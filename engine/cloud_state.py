#!/usr/bin/env python3
"""
더라이어(@theliarkr) 클라우드 봇(Ep03 / Ep08) 무손실 원자적 상태 동기화 모듈 (stdlib 전용).

목적:
  - GitHub Actions `actions/cache` 의 키 충돌·캐시 유실·롤백 버그를 영구 제거한다.
  - 비민감 운영 상태(타임스탬프·단위 카운터·불투명 ID·해시만 허용, 개인정보·댓글 본문·닉네임·시크릿 절대 금지)를
    1) GitHub Repository Variables (`EP03_RUNTIME_STATE` / `EP08_RUNTIME_STATE`)
    2) 고아 브랜치 `runtime-state` (`state/ep03.json` / `state/ep08.json`, Contents REST API CAS)
    양쪽에 원자적으로 읽고/쓰며, `updated_at_epoch` 가 더 최신인 스냅샷을 자동 선택한다.

사용법 (GitHub Actions workflow 내 pip install 전후 어디서나 실행 가능):
  python engine/cloud_state.py pull --bot ep03 --out .ep03-state/quota_state.json
  python engine/cloud_state.py push --bot ep03 --in  .ep03-state/quota_state.json
"""

from __future__ import annotations

import argparse
import base64
import json
import os
import secrets
import sys
import time
import urllib.error
import urllib.request
from pathlib import Path
from typing import Any, Dict, Iterable, Optional, Tuple

GITHUB_API_BASE = "https://api.github.com"
DEFAULT_STATE_BRANCH = "runtime-state"
DEFAULT_TIMEOUT_SEC = 10.0

BOT_SPECS: Dict[str, Dict[str, Any]] = {
  "ep03": {
    "var_name": "EP03_RUNTIME_STATE",
    "branch_path": "state/ep03.json",
    "allow_keys": (
      "schema_v",
      "updated_at_epoch",
      "date",
      "quota_timezone",
      "units_used",
      "last_video_id",
      "last_check_epoch",
      "last_write_epoch",
      "cooldown_until_epoch",
      "next_poll_sec",
      "cloud_poll_step",
      "daemon_poll_step",
      "idle_streak",
      "last_like_count",
      "last_thumb_likes",
      "last_like_delta",
      "published_at",
      "scheduled_publish_at",
      "surge_until_epoch",
    ),
  },
  "ep08": {
    "var_name": "EP08_RUNTIME_STATE",
    "branch_path": "state/ep08.json",
    "allow_keys": (
      "schema_v",
      "updated_at_epoch",
      "date",
      "quota_timezone",
      "units_used",
      "last_video_id",
      "last_privacy_status",
      "published_at",
      "scheduled_publish_at",
      "last_boundary_utc",
      "last_check_epoch",
      "last_write_epoch",
      "last_winner_comment_id",
      "last_winner_render_hash",
      "last_winner_effective_time",
      "total_swaps",
      "initial_comment_done",
      "initial_comment_id",
    ),
  },
}


def sanitize_runtime_state(bot: str, raw: Dict[str, Any], *, stamp_now: Optional[float] = None) -> Dict[str, Any]:
  """개인정보·댓글 본문·닉네임·시크릿을 원천 차단하고 허용된 비민감 운영 필드만 남긴다."""
  if bot not in BOT_SPECS:
    raise ValueError(f"지원하지 않는 bot 타입: {bot}")
  allow = set(BOT_SPECS[bot]["allow_keys"])
  cleaned: Dict[str, Any] = {}
  for key in BOT_SPECS[bot]["allow_keys"]:
    if key in raw:
      cleaned[key] = raw[key]

  # 하위 호환: ep03 last_thumb_like_count -> last_thumb_likes 정규화
  if bot == "ep03" and cleaned.get("last_thumb_likes") is None and raw.get("last_thumb_like_count") is not None:
    cleaned["last_thumb_likes"] = raw.get("last_thumb_like_count")

  cleaned["schema_v"] = 2
  if stamp_now is not None:
    cleaned["updated_at_epoch"] = round(float(stamp_now), 3)
  elif "updated_at_epoch" not in cleaned or not _is_finite_number(cleaned.get("updated_at_epoch")):
    cleaned["updated_at_epoch"] = 0.0

  # 혹시라도 allow 이외 키가 섞이지 않았는지 이중 확인
  return {k: v for k, v in cleaned.items() if k in allow}


def _is_finite_number(val: Any) -> bool:
  if isinstance(val, bool) or not isinstance(val, (int, float)):
    return False
  return val == val and abs(float(val)) != float("inf")


def parse_state_json(raw_text: str, bot: str) -> Optional[Dict[str, Any]]:
  if not raw_text or not raw_text.strip():
    return None
  try:
    loaded = json.loads(raw_text)
  except (json.JSONDecodeError, ValueError):
    return None
  if not isinstance(loaded, dict):
    return None
  return sanitize_runtime_state(bot, loaded)


def pick_freshest_state(bot: str, candidates: Iterable[Tuple[str, Optional[Dict[str, Any]]]]) -> Tuple[str, Optional[Dict[str, Any]]]:
  """여러 백엔드에서 읽은 상태 중 가장 최신(updated_at_epoch 우선, 같으면 units_used/last_check_epoch 우선)을 선택한다."""
  best_src = "none"
  best_state: Optional[Dict[str, Any]] = None
  best_rank: Tuple[float, float, int] = (-1.0, -1.0, -1)

  for src, st in candidates:
    if not isinstance(st, dict):
      continue
    clean = sanitize_runtime_state(bot, st)
    upd = float(clean.get("updated_at_epoch") or 0.0) if _is_finite_number(clean.get("updated_at_epoch")) else 0.0
    chk = float(clean.get("last_check_epoch") or 0.0) if _is_finite_number(clean.get("last_check_epoch")) else 0.0
    units = int(clean.get("units_used") or 0) if _is_finite_number(clean.get("units_used")) else 0
    rank = (upd, chk, units)
    if best_state is None or rank > best_rank:
      best_rank = rank
      best_state = clean
      best_src = src
  return best_src, best_state


def _gh_request(
  method: str,
  url: str,
  token: str,
  payload: Optional[Dict[str, Any]] = None,
  timeout: float = DEFAULT_TIMEOUT_SEC,
) -> Tuple[int, Optional[Dict[str, Any]]]:
  headers = {
    "Accept": "application/vnd.github+json",
    "X-GitHub-Api-Version": "2022-11-28",
    "User-Agent": "theliar-yt-meta-sync/2.0",
  }
  if token:
    headers["Authorization"] = f"Bearer {token}"
  data_bytes: Optional[bytes] = None
  if payload is not None:
    headers["Content-Type"] = "application/json"
    data_bytes = json.dumps(payload, ensure_ascii=False, separators=(",", ":")).encode("utf-8")

  req = urllib.request.Request(url, data=data_bytes, headers=headers, method=method.upper())
  try:
    with urllib.request.urlopen(req, timeout=timeout) as resp:
      status = int(resp.status)
      body = resp.read().decode("utf-8", errors="replace").strip()
      parsed = json.loads(body) if body else None
      return status, parsed if isinstance(parsed, dict) else None
  except urllib.error.HTTPError as exc:
    return int(exc.code), None
  except (urllib.error.URLError, TimeoutError, OSError, json.JSONDecodeError, ValueError):
    return 0, None


def read_repo_variable(repo: str, var_name: str, token: str) -> Optional[str]:
  if not repo or not token:
    return None
  url = f"{GITHUB_API_BASE}/repos/{repo}/actions/variables/{var_name}"
  status, data = _gh_request("GET", url, token)
  if status == 200 and isinstance(data, dict):
    val = data.get("value")
    return str(val) if isinstance(val, str) else None
  return None


def write_repo_variable(repo: str, var_name: str, value: str, token: str) -> Tuple[bool, int]:
  """GitHub Repository Variable 을 PATCH(없으면 POST) 로 원자 갱신한다. 토큰 값은 절대 출력하지 않는다."""
  if not repo or not token:
    return False, 0
  patch_url = f"{GITHUB_API_BASE}/repos/{repo}/actions/variables/{var_name}"
  status, _ = _gh_request("PATCH", patch_url, token, {"name": var_name, "value": value})
  if 200 <= status < 300:
    return True, status
  if status == 404:
    post_url = f"{GITHUB_API_BASE}/repos/{repo}/actions/variables"
    p_status, _ = _gh_request("POST", post_url, token, {"name": var_name, "value": value})
    return (200 <= p_status < 300), p_status
  return False, status


def read_branch_state(
  repo: str,
  branch_path: str,
  token: str,
  branch: str = DEFAULT_STATE_BRANCH,
) -> Tuple[Optional[str], Optional[str]]:
  """고아 브랜치(runtime-state)의 상태 JSON 과 Git blob SHA 를 반환한다."""
  if not repo:
    return None, None
  url = f"{GITHUB_API_BASE}/repos/{repo}/contents/{branch_path}?ref={branch}"
  status, data = _gh_request("GET", url, token)
  if status != 200 or not isinstance(data, dict):
    return None, None
  sha = str(data.get("sha") or "").strip() or None
  content_b64 = data.get("content")
  if not isinstance(content_b64, str):
    return None, sha
  try:
    decoded = base64.b64decode(content_b64.encode("ascii")).decode("utf-8")
    return decoded, sha
  except Exception:
    return None, sha


def write_branch_state(
  repo: str,
  branch_path: str,
  state_json: str,
  token: str,
  *,
  bot: str,
  branch: str = DEFAULT_STATE_BRANCH,
  max_retries: int = 3,
) -> Tuple[bool, int]:
  """GitHub Contents API 로 runtime-state 브랜치에 CAS(sha 확인 + 409 재시도) 저장한다."""
  if not repo or not token:
    return False, 0
  url = f"{GITHUB_API_BASE}/repos/{repo}/contents/{branch_path}"
  encoded = base64.b64encode((state_json + "\n").encode("utf-8")).decode("ascii")

  last_status = 0
  for attempt in range(max_retries):
    _, sha = read_branch_state(repo, branch_path, token, branch=branch)
    payload: Dict[str, Any] = {
      "message": f"chore(state): update {bot} runtime state [skip ci]",
      "content": encoded,
      "branch": branch,
    }
    if sha:
      payload["sha"] = sha
    status, _ = _gh_request("PUT", url, token, payload)
    last_status = status
    if 200 <= status < 300:
      return True, status
    if status == 409 and attempt + 1 < max_retries:
      time.sleep(0.5 * (attempt + 1))
      continue
    break
  return False, last_status


def _write_json_atomic(path: Path, data: Dict[str, Any]) -> None:
  path.parent.mkdir(parents=True, exist_ok=True)
  tmp_path = path.parent / f".{path.name}.{secrets.token_hex(6)}.tmp"
  try:
    with tmp_path.open("w", encoding="utf-8") as handle:
      json.dump(data, handle, ensure_ascii=False, indent=2)
      handle.flush()
      os.fsync(handle.fileno())
    os.replace(str(tmp_path), str(path))
  finally:
    if tmp_path.exists():
      try:
        tmp_path.unlink()
      except OSError:
        pass


def pull_state(
  bot: str,
  out_path: Path,
  *,
  repo: str,
  var_env_value: str = "",
  vars_token: str = "",
  contents_token: str = "",
  branch: str = DEFAULT_STATE_BRANCH,
) -> Tuple[str, Optional[Dict[str, Any]]]:
  spec = BOT_SPECS[bot]
  var_name = spec["var_name"]
  branch_path = spec["branch_path"]

  candidates: list[Tuple[str, Optional[Dict[str, Any]]]] = []

  if out_path.is_file():
    try:
      candidates.append(("local_file", parse_state_json(out_path.read_text(encoding="utf-8"), bot)))
    except OSError:
      pass

  if var_env_value.strip():
    candidates.append((f"env:{var_name}", parse_state_json(var_env_value, bot)))

  if vars_token:
    api_var = read_repo_variable(repo, var_name, vars_token)
    if api_var:
      candidates.append((f"api_var:{var_name}", parse_state_json(api_var, bot)))

  read_tok = contents_token or vars_token
  branch_raw, _ = read_branch_state(repo, branch_path, read_tok, branch=branch)
  if branch_raw:
    candidates.append((f"branch:{branch}", parse_state_json(branch_raw, bot)))

  winner_src, winner_state = pick_freshest_state(bot, candidates)
  if winner_state is not None:
    _write_json_atomic(out_path, winner_state)
  return winner_src, winner_state


def push_state(
  bot: str,
  in_path: Path,
  *,
  repo: str,
  vars_token: str = "",
  contents_token: str = "",
  branch: str = DEFAULT_STATE_BRANCH,
  now_epoch: Optional[float] = None,
) -> Dict[str, Any]:
  spec = BOT_SPECS[bot]
  var_name = spec["var_name"]
  branch_path = spec["branch_path"]

  if not in_path.is_file():
    return {"ok": False, "reason": "no_local_state_file"}

  try:
    raw = json.loads(in_path.read_text(encoding="utf-8"))
  except (OSError, json.JSONDecodeError, ValueError):
    return {"ok": False, "reason": "invalid_local_state_json"}

  if not isinstance(raw, dict):
    return {"ok": False, "reason": "non_dict_local_state"}

  sanitized = sanitize_runtime_state(bot, raw, stamp_now=(time.time() if now_epoch is None else now_epoch))
  compact_json = json.dumps(sanitized, ensure_ascii=False, separators=(",", ":"))

  var_ok, var_status = False, 0
  if vars_token:
    var_ok, var_status = write_repo_variable(repo, var_name, compact_json, vars_token)

  branch_tok = contents_token or vars_token
  branch_ok, branch_status = False, 0
  if branch_tok:
    branch_ok, branch_status = write_branch_state(
      repo, branch_path, compact_json, branch_tok, bot=bot, branch=branch
    )

  return {
    "ok": bool(var_ok or branch_ok),
    "var_name": var_name,
    "var_ok": var_ok,
    "var_status": var_status,
    "branch": branch,
    "branch_path": branch_path,
    "branch_ok": branch_ok,
    "branch_status": branch_status,
    "units_used": sanitized.get("units_used"),
    "pt_date": sanitized.get("date"),
  }


def main(argv: Optional[list[str]] = None) -> int:
  parser = argparse.ArgumentParser(description="더라이어 클라우드 봇 무손실 상태 동기화 (stdlib 전용)")
  sub = parser.add_subparsers(dest="cmd", required=True)

  for action in ("pull", "push"):
    p = sub.add_parser(action)
    p.add_argument("--bot", required=True, choices=tuple(BOT_SPECS.keys()))
    if action == "pull":
      p.add_argument("--out", required=True, type=Path)
    else:
      p.add_argument("--in", dest="in_path", required=True, type=Path)
    p.add_argument("--repo", default=os.environ.get("GITHUB_REPOSITORY", "flwkemd/yt-meta-sync"))
    p.add_argument("--branch", default=DEFAULT_STATE_BRANCH)

  args = parser.parse_args(argv)
  vars_token = (os.environ.get("GH_VARS_TOKEN") or os.environ.get("GH_PAT") or "").strip()
  contents_token = (os.environ.get("GITHUB_TOKEN") or os.environ.get("GH_TOKEN") or "").strip()

  if args.cmd == "pull":
    var_name = BOT_SPECS[args.bot]["var_name"]
    var_env_value = os.environ.get(var_name, "")
    src, st = pull_state(
      args.bot,
      args.out,
      repo=args.repo,
      var_env_value=var_env_value,
      vars_token=vars_token,
      contents_token=contents_token,
      branch=args.branch,
    )
    if st is None:
      print(f"[cloud_state] pull ({args.bot}): 기존 상태 없음 (초기 실행 또는 Self-Healing 진행)")
    else:
      print(
        f"[cloud_state] pull ({args.bot}): source={src} | date={st.get('date')} | "
        f"units={st.get('units_used')} | video={st.get('last_video_id')}"
      )
    return 0

  summary = push_state(
    args.bot,
    args.in_path,
    repo=args.repo,
    vars_token=vars_token,
    contents_token=contents_token,
    branch=args.branch,
  )
  print(
    f"[cloud_state] push ({args.bot}): ok={summary.get('ok')} | "
    f"var={summary.get('var_ok')}(HTTP {summary.get('var_status')}) | "
    f"branch={summary.get('branch_ok')}(HTTP {summary.get('branch_status')}) | "
    f"date={summary.get('pt_date')} | units={summary.get('units_used')}"
  )
  return 0 if summary.get("ok") else 1


if __name__ == "__main__":
  sys.exit(main())
