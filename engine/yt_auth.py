#!/usr/bin/env python3
"""
더라이어(@theliarkr) YouTube Data API v3 로컬 OAuth · 읽기 전용 검증 헬퍼.

계정 범위: 채널 전용 비공개 OAuth 계정 (다른 계정은 이 모듈에서 참조·사용하지 않는다)

사용법:
  .venv/bin/python engine/yt_auth.py --dry-run                   # 오프라인 점검 (0 units, 네트워크 없음) [기본값]
  .venv/bin/python engine/yt_auth.py --auth-only                 # 브라우저 OAuth → 토큰 생성/갱신 (chmod 600)
  .venv/bin/python engine/yt_auth.py --check                     # 읽기 전용 라이브 검증 (최대 3 units)
  .venv/bin/python engine/yt_auth.py --check --non-interactive   # 헤드리스: 토큰 없으면 브라우저 없이 실패

다른 스크립트에서 재사용:
  import sys; sys.path.insert(0, "engine")
  from yt_auth import get_youtube_service

쿼터 메모:
  - YouTube Data API v3 일일 하드 한도: 10,000 units (HARD_MAX_DAILY_QUOTA)
  - 이 모듈은 '호출 단위 사전 점검'만 수행하며 하루 누적 사용량은 추적하지 않는다.
    하루 누적 관리는 호출 측 스크립트가 YT_DAILY_QUOTA_LIMIT(기본 9,000) 안에서 담당한다.
  - search.list 는 1회 100 units 이므로 이 모듈 어디에서도 호출하지 않는다.

보안 메모:
  - client secret / 토큰 / client_id / token_uri 값은 반환값, 출력, 예외 메시지 어디에도 넣지 않는다.
  - 오프라인 검증 함수는 존재 여부, 권한, 키 존재 여부 같은 상태값(boolean, 모드)만 반환한다.
"""

from __future__ import annotations

import argparse
import json
import os
import secrets
import stat
import sys
import time
from pathlib import Path
from typing import Any

from google.auth.exceptions import GoogleAuthError, RefreshError, TransportError
from google.auth.transport.requests import Request
from google.oauth2.credentials import Credentials
from google_auth_oauthlib.flow import InstalledAppFlow
from googleapiclient.discovery import build
from googleapiclient.errors import HttpError

# ---------------------------------------------------------------------------
# 상수 및 경로
# ---------------------------------------------------------------------------

# 프로젝트 루트 (round-studio/). 이 파일은 engine/ 아래에 있다.
STUDIO_ROOT = Path(__file__).resolve().parent.parent

# 다중 채널 오작업 방지: 동일 계정에 타 채널(letter friends 등)이 공존하므로 반드시 본 채널만 허용
EXPECTED_CHANNEL_ID = "UCqcM9K8tC2dUofyH7tdXUtA"
EXPECTED_CHANNEL_HANDLE = "@theliarkr"
EXPECTED_CHANNEL_NAME = "더라이어"

# OAuth 범위: 읽기 검증 + 향후 댓글 모더레이션(heldForReview → published)
# + 메타데이터/썸네일 수정을 단일 동의로 모두 커버한다.
SCOPES = ["https://www.googleapis.com/auth/youtube.force-ssl"]

DEFAULT_CLIENT_SECRET_REL = ".secrets/yt_client_secret.json"
DEFAULT_TOKEN_REL = ".secrets/yt_token.json"
# 기본 경로에 토큰이 없을 때 .secrets/ 안에서 찾을 토큰 파일 패턴 (정확히 1개일 때만 자동 선택)
TOKEN_GLOB_PATTERN = "yt_token*.json"

# YouTube Data API v3 일일 하드 한도 (이 값을 넘는 설정은 무시되고 상한 적용)
HARD_MAX_DAILY_QUOTA = 10000
# 일일 소프트 한도 기본값 (YT_DAILY_QUOTA_LIMIT 환경변수로 조정)
DEFAULT_DAILY_QUOTA_LIMIT = 9000

# --check 1회 예상 비용: channels.list(1) + playlistItems.list(1) + videos.list(1)
ESTIMATED_CHECK_UNITS = 3
# 최근 업로드 조회 상한 (보수적으로 10으로 제한)
MAX_RECENT_VIDEOS_LIMIT = 10
DEFAULT_RECENT_VIDEOS = 3

# 토큰/시크릿 파일 권한 (소유자 읽기/쓰기만 허용)
SECRET_FILE_MODE = 0o600

# client secret 필수 필드 (값 자체는 어디에도 출력하지 않는다)
REQUIRED_CLIENT_FIELDS = ("client_id", "client_secret", "token_uri")


def _resolve_studio_path(raw: str | None, default_rel: str) -> Path:
  """환경변수 값 또는 기본 상대경로를 절대경로로 변환한다. 상대경로는 STUDIO_ROOT 기준."""
  value = (raw or "").strip() or default_rel
  path = Path(value).expanduser()
  if not path.is_absolute():
    path = STUDIO_ROOT / path
  return path.resolve()


def get_client_secret_path() -> Path:
  """YT_CLIENT_SECRET_PATH 환경변수 또는 기본 경로를 반환한다."""
  return _resolve_studio_path(os.environ.get("YT_CLIENT_SECRET_PATH"), DEFAULT_CLIENT_SECRET_REL)


def get_token_path() -> Path:
  """토큰 경로를 결정한다 (파일 내용은 읽지 않고 경로/존재 여부만 확인).

  1) YT_TOKEN_PATH 환경변수가 있으면 그 경로
  2) STUDIO_ROOT/.secrets/yt_token.json 이 있으면 그 경로
  3) .secrets/ 안의 yt_token*.json 이 정확히 1개면 그 파일 (계정별 파일명을 코드에 하드코딩하지 않기 위함)
  4) 그 외에는 기본 경로 (토큰 생성 위치)
  """
  raw = (os.environ.get("YT_TOKEN_PATH") or "").strip()
  if raw:
    return _resolve_studio_path(raw, DEFAULT_TOKEN_REL)

  default_path = STUDIO_ROOT / DEFAULT_TOKEN_REL
  if default_path.is_file():
    return default_path.resolve()

  secrets_dir = STUDIO_ROOT / ".secrets"
  if secrets_dir.is_dir():
    matches = sorted(p for p in secrets_dir.glob(TOKEN_GLOB_PATTERN) if p.is_file())
    if len(matches) == 1:
      return matches[0].resolve()
  return default_path


def get_quota_limit() -> int:
  """YT_DAILY_QUOTA_LIMIT 을 읽어 양의 정수로 검증하고 HARD_MAX_DAILY_QUOTA 로 상한을 적용한다.

  - 미설정이면 DEFAULT_DAILY_QUOTA_LIMIT(9,000)
  - 비정수/0 이하는 ValueError: 쿼터 가드가 조용히 무력화되는 것을 막기 위함
  """
  raw = os.environ.get("YT_DAILY_QUOTA_LIMIT")
  if raw is None or not raw.strip():
    return DEFAULT_DAILY_QUOTA_LIMIT
  try:
    value = int(raw.strip())
  except ValueError:
    raise ValueError("YT_DAILY_QUOTA_LIMIT 는 양의 정수여야 합니다.") from None
  if value <= 0:
    raise ValueError("YT_DAILY_QUOTA_LIMIT 는 1 이상이어야 합니다.")
  return min(value, HARD_MAX_DAILY_QUOTA)


# ---------------------------------------------------------------------------
# 내부 유틸
# ---------------------------------------------------------------------------


def _file_mode(path: Path) -> int:
  """파일의 권한 비트(예: 0o600)를 반환한다."""
  return stat.S_IMODE(path.stat().st_mode)


def _format_mode(mode: int) -> str:
  """권한 비트를 사람이 읽는 문자열(예: '0o600')로 변환한다."""
  return oct(mode)


def _is_non_empty_str(value: object) -> bool:
  """공백이 아닌 문자열인지 확인한다. 값 자체는 반환하지 않는다."""
  return isinstance(value, str) and value.strip() != ""


def _to_int(value: object) -> int | None:
  """API가 문자열로 주는 통계값을 정수로 변환한다. 없거나 비공개면 None."""
  if value is None:
    return None
  try:
    return int(str(value))
  except (TypeError, ValueError):
    return None


# ---------------------------------------------------------------------------
# 토큰 저장 (원자적 + 보안)
# ---------------------------------------------------------------------------


def save_token_atomic(token_path: Path, credentials: Credentials) -> None:
  """토큰을 임시 파일에 0o600 으로 먼저 만든 뒤 원자적으로 교체한다.

  - 임시 파일은 생성 시점부터 0o600 (내용을 쓰기 전에 권한을 먼저 확보)
  - 실패하면 임시 파일만 삭제한다. 토큰 내용은 예외 메시지에 포함하지 않는다.
  """
  token_path = Path(token_path)
  token_path.parent.mkdir(parents=True, exist_ok=True)

  tmp_path = token_path.parent / f".{token_path.name}.{secrets.token_hex(8)}.tmp"
  fd = os.open(str(tmp_path), os.O_WRONLY | os.O_CREAT | os.O_EXCL, SECRET_FILE_MODE)
  try:
    with os.fdopen(fd, "w", encoding="utf-8") as handle:
      handle.write(credentials.to_json())
      handle.flush()
      os.fsync(handle.fileno())
    os.replace(str(tmp_path), str(token_path))
    # os.replace 후에도 권한을 명시적으로 고정 (기존 파일 권한이 남는 경우 대비)
    os.chmod(str(token_path), SECRET_FILE_MODE)
  except BaseException:
    # 임시 파일 정리 (내용은 읽지 않고 삭제만 수행)
    try:
      tmp_path.unlink()
    except OSError:
      pass
    raise


# ---------------------------------------------------------------------------
# 오프라인 검증 (네트워크 없음, 시크릿 값 반환 없음)
# ---------------------------------------------------------------------------


def validate_client_secret_file(client_secret_path: Path) -> dict[str, Any]:
  """client secret 파일을 오프라인으로 검증한다. 네트워크 호출 없음, 시크릿 값 반환 없음.

  반환 키:
    exists, is_regular_file, mode, permissions_ok, valid_json, client_type("installed"|"web"|None),
    has_client_id, has_client_secret, has_token_uri, valid, errors(list[str]), warnings(list[str])
  """
  result: dict[str, Any] = {
    "exists": False,
    "is_regular_file": False,
    "mode": None,
    "permissions_ok": False,
    "valid_json": False,
    "client_type": None,
    "has_client_id": False,
    "has_client_secret": False,
    "has_token_uri": False,
    "valid": False,
    "errors": [],
    "warnings": [],
  }
  errors: list[str] = result["errors"]
  warnings: list[str] = result["warnings"]

  path = Path(client_secret_path)
  if not path.exists():
    errors.append(
      "client secret 파일이 없습니다. Google Cloud Console에서 '데스크톱 앱' 타입 OAuth 클라이언트 JSON을 받아 해당 경로에 두세요."
    )
    return result
  result["exists"] = True

  if not path.is_file():
    errors.append("client secret 경로가 일반 파일이 아닙니다.")
    return result
  result["is_regular_file"] = True

  # 그룹/기타 사용자 읽기 권한이 있으면 경고 (valid 판정에는 영향 없음)
  mode = _file_mode(path)
  result["mode"] = _format_mode(mode)
  result["permissions_ok"] = (mode & 0o077) == 0
  if not result["permissions_ok"]:
    warnings.append("그룹/기타 사용자에게 읽기 권한이 있습니다. chmod 600 을 권장합니다.")

  # 파싱 오류 메시지에는 파일 내용이 들어가지 않도록 고정 문구만 사용
  try:
    with path.open("r", encoding="utf-8") as handle:
      payload = json.load(handle)
  except (OSError, json.JSONDecodeError, UnicodeDecodeError):
    errors.append("JSON 파싱에 실패했습니다. 파일이 손상되었거나 JSON 형식이 아닙니다.")
    return result
  result["valid_json"] = True

  if not isinstance(payload, dict):
    errors.append("최상위 JSON 구조가 객체가 아닙니다.")
    return result

  client_type: str | None = None
  for key in ("installed", "web"):
    if isinstance(payload.get(key), dict):
      client_type = key
      break
  if client_type is None:
    errors.append('최상위에 "installed" 또는 "web" 객체가 없습니다.')
    return result
  result["client_type"] = client_type

  section = payload[client_type]
  for field in REQUIRED_CLIENT_FIELDS:
    present = _is_non_empty_str(section.get(field))
    result[f"has_{field}"] = present
    if not present:
      errors.append(f'"{client_type}.{field}" 값이 없거나 비어 있습니다.')

  result["valid"] = not errors
  return result


def inspect_token_file(token_path: Path) -> dict[str, Any]:
  """토큰 파일의 존재, 권한, 키 존재 여부만 확인한다. 토큰/refresh_token 값은 반환하지 않는다."""
  result: dict[str, Any] = {
    "exists": False,
    "mode": None,
    "permissions_ok": False,
    "valid_json": False,
    "has_token": False,
    "has_refresh_token": False,
    "has_scopes": False,
    "scopes_match": False,
  }

  path = Path(token_path)
  if not path.is_file():
    return result
  result["exists"] = True

  mode = _file_mode(path)
  result["mode"] = _format_mode(mode)
  result["permissions_ok"] = (mode & 0o777) == SECRET_FILE_MODE

  try:
    with path.open("r", encoding="utf-8") as handle:
      payload = json.load(handle)
  except (OSError, json.JSONDecodeError, UnicodeDecodeError):
    return result
  if not isinstance(payload, dict):
    return result
  result["valid_json"] = True

  result["has_token"] = _is_non_empty_str(payload.get("token"))
  result["has_refresh_token"] = _is_non_empty_str(payload.get("refresh_token"))

  scopes = payload.get("scopes")
  if isinstance(scopes, list):
    granted = {item for item in scopes if isinstance(item, str)}
    result["has_scopes"] = len(granted) > 0
    result["scopes_match"] = set(SCOPES).issubset(granted)
  return result


# ---------------------------------------------------------------------------
# 인증 (재사용 가능한 공개 API)
# ---------------------------------------------------------------------------


def get_credentials(
  interactive: bool = True,
  client_secret_path: Path | None = None,
  token_path: Path | None = None,
) -> Credentials:
  """저장된 토큰 로드 → 만료 시 refresh → (interactive일 때만) 브라우저 OAuth 순서로 자격 증명을 얻는다.

  - interactive=False 인데 쓸 수 있는 토큰이 없으면 RuntimeError (헤드리스 실행에서 브라우저를 열지 않음)
  - 토큰 범위(scopes)가 SCOPES 를 포함하지 않으면 재동의가 필요하므로 없는 것으로 취급한다.
  """
  secret_path = Path(client_secret_path) if client_secret_path is not None else get_client_secret_path()
  token_file = Path(token_path) if token_path is not None else get_token_path()

  creds: Credentials | None = None
  if token_file.is_file():
    try:
      loaded = Credentials.from_authorized_user_file(str(token_file), SCOPES)
    except (ValueError, OSError):
      # 손상된 토큰: 내용을 노출하지 않고 재인증 경로로 넘긴다
      loaded = None
    if loaded is not None and set(SCOPES).issubset(set(loaded.scopes or [])):
      creds = loaded

  if creds is not None and creds.valid:
    return creds

  if creds is not None and creds.refresh_token:
    refresh_err: Exception | None = None
    for attempt in range(2):
      try:
        creds.refresh(Request())
        refresh_err = None
        break
      except TransportError as exc:
        refresh_err = exc
        if attempt == 0:
          time.sleep(1.5)
          continue
      except RefreshError as exc:
        refresh_err = exc
        break
    if refresh_err is None:
      save_token_atomic(token_file, creds)
      return creds
    if isinstance(refresh_err, TransportError):
      raise refresh_err
    # 토큰이 폐기/만료되어 refresh 불가 → 재인증 필요
    if not interactive:
      raise RuntimeError(
        "YouTube OAuth refresh_token 이 만료·철회되었거나 클라이언트 시크릿과 불일치합니다. "
        "로컬에서 `.venv/bin/python engine/yt_auth.py --auth-only` 로 재인증 후 GitHub Secret(YT_TOKEN_JSON)을 갱신하세요."
      ) from None
    creds = None

  if not interactive:
    raise RuntimeError(
      "사용 가능한 YouTube 토큰이 없습니다. 먼저 `.venv/bin/python engine/yt_auth.py --auth-only` 를 실행해 "
      "채널 전용 비공개 OAuth 계정으로 인증하세요."
    )

  secret_report = validate_client_secret_file(secret_path)
  if not secret_report["valid"]:
    raise RuntimeError("client secret 검증 실패: " + " / ".join(secret_report["errors"]))
  if secret_report["client_type"] != "installed":
    # InstalledAppFlow 는 '데스크톱 앱'(installed) 타입만 지원한다
    raise RuntimeError("로컬 OAuth 흐름은 '데스크톱 앱'(installed) 타입 client secret 이 필요합니다.")

  flow = InstalledAppFlow.from_client_secrets_file(str(secret_path), SCOPES)
  new_creds = flow.run_local_server(port=0, open_browser=True)
  save_token_atomic(token_file, new_creds)
  return new_creds


def get_youtube_service(
  interactive: bool = True,
  client_secret_path: Path | None = None,
  token_path: Path | None = None,
) -> Any:
  """인증된 YouTube Data API v3 서비스 객체를 반환한다. cache_discovery=False 로 디스크 캐시를 만들지 않는다."""
  creds = get_credentials(
    interactive=interactive,
    client_secret_path=client_secret_path,
    token_path=token_path,
  )
  return build("youtube", "v3", credentials=creds, cache_discovery=False)


# ---------------------------------------------------------------------------
# 읽기 전용 라이브 검증 (최대 3 units)
# ---------------------------------------------------------------------------


def assert_theliar_channel(
  youtube: Any,
  expected_channel_id: str = EXPECTED_CHANNEL_ID,
  part: str = "snippet,contentDetails",
) -> dict[str, Any]:
  """인증된 YouTube 채널이 더라이어(UCqcM9K8tC2dUofyH7tdXUtA)인지 하드 검증한다.

  동일 계정에 letter friends 등 타 채널이 연결된 상태에서 오작업이 나지 않도록 불일치 시 즉시 중단한다.
  """
  channel_resp = youtube.channels().list(part=part, mine=True).execute()
  items = channel_resp.get("items", [])
  if not items:
    raise RuntimeError(
      "인증된 계정에서 채널을 찾지 못했습니다. 인증한 계정이 @theliarkr 채널 권한을 가진 채널 전용 비공개 OAuth 계정인지 확인하세요."
    )
  channel = items[0]
  actual_id = channel.get("id")
  if actual_id != expected_channel_id:
    snippet = channel.get("snippet", {})
    actual_title = snippet.get("title") or "?"
    actual_handle = snippet.get("customUrl") or "?"
    raise RuntimeError(
      f"채널 불일치로 즉시 중단합니다: 현재={actual_id} ({actual_title} / {actual_handle}), "
      f"필수={expected_channel_id} ({EXPECTED_CHANNEL_NAME} {EXPECTED_CHANNEL_HANDLE})"
    )
  return channel


def verify_channel_readonly(youtube: Any, max_videos: int = DEFAULT_RECENT_VIDEOS) -> dict[str, Any]:
  """읽기 전용으로 채널 상태를 확인한다. 최대 ESTIMATED_CHECK_UNITS(3 units)만 사용한다.

  호출 순서 (search.list 는 100 units 이므로 절대 호출하지 않는다):
    1) channels.list(mine=True)            ~1 unit  더라이어 채널 ID 검증 + 통계/uploads ID
    2) playlistItems.list(uploads)         ~1 unit  최근 업로드 영상 ID 수집
    3) videos.list(id=...)                 ~1 unit  영상 제목/조회수/좋아요/댓글수

  사전 점검: ESTIMATED_CHECK_UNITS 가 get_quota_limit() 보다 크면 API를 호출하기 전에 중단한다.
  주의: 하루 누적 사용량은 추적하지 않는다 (호출 측 책임).
  """
  limit = get_quota_limit()
  if ESTIMATED_CHECK_UNITS > limit:
    raise RuntimeError(f"예상 사용량({ESTIMATED_CHECK_UNITS} units)이 일일 소프트 한도({limit})를 넘어 중단합니다.")
  if not 0 <= max_videos <= MAX_RECENT_VIDEOS_LIMIT:
    raise ValueError(f"max_videos 는 0 이상 {MAX_RECENT_VIDEOS_LIMIT} 이하여야 합니다.")

  units_used = 0

  # 1) 채널 정보 + UCqcM9K8tC2dUofyH7tdXUtA 하드 검증 (1 unit)
  channel = assert_theliar_channel(youtube, part="snippet,statistics,contentDetails")
  units_used += 1
  snippet = channel.get("snippet", {})
  statistics = channel.get("statistics", {})
  uploads_id = channel.get("contentDetails", {}).get("relatedPlaylists", {}).get("uploads")

  recent_videos: list[dict[str, Any]] = []
  if uploads_id and max_videos > 0:
    # 2) 업로드 플레이리스트에서 최근 영상 ID 수집 (1 unit)
    playlist_resp = youtube.playlistItems().list(
      part="contentDetails",
      playlistId=uploads_id,
      maxResults=max_videos,
    ).execute()
    units_used += 1
    video_ids = [
      entry.get("contentDetails", {}).get("videoId")
      for entry in playlist_resp.get("items", [])
    ]
    video_ids = [vid for vid in video_ids if vid]

    if video_ids:
      # 3) 영상 통계 일괄 조회 (1 unit, 최대 50개까지 한 번에)
      videos_resp = youtube.videos().list(part="snippet,statistics", id=",".join(video_ids)).execute()
      units_used += 1
      by_id = {video.get("id"): video for video in videos_resp.get("items", [])}
      # 플레이리스트 순서(최신순)를 유지
      for vid in video_ids:
        video = by_id.get(vid)
        if video is None:
          continue
        video_snippet = video.get("snippet", {})
        video_stats = video.get("statistics", {})
        recent_videos.append(
          {
            "id": vid,
            "title": video_snippet.get("title"),
            "publishedAt": video_snippet.get("publishedAt"),
            "viewCount": _to_int(video_stats.get("viewCount")),
            "likeCount": _to_int(video_stats.get("likeCount")),
            "commentCount": _to_int(video_stats.get("commentCount")),  # 댓글 비활성화 시 None
          }
        )

  return {
    "channel_id": channel.get("id"),
    "title": snippet.get("title"),
    "customUrl": snippet.get("customUrl"),
    "subscriberCount": _to_int(statistics.get("subscriberCount")),  # 비공개/미제공 시 None
    "viewCount": _to_int(statistics.get("viewCount")),
    "videoCount": _to_int(statistics.get("videoCount")),
    "uploads_playlist_id": uploads_id,
    "channel_count": 1,
    "estimated_quota_units": units_used,
    "daily_quota_limit": limit,
    "recent_videos": recent_videos,
  }


# ---------------------------------------------------------------------------
# CLI
# ---------------------------------------------------------------------------


def _print_report(title: str, report: dict[str, Any]) -> None:
  """오프라인 점검 결과를 출력한다. errors/warnings 를 제외한 나머지는 상태값(boolean, 모드, 경로)만 담긴다."""
  print(f"[{title}]")
  for key, value in report.items():
    if key in ("errors", "warnings"):
      continue
    print(f"  {key}: {value}")
  for message in report.get("warnings", []):
    print(f"  [경고] {message}")
  for message in report.get("errors", []):
    print(f"  [오류] {message}")


def run_dry_run() -> int:
  """오프라인 점검. API 호출 0 units, 네트워크 없음. client secret 이 유효하면 0, 아니면 1."""
  secret_path = get_client_secret_path()
  token_path = get_token_path()

  secret_report = validate_client_secret_file(secret_path)
  token_report = inspect_token_file(token_path)

  quota_error: str | None = None
  quota_limit: int | None = None
  try:
    quota_limit = get_quota_limit()
  except ValueError as exc:
    quota_error = str(exc)

  print("[yt_auth] 오프라인 점검 (--dry-run, API 호출 0 units)")
  print(f"  STUDIO_ROOT: {STUDIO_ROOT}")
  print(f"  계정 범위 (SCOPES): {', '.join(SCOPES)}")
  print("  계정: 채널 전용 비공개 OAuth 계정 (@theliarkr 채널)")
  print()
  print(f"[client secret] 경로: {secret_path}")
  _print_report("client secret 상태", secret_report)
  print()
  print(f"[token] 경로: {token_path}")
  _print_report("token 상태", token_report)
  print()
  print("[quota guard]")
  print(f"  일일 소프트 한도: {quota_limit if quota_limit is not None else '오류'}")
  print(f"  하드 상한: {HARD_MAX_DAILY_QUOTA}")
  print(f"  --check 예상 사용량: {ESTIMATED_CHECK_UNITS} units")
  if quota_error:
    print(f"  [오류] {quota_error}")
  print()

  ok = secret_report["valid"] and quota_error is None
  print("결과: OK" if ok else "결과: FAIL")
  return 0 if ok else 1


def run_auth_only() -> int:
  """브라우저 OAuth 를 실행해 토큰을 만들거나 갱신한다. 토큰 값은 출력하지 않는다."""
  secret_path = get_client_secret_path()
  token_path = get_token_path()

  print("[auth-only] 브라우저가 열리면 채널 전용 비공개 OAuth 계정을 선택하고 @theliarkr 채널 권한을 허용하세요.")
  try:
    get_credentials(interactive=True, client_secret_path=secret_path, token_path=token_path)
  except (RuntimeError, ValueError, OSError, GoogleAuthError) as exc:
    print(f"[실패] {exc}")
    return 1

  # 기존 유효 토큰을 그대로 쓴 경우에도 권한을 0o600 으로 보장
  if token_path.is_file():
    os.chmod(str(token_path), SECRET_FILE_MODE)

  print("[완료] 토큰 준비 완료")
  print(f"  토큰 경로: {token_path}")
  print(f"  권한(mode): {_format_mode(_file_mode(token_path))}")
  print(f"  scopes: {', '.join(SCOPES)}")
  print("  (토큰 값은 출력하지 않습니다)")
  return 0


def run_check(interactive: bool) -> int:
  """읽기 전용 라이브 검증 (최대 3 units). 실패 시 1."""
  try:
    youtube = get_youtube_service(interactive=interactive)
    summary = verify_channel_readonly(youtube, max_videos=DEFAULT_RECENT_VIDEOS)
  except HttpError as exc:
    # 응답 본문에는 민감 정보가 있을 수 있으므로 상태 코드만 출력
    status = getattr(exc.resp, "status", "?")
    print(f"[실패] YouTube API 오류 (HTTP {status}). 응답 본문은 출력하지 않습니다.")
    return 1
  except (RuntimeError, ValueError, OSError, GoogleAuthError) as exc:
    print(f"[실패] {exc}")
    return 1

  subscribers = summary["subscriberCount"]
  print("[check] 읽기 전용 검증 완료")
  print(f"  채널 ID: {summary['channel_id']}")
  print(f"  채널 제목: {summary['title']}")
  print(f"  핸들(customUrl): {summary['customUrl']}")
  print(f"  구독자: {subscribers if subscribers is not None else '비공개 또는 미제공'}")
  print(f"  총 조회수: {summary['viewCount']}")
  print(f"  영상 수: {summary['videoCount']}")
  print(f"  uploads 플레이리스트: {summary['uploads_playlist_id']}")
  print(f"  예상 쿼터 사용량: {summary['estimated_quota_units']} units "
        f"(일일 소프트 한도 {summary['daily_quota_limit']}, 하드 상한 {HARD_MAX_DAILY_QUOTA})")
  if summary["channel_count"] > 1:
    print(f"  [경고] 인증 계정에 채널이 {summary['channel_count']}개 있어 첫 번째 채널을 사용했습니다.")

  videos = summary["recent_videos"]
  print(f"  최근 업로드 {len(videos)}개:")
  for video in videos:
    print(
      f"    - {video['title']} | 조회 {video['viewCount']} | 좋아요 {video['likeCount']} "
      f"| 댓글 {video['commentCount']} | {video['publishedAt']}"
    )
  return 0


def build_parser() -> argparse.ArgumentParser:
  parser = argparse.ArgumentParser(
    description="더라이어 YouTube Data API v3 로컬 OAuth · 읽기 전용 검증 헬퍼 (채널 전용 비공개 OAuth 계정)",
  )
  mode_group = parser.add_mutually_exclusive_group()
  mode_group.add_argument(
    "--dry-run",
    action="store_true",
    help="오프라인 점검 (0 units, 네트워크 없음). 플래그를 주지 않으면 기본 동작.",
  )
  mode_group.add_argument(
    "--auth-only",
    action="store_true",
    help="브라우저 OAuth 로 토큰 생성/갱신 (chmod 600)",
  )
  mode_group.add_argument(
    "--check",
    action="store_true",
    help="읽기 전용 라이브 검증 (최대 3 units, search.list 미사용)",
  )
  parser.add_argument(
    "--non-interactive",
    action="store_true",
    help="--check 전용: 사용 가능한 토큰이 없으면 브라우저를 열지 않고 실패",
  )
  return parser


def main(argv: list[str] | None = None) -> int:
  parser = build_parser()
  args = parser.parse_args(argv)

  if args.non_interactive and not args.check:
    parser.error("--non-interactive 는 --check 와 함께만 사용할 수 있습니다.")

  if args.auth_only:
    return run_auth_only()
  if args.check:
    return run_check(interactive=not args.non_interactive)
  # --dry-run 이거나 플래그 없음 (기본값)
  return run_dry_run()


if __name__ == "__main__":
  sys.exit(main())
