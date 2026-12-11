#!/usr/bin/env python3
"""
더라이어(@theliarkr) cron-job.org 원샷 자동 프로비저너.

사용법:
  CRONJOB_API_KEY=<key> GH_PAT=<fine_grained_pat> python3 cloud_cron/cronjob_org/provision_cronjob_org.py

동작:
  - 기존 잡 목록을 조회해 동일 제목 잡이 있으면 PATCH, 없으면 PUT 으로 2개 잡을 생성/갱신한다:
    1) theliar-ep08-quarter: Asia/Seoul 매시 00, 15, 30, 45분 정각 (ep08_throne_thumb.yml)
    2) theliar-ep03-interval: 매 5분 (ep03_live_like.yml, respect_schedule=true → 5m→10m→15m→30m→1h→2h→3h→6h 봇 제어)
  - API 키/PAT 값은 출력하지 않는다.
"""

from __future__ import annotations

import json
import os
import sys
import urllib.error
import urllib.request
from typing import Any, Dict, List, Optional

API_BASE = "https://api.cron-job.org"
GH_REPO = "flwkemd/yt-meta-sync"


def _req(method: str, path: str, api_key: str, payload: Optional[Dict[str, Any]] = None) -> Dict[str, Any]:
  headers = {
    "Authorization": f"Bearer {api_key}",
    "Content-Type": "application/json",
    "User-Agent": "theliar-cronjob-setup/2.0",
  }
  data = json.dumps(payload).encode("utf-8") if payload is not None else None
  req = urllib.request.Request(f"{API_BASE}{path}", data=data, headers=headers, method=method)
  with urllib.request.urlopen(req, timeout=15) as resp:
    raw = resp.read().decode("utf-8", errors="replace").strip()
    return json.loads(raw) if raw else {}


def _job_spec(title: str, workflow_file: str, inputs: Dict[str, str], minutes: List[int], gh_pat: str) -> Dict[str, Any]:
  return {
    "job": {
      "title": title,
      "url": f"https://api.github.com/repos/{GH_REPO}/actions/workflows/{workflow_file}/dispatches",
      "enabled": True,
      "saveResponses": False,
      "requestMethod": 1,  # POST
      "schedule": {
        "timezone": "Asia/Seoul",
        "expiresAt": 0,
        "hours": [-1],
        "mdays": [-1],
        "minutes": minutes,
        "months": [-1],
        "wdays": [-1],
      },
      "extendedData": {
        "headers": {
          "Accept": "application/vnd.github+json",
          "Authorization": f"Bearer {gh_pat}",
          "X-GitHub-Api-Version": "2022-11-28",
          "Content-Type": "application/json",
        },
        "body": json.dumps({"ref": "main", "inputs": inputs}, separators=(",", ":")),
      },
    }
  }


def main() -> int:
  api_key = os.environ.get("CRONJOB_API_KEY", "").strip()
  gh_pat = os.environ.get("GH_PAT", "").strip()
  if not api_key or not gh_pat:
    print("오류: CRONJOB_API_KEY 와 GH_PAT 환경변수가 필요합니다.", file=sys.stderr)
    return 1

  existing = {j.get("title"): j.get("jobId") for j in _req("GET", "/jobs", api_key).get("jobs", [])}
  specs = [
    _job_spec("theliar-ep08-quarter", "ep08_throne_thumb.yml", {"mode": "apply", "force": "false"}, [0, 15, 30, 45], gh_pat),
    _job_spec("theliar-ep03-interval", "ep03_live_like.yml", {"mode": "apply", "respect_schedule": "true"}, list(range(0, 60, 5)), gh_pat),
  ]

  for spec in specs:
    title = spec["job"]["title"]
    if title in existing and existing[title] is not None:
      jid = existing[title]
      _req("PATCH", f"/jobs/{jid}", api_key, spec)
      print(f"[updated] {title} (jobId={jid})")
    else:
      res = _req("PUT", "/jobs", api_key, spec)
      print(f"[created] {title} (jobId={res.get('jobId')})")
  return 0


if __name__ == "__main__":
  sys.exit(main())
