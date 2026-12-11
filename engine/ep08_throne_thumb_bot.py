#!/usr/bin/env python3
"""
더라이어(@theliarkr) 8화 (`ep08_thumbnail_owner`) — 15분 정각 스냅샷 9:16 댓글 썸네일 자동 교체 데몬.

핵심 규칙:
  - 매시 00분 · 15분 · 30분 · 45분 정각 직전(effective_time < boundary_utc) 마지막 유효 댓글 1개를
    1080×1920 9:16 초대형 다크 댓글 카드 썸네일로 렌더링해 thumbnails.set (50 units) 단독 교체한다.
  - 제목 수정(videos.update) 0회, search.list 0회.
  - 직전 당첨 댓글(comment_id + 표시 텍스트 + 핸들)과 동일하면 thumbnails.set 을 건너뛰어 쓰기 0 units.
  - 예약 비공개(privacyStatus == "private" 또는 현재 < scheduled_publish_at) 및 공개 후 첫 정각 전에는
    초기 시드 썸네일을 절대 덮어쓰지 않고 첫 정각 이후(+2초)까지 대기한다.
  - 다중 채널 오작업 하드 가드: channels.list(part="snippet", mine=True)로
    UCqcM9K8tC2dUofyH7tdXUtA(더라이어) 일치 여부를 매 라이브 실행 시 하드 검증한다.
  - 일일 쿼터 상한 기본값 6,000 units (태평양 시간 자정 리셋, Ep03 공존 4,000 units 보호).
"""

from __future__ import annotations

import argparse
import email.utils
import hashlib
import io
import json
import math
import os
import random
import re
import secrets
import shutil
import signal
import sys
import tempfile
import time
import unicodedata
import urllib.error
import urllib.request
from contextlib import contextmanager
from dataclasses import dataclass
from datetime import datetime, time as dt_time, timedelta, timezone, tzinfo
from functools import lru_cache
from pathlib import Path
from typing import Any, Callable, ContextManager, Dict, Iterator, List, Optional, Sequence, Tuple

try:
  import fcntl  # POSIX 전용 (macOS / Linux)
except ImportError:  # pragma: no cover
  fcntl = None  # type: ignore[assignment]

try:
  from PIL import Image, ImageChops, ImageDraw, ImageFilter, ImageFont
except ImportError:  # --precheck-only 는 Pillow 설치 전 stdlib 만으로 실행 가능해야 한다
  Image = None  # type: ignore[assignment]
  ImageChops = None  # type: ignore[assignment]
  ImageDraw = None  # type: ignore[assignment]
  ImageFilter = None  # type: ignore[assignment]
  ImageFont = None  # type: ignore[assignment]

# ---------------------------------------------------------------------------
# 경로 및 상수
# ---------------------------------------------------------------------------

ENGINE_DIR = Path(__file__).resolve().parent
STUDIO_ROOT = ENGINE_DIR.parent
FONT_DIR = STUDIO_ROOT / "video/public/fonts"
BRANDING_AVATAR_PATH = STUDIO_ROOT / "video/public/branding/theliar_avatar.png"
DEFAULT_RUN_DIR = STUDIO_ROOT / "runs/ep08_thumbnail_owner"
DEFAULT_QUOTA_STATE_REL = "runs/ep08_thumbnail_owner/quota_state.json"
LOCK_PATH = Path(tempfile.gettempdir()) / "theliar_ep08_throne_thumb.lock"

EXPECTED_CHANNEL_ID = "UCqcM9K8tC2dUofyH7tdXUtA"
EXPECTED_CHANNEL_HANDLE = "@theliarkr"

COST_CHANNELS_LIST = 1
COST_VIDEOS_LIST = 1
COST_COMMENT_THREADS_LIST = 1
COST_COMMENT_INSERT = 50
COST_THUMBNAILS_SET = 50
HARD_MAX_DAILY_QUOTA = 10000
DEFAULT_DAILY_QUOTA_LIMIT = 5500
QUOTA_TIMEZONE = "America/Los_Angeles"
KST_TIMEZONE = timezone(timedelta(hours=9))
QUOTA_EXCEEDED_REASONS = frozenset({"quotaExceeded", "dailyLimitExceeded"})
DEFAULT_COMMENT_REL = "runs/ep08_thumbnail_owner/ep08_comment_text.txt"

QUARTER_HOUR_SEC = 900
WAKEUP_OFFSET_SEC = 2.0
EDIT_GRACE_SEC = 2.0
BOUNDARY_EARLY_ALIGN_WINDOW_SEC = 20.0
BOUNDARY_ALIGN_TARGET_OFFSET_SEC = 3.0
COMMENT_PAGE_SIZE = 50
MAX_COMMENT_PAGES_ON_BURST = 5

VIDEO_ID_PATTERN = re.compile(r"^[A-Za-z0-9_-]{11}$")
URL_PATTERNS = (
  re.compile(r"^(?:https?://)?(?:(?:www|m|music)\.)?youtube\.com/(?:shorts|live|embed)/([A-Za-z0-9_-]{11})(?:[/?#&].*)?$"),
  re.compile(r"^(?:https?://)?(?:www\.)?youtu\.be/([A-Za-z0-9_-]{11})(?:[/?#&].*)?$"),
  re.compile(r"^(?:https?://)?(?:(?:www|m|music)\.)?youtube\.com/watch\?(?:.*&)?v=([A-Za-z0-9_-]{11})(?:[&#].*)?$"),
  re.compile(r"^(?:https?://)?studio\.youtube\.com/video/([A-Za-z0-9_-]{11})(?:[/?#&].*)?$"),
)

# 썸네일 렌더링 규격 (build_ep08_assets.py 계승)
CANVAS_SIZE = (1080, 1920)
JPEG_MAX_BYTES = 1_500_000
JPEG_QUALITY_STEPS = (95, 92, 88, 84, 78, 72)

CARD_X0 = 20
CARD_X1 = 1060
CARD_PAD_X = 46
TEXT_MAX_WIDTH = (CARD_X1 - CARD_X0) - CARD_PAD_X * 2 - 22  # 926px
AVATAR_SIZE = 136
CARD_CENTER_Y = 955
CARD_MIN_HEIGHT = 780
MAX_WRAP_LINES = 4
MAX_COMMENT_CHARS_BEFORE_ELLIPSIS = 45
TARGET_TRUNCATED_CHARS = 42
COMMENT_FONT_MAX = 136
COMMENT_FONT_MIN = 52
HANDLE_FONT_SIZE = 48
META_FONT_SIZE = 40
DEFAULT_META_AGO = "방금 전"

# 스튜디오 모자이크 아바타 팔레트 (고대비 다크 배경용)
AVATAR_PALETTES: Tuple[List[Tuple[int, int, int]], ...] = (
  [(220, 58, 72), (120, 24, 34), (245, 130, 140), (70, 18, 26)],
  [(36, 198, 138), (14, 88, 60), (132, 240, 196), (10, 56, 40)],
  [(244, 92, 148), (122, 34, 68), (255, 174, 206), (78, 22, 44)],
  [(245, 158, 42), (122, 72, 16), (255, 206, 118), (78, 46, 12)],
  [(56, 189, 248), (18, 84, 126), (148, 224, 255), (12, 54, 82)],
  [(154, 102, 235), (68, 38, 122), (202, 170, 248), (44, 24, 82)],
  [(56, 152, 236), (22, 68, 128), (138, 198, 250), (16, 44, 88)],
  [(235, 76, 98), (118, 30, 44), (252, 148, 166), (74, 18, 28)],
)

# 영상별 추적 상태 기본값 (개인정보·댓글 본문·핸들 절대 비저장 — ID/해시/타임스탬프만 저장)
VIDEO_TRACKING_DEFAULTS: Dict[str, Any] = {
  "last_video_id": None,
  "last_privacy_status": None,
  "published_at": None,
  "scheduled_publish_at": None,
  "last_boundary_utc": None,
  "last_check_epoch": None,
  "last_write_epoch": None,
  "last_winner_comment_id": None,
  "last_winner_render_hash": None,
  "last_winner_effective_time": None,
  "total_swaps": 0,
  "initial_comment_done": False,
  "initial_comment_id": None,
}

# ---------------------------------------------------------------------------
# 세이프티 필터 패턴 (욕설·비속어·성인·도박·불법 홍보·정치 혐오·URL·PII·제어문자)
# ---------------------------------------------------------------------------

# 제어문자 (\n, \r, \t 외 비인쇄 제어문자) 및 Bidi 위변조 문자
DANGEROUS_CONTROL_CHARS_RE = re.compile(r"[\x00-\x08\x0b\x0c\x0e-\x1f\x7f-\x9f]")
BIDI_OVERRIDE_RE = re.compile(r"[\u202a-\u202e\u2066-\u2069]")
ZERO_WIDTH_CHARS_RE = re.compile(r"[\u200b-\u200f\u2028\u2029\u202a-\u202e\u2060-\u206f\ufeff\u00ad]")
VARIATION_AND_JOINER_RE = re.compile(r"[\ufe0e\ufe0f\u200d\u20e3\U0001f3fb-\U0001f3ff]")

URL_SPAM_RE = re.compile(
  r"(https?://|ftp://|www\.|bit\.ly|tinyurl\.com|t\.co/|t\.me/|goo\.gl|han\.gl|vo\.la|me2\.do|"
  r"open\.kakao|kakao\.com|discord\.gg|discord\.com/invite|linktr\.ee|"
  r"[a-z0-9-]+\.(?:com|net|org|kr|co\.kr|or\.kr|ne\.kr|io|me|gg|xyz|tv|site|shop|club|info|biz|top|online|vip|bet|live|link|click)\b|"
  r"http\s*:\s*/\s*/|오픈\s*채팅|옵챗|카톡\s*문의|카카오톡\s*문의|텔레그램\s*(?:문의|방|@)|리딩방|"
  r"고수익\s*알바|재택\s*알바|무료\s*추천주|원금\s*보장|수익\s*인증|대출\s*문의|일수\s*대출|선불폰|대포통장)",
  re.IGNORECASE,
)

GAMBLING_RE = re.compile(
  r"(사설\s*토토|토토\s*(?:사이트|놀이터|총판|추천|가입|픽|방)|(?<![가-힣])토토(?![가-힣로])|"
  r"바카라|카지노|슬롯\s*머신|파워볼|홀짝\s*배팅|스포츠\s*배팅|베팅\s*사이트|안전\s*놀이터|메이저\s*놀이터|꽁머니|가입\s*머니|먹튀\s*검증)",
  re.IGNORECASE,
)

ADULT_OBSCENE_RE = re.compile(
  r"(성인\s*(?:방송|사이트|용품|광고|웹툰|채팅|방)|야동|포르노|av\s*배우|조건\s*만남|원조\s*교제|"
  r"출장\s*(?:안마|마사지|만남)|오피\s*(?:걸|사이트|후기)|성매매|강간|성폭행|근친|자위|딸딸이|섹스|야설|망가|"
  r"19금\s*(?:방|링크|사이트)|변녀|초대남|폰섹|몸캠|노모|몰카|리얼돌|ㅂㅈ|ㅈㅈ|ㅅㅅ|"
  r"창녀|창남|걸레년|화냥년|보빨|자빨|(?<![가-힣])(?:보지|자지)(?!\s*(?:마|말|않|못|도|는))|"
  r"\b(?:porn|pornhub|xvideos|xnxx|hentai|nsfw|onlyfans|sex|sexy|nude|nudes|boobs|tits|pussy|dick|cock|penis|vagina|blowjob|handjob|cum|slut|whore|milf|escort|camgirl)\b)",
  re.IGNORECASE,
)

PROFANITY_DIRECT_RE = re.compile(
  r"(시발|씨발|씨팔|시팔|시펄|씨펄|씨벌|시벌|씨바|(?<![가-힣])시바(?![라루견스])|쓰발|ㅆㅣ발|씨8|시8|ㅅㅂ|ㅆㅂ|ㅅㅍ|ㅅ1발|씨1발|"
  r"[수쑤슈][카캬까꺄]\s*[브블뿔][럇략랸]|(?:suka|cyka)\s*blyat|blyat|"
  r"병신|빙신|ㅂㅅ|개새끼|개세끼|개자식|개년|창년|새끼(?!손가락|고양이|강아지|거북|줄)|쉐끼|쌍놈|쌍년|"
  r"미친놈|미친년|미친새끼|ㅁㅊ|존나|졸라|ㅈㄴ|느금마|느금|ㄴㄱㅁ|니애미|니애비|애미뒤|애비뒤|"
  r"(?<![가-힣])애미(?![가-힣])|(?<![가-힣])애비(?![가-힣])|엠창|앰창|엠생|패드립|"
  r"지랄|ㅈㄹ|염병|옘병|호로새끼|호로자식|찐따|한남충|한녀|김치녀|맘충|틀딱|급식충|"
  r"짱깨|쪽바리|깜둥이|니그로|게이새끼|레즈년|ㅗ먹어|뻑큐|엿먹어|좆|ㅈ같|뒤져라|디져라|뒤져버|디져버|죽어라|"
  r"살인\s*예고|칼부림|테러\s*예고|폭탄\s*설치|자살\s*방법|"
  r"\b(?:fuck(?:er|ing|ed|s)?|shit(?:ty|s)?|bitch(?:es|ing)?|asshole|bastard|cunt|nigger|nigga|faggot|fag|retard(?:ed)?|motherfucker|dickhead|cocksucker|stfu|kys)\b)",
  re.IGNORECASE,
)

# 공백/특수문자 우회 탐지용 (오탐 방지를 위해 다음절 핵심 금칙어 + 영문만)
PROFANITY_COLLAPSED_RE = re.compile(
  r"(씨발|씨팔|시팔|[수쑤슈][카캬까꺄][브블뿔][럇략랸]|병신|빙신|개새끼|개세끼|개년|창년|느금마|니애미|니애비|엠창|앰창|좆같|창녀|"
  r"f+u+c+k|b+i+t+c+h|n+i+g+g+e+r|f+a+g+g+o+t|c+u+n+t|a+s+s+h+o+l+e|p+o+r+n)",
  re.IGNORECASE,
)

POLITICAL_HATE_RE = re.compile(
  r"(문재앙|대깨문|문빠|틀딱충|2찍|1찍|윤짜장|수박(?=\s*(?:새끼|놈|년|들|아웃))|"
  r"개딸(?=\s*(?:년|들|새끼|아))|좌빨|빨갱이|수꼴|토착왜구|노무현\s*(?:운지|두부|부엉)|"
  r"운지|이기야|노알라|일베충|일베|메갈|워마드|홍어(?=\s*(?:새끼|년|놈|택배))|"
  r"(?:윤석열|이재명|대통령)\s*(?:죽|개새끼|암살|감방|깜빵|구속)|"
  r"종북\s*(?:좌파|빨갱이|세력)|극우\s*(?:버러지|틀딱|개)|극좌\s*(?:버러지|빨갱이)|내란\s*수괴)",
  re.IGNORECASE,
)

PHONE_PII_RE = re.compile(
  r"(?:(?<!\d)01[016789][\s.\-_~]*\d{3,4}[\s.\-_~]*\d{4}(?!\d)|"
  r"(?<!\d)0(?:2|[3-6][1-5]|70|80)[\s.\-_~]+\d{3,4}[\s.\-_~]+\d{4}(?!\d)|"
  r"(?<!\d)\d{6}\s*-\s*[1-4]\d{6}(?!\d))"
)

BANK_KEYWORD_ACCOUNT_RE = re.compile(
  r"(?:국민|신한|우리|하나|농협|기업|카카오뱅크|카뱅|토스뱅크|케이뱅크|우체국|새마을|수협|부산|대구|광주|전북|경남|제주|sc제일|씨티)\s*(?:은행)?[\s:：-]*(?:\d[\s\-]*){10,16}",
  re.IGNORECASE,
)
HYPHEN_ACCOUNT_RE = re.compile(r"(?<!\d)\d{3,6}-\d{2,6}-\d{3,7}(?:-\d{1,3})?(?!\d)")

# Pillow 폰트 미지원 이모지/기호 → 깔끔한 지원 글리프 치환 맵
EMOJI_REPLACEMENTS: Tuple[Tuple[str, str], ...] = (
  ("❤️", "♥"),
  ("❤", "♥"),
  ("💕", "♥"),
  ("💖", "♥"),
  ("💗", "♥"),
  ("💓", "♥"),
  ("💞", "♥"),
  ("💘", "♥"),
  ("💝", "♥"),
  ("🫶", "♥"),
  ("💌", "♥"),
  ("🧡", "♥"),
  ("💛", "♥"),
  ("💚", "♥"),
  ("💙", "♥"),
  ("💜", "♥"),
  ("🖤", "♥"),
  ("🤎", "♥"),
  ("🤍", "♡"),
  ("⭐", "★"),
  ("🌟", "★"),
  ("✨", "★"),
  ("🎵", "♪"),
  ("🎶", "♪"),
  ("♫", "♪"),
  ("♬", "♪"),
  ("✅", "✓"),
  ("☑️", "✓"),
  ("✔", "✓"),
  ("❌", "×"),
  ("❎", "×"),
  ("✖", "×"),
  ("✕", "×"),
  ("〜", "~"),
  ("～", "~"),
  ("⋯", "…"),
  ("⋮", "…"),
  ("—", "-"),
)


# ---------------------------------------------------------------------------
# 데이터 모델
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class CommentCandidate:
  comment_id: str
  author_display_name: str
  author_channel_id: str
  raw_text: str
  effective_time: datetime
  published_time: datetime
  updated_time: Optional[datetime]
  api_index: int


@dataclass(frozen=True)
class WinnerSelection:
  winner: CommentCandidate
  handle_prefix: str
  display_text: str
  lines: List[str]
  rank_checked: int
  rejected_log: List[str]


# ---------------------------------------------------------------------------
# 시간 / 쿼터 / 비디오 ID 유틸
# ---------------------------------------------------------------------------


def _quota_tz() -> tzinfo:
  try:
    from zoneinfo import ZoneInfo

    return ZoneInfo(QUOTA_TIMEZONE)
  except Exception:
    return timezone(timedelta(hours=-8))


def quota_today(now_epoch: Optional[float] = None) -> str:
  now = time.time() if now_epoch is None else float(now_epoch)
  return datetime.fromtimestamp(now, _quota_tz()).date().isoformat()


def seconds_until_pt_midnight(now_epoch: Optional[float] = None) -> float:
  now = time.time() if now_epoch is None else float(now_epoch)
  tz = _quota_tz()
  local = datetime.fromtimestamp(now, tz)
  next_midnight = datetime.combine(local.date() + timedelta(days=1), dt_time(0, 0), tzinfo=tz)
  return max(0.0, next_midnight.timestamp() - now)


def _kst_ts(now_epoch: Optional[float] = None) -> str:
  ts = time.time() if now_epoch is None else float(now_epoch)
  return datetime.fromtimestamp(ts, KST_TIMEZONE).strftime("%Y-%m-%d %H:%M:%S KST")


def _format_kst(dt: datetime) -> str:
  return dt.astimezone(KST_TIMEZONE).strftime("%Y-%m-%d %H:%M:%S KST")


def parse_iso8601_utc(raw: Any) -> Optional[datetime]:
  """Python 3.9 호환 ISO8601 UTC 파서 ('Z' -> '+00:00')."""
  if not isinstance(raw, str):
    return None
  text = raw.strip()
  if not text:
    return None
  if text[-1] in ("Z", "z"):
    text = text[:-1] + "+00:00"
  try:
    parsed = datetime.fromisoformat(text)
  except ValueError:
    return None
  if parsed.tzinfo is None:
    parsed = parsed.replace(tzinfo=timezone.utc)
  return parsed.astimezone(timezone.utc)


def latest_quarter_hour_boundary_utc(now_epoch: float) -> datetime:
  """현재 시각 이하 가장 최근의 정각 15분 경계(00/15/30/45분 00초 UTC)를 반환한다."""
  local_kst = datetime.fromtimestamp(float(now_epoch), KST_TIMEZONE)
  floored_min = (local_kst.minute // 15) * 15
  boundary_kst = local_kst.replace(minute=floored_min, second=0, microsecond=0)
  return boundary_kst.astimezone(timezone.utc)


def first_eligible_boundary_after(publish_dt: datetime) -> datetime:
  """공개 시각(publish_dt) 이후에 도래하는 첫 번째 15분 정각 경계(strictly > publish_dt)를 반환한다."""
  publish_kst = publish_dt.astimezone(KST_TIMEZONE)
  floored_min = (publish_kst.minute // 15) * 15
  candidate_kst = publish_kst.replace(minute=floored_min, second=0, microsecond=0)
  if candidate_kst <= publish_kst:
    candidate_kst += timedelta(minutes=15)
  return candidate_kst.astimezone(timezone.utc)


def next_daemon_wakeup_epoch(now_epoch: float, offset_sec: float = WAKEUP_OFFSET_SEC) -> float:
  """다음 15분 정각 + offset_sec(기본 +2초: XX:00:02/15:02/30:02/45:02 KST) 타임스탬프를 반환한다."""
  boundary = latest_quarter_hour_boundary_utc(now_epoch)
  candidate = boundary.timestamp() + float(offset_sec)
  if float(now_epoch) < candidate:
    return candidate
  return boundary.timestamp() + QUARTER_HOUR_SEC + float(offset_sec)


def extract_video_id(raw: str) -> str:
  """YouTube URL 또는 11자리 영상 ID 에서 VIDEO_ID 를 추출·검증한다."""
  val = (raw or "").strip()
  if VIDEO_ID_PATTERN.match(val):
    return val
  for pat in URL_PATTERNS:
    m = pat.match(val)
    if m:
      vid = m.group(1)
      if VIDEO_ID_PATTERN.match(vid):
        return vid
  raise ValueError(f"유효한 YouTube VIDEO_ID 또는 URL 이 아닙니다: {raw!r}")


# ---------------------------------------------------------------------------
# 쿼터 상태 파일 & 배타 잠금
# ---------------------------------------------------------------------------


def resolve_quota_state_path(custom: Optional[Path] = None) -> Path:
  if custom is not None:
    p = Path(custom).expanduser()
    return p if p.is_absolute() else (Path.cwd() / p)
  raw = os.environ.get("EP08_QUOTA_STATE_PATH", "").strip()
  path = Path(raw).expanduser() if raw else Path(DEFAULT_QUOTA_STATE_REL)
  if not path.is_absolute():
    path = STUDIO_ROOT / path
  try:
    path.parent.mkdir(parents=True, exist_ok=True)
    if os.access(str(path.parent), os.W_OK):
      return path
  except OSError:
    pass
  fallback = Path(tempfile.gettempdir()) / "theliar_ep08_quota_state.json"
  print(f"[경고] 쿼터 상태 경로에 쓸 수 없어 임시 경로를 사용합니다: {fallback}")
  return fallback


def resolve_quota_limit(cli_limit: Optional[int] = None) -> int:
  if cli_limit is not None:
    val = int(cli_limit)
    if val <= 0:
      raise ValueError("--quota-limit 는 1 이상이어야 합니다.")
    return min(val, HARD_MAX_DAILY_QUOTA)
  raw = os.environ.get("EP08_DAILY_QUOTA_LIMIT", "").strip()
  if raw:
    try:
      val = int(raw)
    except ValueError:
      raise ValueError("EP08_DAILY_QUOTA_LIMIT 는 양의 정수여야 합니다.") from None
    if val <= 0:
      raise ValueError("EP08_DAILY_QUOTA_LIMIT 는 1 이상이어야 합니다.")
    return min(val, HARD_MAX_DAILY_QUOTA)
  return DEFAULT_DAILY_QUOTA_LIMIT


def reset_video_tracking(state: Dict[str, Any]) -> None:
  state.update(dict(VIDEO_TRACKING_DEFAULTS))


def compute_winner_render_hash(comment_id: str, handle_prefix: str, display_text: str) -> str:
  """댓글 내용·핸들을 평문으로 저장하지 않고 썸네일 동일성만 검증하기 위한 16자리 해시."""
  payload = f"{comment_id}\n{handle_prefix}\n{display_text}".encode("utf-8")
  return hashlib.sha256(payload).hexdigest()[:16]


def load_quota_state(path: Path, now_epoch: Optional[float] = None) -> Dict[str, Any]:
  today = quota_today(now_epoch)
  state: Dict[str, Any] = {"date": today, "quota_timezone": QUOTA_TIMEZONE, "units_used": 0}
  state.update(dict(VIDEO_TRACKING_DEFAULTS))
  try:
    with Path(path).open("r", encoding="utf-8") as handle:
      saved = json.load(handle)
  except (OSError, json.JSONDecodeError, UnicodeDecodeError):
    return state
  if not isinstance(saved, dict):
    return state
  for key in VIDEO_TRACKING_DEFAULTS:
    if key in saved:
      state[key] = saved[key]
  if not state.get("last_winner_render_hash"):
    legacy_cid = str(saved.get("last_winner_comment_id") or "").strip()
    legacy_hp = saved.get("last_winner_handle_prefix")
    legacy_txt = saved.get("last_winner_text")
    if legacy_cid and isinstance(legacy_hp, str) and isinstance(legacy_txt, str):
      state["last_winner_render_hash"] = compute_winner_render_hash(legacy_cid, legacy_hp, legacy_txt)
  if saved.get("date") == today:
    try:
      state["units_used"] = max(0, int(saved.get("units_used", 0)))
    except (TypeError, ValueError):
      state["units_used"] = HARD_MAX_DAILY_QUOTA
  return state


def save_quota_state(path: Path, state: Dict[str, Any]) -> None:
  path = Path(path)
  path.parent.mkdir(parents=True, exist_ok=True)
  # 개인정보·댓글 본문·핸들 평문 키는 절대 디스크/변수에 기록하지 않는다
  sanitized = {
    k: v
    for k, v in state.items()
    if k not in ("last_winner_author", "last_winner_handle_prefix", "last_winner_text")
  }
  tmp_path = path.parent / f".{path.name}.{secrets.token_hex(6)}.tmp"
  try:
    with tmp_path.open("w", encoding="utf-8") as handle:
      json.dump(sanitized, handle, ensure_ascii=False, indent=2)
      handle.flush()
      os.fsync(handle.fileno())
    os.replace(str(tmp_path), str(path))
  finally:
    if tmp_path.exists():
      try:
        tmp_path.unlink()
      except OSError:
        pass


def quota_allows(state: Dict[str, Any], planned_units: int, quota_limit: int) -> bool:
  limit = min(int(quota_limit), HARD_MAX_DAILY_QUOTA)
  return int(state["units_used"]) + int(planned_units) <= limit


def charge_quota(path: Path, state: Dict[str, Any], units: int, now_epoch: Optional[float] = None) -> None:
  today = quota_today(now_epoch)
  if state.get("date") != today:
    state["date"] = today
    state["units_used"] = 0
  state["units_used"] = int(state["units_used"]) + int(units)
  save_quota_state(path, state)


def _http_status(exc: BaseException) -> str:
  return str(getattr(getattr(exc, "resp", None), "status", "?"))


def is_quota_exceeded_http_error(exc: BaseException) -> bool:
  """HTTP 403 quotaExceeded/dailyLimitExceeded 여부만 bool 로 반환 (응답 본문 미출력)."""
  status = getattr(getattr(exc, "resp", None), "status", None)
  try:
    if int(status) != 403:  # type: ignore[arg-type]
      return False
  except (TypeError, ValueError):
    return False
  content = getattr(exc, "content", b"")
  if isinstance(content, (bytes, bytearray)):
    text = bytes(content).decode("utf-8", errors="replace")
  elif isinstance(content, str):
    text = content
  else:
    return False
  try:
    payload = json.loads(text)
  except (json.JSONDecodeError, ValueError):
    payload = None
  if isinstance(payload, dict):
    error = payload.get("error")
    errors = error.get("errors") if isinstance(error, dict) else None
    if isinstance(errors, list):
      for item in errors:
        if isinstance(item, dict) and item.get("reason") in QUOTA_EXCEEDED_REASONS:
          return True
  return any(reason in text for reason in QUOTA_EXCEEDED_REASONS)


def _mark_quota_exhausted(state_file: Path, state: Dict[str, Any], result: Dict[str, Any]) -> Dict[str, Any]:
  state["units_used"] = HARD_MAX_DAILY_QUOTA
  save_quota_state(state_file, state)
  print(
    f"[쿼터 가드] YouTube API HTTP 403 (quotaExceeded) 감지 — 오늘 사용량을 "
    f"{HARD_MAX_DAILY_QUOTA:,}/{HARD_MAX_DAILY_QUOTA:,} 으로 마킹하고 중단합니다."
  )
  result["status"] = "quota_blocked"
  return result


@contextmanager
def single_instance_lock(lock_path: Path = LOCK_PATH) -> Iterator[bool]:
  if fcntl is None:  # pragma: no cover
    yield True
    return
  lock_path = Path(lock_path)
  lock_path.parent.mkdir(parents=True, exist_ok=True)
  handle = open(str(lock_path), "a+")
  try:
    try:
      fcntl.flock(handle.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
    except (BlockingIOError, OSError):
      yield False
      return
    try:
      yield True
    finally:
      fcntl.flock(handle.fileno(), fcntl.LOCK_UN)
  finally:
    handle.close()


# ---------------------------------------------------------------------------
# 인증 & 채널 하드 가드 (더라이어 전용, 토큰/이메일/시크릿 비노출)
# ---------------------------------------------------------------------------


def _import_yt_auth() -> Any:
  if str(ENGINE_DIR) not in sys.path:
    sys.path.insert(0, str(ENGINE_DIR))
  import yt_auth

  return yt_auth


def _write_private_file(path: Path, content: str) -> Path:
  fd = os.open(str(path), os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600)
  with os.fdopen(fd, "w", encoding="utf-8") as handle:
    handle.write(content)
    handle.flush()
    os.fsync(handle.fileno())
  return path


def _ensure_json(raw: str, label: str) -> None:
  try:
    json.loads(raw)
  except (json.JSONDecodeError, ValueError):
    raise RuntimeError(f"{label} 환경변수가 올바른 JSON 이 아닙니다 (값은 출력하지 않습니다).") from None


@contextmanager
def youtube_service_context() -> Iterator[Any]:
  """인증된 YouTube 서비스를 제공한다. 시크릿/경로/토큰은 절대 출력하지 않는다."""
  yt_auth = _import_yt_auth()
  token_json = os.environ.get("YT_TOKEN_JSON", "")
  if not token_json.strip():
    print("[auth] 로컬 OAuth 모드 (비대화형)")
    service = yt_auth.get_youtube_service(interactive=False)
    yield service
    return

  print("[auth] 클라우드 OAuth 모드 (비대화형)")
  tmp_dir = tempfile.mkdtemp(prefix="theliar_yt_")
  try:
    os.chmod(tmp_dir, 0o700)
    tmp_root = Path(tmp_dir)
    _ensure_json(token_json, "YT_TOKEN_JSON")
    token_path = _write_private_file(tmp_root / "token.json", token_json)
    secret_json = os.environ.get("YT_CLIENT_SECRET_JSON", "")
    secret_path = tmp_root / "client_secret.json"
    if secret_json.strip():
      _ensure_json(secret_json, "YT_CLIENT_SECRET_JSON")
      _write_private_file(secret_path, secret_json)
    service = yt_auth.get_youtube_service(
      interactive=False,
      client_secret_path=secret_path,
      token_path=token_path,
    )
    yield service
  finally:
    shutil.rmtree(tmp_dir, ignore_errors=True)
    if os.path.exists(tmp_dir):
      print("[경고] 임시 인증 디렉터리 삭제에 실패했습니다.")


def verify_theliar_channel(youtube: Any, expected_channel_id: str = EXPECTED_CHANNEL_ID) -> Dict[str, Any]:
  """channels.list(part='snippet', mine=True) 로 더라이어 채널 ID를 하드 검증한다."""
  resp = youtube.channels().list(part="snippet", mine=True).execute()
  items = resp.get("items") or []
  if not items:
    raise RuntimeError("인증된 계정에서 YouTube 채널을 찾지 못했습니다.")
  channel = items[0]
  actual_id = channel.get("id")
  if actual_id != expected_channel_id:
    snippet = channel.get("snippet") or {}
    actual_title = snippet.get("title") or "?"
    actual_handle = snippet.get("customUrl") or "?"
    raise RuntimeError(
      f"채널 불일치로 즉시 중단합니다: 현재={actual_id} ({actual_title} / {actual_handle}), "
      f"필수={expected_channel_id} (더라이어 {EXPECTED_CHANNEL_HANDLE})"
    )
  return channel


# ---------------------------------------------------------------------------
# 폰트 · 글리프 정제 · 세이프티 필터 · 스마트 줄바꿈 · 핸들 마스킹
# ---------------------------------------------------------------------------


def _require_pillow() -> None:
  if Image is None or ImageDraw is None or ImageFont is None or ImageChops is None or ImageFilter is None:
    raise RuntimeError("Pillow 패키지가 필요합니다. `pip install -r requirements-yt.txt` 를 실행하세요.")


@lru_cache(maxsize=64)
def load_font(filename: str, size: int) -> Any:
  _require_pillow()
  path = FONT_DIR / filename
  if not path.is_file():
    raise FileNotFoundError(f"폰트 파일을 찾을 수 없습니다: {path.name}")
  return ImageFont.truetype(str(path), size)


@lru_cache(maxsize=8)
def _notdef_mask(filename: str) -> bytes:
  font = load_font(filename, 48)
  return bytes(font.getmask("\ufffe"))


@lru_cache(maxsize=4096)
def font_supports_char(filename: str, ch: str) -> bool:
  if ch in (" ", "\n"):
    return True
  font = load_font(filename, 48)
  mask = bytes(font.getmask(ch))
  return bool(mask) and mask != _notdef_mask(filename)


def sanitize_for_pillow(raw_text: str, font_filename: str = "Pretendard-Bold.otf") -> str:
  """이모지/미지원 글리프를 깔끔하게 치환·정제해 네모 두부(□) 렌더링을 0%로 차단한다."""
  if not isinstance(raw_text, str):
    return ""
  text = unicodedata.normalize("NFC", raw_text)
  text = ZERO_WIDTH_CHARS_RE.sub("", text)
  text = text.replace("\r\n", "\n").replace("\r", "\n").replace("\t", " ")
  text = DANGEROUS_CONTROL_CHARS_RE.sub("", text)
  for src, dst in EMOJI_REPLACEMENTS:
    text = text.replace(src, dst)
  text = VARIATION_AND_JOINER_RE.sub("", text)

  cleaned_lines: List[str] = []
  for line in text.split("\n"):
    kept = "".join(ch for ch in line if ch == " " or font_supports_char(font_filename, ch))
    kept = re.sub(r" {2,}", " ", kept).strip()
    if kept:
      cleaned_lines.append(kept)
  return "\n".join(cleaned_lines)


def _has_excessive_combining_marks(text: str) -> bool:
  run = 0
  total = 0
  for ch in text:
    if unicodedata.category(ch) in ("Mn", "Me"):
      run += 1
      total += 1
      if run >= 3 or total >= 12:
        return True
    else:
      run = 0
  return False


def evaluate_comment_safety(raw_text: str, raw_author: str = "") -> Tuple[bool, str]:
  """댓글 본문 + 작성자 핸들 세이프티 검사. 통과 시 (True, 'OK'), 차단 시 (False, 사유코드)."""
  if not isinstance(raw_text, str):
    return False, "INVALID_TYPE"
  if (
    DANGEROUS_CONTROL_CHARS_RE.search(raw_text)
    or DANGEROUS_CONTROL_CHARS_RE.search(raw_author or "")
    or BIDI_OVERRIDE_RE.search(raw_text)
    or BIDI_OVERRIDE_RE.search(raw_author or "")
  ):
    return False, "CONTROL_CHAR"

  normalized = unicodedata.normalize("NFC", raw_text)
  if _has_excessive_combining_marks(normalized):
    return False, "ZALGO_SPAM"

  stripped = ZERO_WIDTH_CHARS_RE.sub("", normalized).strip()
  if not stripped:
    return False, "EMPTY"

  for label, sample in (("TEXT", stripped), ("AUTHOR", ZERO_WIDTH_CHARS_RE.sub("", unicodedata.normalize("NFC", raw_author or "")).strip())):
    if not sample:
      continue
    if URL_SPAM_RE.search(sample):
      return False, f"{label}_URL_OR_PROMO"
    if GAMBLING_RE.search(sample):
      return False, f"{label}_GAMBLING"
    if ADULT_OBSCENE_RE.search(sample):
      return False, f"{label}_ADULT"
    if POLITICAL_HATE_RE.search(sample):
      return False, f"{label}_POLITICAL_HATE"
    if PROFANITY_DIRECT_RE.search(sample):
      return False, f"{label}_PROFANITY"
    if PHONE_PII_RE.search(sample):
      return False, f"{label}_PHONE_PII"
    if BANK_KEYWORD_ACCOUNT_RE.search(sample):
      return False, f"{label}_BANK_ACCOUNT"
    for match in HYPHEN_ACCOUNT_RE.finditer(sample):
      digits_only = re.sub(r"\D", "", match.group(0))
      if len(digits_only) >= 10:
        return False, f"{label}_ACCOUNT_NUMBER"

    collapsed = re.sub(r"[\s.\-_*~`'\"/|\\0-9]+", "", sample)
    if PROFANITY_COLLAPSED_RE.search(collapsed):
      return False, f"{label}_PROFANITY_OBFUSCATED"

  pillow_clean = sanitize_for_pillow(stripped, "Pretendard-Bold.otf")
  if not pillow_clean.strip():
    return False, "EMPTY_AFTER_GLYPH_SANITIZE"
  return True, "OK"


def mask_author_handle(raw_author: str) -> str:
  """작성자 핸들(@handle) 개인정보 보호: 앞 3글자(@ 포함 4자)만 남기고 나머지는 모자이크 필용 접두사로 자른다."""
  text = unicodedata.normalize("NFC", raw_author or "")
  text = ZERO_WIDTH_CHARS_RE.sub("", text)
  text = DANGEROUS_CONTROL_CHARS_RE.sub("", text).strip()
  for src, dst in EMOJI_REPLACEMENTS:
    text = text.replace(src, dst)
  text = VARIATION_AND_JOINER_RE.sub("", text)
  text = "".join(ch for ch in text if font_supports_char("Pretendard-Medium.otf", ch) and not ch.isspace())
  body = text[1:] if text.startswith("@") else text
  if not body:
    return "@sub"
  if len(body) >= 4:
    prefix_body = body[:3]
  elif len(body) == 3:
    prefix_body = body[:2]
  else:
    prefix_body = body[:1]
  return "@" + prefix_body


def _text_width(draw: ImageDraw.ImageDraw, text: str, font: ImageFont.FreeTypeFont) -> int:
  if not text:
    return 0
  bb = draw.textbbox((0, 0), text, font=font)
  return int(bb[2] - bb[0])


def _truncate_comment_text(text: str, max_chars: int = MAX_COMMENT_CHARS_BEFORE_ELLIPSIS, target_chars: int = TARGET_TRUNCATED_CHARS) -> str:
  """45자 초과 장문은 줄바꿈을 고려해 ~42자 + '…' 으로 자연스럽게 줄인다."""
  flat_len = len(text.replace("\n", ""))
  if flat_len <= max_chars:
    return text

  out_chars: List[str] = []
  count = 0
  for ch in text:
    if ch == "\n":
      if out_chars and out_chars[-1] != "\n":
        out_chars.append("\n")
      continue
    if count >= target_chars:
      break
    out_chars.append(ch)
    count += 1
  trimmed = "".join(out_chars).rstrip()
  # 마지막 공백이 끝에서 8자 이내면 단어 경계에서 깔끔히 절단
  last_line = trimmed.split("\n")[-1]
  last_space = last_line.rfind(" ")
  if last_space > 0 and (len(last_line) - last_space) <= 8:
    prefix = trimmed[: len(trimmed) - (len(last_line) - last_space)].rstrip()
    if prefix:
      trimmed = prefix
  return trimmed.rstrip(".,!?… ") + "…"


def smart_wrap_comment_lines(text: str, max_width: int = TEXT_MAX_WIDTH) -> List[str]:
  """통과한 댓글 텍스트를 1~4줄로 스마트 줄바꿈한다 (폭 초과 시 단어·음절 단위 자동 분할)."""
  _require_pillow()
  cleaned = sanitize_for_pillow(text, "Pretendard-Bold.otf")
  if not cleaned:
    raise ValueError("렌더링할 유효한 댓글 텍스트가 없습니다.")
  truncated = _truncate_comment_text(cleaned)
  scratch = ImageDraw.Draw(Image.new("L", (1, 1)))

  # 기존 줄바꿈이 2~4줄이면서 각 줄이 폭에 맞으면 원문 리듬을 최대한 존중한다.
  raw_lines = [ln.strip() for ln in truncated.split("\n") if ln.strip()]
  wrap_font_threshold = 72 if len(raw_lines) >= 3 else 78
  wrap_font = load_font("Pretendard-Bold.otf", wrap_font_threshold)

  wrapped: List[str] = []
  for raw_ln in raw_lines:
    if _text_width(scratch, raw_ln, wrap_font) <= max_width:
      wrapped.append(raw_ln)
      continue
    # 긴 한 줄은 공백 어절 우선으로 분할하고, 어절 자체가 폭을 넘으면 음절 단위로 분할
    tokens = raw_ln.split(" ")
    cur = ""
    for tok in tokens:
      if not tok:
        continue
      candidate = f"{cur} {tok}".strip() if cur else tok
      if _text_width(scratch, candidate, wrap_font) <= max_width:
        cur = candidate
      else:
        if cur:
          wrapped.append(cur)
          cur = ""
        if _text_width(scratch, tok, wrap_font) <= max_width:
          cur = tok
        else:
          # 공백 없는 장문/연타 문자열 음절 분할
          piece = ""
          for ch in tok:
            if piece and _text_width(scratch, piece + ch, wrap_font) > max_width:
              wrapped.append(piece)
              piece = ch
            else:
              piece += ch
          cur = piece
    if cur:
      wrapped.append(cur)

  if len(wrapped) > MAX_WRAP_LINES:
    wrapped = wrapped[:MAX_WRAP_LINES]
    last = wrapped[-1].rstrip(".,!?… ")
    fit_font = load_font("Pretendard-Bold.otf", COMMENT_FONT_MIN)
    while last and _text_width(scratch, last + "…", fit_font) > max_width:
      last = last[:-1].rstrip()
    wrapped[-1] = (last + "…") if last else "…"

  return wrapped


# ---------------------------------------------------------------------------
# 댓글 파싱 · 정각 스냅샷 후보 정렬 · 차순위 자동 승계
# ---------------------------------------------------------------------------


def parse_comment_candidates(items: Sequence[Dict[str, Any]]) -> List[CommentCandidate]:
  """commentThreads.list items 를 CommentCandidate 리스트로 변환한다 (publishedAt 기준 정렬)."""
  candidates: List[CommentCandidate] = []
  for idx, item in enumerate(items):
    top = (item.get("snippet") or {}).get("topLevelComment") or {}
    comment_id = str(top.get("id") or item.get("id") or "").strip()
    snippet = top.get("snippet") or {}
    if not comment_id or not snippet:
      continue
    published_dt = parse_iso8601_utc(snippet.get("publishedAt"))
    updated_dt = parse_iso8601_utc(snippet.get("updatedAt"))
    effective_dt = published_dt if published_dt is not None else updated_dt
    if effective_dt is None:
      continue
    if published_dt is None:
      published_dt = effective_dt
    author_channel_id = str((snippet.get("authorChannelId") or {}).get("value") or "").strip()
    author_name = str(snippet.get("authorDisplayName") or "").strip()
    raw_text = snippet.get("textOriginal")
    if raw_text is None:
      raw_text = snippet.get("textDisplay")
    raw_text_str = str(raw_text or "")
    candidates.append(
      CommentCandidate(
        comment_id=comment_id,
        author_display_name=author_name,
        author_channel_id=author_channel_id,
        raw_text=raw_text_str,
        effective_time=effective_dt,
        published_time=published_dt,
        updated_time=updated_dt,
        api_index=idx,
      )
    )
  return candidates


def is_edited_comment(cand: CommentCandidate, grace_sec: float = EDIT_GRACE_SEC) -> bool:
  """수정 댓글(updatedAt > publishedAt + grace_sec) 여부를 판정한다 (사후 변조·시간 역전 어뷰징 차단)."""
  if cand.updated_time is None:
    return False
  return (cand.updated_time - cand.published_time).total_seconds() > float(grace_sec)


def select_winner_comment(
  items: Sequence[Dict[str, Any]],
  boundary_utc: datetime,
  *,
  owner_channel_id: str = EXPECTED_CHANNEL_ID,
) -> Tuple[Optional[WinnerSelection], List[str]]:
  """정각 직전(published_time < boundary_utc, 미수정) 1등 유효 댓글을 선정하고 부적격 시 차순위로 승계한다."""
  parsed = parse_comment_candidates(items)
  rejected_log: List[str] = []
  pre_boundary: List[CommentCandidate] = []

  for cand in parsed:
    if cand.author_channel_id == owner_channel_id:
      rejected_log.append(f"{cand.comment_id}:SKIP_OWNER")
      continue
    if not (cand.published_time < boundary_utc):
      rejected_log.append(f"{cand.comment_id}:AFTER_BOUNDARY")
      continue
    if (
      cand.updated_time is not None
      and not (cand.updated_time < boundary_utc)
      and (cand.updated_time - cand.published_time).total_seconds() > 0.5
    ):
      rejected_log.append(f"{cand.comment_id}:EDITED_AFTER_BOUNDARY")
      continue
    if is_edited_comment(cand):
      rejected_log.append(f"{cand.comment_id}:SKIP_EDITED")
      continue
    pre_boundary.append(cand)

  # (published_time DESC, api_index ASC): 안정 정렬로 동시간대 api_index 오름차순 보존
  pre_boundary.sort(key=lambda c: c.api_index)
  pre_boundary.sort(key=lambda c: c.published_time, reverse=True)

  for rank, cand in enumerate(pre_boundary, start=1):
    safe, reason = evaluate_comment_safety(cand.raw_text, cand.author_display_name)
    if not safe:
      rejected_log.append(f"{cand.comment_id}:SAFETY:{reason}")
      continue
    lines = smart_wrap_comment_lines(cand.raw_text)
    display_text = "\n".join(lines)
    handle_prefix = mask_author_handle(cand.author_display_name)
    return (
      WinnerSelection(
        winner=cand,
        handle_prefix=handle_prefix,
        display_text=display_text,
        lines=lines,
        rank_checked=rank,
        rejected_log=rejected_log,
      ),
      rejected_log,
    )

  return None, rejected_log


# ---------------------------------------------------------------------------
# 9:16 썸네일 렌더러 (build_ep08_assets.py 100% 계승 + quality=95 subsampling=0)
# ---------------------------------------------------------------------------


def _deterministic_seed(key: str) -> int:
  digest = hashlib.sha256(key.encode("utf-8")).digest()
  return int.from_bytes(digest[:8], "big")


def _select_palette(seed: int) -> List[Tuple[int, int, int]]:
  return AVATAR_PALETTES[seed % len(AVATAR_PALETTES)]


def make_mosaic_avatar(size: int, palette: List[Tuple[int, int, int]], seed: int) -> Image.Image:
  rng = random.Random(seed)
  grid = Image.new("RGB", (6, 6))
  px = grid.load()
  for y in range(6):
    for x in range(6):
      px[x, y] = palette[rng.randrange(len(palette))]
  pix = grid.resize((size, size), Image.Resampling.NEAREST)
  # 4x 슈퍼샘플 원형 마스크로 안티에일리어싱 깔끔 처리
  ss = 4
  mask_hi = Image.new("L", (size * ss, size * ss), 0)
  ImageDraw.Draw(mask_hi).ellipse([0, 0, size * ss - 1, size * ss - 1], fill=255)
  mask = mask_hi.resize((size, size), Image.Resampling.LANCZOS)
  out = Image.new("RGBA", (size, size), (0, 0, 0, 0))
  out.paste(pix, (0, 0), mask)
  return out


def make_mosaic_pill(w: int, h: int, seed: int) -> Image.Image:
  rng = random.Random(seed + 99)
  cols = max(4, w // 12)
  rows = max(2, h // 12)
  grid = Image.new("RGB", (cols, rows))
  px = grid.load()
  for y in range(rows):
    for x in range(cols):
      v = rng.randint(105, 205)
      px[x, y] = (v, v, min(255, v + 4))
  pix = grid.resize((w, h), Image.Resampling.NEAREST)
  mask = Image.new("L", (w, h), 0)
  ImageDraw.Draw(mask).rounded_rectangle([0, 0, w - 1, h - 1], radius=6, fill=255)
  out = Image.new("RGBA", (w, h), (0, 0, 0, 0))
  out.paste(pix, (0, 0), mask)
  return out


@lru_cache(maxsize=2)
def load_channel_mascot_avatar(size: int = AVATAR_SIZE) -> Image.Image:
  """@theliarkr 공식 마스코트 아바타를 4x 안티에일리어싱 원형 마스크로 로드한다."""
  ss = 4
  mask_hi = Image.new("L", (size * ss, size * ss), 0)
  ImageDraw.Draw(mask_hi).ellipse([0, 0, size * ss - 1, size * ss - 1], fill=255)
  mask = mask_hi.resize((size, size), Image.Resampling.LANCZOS)

  if BRANDING_AVATAR_PATH.is_file():
    with Image.open(BRANDING_AVATAR_PATH) as src:
      img = src.convert("RGB").resize((size, size), Image.Resampling.LANCZOS)
  else:
    # 폴백: 다크/화이트 반전 마스코트 심볼
    img = Image.new("RGB", (size, size), (14, 14, 18))
    d = ImageDraw.Draw(img)
    d.rectangle([0, 0, size // 2, size], fill=(242, 242, 246))
    d.rectangle([size // 2, 0, size, size], fill=(14, 14, 18))

  out = Image.new("RGBA", (size, size), (0, 0, 0, 0))
  out.paste(img, (0, 0), mask)
  return out


@lru_cache(maxsize=1)
def make_studio_backdrop() -> Image.Image:
  """build_ep08_assets.py 동일 사양: 딥 옵시디언 #09090D + 광학 스포트라이트 + ±2 단색 그레인."""
  w, h = CANVAS_SIZE
  low_w, low_h = 135, 240
  grad = Image.new("RGB", (low_w, low_h), (9, 9, 13))
  gpx = grad.load()
  cx, cy = low_w * 0.50, low_h * 0.44
  rx, ry = low_w * 0.68, low_h * 0.42
  for y in range(low_h):
    for x in range(low_w):
      d2 = ((x - cx) / rx) ** 2 + ((y - cy) / ry) ** 2
      fall = max(0.0, min(1.0, 1.0 - d2)) ** 1.7
      r = int(round(9 + 18 * fall))
      g = int(round(9 + 18 * fall))
      b = int(round(13 + 24 * fall))
      gpx[x, y] = (r, g, b)
  base = grad.resize((w, h), Image.Resampling.BICUBIC)

  rng = random.Random(202608)
  patch = bytearray(270 * 480)
  for i in range(len(patch)):
    patch[i] = 128 + rng.randint(-2, 2)
  gp = Image.frombytes("L", (270, 480), bytes(patch))
  g_full = Image.new("L", (w, h), 128)
  for yy in range(0, h, 480):
    for xx in range(0, w, 270):
      g_full.paste(gp, (xx, yy))
  dp = ImageChops.subtract(g_full, Image.new("L", (w, h), 128))
  dn = ImageChops.subtract(Image.new("L", (w, h), 128), g_full)
  base = ImageChops.add(base, Image.merge("RGB", (dp, dp, dp)))
  base = ImageChops.subtract(base, Image.merge("RGB", (dn, dn, dn)))
  return base


def _choose_handle_font(handle_prefix: str) -> ImageFont.FreeTypeFont:
  if (FONT_DIR / "Roboto-Medium.ttf").is_file():
    if all(font_supports_char("Roboto-Medium.ttf", ch) for ch in handle_prefix):
      return load_font("Roboto-Medium.ttf", HANDLE_FONT_SIZE)
  return load_font("Pretendard-Medium.otf", HANDLE_FONT_SIZE)


def _fit_comment_font(
  draw: ImageDraw.ImageDraw,
  lines: Sequence[str],
  max_w: int,
  start_size: int = 122,
) -> ImageFont.FreeTypeFont:
  for sz in range(start_size, COMMENT_FONT_MIN - 2, -2):
    f = load_font("Pretendard-Bold.otf", sz)
    if all(_text_width(draw, ln, f) <= max_w for ln in lines):
      return f
  return load_font("Pretendard-Bold.otf", COMMENT_FONT_MIN)


def build_comment_thumbnail_image(
  handle_prefix: str,
  lines: Sequence[str],
  *,
  mask_handle: bool = True,
  use_channel_avatar: bool = False,
  avatar_seed: Optional[int] = None,
  palette: Optional[List[Tuple[int, int, int]]] = None,
  ago: str = DEFAULT_META_AGO,
) -> Image.Image:
  """시간 표시 없는 순수 초대형 댓글 9:16 썸네일(1080×1920 RGB)을 생성한다."""
  _require_pillow()
  clean_lines = [sanitize_for_pillow(ln, "Pretendard-Bold.otf") for ln in lines if ln.strip()]
  if not clean_lines:
    raise ValueError("렌더링할 댓글 줄이 비어 있습니다.")

  im = make_studio_backdrop().copy().convert("RGBA")
  draw = ImageDraw.Draw(im)

  max_len = max(len(ln) for ln in clean_lines)
  init_sz = 136 if (len(clean_lines) <= 2 and max_len <= 10) else (126 if len(clean_lines) <= 2 else 104)
  font_cmt = _fit_comment_font(draw, clean_lines, TEXT_MAX_WIDTH, start_size=init_sz)
  line_step = round(font_cmt.size * 1.40)
  block_h = (len(clean_lines) - 1) * line_step + font_cmt.size

  header_h = AVATAR_SIZE
  gap_hdr_txt = 84
  pad_top = 92
  pad_bot = 102
  card_h = max(CARD_MIN_HEIGHT, pad_top + header_h + gap_hdr_txt + block_h + pad_bot)
  cy0 = CARD_CENTER_Y - card_h // 2
  cy1 = cy0 + card_h

  # 카드 그림자
  card_shadow = Image.new("RGBA", im.size, (0, 0, 0, 0))
  sd = ImageDraw.Draw(card_shadow)
  sd.rounded_rectangle([CARD_X0, cy0 + 18, CARD_X1, cy1 + 18], radius=36, fill=(0, 0, 0, 195))
  card_shadow = card_shadow.filter(ImageFilter.GaussianBlur(radius=28))
  im = Image.alpha_composite(im, card_shadow)

  # 카드 본체 + 좌측 #FF0000 포인트 바
  card_layer = Image.new("RGBA", im.size, (0, 0, 0, 0))
  cd = ImageDraw.Draw(card_layer)
  cd.rounded_rectangle(
    [CARD_X0, cy0, CARD_X1, cy1],
    radius=34,
    fill=(22, 24, 30, 252),
    outline=(255, 255, 255, 68),
    width=3,
  )
  cd.rounded_rectangle([CARD_X0 + 26, cy0 + 44, CARD_X0 + 36, cy1 - 44], radius=5, fill=(255, 0, 0, 245))
  im = Image.alpha_composite(im, card_layer)
  draw = ImageDraw.Draw(im)

  # 아바타 + 핸들 (+ 선택적 모자이크 필) + 메타("방금 전")
  av_x, av_y = CARD_X0 + 60, cy0 + pad_top
  seed = avatar_seed if avatar_seed is not None else _deterministic_seed(handle_prefix + "\n".join(clean_lines))
  if use_channel_avatar:
    av = load_channel_mascot_avatar(AVATAR_SIZE)
  else:
    av_palette = palette if palette is not None else _select_palette(seed)
    av = make_mosaic_avatar(AVATAR_SIZE, av_palette, seed)
  im.paste(av, (av_x, av_y), av)

  hx = av_x + AVATAR_SIZE + 30
  hy = av_y + 14
  font_handle = _choose_handle_font(handle_prefix)
  bb_p = draw.textbbox((0, 0), handle_prefix, font=font_handle)
  draw.text((hx, hy - bb_p[1]), handle_prefix, font=font_handle, fill=(238, 240, 246))
  pw = bb_p[2] - bb_p[0]

  if mask_handle:
    mpill = make_mosaic_pill(144, 42, seed)
    im.paste(mpill, (hx + pw + 10, hy + 4), mpill)

  font_meta = load_font("Pretendard-Medium.otf", META_FONT_SIZE)
  safe_ago = sanitize_for_pillow(ago, "Pretendard-Medium.otf") or DEFAULT_META_AGO
  bb_t = draw.textbbox((0, 0), safe_ago, font=font_meta)
  draw.text((hx, hy + 70 - bb_t[1]), safe_ago, font=font_meta, fill=(158, 164, 178))

  # 중앙 초대형 댓글 본문 (♥ 는 선명한 #FF3058 포인트)
  text_y = av_y + header_h + gap_hdr_txt
  for idx, line in enumerate(clean_lines):
    ty = text_y + idx * line_step
    bb = draw.textbbox((0, 0), line, font=font_cmt)
    base_y = ty - bb[1]
    if "♥" in line:
      parts = line.split("♥")
      cur_x = float(av_x)
      for pi, seg in enumerate(parts):
        if seg:
          draw.text((cur_x, base_y), seg, font=font_cmt, fill=(255, 255, 255))
          cur_x += draw.textlength(seg, font=font_cmt)
        if pi < len(parts) - 1:
          draw.text((cur_x, base_y), "♥", font=font_cmt, fill=(255, 48, 88))
          cur_x += draw.textlength("♥", font=font_cmt)
    else:
      draw.text((av_x, base_y), line, font=font_cmt, fill=(255, 255, 255))

  return im.convert("RGB")


def _encode_jpeg(image: Image.Image) -> bytes:
  """quality=95, subsampling=0 (4:4:4) 초선명 베이스라인 JPEG 인코딩 (1.5MB 미만 보장)."""
  for quality in JPEG_QUALITY_STEPS:
    buffer = io.BytesIO()
    image.save(buffer, format="JPEG", quality=quality, subsampling=0, optimize=True)
    data = buffer.getvalue()
    if len(data) < JPEG_MAX_BYTES:
      return data
  raise RuntimeError("썸네일 JPEG 가 최저 품질에서도 1.5MB 이상입니다.")


def save_image_atomic_jpeg(image: Image.Image, out_path: Path) -> Path:
  out_path = Path(out_path)
  data = _encode_jpeg(image)
  out_path.parent.mkdir(parents=True, exist_ok=True)
  tmp_path = out_path.parent / f".{out_path.name}.{secrets.token_hex(6)}.tmp"
  try:
    tmp_path.write_bytes(data)
    os.replace(str(tmp_path), str(out_path))
  finally:
    if tmp_path.exists():
      tmp_path.unlink()
  return out_path


def render_comment_thumbnail(
  handle_prefix: str,
  text_or_lines: Any,
  out_path: Path,
  *,
  mask_handle: bool = True,
  use_channel_avatar: bool = False,
  avatar_seed: Optional[int] = None,
  palette: Optional[List[Tuple[int, int, int]]] = None,
  ago: str = DEFAULT_META_AGO,
) -> Path:
  if isinstance(text_or_lines, str):
    lines = smart_wrap_comment_lines(text_or_lines)
  else:
    lines = [str(x) for x in text_or_lines]
  img = build_comment_thumbnail_image(
    handle_prefix,
    lines,
    mask_handle=mask_handle,
    use_channel_avatar=use_channel_avatar,
    avatar_seed=avatar_seed,
    palette=palette,
    ago=ago,
  )
  return save_image_atomic_jpeg(img, out_path)


def build_seed_thumbnails(out_dir: Path = DEFAULT_RUN_DIR) -> Tuple[Path, Path]:
  """초기 업로드용 0호 시드 썸네일 시안 2종을 0 API units 로 생성한다."""
  out_dir = Path(out_dir)
  seed1 = out_dir / "ep08_seed_thumb_1_empty_throne.jpg"
  seed2 = out_dir / "ep08_seed_thumb_2_propose_seed.jpg"

  render_comment_thumbnail(
    "@theliarkr",
    ["지금 이 자리는 비어 있습니다", "첫 15분 주인은 당신입니다"],
    seed1,
    mask_handle=False,
    use_channel_avatar=True,
    ago=DEFAULT_META_AGO,
  )
  render_comment_thumbnail(
    "@myu",
    ["아가야 사랑해 ♥ 나랑 결혼해줘", "평생 같이 재밌게 놀자!", "- 뮤트가"],
    seed2,
    mask_handle=True,
    use_channel_avatar=False,
    avatar_seed=505,
    palette=[(154, 102, 235), (68, 38, 122), (202, 170, 248), (44, 24, 82)],
    ago=DEFAULT_META_AGO,
  )
  return seed1, seed2


# ---------------------------------------------------------------------------
# 15분 정각 스냅샷 동기화 엔진
# ---------------------------------------------------------------------------


def _coerce_boundary_dt(boundary_utc: Any) -> datetime:
  if isinstance(boundary_utc, datetime):
    return boundary_utc
  parsed = parse_iso8601_utc(str(boundary_utc or ""))
  if parsed is None:
    raise ValueError(f"유효하지 않은 boundary_utc: {boundary_utc!r}")
  return parsed


def _stream_crossed_boundary_with_winner(
  all_items: Sequence[Dict[str, Any]],
  latest_page_items: Sequence[Dict[str, Any]],
  boundary_utc: Any,
  *,
  owner_channel_id: str = EXPECTED_CHANNEL_ID,
) -> bool:
  """고정 댓글(page 0 index 0)에 속지 않고 역순 스트림이 boundary_utc 를 넘어 유효 우승 댓글을 확보했는지 판정한다."""
  boundary_dt = _coerce_boundary_dt(boundary_utc)
  page_cands = parse_comment_candidates(latest_page_items)
  if not page_cands:
    return False
  # order="time" 에서 page 0 index 0 은 작성 시각과 무관한 고정 댓글일 수 있으므로,
  # 마지막(가장 오래된) 항목이 boundary_utc 미만인지 먼저 확인한다 (단일 항목만 있는 경우 제외).
  tail_cand = page_cands[-1]
  if len(page_cands) == 1 and len(all_items) == 1:
    # 1개뿐인 댓글이 고정 댓글일 수 있으므로 next_token 이 없으면 호출측에서 종료
    return False
  if not (tail_cand.published_time < boundary_dt):
    return False
  sel, _ = select_winner_comment(all_items, boundary_dt, owner_channel_id=owner_channel_id)
  return sel is not None


def _fetch_comment_items(
  youtube: Any,
  video_id: str,
  boundary_utc: datetime,
  state_file: Path,
  state: Dict[str, Any],
  quota_limit: int,
  result: Dict[str, Any],
  now_epoch: Optional[float] = None,
) -> List[Dict[str, Any]]:
  """commentThreads.list (1 unit/page) 호출. 고정 댓글·정각 이후 폭주 댓글을 건너뛰어 최대 5페이지까지 보충."""
  all_items: List[Dict[str, Any]] = []
  page_token: Optional[str] = None

  for _page in range(MAX_COMMENT_PAGES_ON_BURST):
    if not quota_allows(state, COST_COMMENT_THREADS_LIST, quota_limit):
      raise RuntimeError("QUOTA_GUARD_BEFORE_COMMENTS")
    kwargs: Dict[str, Any] = {
      "part": "snippet",
      "videoId": video_id,
      "order": "time",
      "maxResults": COMMENT_PAGE_SIZE,
      "textFormat": "plainText",
    }
    if page_token is not None:
      kwargs["pageToken"] = page_token

    try:
      resp = youtube.commentThreads().list(**kwargs).execute()
    finally:
      charge_quota(state_file, state, COST_COMMENT_THREADS_LIST, now_epoch)
      result["units_used_this_run"] += COST_COMMENT_THREADS_LIST

    page_items = resp.get("items") or []
    all_items.extend(page_items)

    next_token = resp.get("nextPageToken")
    if not next_token or not page_items:
      break
    if _stream_crossed_boundary_with_winner(
      all_items, page_items, boundary_utc, owner_channel_id=EXPECTED_CHANNEL_ID
    ):
      break
    page_token = str(next_token)

  return all_items


def _resolve_effective_publish_dt(
  status_obj: Dict[str, Any],
  snippet: Dict[str, Any],
  state: Dict[str, Any],
  prev_video_id: Optional[str],
  video_id: str,
  scheduled_override: Optional[datetime] = None,
) -> Tuple[Optional[datetime], Optional[str]]:
  """예약 공개 시각 또는 실제 공개 시각을 UTC datetime 으로 반환한다."""
  sched_raw = status_obj.get("publishAt")
  sched_dt = parse_iso8601_utc(sched_raw) if isinstance(sched_raw, str) and sched_raw.strip() else None
  pub_raw = snippet.get("publishedAt")
  pub_dt = parse_iso8601_utc(pub_raw) if isinstance(pub_raw, str) and pub_raw.strip() else None

  saved_sched_dt: Optional[datetime] = None
  if prev_video_id == video_id:
    saved_sched_dt = parse_iso8601_utc(state.get("scheduled_publish_at"))

  if scheduled_override is not None:
    sched_dt = scheduled_override

  privacy = str(status_obj.get("privacyStatus") or "").strip()
  if privacy == "private":
    eff = sched_dt or saved_sched_dt or pub_dt
    return eff, (sched_dt.isoformat() if sched_dt else (saved_sched_dt.isoformat() if saved_sched_dt else None))

  if sched_dt is not None:
    return sched_dt, sched_dt.isoformat()

  if pub_dt is not None and saved_sched_dt is not None:
    # 예약 공개 직전 1~2초 조기 전환 지터로 인해 정각 전 교체가 발동하지 않도록 보호
    if abs(pub_dt.timestamp() - saved_sched_dt.timestamp()) <= 120.0:
      return max(pub_dt, saved_sched_dt), saved_sched_dt.isoformat()

  return pub_dt, (saved_sched_dt.isoformat() if saved_sched_dt else None)


def _parse_cdn_timestamp_headers(headers: Any) -> Optional[float]:
  """i.ytimg.com 응답 헤더의 ETag(Unix epoch) 및 Last-Modified 를 UTC 타임스탬프로 파싱한다."""
  candidates: List[float] = []
  if headers is None:
    return None
  etag_raw = str(headers.get("ETag") or headers.get("etag") or "").strip()
  if etag_raw.startswith("W/"):
    etag_raw = etag_raw[2:].strip()
  etag_clean = etag_raw.strip('"').strip("'")
  if etag_clean.isdigit() and 9 <= len(etag_clean) <= 11:
    ts_val = float(int(etag_clean))
    if 1_600_000_000.0 <= ts_val <= 2_500_000_000.0:
      candidates.append(ts_val)
  lm_raw = str(headers.get("Last-Modified") or headers.get("last-modified") or "").strip()
  if lm_raw:
    try:
      dt = email.utils.parsedate_to_datetime(lm_raw)
      if dt.tzinfo is None:
        dt = dt.replace(tzinfo=timezone.utc)
      candidates.append(dt.astimezone(timezone.utc).timestamp())
    except (TypeError, ValueError, OverflowError):
      pass
  return max(candidates) if candidates else None


def probe_cdn_thumb_timestamp(
  video_id: str,
  sardefault_url: Optional[str] = None,
  timeout_sec: float = 5.0,
) -> Optional[float]:
  """sardefault.jpg CDN 의 최신 ETag/Last-Modified 타임스탬프를 조회한다 (API 0 units)."""
  base_url = (sardefault_url or "").strip() or f"https://i.ytimg.com/vi/{video_id}/sardefault.jpg"
  sep = "&" if "?" in base_url else "?"
  probe_url = f"{base_url}{sep}t={int(time.time())}"
  req = urllib.request.Request(probe_url, method="HEAD", headers={"User-Agent": "Mozilla/5.0"})
  try:
    with urllib.request.urlopen(req, timeout=timeout_sec) as resp:
      return _parse_cdn_timestamp_headers(resp.headers)
  except (urllib.error.HTTPError, urllib.error.URLError, TimeoutError, OSError, ValueError):
    return None


def _load_comment_text(comment_file: Optional[Path]) -> Optional[str]:
  if comment_file is None:
    return None
  p = Path(comment_file)
  if not p.is_file():
    return None
  txt = p.read_text(encoding="utf-8").strip()
  return txt or None


def _find_owner_comment_id(
  items: Sequence[Dict[str, Any]],
  owner_channel_id: str,
  target_text: str,
) -> Optional[str]:
  for item in items:
    top = (item.get("snippet") or {}).get("topLevelComment") or {}
    snip = top.get("snippet") or {}
    cid = str((snip.get("authorChannelId") or {}).get("value") or "").strip()
    existing_txt = str(snip.get("textOriginal") or snip.get("textDisplay") or "").strip()
    if cid == owner_channel_id or (target_text and existing_txt == target_text):
      return str(top.get("id") or item.get("id") or "existing")
  return None


def _ensure_initial_owner_comment(
  youtube: Any,
  video_id: str,
  comment_text: str,
  state_file: Path,
  state: Dict[str, Any],
  limit: int,
  result: Dict[str, Any],
  now: float,
  *,
  dry_run: bool,
) -> Tuple[Optional[List[Dict[str, Any]]], bool]:
  """공개 직후 채널 주인 초기 댓글이 없을 때만 1회 안전 게시한다 (중복 방지 100%).

  반환: (조회한 time-order commentThreads items 또는 None, more_pages_exist)
  """
  ts = _kst_ts(now)
  if state.get("initial_comment_done"):
    result["initial_comment_status"] = "already_done"
    return None, True

  if not quota_allows(state, COST_COMMENT_THREADS_LIST, limit):
    print(f"[{ts}] [쿼터 가드] 초기 댓글 확인용 쿼터 부족 — 댓글 확인을 건너뜁니다.")
    result["initial_comment_status"] = "quota_blocked"
    return None, True

  try:
    resp = youtube.commentThreads().list(
      part="snippet",
      videoId=video_id,
      order="time",
      maxResults=COMMENT_PAGE_SIZE,
      textFormat="plainText",
    ).execute()
  except Exception as exc:
    charge_quota(state_file, state, COST_COMMENT_THREADS_LIST, now)
    result["units_used_this_run"] += COST_COMMENT_THREADS_LIST
    if is_quota_exceeded_http_error(exc):
      _mark_quota_exhausted(state_file, state, result)
      return None, True
    print(f"[{ts}] [경고] 초기 댓글 목록 조회 실패 (HTTP {_http_status(exc)})")
    return None, True

  charge_quota(state_file, state, COST_COMMENT_THREADS_LIST, now)
  result["units_used_this_run"] += COST_COMMENT_THREADS_LIST
  time_items = resp.get("items") or []
  has_more = bool(resp.get("nextPageToken"))

  found_id = _find_owner_comment_id(time_items, EXPECTED_CHANNEL_ID, comment_text)
  if found_id is None and has_more and quota_allows(state, COST_COMMENT_THREADS_LIST, limit):
    # 댓글 50개 초과 시 relevance 정렬(고정/상단/채널 댓글)로 1회 추가 교차 확인
    try:
      rel_resp = youtube.commentThreads().list(
        part="snippet",
        videoId=video_id,
        order="relevance",
        maxResults=25,
        textFormat="plainText",
      ).execute()
      charge_quota(state_file, state, COST_COMMENT_THREADS_LIST, now)
      result["units_used_this_run"] += COST_COMMENT_THREADS_LIST
      found_id = _find_owner_comment_id(rel_resp.get("items") or [], EXPECTED_CHANNEL_ID, comment_text)
    except Exception as exc:
      charge_quota(state_file, state, COST_COMMENT_THREADS_LIST, now)
      result["units_used_this_run"] += COST_COMMENT_THREADS_LIST
      if is_quota_exceeded_http_error(exc):
        _mark_quota_exhausted(state_file, state, result)
        return time_items, has_more

  if found_id is not None:
    state["initial_comment_done"] = True
    state["initial_comment_id"] = found_id
    save_quota_state(state_file, state)
    result["initial_comment_status"] = "already_exists"
    print(f"[{ts}] [초기 댓글 확인] 채널 주인 댓글 이미 존재(id={found_id}) — 중복 게시 생략")
    return time_items, has_more

  if dry_run:
    result["initial_comment_status"] = "dry_run_pending"
    print(f"[{ts}] [dry-run] 초기 댓글 미게시 상태 — --apply 시 1회 게시 예정")
    return time_items, has_more

  if not quota_allows(state, COST_COMMENT_INSERT, limit):
    print(f"[{ts}] [쿼터 가드] 초기 댓글 게시 쿼터(50 units) 부족 — 건너뜁니다.")
    result["initial_comment_status"] = "quota_blocked"
    return time_items, has_more

  try:
    c_resp = youtube.commentThreads().insert(
      part="snippet",
      body={
        "snippet": {
          "videoId": video_id,
          "topLevelComment": {"snippet": {"textOriginal": comment_text}},
        }
      },
    ).execute()
  except Exception as exc:
    charge_quota(state_file, state, COST_COMMENT_INSERT, now)
    result["units_used_this_run"] += COST_COMMENT_INSERT
    if is_quota_exceeded_http_error(exc):
      _mark_quota_exhausted(state_file, state, result)
      return time_items, has_more
    print(f"[{ts}] [경고] 초기 댓글 게시 실패 (HTTP {_http_status(exc)}) — 다음 주기에 재시도합니다.")
    result["initial_comment_status"] = f"error_http_{_http_status(exc)}"
    return time_items, has_more

  charge_quota(state_file, state, COST_COMMENT_INSERT, now)
  result["units_used_this_run"] += COST_COMMENT_INSERT
  comment_id = str(c_resp.get("id") or "posted")
  state["initial_comment_done"] = True
  state["initial_comment_id"] = comment_id
  save_quota_state(state_file, state)
  result["writes"] += 1
  result["initial_comment_status"] = "posted"
  print(f"[{ts}] [apply] 초기 고정댓글 자동 게시 완료! (commentId={comment_id}, 오늘 {state['units_used']}/{limit})")
  return time_items, has_more


def sync_throne_thumbnail(
  youtube: Any,
  video_id: str,
  *,
  apply: bool = False,
  quota_limit: int = DEFAULT_DAILY_QUOTA_LIMIT,
  state_path: Optional[Path] = None,
  boundary_override: Optional[datetime] = None,
  scheduled_override: Optional[datetime] = None,
  preview_out: Optional[Path] = None,
  now_epoch: Optional[float] = None,
  initial_comment_text: Optional[str] = None,
  wait_publish_grace_sec: float = 0.0,
  cdn_dedup: bool = False,
  now_fn: Callable[[], float] = time.time,
  sleep_fn: Callable[[float], None] = time.sleep,
) -> Dict[str, Any]:
  """15분 정각 스냅샷을 판정하고 썸네일을 동기화한다 (videos.update 호출 0회)."""
  dry_run = not apply
  now = float(now_fn()) if now_epoch is None else float(now_epoch)
  now_utc = datetime.fromtimestamp(now, timezone.utc)
  boundary_utc = boundary_override.astimezone(timezone.utc) if boundary_override is not None else latest_quarter_hour_boundary_utc(now)
  ts = _kst_ts(now)

  state_file = resolve_quota_state_path(state_path)
  state = load_quota_state(state_file, now)
  limit = min(int(quota_limit), HARD_MAX_DAILY_QUOTA)

  result: Dict[str, Any] = {
    "status": None,
    "video_id": video_id,
    "boundary_utc": boundary_utc.isoformat(),
    "boundary_kst": _format_kst(boundary_utc),
    "units_used_this_run": 0,
    "writes": 0,
    "thumbnail_updated": False,
    "initial_comment_status": None,
    "winner_comment_id": None,
    "winner_handle_prefix": None,
    "winner_text": None,
    "winner_effective_time": None,
    "rank_checked": None,
    "rejected_count": 0,
    "next_eligible_boundary_utc": None,
  }

  prev_video_id = state.get("last_video_id")
  if prev_video_id is not None and prev_video_id != video_id:
    print("[상태] 대상 영상이 바뀌어 영상별 추적 필드를 초기화합니다 (오늘 쿼터 사용량은 유지).")
    reset_video_tracking(state)
    save_quota_state(state_file, state)

  # 1) 채널 ID 하드 검증: channels.list(part="snippet", mine=True) (1 unit)
  if not quota_allows(state, COST_CHANNELS_LIST, limit):
    print(f"[쿼터 가드] 오늘 사용량 {state['units_used']}/{limit} units — channels.list 를 호출하지 않습니다.")
    result["status"] = "quota_blocked"
    return result
  try:
    try:
      verify_theliar_channel(youtube, EXPECTED_CHANNEL_ID)
    finally:
      charge_quota(state_file, state, COST_CHANNELS_LIST, now)
      result["units_used_this_run"] += COST_CHANNELS_LIST
  except Exception as exc:
    if is_quota_exceeded_http_error(exc):
      return _mark_quota_exhausted(state_file, state, result)
    raise

  # 2) 영상 메타/예약/처리 상태 조회: videos.list (1 unit)
  if not quota_allows(state, COST_VIDEOS_LIST, limit):
    print(f"[쿼터 가드] 오늘 사용량 {state['units_used']}/{limit} units — videos.list 를 호출하지 않습니다.")
    result["status"] = "quota_blocked"
    return result
  try:
    try:
      video_resp = youtube.videos().list(part="snippet,status,processingDetails", id=video_id).execute()
    finally:
      charge_quota(state_file, state, COST_VIDEOS_LIST, now)
      result["units_used_this_run"] += COST_VIDEOS_LIST
  except Exception as exc:
    if is_quota_exceeded_http_error(exc):
      return _mark_quota_exhausted(state_file, state, result)
    raise

  items = video_resp.get("items") or []
  if not items:
    raise RuntimeError("영상을 찾지 못했습니다. video ID 와 채널 소유 여부를 확인하세요.")
  item = items[0]
  snippet = item.get("snippet") or {}
  snippet_channel_id = snippet.get("channelId")
  if snippet_channel_id and snippet_channel_id != EXPECTED_CHANNEL_ID:
    raise RuntimeError(
      f"채널 불일치로 즉시 중단합니다: video={video_id} channelId={snippet_channel_id} != {EXPECTED_CHANNEL_ID}"
    )

  status_obj = item.get("status") or {}
  privacy_status = str(status_obj.get("privacyStatus") or "").strip()
  processing_status = (item.get("processingDetails") or {}).get("processingStatus")
  eff_publish_dt, saved_sched_iso = _resolve_effective_publish_dt(
    status_obj, snippet, state, prev_video_id, video_id, scheduled_override
  )

  # 예약 공개 정시 직후(±유예창) YouTube public 전환이 수 초 늦어질 때만 짧게 대기 후 재확인
  if (
    privacy_status == "private"
    and wait_publish_grace_sec > 0
    and now_epoch is None
    and eff_publish_dt is not None
    and (eff_publish_dt.timestamp() - 30.0) <= now <= (eff_publish_dt.timestamp() + float(wait_publish_grace_sec))
  ):
    grace_deadline = eff_publish_dt.timestamp() + float(wait_publish_grace_sec)
    while privacy_status == "private" and float(now_fn()) < grace_deadline:
      sleep_sec = min(15.0, max(1.0, grace_deadline - float(now_fn())))
      print(f"[{_kst_ts(float(now_fn()))}] [공개 전환 대기] 예약 시각 도래 — {sleep_sec:.0f}초 후 public 전환 재확인")
      sleep_fn(sleep_sec)
      now = float(now_fn())
      now_utc = datetime.fromtimestamp(now, timezone.utc)
      ts = _kst_ts(now)
      if not quota_allows(state, COST_VIDEOS_LIST, limit):
        break
      try:
        try:
          video_resp = youtube.videos().list(part="snippet,status,processingDetails", id=video_id).execute()
        finally:
          charge_quota(state_file, state, COST_VIDEOS_LIST, now)
          result["units_used_this_run"] += COST_VIDEOS_LIST
      except Exception as exc:
        if is_quota_exceeded_http_error(exc):
          return _mark_quota_exhausted(state_file, state, result)
        raise
      v_items = video_resp.get("items") or []
      if v_items:
        item = v_items[0]
        snippet = item.get("snippet") or {}
        status_obj = item.get("status") or {}
        privacy_status = str(status_obj.get("privacyStatus") or "").strip()
        processing_status = (item.get("processingDetails") or {}).get("processingStatus")
        eff_publish_dt, saved_sched_iso = _resolve_effective_publish_dt(
          status_obj, snippet, state, prev_video_id, video_id, scheduled_override
        )

  state["last_video_id"] = video_id
  state["last_privacy_status"] = privacy_status or None
  state["scheduled_publish_at"] = saved_sched_iso
  state["published_at"] = eff_publish_dt.isoformat() if eff_publish_dt is not None else None
  state["last_check_epoch"] = now
  save_quota_state(state_file, state)

  # 3) 예약 공개 보호 가드 (비공개이거나 현재 < scheduled_publish_at 이거나 공개 후 첫 정각 전이면 절대 교체 금지)
  if privacy_status == "private":
    next_b = first_eligible_boundary_after(eff_publish_dt) if eff_publish_dt is not None else None
    result["next_eligible_boundary_utc"] = next_b.isoformat() if next_b else None
    msg_target = _format_kst(next_b) if next_b else "공개 후 첫 정각"
    print(f"[{ts}] [예약 보호 대기] privacyStatus='private' — 시드 썸네일 유지, {msg_target} 까지 교체 보류 (쓰기 0회)")
    result["status"] = "waiting_publish"
    return result

  # 3-1) 공개 전환 확인 직후 초기 고정댓글 1회 안전 게시 (중복 방지)
  cached_time_items: Optional[List[Dict[str, Any]]] = None
  cached_has_more = True
  if initial_comment_text and not state.get("initial_comment_done"):
    cached_time_items, cached_has_more = _ensure_initial_owner_comment(
      youtube,
      video_id,
      initial_comment_text.strip(),
      state_file,
      state,
      limit,
      result,
      now,
      dry_run=dry_run,
    )
    if result.get("status") == "quota_blocked":
      return result

  if eff_publish_dt is not None and (now_utc < eff_publish_dt or boundary_utc <= eff_publish_dt):
    next_b = first_eligible_boundary_after(eff_publish_dt)
    result["next_eligible_boundary_utc"] = next_b.isoformat()
    print(
      f"[{ts}] [첫 정각 대기] 공개 시각({_format_kst(eff_publish_dt)}) 이후 첫 정각 "
      f"({_format_kst(next_b)}) 전이므로 초기 시드 썸네일을 유지합니다 (쓰기 0회)."
    )
    result["status"] = "waiting_first_boundary"
    return result

  # 4) 최신 댓글 스냅샷 조회: commentThreads.list (1 unit) — 앞서 조회한 1페이지로 충분하면 재사용
  can_reuse_cached = (
    cached_time_items is not None
    and (
      not cached_has_more
      or _stream_crossed_boundary_with_winner(
        cached_time_items, cached_time_items, boundary_utc, owner_channel_id=EXPECTED_CHANNEL_ID
      )
    )
  )
  if can_reuse_cached and cached_time_items is not None:
    comment_items = cached_time_items
  else:
    try:
      comment_items = _fetch_comment_items(youtube, video_id, boundary_utc, state_file, state, limit, result, now_epoch=now)
    except RuntimeError as exc:
      if str(exc) == "QUOTA_GUARD_BEFORE_COMMENTS":
        print(f"[쿼터 가드] 오늘 사용량 {state['units_used']}/{limit} units — commentThreads.list 를 호출하지 않습니다.")
        result["status"] = "quota_blocked"
        return result
      raise
    except Exception as exc:
      if is_quota_exceeded_http_error(exc):
        return _mark_quota_exhausted(state_file, state, result)
      raise

  selection, rejected_log = select_winner_comment(comment_items, boundary_utc, owner_channel_id=EXPECTED_CHANNEL_ID)
  result["rejected_count"] = len(rejected_log)

  if selection is None:
    state["last_boundary_utc"] = boundary_utc.isoformat()
    save_quota_state(state_file, state)
    print(
      f"[{ts}] [No candidate] 정각({_format_kst(boundary_utc)}) 직전 유효 댓글 없음 "
      f"(제외 {len(rejected_log)}건) — 쓰기 0회 (오늘 {state['units_used']}/{limit})"
    )
    result["status"] = "no_candidate"
    return result

  winner = selection.winner
  winner_render_hash = compute_winner_render_hash(
    winner.comment_id, selection.handle_prefix, selection.display_text
  )
  result["winner_comment_id"] = winner.comment_id
  result["winner_handle_prefix"] = selection.handle_prefix
  result["winner_text"] = selection.display_text
  result["winner_render_hash"] = winner_render_hash
  result["winner_effective_time"] = winner.effective_time.isoformat()
  result["rank_checked"] = selection.rank_checked

  # 5) 무변화 스킵 (직전 당첨 댓글 ID + 렌더링 해시가 동일하면 쓰기 0 units)
  same_as_prev = (
    prev_video_id == video_id
    and state.get("last_winner_comment_id") == winner.comment_id
    and (
      state.get("last_winner_render_hash") == winner_render_hash
      or not state.get("last_winner_render_hash")
    )
  )
  if same_as_prev:
    state["last_boundary_utc"] = boundary_utc.isoformat()
    state["last_winner_render_hash"] = winner_render_hash
    save_quota_state(state_file, state)
    print(
      f"[{ts}] [No change] 정각({_format_kst(boundary_utc)}) 1등 댓글 동일 "
      f"({selection.handle_prefix}***, id={winner.comment_id}) — thumbnails.set 생략 (쓰기 0 units, 오늘 {state['units_used']}/{limit})"
    )
    result["status"] = "no_change"
    return result

  # 6) dry-run: 쓰기 0회
  if dry_run:
    print(f"[{ts}] [dry-run] 정각({_format_kst(boundary_utc)}) 판정 완료 (쓰기 0회)")
    print(f"  당첨 순위   : 후보 #{selection.rank_checked} (필터/제외 {len(rejected_log)}건)")
    print(f"  작성자      : {selection.handle_prefix}*** (id={winner.comment_id})")
    print(f"  판정 시각   : {_format_kst(winner.effective_time)}")
    print(f"  썸네일 줄수 : {len(selection.lines)}줄")
    print(f"  영상 처리   : {processing_status}")
    print(f"  --apply 예상: {COST_THUMBNAILS_SET} units (thumbnails.set 단독, 오늘 {state['units_used']}/{limit})")
    if preview_out is not None:
      saved = render_comment_thumbnail(selection.handle_prefix, selection.lines, Path(preview_out), mask_handle=True)
      print(f"  미리보기 JPG: {saved}")
    result["status"] = "dry_run"
    return result

  # 7) 영상 인코딩 완료 여부 검증
  if processing_status != "succeeded":
    print(f"[{ts}] [안전 경고] processingStatus={processing_status!r} — 처리 완료 전에는 thumbnails.set 을 건너뜁니다.")
    result["status"] = "processing_pending"
    return result

  # 7-1) 스마트 CDN 중복 방지 (로컬/수동 업로드 등으로 이미 현재 경계 이후 sardefault.jpg 가 갱신되었으면 50 units 생략)
  if cdn_dedup and state.get("last_boundary_utc") != boundary_utc.isoformat():
    sar_url = ((snippet.get("thumbnails") or {}).get("shortsAspectRatio") or {}).get("url")
    cdn_ts = probe_cdn_thumb_timestamp(video_id, sar_url)
    if cdn_ts is not None and cdn_ts >= boundary_utc.timestamp():
      state.update(
        last_boundary_utc=boundary_utc.isoformat(),
        last_write_epoch=cdn_ts,
        last_winner_comment_id=winner.comment_id,
        last_winner_render_hash=winner_render_hash,
        last_winner_effective_time=winner.effective_time.isoformat(),
      )
      save_quota_state(state_file, state)
      print(
        f"[{ts}] [CDN 중복 방지] sardefault.jpg 이미 최신(ts={cdn_ts:.0f} >= {_format_kst(boundary_utc)}) — "
        f"thumbnails.set 생략 (50 units 절약, 오늘 {state['units_used']}/{limit})"
      )
      result["status"] = "cdn_already_synced"
      return result

  # 8) 쿼터 확인 후 thumbnails.set (50 units) 단독 호출 (videos.update 0회)
  if not quota_allows(state, COST_THUMBNAILS_SET, limit):
    print(
      f"[{ts}] [쿼터 가드] 오늘 사용량 {state['units_used']}/{limit} units (필요 {COST_THUMBNAILS_SET}) — "
      f"thumbnails.set 을 건너뜁니다."
    )
    result["status"] = "quota_blocked"
    return result

  tmp_jpg: Optional[Path] = None
  try:
    fd, tmp_name = tempfile.mkstemp(prefix="theliar_ep08_thumb_", suffix=".jpg")
    os.close(fd)
    tmp_jpg = Path(tmp_name)
    render_comment_thumbnail(selection.handle_prefix, selection.lines, tmp_jpg, mask_handle=True)

    from googleapiclient.http import MediaFileUpload

    try:
      try:
        youtube.thumbnails().set(
          videoId=video_id,
          media_body=MediaFileUpload(str(tmp_jpg), mimetype="image/jpeg", resumable=False),
        ).execute()
      finally:
        charge_quota(state_file, state, COST_THUMBNAILS_SET, now)
        result["units_used_this_run"] += COST_THUMBNAILS_SET
    except Exception as exc:
      if is_quota_exceeded_http_error(exc):
        return _mark_quota_exhausted(state_file, state, result)
      raise
  finally:
    if tmp_jpg is not None:
      try:
        tmp_jpg.unlink()
      except OSError:
        pass

  state.update(
    last_boundary_utc=boundary_utc.isoformat(),
    last_write_epoch=now,
    last_winner_comment_id=winner.comment_id,
    last_winner_render_hash=winner_render_hash,
    last_winner_effective_time=winner.effective_time.isoformat(),
    total_swaps=int(state.get("total_swaps") or 0) + 1,
  )
  save_quota_state(state_file, state)

  result["writes"] = 1
  result["thumbnail_updated"] = True
  result["status"] = "applied"
  print(
    f"[{ts}] [apply] 왕좌 썸네일 교체 완료! ({_format_kst(boundary_utc)} 스냅샷 | "
    f"후보 #{selection.rank_checked} {selection.handle_prefix}*** | "
    f"이번 {result['units_used_this_run']} units, 오늘 {state['units_used']}/{limit})"
  )
  return result


# ---------------------------------------------------------------------------
# 15분 정각(+2초) 상주 데몬 루프
# ---------------------------------------------------------------------------


def _sleep_until(
  target_epoch: float,
  stop_flag: List[bool],
  now_fn: Callable[[], float] = time.time,
  sleep_fn: Callable[[float], None] = time.sleep,
) -> None:
  while not stop_flag[0]:
    remaining = float(target_epoch) - float(now_fn())
    if remaining <= 0.0:
      break
    sleep_fn(min(10.0, remaining))


def _compute_daemon_sleep_target(
  now_epoch: float,
  last_res: Optional[Dict[str, Any]],
  state: Dict[str, Any],
  quota_limit: int,
) -> Tuple[float, str]:
  """다음 15분 정각(+2초) 또는 PT 자정 / 첫 정각 대기 목표 시각을 계산한다."""
  if (last_res and last_res.get("status") == "quota_blocked") or not quota_allows(state, COST_CHANNELS_LIST + COST_VIDEOS_LIST, quota_limit):
    target = float(now_epoch) + seconds_until_pt_midnight(now_epoch) + 5.0
    return target, "일일 쿼터 보호 — PT 자정 초기화까지 대기"

  if last_res and last_res.get("status") in ("waiting_publish", "waiting_first_boundary"):
    next_b_iso = last_res.get("next_eligible_boundary_utc")
    next_b = parse_iso8601_utc(next_b_iso)
    if next_b is not None:
      target = next_b.timestamp() + WAKEUP_OFFSET_SEC
      if target > float(now_epoch):
        return target, f"예약 공개 첫 정각({_format_kst(next_b)} +2초)까지 API 0 units 대기"

  target = next_daemon_wakeup_epoch(now_epoch, WAKEUP_OFFSET_SEC)
  target_dt = datetime.fromtimestamp(target - WAKEUP_OFFSET_SEC, timezone.utc)
  return target, f"다음 정각 스냅샷({_format_kst(target_dt)} +2초) 대기"


def run_local_daemon(
  youtube_factory: Callable[[], ContextManager[Any]],
  video_id: str,
  *,
  apply: bool = True,
  quota_limit: int = DEFAULT_DAILY_QUOTA_LIMIT,
  state_path: Optional[Path] = None,
  scheduled_override: Optional[datetime] = None,
  max_ticks: Optional[int] = None,
  now_fn: Callable[[], float] = time.time,
  sleep_fn: Callable[[float], None] = time.sleep,
) -> int:
  """매시 00/15/30/45분 +2초 KST 에 정확히 깨어나 왕좌 썸네일을 교체하는 로컬 상주 데몬."""
  stop_flag: List[bool] = [False]
  state_file = resolve_quota_state_path(state_path)

  def _handle_signal(signum: int, _frame: Any) -> None:
    print(f"\n[daemon] 종료 신호({signum}) 수신 — 현재 작업 완료 후 안전하게 종료합니다.", flush=True)
    stop_flag[0] = True

  old_sigint = signal.getsignal(signal.SIGINT)
  old_sigterm = signal.getsignal(signal.SIGTERM)
  try:
    signal.signal(signal.SIGINT, _handle_signal)
    signal.signal(signal.SIGTERM, _handle_signal)
  except ValueError:
    pass

  ticks = 0
  print(
    f"[{_kst_ts(now_fn())}] [daemon] 8화 왕좌 썸네일 데몬 시작 "
    f"(video={video_id}, apply={apply}, quota_limit={quota_limit:,}, 정각=00/15/30/45m +2s KST)",
    flush=True,
  )

  try:
    while not stop_flag[0]:
      if max_ticks is not None and ticks >= max_ticks:
        break
      ticks += 1
      now = now_fn()
      state = load_quota_state(state_file, now)
      last_res: Optional[Dict[str, Any]] = None

      if not quota_allows(state, COST_CHANNELS_LIST + COST_VIDEOS_LIST, quota_limit):
        eff_limit = min(int(quota_limit), HARD_MAX_DAILY_QUOTA)
        print(
          f"[{_kst_ts(now)}] [쿼터 가드] 오늘 사용량 {state['units_used']}/{eff_limit} units — "
          f"PT 자정까지 API 0 units 대기합니다.",
          flush=True,
        )
        last_res = {"status": "quota_blocked"}
      else:
        try:
          with single_instance_lock() as acquired:
            if not acquired:
              print("[daemon] 다른 프로세스가 잠금 보유 중 — 다음 정각으로 건너뜁니다.", flush=True)
            else:
              with youtube_factory() as youtube:
                last_res = sync_throne_thumbnail(
                  youtube,
                  video_id,
                  apply=apply,
                  quota_limit=quota_limit,
                  state_path=state_file,
                  scheduled_override=scheduled_override,
                  now_epoch=now_fn(),
                )
        except Exception as exc:
          if is_quota_exceeded_http_error(exc):
            last_res = _mark_quota_exhausted(state_file, state, {"status": None})
          else:
            # 민감 응답 본문 출력 금지: 예외 클래스/HTTP 상태 코드만 기록
            print(
              f"[{_kst_ts(now_fn())}] [daemon 경고] 일시적 오류 ({type(exc).__name__}, HTTP {_http_status(exc)}) — "
              f"다음 정각에 재시도합니다.",
              flush=True,
            )

      sys.stdout.flush()
      if stop_flag[0] or (max_ticks is not None and ticks >= max_ticks):
        break

      now_after = now_fn()
      latest_state = load_quota_state(state_file, now_after)
      target_epoch, reason = _compute_daemon_sleep_target(now_after, last_res, latest_state, quota_limit)
      wait_sec = max(0.0, target_epoch - now_after)
      print(f"[{_kst_ts(now_after)}] [daemon] {reason} ({wait_sec:.1f}초 슬립)", flush=True)
      _sleep_until(target_epoch, stop_flag, now_fn=now_fn, sleep_fn=sleep_fn)
  finally:
    try:
      signal.signal(signal.SIGINT, old_sigint)
      signal.signal(signal.SIGTERM, old_sigterm)
    except ValueError:
      pass

  print(f"[daemon] 종료 완료 (총 {ticks}틱 수행)", flush=True)
  return 0


# ---------------------------------------------------------------------------
# CLI
# ---------------------------------------------------------------------------


def _positive_int(raw: str) -> int:
  try:
    value = int(raw)
  except ValueError:
    raise argparse.ArgumentTypeError("양의 정수여야 합니다.") from None
  if value <= 0:
    raise argparse.ArgumentTypeError("1 이상의 정수여야 합니다.")
  return value


def align_near_quarter_boundary(
  *,
  now_fn: Callable[[], float] = time.time,
  sleep_fn: Callable[[float], None] = time.sleep,
) -> float:
  """크론이 정각 직전(:14:40~59)에 일찍 발화한 경우 다음 정각 +3초까지 대기해 직전 슬롯 오판을 차단한다."""
  now = float(now_fn())
  now_dt = datetime.fromtimestamp(now, timezone.utc)
  next_b = first_eligible_boundary_after(now_dt)
  until_next = next_b.timestamp() - now
  if 0.0 < until_next <= BOUNDARY_EARLY_ALIGN_WINDOW_SEC:
    sleep_fn(until_next + BOUNDARY_ALIGN_TARGET_OFFSET_SEC)
    return float(now_fn())
  latest_b = latest_quarter_hour_boundary_utc(now)
  since_latest = now - latest_b.timestamp()
  if 0.0 <= since_latest < 2.5:
    sleep_fn(2.5 - since_latest)
    return float(now_fn())
  return now


def should_skip_ep08_precheck(
  state: Dict[str, Any],
  video_id: str,
  boundary_utc: Any,
  quota_limit: int,
  *,
  now_epoch: Optional[float] = None,
  force: bool = False,
  require_initial_comment: bool = False,
) -> Tuple[bool, str]:
  """Google SDK/API 호출 전(0 units) 중복·쿼터·예약 상태를 사전 점검한다."""
  boundary_dt = _coerce_boundary_dt(boundary_utc)
  now = time.time() if now_epoch is None else float(now_epoch)
  if not quota_allows(state, COST_CHANNELS_LIST + COST_VIDEOS_LIST + COST_COMMENT_THREADS_LIST, quota_limit):
    eff_limit = min(int(quota_limit), HARD_MAX_DAILY_QUOTA)
    return True, f"당일 Ep08 쿼터 한도 도달 ({state['units_used']}/{eff_limit}) — API 0 units 스킵"

  if force:
    return False, "강제(--force) 실행 — 정각 평가를 진행합니다."

  if state.get("last_video_id") != video_id:
    return False, "다른 영상이거나 초기 실행 — 정각 평가를 진행합니다."

  if state.get("last_privacy_status") == "private":
    sched_dt = parse_iso8601_utc(state.get("scheduled_publish_at"))
    if sched_dt is not None and now < sched_dt.timestamp() - 30.0:
      return True, f"예약 비공개 대기 중 ({_format_kst(sched_dt)}) — API 0 units 스킵"
    return False, "예약 공개 시각 도래 구간 — 공개 전환 확인을 진행합니다."

  need_init = require_initial_comment and not bool(state.get("initial_comment_done"))
  if need_init:
    return False, "초기 고정댓글 미확인 상태 — 점검을 진행합니다."

  pub_dt = parse_iso8601_utc(state.get("published_at"))
  if pub_dt is not None and state.get("last_privacy_status") == "public" and boundary_dt <= pub_dt:
    next_b = first_eligible_boundary_after(pub_dt)
    return True, f"공개 후 첫 정각({_format_kst(next_b)}) 전 — API 0 units 스킵"

  last_b_dt = parse_iso8601_utc(state.get("last_boundary_utc"))
  if last_b_dt is not None and last_b_dt == boundary_dt:
    return True, f"현재 정각({_format_kst(boundary_dt)}) 이미 평가 완료 — API 0 units 중복 스킵"

  return False, f"정각({_format_kst(boundary_dt)}) 스냅샷 미평가 — 점검을 진행합니다."


def _write_github_output(key: str, value: str) -> None:
  gh_out = os.environ.get("GITHUB_OUTPUT", "").strip()
  if not gh_out:
    return
  try:
    with open(gh_out, "a", encoding="utf-8") as handle:
      handle.write(f"{key}={value}\n")
  except OSError:
    pass


def build_parser() -> argparse.ArgumentParser:
  parser = argparse.ArgumentParser(
    description="더라이어(@theliarkr) 8화 — 15분 정각 스냅샷 9:16 썸네일 자동 교체 데몬",
  )
  parser.add_argument(
    "--preview-comment",
    nargs=2,
    metavar=("HANDLE", "TEXT"),
    help="오프라인 댓글 썸네일 미리보기 생성 (0 units, 네트워크 없음)",
  )
  parser.add_argument(
    "--build-seeds",
    action="store_true",
    help="초기 업로드용 0호 시드 썸네일 시안 2종 생성 (0 units)",
  )
  parser.add_argument("--no-mask", action="store_true", help="--preview-comment 전용: 핸들 모자이크 생략")
  parser.add_argument("--use-channel-avatar", action="store_true", help="--preview-comment 전용: 공식 마스코트 아바타 사용")
  parser.add_argument("--out", type=Path, metavar="PATH", help="출력 이미지 경로 (--preview-comment / --dry-run / --build-seeds 디렉터리)")

  parser.add_argument("--video-id", metavar="ID_OR_URL", help="대상 영상 ID 또는 URL (없으면 EP08_VIDEO_ID 환경변수)")
  mode = parser.add_mutually_exclusive_group()
  mode.add_argument("--dry-run", action="store_true", help="읽기 전용 정각 판정 (쓰기 0회) [기본값]")
  mode.add_argument("--apply", action="store_true", help="thumbnails.set 실제 교체 (50 units, 제목 수정 0회)")
  parser.add_argument("--daemon", action="store_true", help="매시 00/15/30/45분 +2초 KST 상주 데몬")
  parser.add_argument("--quota-limit", type=_positive_int, default=None, help=f"일일 쿼터 상한 (기본 {DEFAULT_DAILY_QUOTA_LIMIT:,}, 최대 {HARD_MAX_DAILY_QUOTA:,})")
  parser.add_argument("--state-path", type=Path, default=None, help=f"쿼터 상태 JSON 경로 (기본 {DEFAULT_QUOTA_STATE_REL})")
  parser.add_argument("--boundary", type=str, default=None, help="수동 정각 경계 ISO8601 (예: 2026-12-11T14:45:00+09:00)")
  parser.add_argument("--scheduled-at", type=str, default=None, help="예약 공개 시각 ISO8601 (예: 2026-12-11T14:30:00+09:00)")
  parser.add_argument("--max-ticks", type=_positive_int, default=None, help="--daemon 최대 실행 틱 수")
  parser.add_argument("--comment-file", type=Path, default=None, help="공개 직후 1회 자동 게시할 초기 댓글 텍스트 파일 (중복 방지)")
  parser.add_argument("--wait-publish-grace", type=float, default=0.0, help="예약 공개 시각 직후 public 전환 대기 최대 초(클라우드 cron 지연 보완)")
  parser.add_argument("--cdn-dedup", action="store_true", help="sardefault.jpg ETag/Last-Modified 로 중복 50 units 쓰기 방지")
  parser.add_argument("--align-quarter", action="store_true", help="정각 직전(<=20s) 조기 발화 시 정각+3초까지 정렬 대기")
  parser.add_argument("--precheck-only", action="store_true", help="Google SDK/API 호출 없이 중복 정각·쿼터 사전 점검만 수행 (GITHUB_OUTPUT 지원)")
  parser.add_argument("--force", action="store_true", help="동일 정각(last_boundary_utc) 중복 스킵을 무시하고 강제 평가")
  parser.add_argument("--skip-if-no-video-id", action="store_true", help="VIDEO_ID 미설정 시 0으로 안전 종료")
  return parser


def main(argv: Optional[List[str]] = None) -> int:
  parser = build_parser()
  args = parser.parse_args(argv)

  if args.build_seeds:
    _require_pillow()
    out_dir = args.out if args.out is not None else DEFAULT_RUN_DIR
    if not out_dir.is_absolute():
      out_dir = Path.cwd() / out_dir
    s1, s2 = build_seed_thumbnails(out_dir)
    for p in (s1, s2):
      with Image.open(p) as im:
        print(f"[seed] {p} | {im.size[0]}×{im.size[1]} | {p.stat().st_size:,} bytes | 0 API units")
    return 0

  if args.preview_comment is not None:
    _require_pillow()
    raw_handle, raw_text = args.preview_comment
    raw_text_norm = raw_text.replace("\\n", "\n")
    if not args.no_mask:
      safe, reason = evaluate_comment_safety(raw_text_norm, raw_handle)
      if not safe:
        print(f"[실패] 세이프티 필터 차단 ({reason})")
        return 1
      handle_prefix = mask_author_handle(raw_handle)
    else:
      handle_prefix = raw_handle.strip() or "@theliarkr"
    out_path = args.out if args.out is not None else (DEFAULT_RUN_DIR / "ep08_preview_comment.jpg")
    if not out_path.is_absolute():
      out_path = Path.cwd() / out_path
    saved = render_comment_thumbnail(
      handle_prefix,
      raw_text_norm,
      out_path,
      mask_handle=not args.no_mask,
      use_channel_avatar=bool(args.use_channel_avatar),
    )
    with Image.open(saved) as im:
      print(f"[preview] {saved} | {im.size[0]}×{im.size[1]} | {saved.stat().st_size:,} bytes | handle={handle_prefix} | 0 API units")
    return 0

  raw_vid = (args.video_id or os.environ.get("EP08_VIDEO_ID", "")).strip()
  if not raw_vid:
    if args.skip_if_no_video_id:
      print("[skip] EP08_VIDEO_ID 가 비어 있습니다. API 호출 없이 종료합니다.")
      _write_github_output("should_run", "false")
      return 0
    parser.error("--video-id 또는 EP08_VIDEO_ID 가 필요합니다.")
  try:
    video_id = extract_video_id(raw_vid)
  except ValueError as exc:
    print(f"[실패] {exc}")
    return 1

  try:
    quota_limit = resolve_quota_limit(args.quota_limit)
  except ValueError as exc:
    print(f"[실패] {exc}")
    return 1

  boundary_dt: Optional[datetime] = None
  if args.boundary:
    boundary_dt = parse_iso8601_utc(args.boundary)
    if boundary_dt is None:
      print("[실패] --boundary ISO8601 형식이 올바르지 않습니다.")
      return 1

  scheduled_dt: Optional[datetime] = None
  if args.scheduled_at:
    scheduled_dt = parse_iso8601_utc(args.scheduled_at)
    if scheduled_dt is None:
      print("[실패] --scheduled-at ISO8601 형식이 올바르지 않습니다.")
      return 1

  comment_path_raw = args.comment_file
  if comment_path_raw is None:
    env_cpath = os.environ.get("EP08_COMMENT_FILE", "").strip()
    if env_cpath:
      comment_path_raw = Path(env_cpath)
  if comment_path_raw is not None and not comment_path_raw.is_absolute():
    comment_path_raw = STUDIO_ROOT / comment_path_raw
  initial_comment_text = _load_comment_text(comment_path_raw)

  if args.align_quarter and boundary_dt is None and not args.daemon:
    align_near_quarter_boundary()

  if args.precheck_only:
    state_file = resolve_quota_state_path(args.state_path)
    now = time.time()
    pre_state = load_quota_state(state_file, now)
    eff_boundary = boundary_dt.astimezone(timezone.utc) if boundary_dt is not None else latest_quarter_hour_boundary_utc(now)
    skip, reason = should_skip_ep08_precheck(
      pre_state,
      video_id,
      eff_boundary,
      quota_limit,
      now_epoch=now,
      force=bool(args.force),
      require_initial_comment=bool(initial_comment_text),
    )
    print(f"[precheck] {reason}")
    _write_github_output("should_run", "false" if skip else "true")
    return 0

  apply = bool(args.apply)
  daemon = bool(args.daemon)
  print(
    f"[ep08] 모드: {'APPLY (thumbnails.set 단독)' if apply else 'DRY-RUN (쓰기 0회)'}"
    f"{' + DAEMON' if daemon else ''} | video={video_id} | quota_limit={quota_limit:,}"
  )

  try:
    from google.auth.exceptions import GoogleAuthError  # noqa: F401
    from googleapiclient.errors import HttpError  # noqa: F401
  except ImportError:
    print("[실패] google-api-python-client / google-auth 패키지가 필요합니다.")
    return 1

  if daemon:
    try:
      return run_local_daemon(
        youtube_service_context,
        video_id,
        apply=apply,
        quota_limit=quota_limit,
        state_path=args.state_path,
        scheduled_override=scheduled_dt,
        max_ticks=args.max_ticks,
      )
    except Exception as exc:
      print(f"[실패] 데몬 오류 ({type(exc).__name__}).")
      return 1

  with single_instance_lock() as acquired:
    if not acquired:
      print("[lock] 다른 ep08 실행이 진행 중입니다. 이번 실행은 건너뜁니다.")
      return 0
    state_file = resolve_quota_state_path(args.state_path)
    now = time.time()
    pre_state = load_quota_state(state_file, now)
    eff_boundary = boundary_dt.astimezone(timezone.utc) if boundary_dt is not None else latest_quarter_hour_boundary_utc(now)
    skip, reason = should_skip_ep08_precheck(
      pre_state,
      video_id,
      eff_boundary,
      quota_limit,
      now_epoch=now,
      force=(bool(args.force) or (not apply)),
      require_initial_comment=bool(initial_comment_text),
    )
    if skip:
      print(f"[precheck] {reason}")
      return 0
    try:
      with youtube_service_context() as youtube:
        result = sync_throne_thumbnail(
          youtube,
          video_id,
          apply=apply,
          quota_limit=quota_limit,
          state_path=state_file,
          boundary_override=boundary_dt,
          scheduled_override=scheduled_dt,
          preview_out=args.out,
          initial_comment_text=initial_comment_text,
          wait_publish_grace_sec=max(0.0, float(args.wait_publish_grace)),
          cdn_dedup=bool(args.cdn_dedup),
        )
    except HttpError as exc:
      if is_quota_exceeded_http_error(exc):
        _mark_quota_exhausted(state_file, load_quota_state(state_file), {})
        return 0
      print(f"[실패] YouTube API 오류 (HTTP {_http_status(exc)}). 응답 본문은 출력하지 않습니다.")
      return 1
    except GoogleAuthError as exc:
      print(f"[실패] 인증 오류 ({type(exc).__name__}). 토큰 갱신이 필요할 수 있습니다.")
      return 1
    except (RuntimeError, ValueError, OSError) as exc:
      print(f"[실패] {exc}")
      return 1

  ok_statuses = (
    "applied",
    "dry_run",
    "no_change",
    "no_candidate",
    "waiting_publish",
    "waiting_first_boundary",
    "processing_pending",
    "quota_blocked",
    "cdn_already_synced",
  )
  return 0 if result.get("status") in ok_statuses else 1


if __name__ == "__main__":
  sys.exit(main())
