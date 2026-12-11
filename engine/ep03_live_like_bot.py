#!/usr/bin/env python3
"""
더라이어(@theliarkr) Ep 3 — 실시간 좋아요 수 제목 + v3-B Raw 2026 Shorts Heart UI 썸네일 자동 업데이터.

계정 범위: 채널 전용 비공개 OAuth 계정 (engine/yt_auth.py 재사용)

사용법:
  # 오프라인 썸네일 샘플 (0 units, 네트워크 없음)
  .venv/bin/python engine/ep03_live_like_bot.py --preview-jpg 15 --out runs/ep03/sample_thumb_15.jpg

  # 읽기 전용 점검 (videos.list 1 unit, 쓰기 0회) [기본값]
  .venv/bin/python engine/ep03_live_like_bot.py --video-id <ID> --dry-run

  # 실제 반영 (제목 50 units + 썸네일 50 units)
  .venv/bin/python engine/ep03_live_like_bot.py --video-id <ID> --apply [--title-only]

  # 적응형 다단계 루프 (GitHub Actions 5분 cron 1회 = 최대 4분 창 안에서 여러 번 점검)
  .venv/bin/python engine/ep03_live_like_bot.py --video-id <ID> --apply --adaptive

인증 모드:
  - 클라우드(GitHub Actions): YT_TOKEN_JSON(+선택 YT_CLIENT_SECRET_JSON) 환경변수 → 0o700 임시 디렉터리의
    0o600 파일로 기록 → 비대화형 인증 → finally 에서 반드시 삭제
  - 로컬: .secrets/yt_client_secret.json + 로컬 OAuth 토큰 (yt_auth 기본 경로)

적응형 다단계 스케줄러 (--adaptive, 게시 후 경과 시간 기준):
  - Phase 1 (0–24h 또는 Auto-Surge) : 60초 간격, 최대 5틱 (t=0/60/120/180/240s)
  - Phase 2 (24–48h)                : 180초 간격, 최대 2틱 (t=0/180s)
  - Phase 3 (48–96h)                : 300초 간격, 1틱
  - Phase 4 (96h 이상)              : 600초 간격 — 직전 점검 후 540초 미만이면 API 0 units 로 즉시 건너뜀
  - Auto-Surge: 직전 점검 대비 |좋아요 변화| >= 2 이면 30분 동안 Phase 1 로 승격 (현재 실행에도 즉시 반영)

쿼터 가드:
  - videos.list 1 / thumbnails.set 50 / videos.update 50 units (1:1 동기화 시 100 units)
  - 일일 누적 사용량을 상태 파일(runs/ep03/quota_state.json)에 PT 날짜(America/Los_Angeles, 17:00 KST 초기화) 기준으로 기록하고
    units_used + 예정 units 가 한도(YT_DAILY_QUOTA_LIMIT, 기본 9,950, 하드 상한 10,000)를 넘으면 호출하지 않는다.
  - 1:1 원자적 동기화 원칙: 제목과 썸네일은 별도 썸네일 절약/스킵 없이 항상 같은 사이클에 동시 업데이트하며,
    이미지 반영 지연을 줄이기 위해 thumbnails.set (resumable=False) 을 먼저 실행한 직후 videos.update 를 호출한다.
  - last_thumb_likes Self-Healing: 라이브 제목이 이미 '{N}개입니다' 여도 last_thumb_likes != N 이면 즉시 thumbnails.set 보정.
  - 9,200+ units 구간에서는 최후 쿼터 페이서가 PT 자정 초기화까지 남은 쿼터로 1:1 쓰기 간격(최대 240초)을 보호한다.
  - HTTP 403 quotaExceeded 감지 시 오늘 사용량을 10,000 으로 마킹하고 quota_blocked 로 중단한다.

보안:
  - 토큰/시크릿 값, HttpError 응답 본문, 예외 페이로드는 어디에도 출력하지 않는다 (HTTP 상태 코드만 출력).
"""

from __future__ import annotations

import argparse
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
from contextlib import contextmanager
from datetime import datetime, time as dt_time, timedelta, timezone, tzinfo
from functools import lru_cache
from pathlib import Path
from typing import Any, Callable, ContextManager, Dict, Iterator, List, Optional, Tuple

try:
  import fcntl  # POSIX 전용 (macOS / Linux)
except ImportError:  # pragma: no cover - Windows 는 지원 대상 아님
  fcntl = None  # type: ignore[assignment]

try:
  from PIL import Image, ImageChops, ImageDraw, ImageFont
except ImportError:  # --precheck-only 는 Pillow 설치 전 stdlib 만으로 실행 가능해야 한다
  Image = None  # type: ignore[assignment]
  ImageChops = None  # type: ignore[assignment]
  ImageDraw = None  # type: ignore[assignment]
  ImageFont = None  # type: ignore[assignment]

# ---------------------------------------------------------------------------
# 경로 및 상수
# ---------------------------------------------------------------------------

ENGINE_DIR = Path(__file__).resolve().parent
STUDIO_ROOT = ENGINE_DIR.parent
FONT_DIR = STUDIO_ROOT / "video/public/fonts"

EXPECTED_CHANNEL_ID = "UCqcM9K8tC2dUofyH7tdXUtA"
DEFAULT_TITLE_TEMPLATE = "이 영상의 좋아요는 {like_count:,}개입니다. #shorts"
MAX_TITLE_LENGTH = 100
MIN_DISPLAY_LIKES = 1               # 콜드스타트 하한선: likeCount=0 이어도 1개 / ♥ 1 유지

COST_CHANNELS_LIST = 1
COST_VIDEOS_LIST = 1
COST_VIDEOS_UPDATE = 50
COST_THUMBNAILS_SET = 50
HARD_MAX_DAILY_QUOTA = 10000
DEFAULT_DAILY_QUOTA_LIMIT = 9950

# 속도 기반 터보 + 무변화 미세 백오프 + 최후 쿼터 안전망(9,200 units+)
# 0 ~ 9,200 units 구간에서는 개수 비례 감속 없이 실시간 상승 속도(delta) 기반으로만 주기를 결정한다.
# 제목(videos.update)과 썸네일(thumbnails.set)은 별도 썸네일 절약/스킵 없이 항상 1:1 동시 동기화한다.
TURBO_POLL_SEC = 20                 # 급상승(delta >= 2): 20초 초고속 터보
BASE_POLL_SEC = 30                  # 일반 상승(delta == 1) / 초기 대기 기본 주기: 30초
IDLE_GRACE_STREAK = 4               # 무변화(delta == 0) 첫 4회(~2분)는 30초 그대로 유지
IDLE_BACKOFF_STEP_SEC = 10          # 5회차부터 무변화 시 +10초씩 미세 증가
MAX_IDLE_POLL_SEC = 240             # (--adaptive 전용) 무변화 백오프 상한: 240초 (4분)
DAEMON_STEPPED_POLL_SECS: Tuple[int, ...] = (180, 300, 600, 900, 1200, 1800)  # 3분→5분→10분→15분→20분→30분
DAEMON_FIRST_STEP_IDLE_THRESHOLD = 2  # 3분(180s) 구간 연속 2회 무변화 후 5분 확장
DAEMON_STEP_IDLE_THRESHOLD = 1        # 5분(300s)+ 구간 1회 무변화 후 다음 단계 확장
MAX_DAEMON_PHASE_POLL_SEC = DAEMON_STEPPED_POLL_SECS[-1]  # (--daemon 전용) 최대 계단식 주기 상한: 1,800초 (30분)
DEFAULT_DAEMON_FALLBACK_POLL_SEC = DAEMON_STEPPED_POLL_SECS[0]  # (--daemon 전용) 초기/시작 주기: 180초 (3분)
CLOUD_STEPPED_POLL_SECS: Tuple[int, ...] = (300, 600, 900, 1800, 3600, 7200, 10800, 21600)  # 5분→10분→15분→30분→1시간→2시간→3시간→6시간
CLOUD_FIRST_STEP_IDLE_THRESHOLD = 1   # 5분(300s) 구간 포함 Δ == 0 1회마다 +1단계 확장 (최대 6시간=21,600s)
CLOUD_STEP_IDLE_THRESHOLD = 1         # 각 구간 1회 무변화 후 다음 단계 확장 (최대 6시간=21,600s)
MAX_CLOUD_STEPPED_POLL_SEC = CLOUD_STEPPED_POLL_SECS[-1]  # (--stepped 클라우드 전용) 최대 21,600초 (6시간)
CLOUD_CRON_GRACE_SEC = 50.0           # 5분(300s) 크론 지터(260~305s) 누락 방지 (target 300s 시 250s 이상 통과)
DEFAULT_THUMB_CONSERVE_THRESHOLD = HARD_MAX_DAILY_QUOTA  # 레거시 호환용 (1:1 동기화 원칙으로 썸네일 단독 스킵 폐지)
THUMB_CONSERVE_MIN_DELTA = 5
THUMB_CONSERVE_RATIO_DIVISOR = 25
DEFAULT_VIRAL_PACE_THRESHOLD = 9200
DEFAULT_DAEMON_VIRAL_PACE_THRESHOLD = 2500  # 데몬 상시 가동 시 2,500 units 초과부터 24시간 균등 배분 보호
DEFAULT_DAEMON_POLL_SEC = DEFAULT_DAEMON_FALLBACK_POLL_SEC
MAX_PACE_COOLDOWN_SEC = 240
DEFAULT_DAEMON_MAX_PACE_COOLDOWN_SEC = 1200  # 데몬 상시 가동 시 최대 20분(1,200s) 쿨다운으로 조기 고갈 차단
QUOTA_EXCEEDED_REASONS = frozenset({"quotaExceeded", "dailyLimitExceeded"})

# 적응형 다단계 스케줄러
ADAPTIVE_WINDOW_SEC = 240           # 1회 실행(5분 cron) 안에서 점검하는 최대 창 (t=0..240s)
PHASE4_SKIP_WINDOW_SEC = 540.0      # Phase 4: 직전 점검 후 540초 미만이면 API 호출 없이 건너뜀 (≈10분 주기)
SCHEDULED_PREWAKE_SEC = 180.0       # 예약 공개 시각 3분 전부터 Phase 1 감시 자동 점화
SURGE_MIN_DELTA = 2                 # |좋아요 변화| >= 2 이면 Auto-Surge
SURGE_DURATION_SEC = 1800.0         # Auto-Surge 유지 시간 (30분)
# (phase, interval_sec, max_ticks)
ADAPTIVE_PHASES: Dict[int, Tuple[int, int, int]] = {
  1: (1, 60, 5),
  2: (2, 180, 2),
  3: (3, 300, 1),
  4: (4, 600, 1),
}

# 영상이 바뀌면 초기화하는 영상별 추적 필드 (date / units_used 는 유지)
VIDEO_TRACKING_DEFAULTS: Dict[str, Any] = {
  "last_like_count": None,
  "last_thumb_likes": None,       # thumbnails.set 성공 시에만 갱신 (Self-Healing 원장)
  "last_thumb_like_count": None,  # 하위 호환 미러 (last_thumb_likes 와 동일값 유지)
  "last_title": None,
  "last_video_id": None,
  "published_at": None,
  "scheduled_publish_at": None,
  "last_check_epoch": None,
  "last_like_delta": 0,
  "idle_streak": 0,
  "daemon_poll_step": 0,
  "cloud_poll_step": 0,
  "next_poll_sec": BASE_POLL_SEC,
  "surge_until_epoch": 0.0,
  "cooldown_until_epoch": 0.0,
  "last_write_epoch": None,
}

LOCK_PATH = Path(tempfile.gettempdir()) / "theliar_ep03_live_like.lock"
DEFAULT_QUOTA_STATE_REL = "runs/ep03/quota_state.json"
QUOTA_TIMEZONE = "America/Los_Angeles"  # YouTube 쿼터는 태평양 시간 자정에 초기화 (17:00 KST / DST 16:00 KST)
KST_TIMEZONE = timezone(timedelta(hours=9))

# YouTube 영상 ID 형식 (11자, URL-safe base64 문자)
VIDEO_ID_PATTERN = re.compile(r"^[A-Za-z0-9_-]{11}$")
# 제목에 넣으면 안 되는 제어 문자 (개행 포함)
CONTROL_CHARS_PATTERN = re.compile(r"[\x00-\x1f\x7f-\x9f  ]")
# 제목에서 전체 숫자 토큰만 정확히 추출 ('19개입니다' 를 '9개입니다' 로 오인하지 않기 위함)
TITLE_COUNT_PATTERN = re.compile(r"(?:^|[^\d,])(\d[\d,]*)개입니다")

# --- 썸네일 사양 (v4 C안: 글씨 0% 초고대비 1.35x 확대 + 굵은 #FF0000 마커, 하단 제목 보호) ---
CANVAS_SIZE = (1080, 1920)
JPEG_MAX_BYTES = 1_500_000
JPEG_QUALITY_STEPS = (95, 92, 88, 84, 78, 72)  # quality=95 + subsampling=0 (4:4:4 초선명·경량 베이스라인 JPEG)

COLOR_BG = (4, 4, 5)                        # 초고대비 딥 다크 배경 (#040405)
COLOR_BG_GLOW = (23, 23, 29)                # 중앙 앰비언트 글로우 (#17171D)
COLOR_LIKE_BUTTON = (54, 54, 61)            # 고대비 좋아요 원형 버튼 (#36363D)
COLOR_WHITE = (0xFF, 0xFF, 0xFF)
COLOR_MARKER = (255, 0, 0)                  # 시뻘건 손그림 빨간 마커 (#FF0000)

# 배경 글로우 / 노이즈
GLOW_CENTER = (540, 800)
GLOW_RADIUS = (650, 900)  # 1x 픽셀 기준 타원 반경 (가장자리에서 #040405 로 자연스럽게 소멸)
GLOW_LOW_RES = (135, 240)
NOISE_AMPLITUDE = 2        # ±2 단색 그레인
NOISE_PATCH = (270, 480)
GRAIN_SEED = 20260303      # 결정적 그레인 (같은 입력 → 같은 출력)

# 좋아요 버튼 + 하트 (1.35x 확대, 4x 슈퍼샘플)
SUPERSAMPLE = 4
LIKE_BUTTON_SCALE = 1.35
LIKE_BUTTON_CENTER = (540, 695)
LIKE_BUTTON_RADIUS = round(165 * LIKE_BUTTON_SCALE)   # 223
HEART_WIDTH = 142.0 * LIKE_BUTTON_SCALE               # 191.7
HEART_CENTER = (540.0, 695.0 + 5.0 * LIKE_BUTTON_SCALE)  # (540.0, 701.75)
HEART_SAMPLES_PER_CURVE = 48

# 좋아요 수 숫자 (초대형)
COUNT_CENTER = (540, 1058)
COUNT_BASE_SIZE = 248
COUNT_MAX_WIDTH = 500
COUNT_MIN_SIZE = 64
COUNT_SIZE_STEP = 4

# 손그림 빨간 마커 원 + 화살표 (2x 슈퍼샘플, 훨씬 굵고 강렬한 #FF0000)
MARKER_SUPERSAMPLE = 2
MARKER_CENTER = (540.0, 822.0)
MARKER_RADII = (378.0, 415.0)
MARKER_START_DEG = -16.0    # 오른쪽 약간 위에서 시작
MARKER_SWEEP_DEG = 378.0    # 18° 겹쳐 그리는 자연스러운 오버드로
MARKER_TILT_DEG = -3.0
MARKER_STROKE_RANGE = (29.0, 35.0)
ARROW_TAIL = (135.0, 1415.0)
ARROW_TIP = (318.0, 1235.0)
ARROW_STROKE = 29.0
ARROW_BOW = 13.0            # 화살대 곡률 (수직 오프셋 px)
ARROW_WING_LEN = 86.0
ARROW_WING_DEG = 38.0

FONT_BOLD = "Pretendard-Bold.otf"
FONT_BLACK = "Pretendard-Black.otf"
FONT_MEDIUM = "Pretendard-Medium.otf"

Point = Tuple[float, float]

# Material / YouTube 하트 SVG 경로 (24×24 viewBox)
# M 12 21.35 L 10.55 20.03 C 5.4 15.36 2 12.28 2 8.5 ... L 12 21.35 Z
HEART_PATH_START: Point = (12.0, 21.35)
HEART_PATH_SEGMENTS: Tuple[Tuple[Point, ...], ...] = (
  ((10.55, 20.03),),
  ((5.4, 15.36), (2.0, 12.28), (2.0, 8.5)),
  ((2.0, 5.42), (4.42, 3.0), (7.5, 3.0)),
  ((9.24, 3.0), (10.91, 3.81), (12.0, 5.09)),
  ((13.09, 3.81), (14.76, 3.0), (16.5, 3.0)),
  ((19.58, 3.0), (22.0, 5.42), (22.0, 8.5)),
  ((22.0, 12.28), (18.6, 15.36), (13.45, 20.04)),
  ((12.0, 21.35),),
)
HEART_VIEWBOX_BOUNDS = (2.0, 3.0, 22.0, 21.35)  # (x0, y0, x1, y1)

if Image is not None:
  try:
    _BICUBIC = Image.Resampling.BICUBIC  # Pillow >= 9.1
    _LANCZOS = Image.Resampling.LANCZOS
  except AttributeError:  # pragma: no cover
    _BICUBIC = Image.BICUBIC  # type: ignore[attr-defined]
    _LANCZOS = Image.LANCZOS  # type: ignore[attr-defined]
else:
  _BICUBIC = None
  _LANCZOS = None


def _require_pillow() -> None:
  if Image is None or ImageDraw is None or ImageFont is None or ImageChops is None:
    raise RuntimeError("Pillow 패키지가 필요합니다. `pip install -r requirements-yt.txt` 를 실행하세요.")


# ---------------------------------------------------------------------------
# 폰트
# ---------------------------------------------------------------------------


_FONT_FALLBACKS: Dict[str, Tuple[str, ...]] = {
  FONT_BOLD: (FONT_BOLD, FONT_BLACK),
  FONT_MEDIUM: (FONT_MEDIUM, FONT_BOLD, FONT_BLACK),
}


@lru_cache(maxsize=128)
def load_pretendard_font(size: int, preferred: str = FONT_BOLD) -> ImageFont.FreeTypeFont:
  """Pretendard 폰트를 로드한다. 파일이 없으면 지정된 대체 굵기 순서로 시도한다."""
  _require_pillow()
  for name in _FONT_FALLBACKS.get(preferred, (preferred, FONT_BLACK)):
    path = FONT_DIR / name
    if path.is_file():
      return ImageFont.truetype(str(path), size)
  raise FileNotFoundError(f"Pretendard 폰트 파일이 없습니다: {FONT_DIR / preferred}")


def _text_box(draw: ImageDraw.ImageDraw, text: str, font: ImageFont.FreeTypeFont) -> Tuple[int, int, int, int]:
  """(bbox_x0, bbox_y0, width, height) — 잉크 영역 기준 오프셋/크기."""
  x0, y0, x1, y1 = draw.textbbox((0, 0), text, font=font)
  return x0, y0, x1 - x0, y1 - y0


def _draw_text_ink_at(
  draw: ImageDraw.ImageDraw,
  left: float,
  top: float,
  text: str,
  font: ImageFont.FreeTypeFont,
  fill: Tuple[int, int, int],
) -> None:
  """잉크 영역의 좌상단이 정확히 (left, top) 에 오도록 bbox 오프셋을 보정해 그린다."""
  x0, y0, _, _ = _text_box(draw, text, font)
  draw.text((round(left - x0), round(top - y0)), text, font=font, fill=fill)


def count_tier_font_size(like_count: int) -> int:
  """자릿수 티어별 기본 글자 크기 (1–3자리 248 / 4자리 211 / 5–6자리 179 / 7자리+ 144)."""
  digits = len(str(int(like_count)))
  if digits <= 3:
    return COUNT_BASE_SIZE
  if digits == 4:
    return round(COUNT_BASE_SIZE * 0.85)
  if digits <= 6:
    return round(COUNT_BASE_SIZE * 0.72)
  return round(COUNT_BASE_SIZE * 0.58)


def fit_count_font(like_count: int) -> Tuple[ImageFont.FreeTypeFont, int]:
  """티어 크기에서 시작해 잉크 폭이 COUNT_MAX_WIDTH(500px) 이하가 될 때까지 4px 씩 줄인다."""
  _require_pillow()
  text = f"{like_count:,}"
  scratch = ImageDraw.Draw(Image.new("L", (1, 1)))
  size = count_tier_font_size(like_count)
  while True:
    font = load_pretendard_font(size, FONT_BOLD)
    _, _, width, _ = _text_box(scratch, text, font)
    if width <= COUNT_MAX_WIDTH or size <= COUNT_MIN_SIZE:
      return font, size
    size = max(COUNT_MIN_SIZE, size - COUNT_SIZE_STEP)


# ---------------------------------------------------------------------------
# 배경 (앰비언트 글로우 + 스크린 노이즈)
# ---------------------------------------------------------------------------


def _smoothstep(value: float) -> float:
  value = min(1.0, max(0.0, value))
  return value * value * (3.0 - 2.0 * value)


@lru_cache(maxsize=1)
def _ambient_background() -> Image.Image:
  """135×240 저해상도에서 중앙 앰비언트 글로우를 계산한 뒤 BICUBIC 으로 1080×1920 확대 (numpy 불필요)."""
  low_w, low_h = GLOW_LOW_RES
  scale_x = CANVAS_SIZE[0] / low_w
  scale_y = CANVAS_SIZE[1] / low_h
  pixels = []
  for y in range(low_h):
    ny = ((y + 0.5) * scale_y - GLOW_CENTER[1]) / GLOW_RADIUS[1]
    for x in range(low_w):
      nx = ((x + 0.5) * scale_x - GLOW_CENTER[0]) / GLOW_RADIUS[0]
      glow = (1.0 - _smoothstep(math.sqrt(nx * nx + ny * ny))) ** 1.65
      pixels.append(tuple(round(e + (c - e) * glow) for e, c in zip(COLOR_BG, COLOR_BG_GLOW)))
  low = Image.new("RGB", (low_w, low_h))
  low.putdata(pixels)
  return low.resize(CANVAS_SIZE, _BICUBIC)


@lru_cache(maxsize=1)
def _screen_noise_layer() -> Image.Image:
  """0..2A 범위의 결정적 단색 노이즈 (270×480 패치 4×4 타일링).

  ImageChops.add(offset=-A) 로 합성하면 ±A 그레인이 되어 그라디언트 밴딩을 막는다.
  """
  patch_w, patch_h = NOISE_PATCH
  span = NOISE_AMPLITUDE * 2 + 1
  rng = random.Random(GRAIN_SEED)
  raw = rng.getrandbits(8 * patch_w * patch_h).to_bytes(patch_w * patch_h, "little")
  table = bytes(i % span for i in range(256))
  patch = Image.frombytes("L", (patch_w, patch_h), raw.translate(table))
  full = Image.new("L", CANVAS_SIZE)
  for ty in range(0, CANVAS_SIZE[1], patch_h):
    for tx in range(0, CANVAS_SIZE[0], patch_w):
      full.paste(patch, (tx, ty))
  return Image.merge("RGB", (full, full, full))


def _render_background() -> Image.Image:
  return ImageChops.add(_ambient_background(), _screen_noise_layer(), scale=1.0, offset=-NOISE_AMPLITUDE)


# ---------------------------------------------------------------------------
# 벡터 도형 (4x 슈퍼샘플 타일)
# ---------------------------------------------------------------------------


def _cubic_bezier(p0: Point, p1: Point, p2: Point, p3: Point, samples: int) -> List[Point]:
  """p0 를 제외한 samples 개의 3차 베지어 샘플 점."""
  points: List[Point] = []
  for i in range(1, samples + 1):
    t = i / samples
    u = 1.0 - t
    x = u ** 3 * p0[0] + 3 * u * u * t * p1[0] + 3 * u * t * t * p2[0] + t ** 3 * p3[0]
    y = u ** 3 * p0[1] + 3 * u * u * t * p1[1] + 3 * u * t * t * p2[1] + t ** 3 * p3[1]
    points.append((x, y))
  return points


def heart_polygon(
  center: Point = HEART_CENTER,
  width: float = HEART_WIDTH,
  samples_per_curve: int = HEART_SAMPLES_PER_CURVE,
) -> List[Point]:
  """Material 하트 SVG 경로를 조밀하게 샘플링해 1x 캔버스 좌표 다각형으로 반환한다 (균일 배율)."""
  vx0, vy0, vx1, vy1 = HEART_VIEWBOX_BOUNDS
  scale = width / (vx1 - vx0)
  offset_x = center[0] - (vx0 + vx1) / 2 * scale
  offset_y = center[1] - (vy0 + vy1) / 2 * scale

  raw: List[Point] = [HEART_PATH_START]
  current = HEART_PATH_START
  for segment in HEART_PATH_SEGMENTS:
    if len(segment) == 1:
      raw.append(segment[0])
    else:
      raw.extend(_cubic_bezier(current, segment[0], segment[1], segment[2], samples_per_curve))
    current = segment[-1]
  if raw[-1] == raw[0]:
    raw.pop()  # Z 로 닫히는 중복 시작점 제거
  return [(offset_x + x * scale, offset_y + y * scale) for x, y in raw]


def _paste_supersampled(
  canvas: Image.Image,
  origin: Tuple[int, int],
  size: Tuple[int, int],
  painter: Callable[[ImageDraw.ImageDraw, Callable[[float, float], Point]], None],
) -> None:
  """로컬 4x RGBA 타일에 그린 뒤 LANCZOS 로 축소해 캔버스에 알파 합성한다.

  painter(draw, to_tile) — to_tile(x, y) 는 1x 캔버스 좌표를 4x 타일 좌표로 변환한다.
  """
  ss = SUPERSAMPLE
  tile = Image.new("RGBA", (size[0] * ss, size[1] * ss), (0, 0, 0, 0))

  def to_tile(x: float, y: float) -> Point:
    return ((x - origin[0]) * ss, (y - origin[1]) * ss)

  painter(ImageDraw.Draw(tile), to_tile)
  small = tile.resize(size, _LANCZOS)  # Pillow 는 RGBA 리샘플 시 premultiplied 로 처리 (가장자리 헤일로 없음)
  canvas.paste(small.convert("RGB"), origin, small)


def _box(to_tile: Callable[[float, float], Point], x0: float, y0: float, x1: float, y1: float) -> Tuple[float, ...]:
  """1x 좌표 사각형 [x0, x1) × [y0, y1) → 타일 좌표 (Pillow 의 끝 좌표 포함 규칙 보정)."""
  a = to_tile(x0, y0)
  b = to_tile(x1, y1)
  return (a[0], a[1], b[0] - 1, b[1] - 1)


def _draw_like_button(canvas: Image.Image) -> None:
  """고대비 좋아요 원형 버튼(#36363D) + 순백 Material 하트 (1.35x 확대)."""
  cx, cy = LIKE_BUTTON_CENTER
  r = LIKE_BUTTON_RADIUS
  pad = 8
  heart = heart_polygon()

  def painter(draw: ImageDraw.ImageDraw, to_tile: Callable[[float, float], Point]) -> None:
    draw.ellipse(_box(to_tile, cx - r, cy - r, cx + r, cy + r), fill=COLOR_LIKE_BUTTON + (255,))
    draw.polygon([to_tile(x, y) for x, y in heart], fill=COLOR_WHITE + (255,))

  _paste_supersampled(canvas, (cx - r - pad, cy - r - pad), (2 * (r + pad), 2 * (r + pad)), painter)


# ---------------------------------------------------------------------------
# 손그림 빨간 마커 원 + 화살표 (2x 슈퍼샘플)
# ---------------------------------------------------------------------------


StrokePoint = Tuple[float, float, float]  # (x, y, 1x 기준 획 굵기)


def marker_circle_path() -> List[StrokePoint]:
  """저주파 흔들림 + 378° 오버드로 + 29–35px 굵기 변조가 들어간 결정적 손그림 원 경로."""
  cx, cy = MARKER_CENTER
  rx, ry = MARKER_RADII
  tilt = math.radians(MARKER_TILT_DEG)
  cos_t, sin_t = math.cos(tilt), math.sin(tilt)
  w_min, w_max = MARKER_STROKE_RANGE
  w_mid, w_amp = (w_min + w_max) / 2, (w_max - w_min) / 2

  approx_len = math.pi * (rx + ry) * (MARKER_SWEEP_DEG / 360.0)
  steps = max(840, int(approx_len / 0.7))
  points: List[StrokePoint] = []
  for i in range(steps + 1):
    t = i / steps
    theta = math.radians(MARKER_START_DEG + MARKER_SWEEP_DEG * t)
    theta += 0.017 * math.sin(3 * theta + 1.3)  # 접선 방향 흔들림
    wobble = (
      1.0
      + 0.022 * math.sin(2 * theta + 0.6)
      + 0.011 * math.sin(3 * theta + 2.1)
      + 0.006 * math.sin(5 * theta + 0.9)
    )
    drift = -7.0 + 16.0 * t  # 끝 획이 시작 획 바깥으로 살짝 비켜 겹치는 자연스러운 오버드로
    ex = (rx * wobble + drift) * math.cos(theta)
    ey = (ry * wobble + drift) * math.sin(theta)
    x = cx + ex * cos_t - ey * sin_t
    y = cy + ex * sin_t + ey * cos_t
    width = w_mid + w_amp * math.sin(2 * math.pi * 2.3 * t + 0.4)
    points.append((x, y, width))
  return points


def _sample_line(p0: Point, p1: Point, width: float, spacing: float = 0.7) -> List[StrokePoint]:
  length = math.hypot(p1[0] - p0[0], p1[1] - p0[1])
  steps = max(2, int(length / spacing))
  return [
    (p0[0] + (p1[0] - p0[0]) * i / steps, p0[1] + (p1[1] - p0[1]) * i / steps, width) for i in range(steps + 1)
  ]


def marker_arrow_path() -> List[StrokePoint]:
  """살짝 휜 화살대(2차 베지어) + 열린 V 자 화살촉 경로."""
  (x0, y0), (x1, y1) = ARROW_TAIL, ARROW_TIP
  length = math.hypot(x1 - x0, y1 - y0)
  nx, ny = -(y1 - y0) / length, (x1 - x0) / length
  ctrl = ((x0 + x1) / 2 + nx * ARROW_BOW, (y0 + y1) / 2 + ny * ARROW_BOW)
  steps = max(2, int(length / 0.7))
  points: List[StrokePoint] = []
  for i in range(steps + 1):
    t = i / steps
    u = 1.0 - t
    px = u * u * x0 + 2 * u * t * ctrl[0] + t * t * x1
    py = u * u * y0 + 2 * u * t * ctrl[1] + t * t * y1
    points.append((px, py, ARROW_STROKE))

  tan_x, tan_y = x1 - ctrl[0], y1 - ctrl[1]
  tlen = math.hypot(tan_x, tan_y)
  ux, uy = tan_x / tlen, tan_y / tlen
  back_angle = math.atan2(-uy, -ux)
  for sign in (-1.0, 1.0):
    ang = back_angle + sign * math.radians(ARROW_WING_DEG)
    wing = (x1 + ARROW_WING_LEN * math.cos(ang), y1 + ARROW_WING_LEN * math.sin(ang))
    points.extend(_sample_line(ARROW_TIP, wing, ARROW_STROKE))
  return points


@lru_cache(maxsize=1)
def _marker_overlay_image() -> Image.Image:
  """2160×3840 RGBA 오버레이에 원형 브러시를 스탬프한 뒤 LANCZOS 로 축소해 캐시한다."""
  ss = MARKER_SUPERSAMPLE
  overlay = Image.new("RGBA", (CANVAS_SIZE[0] * ss, CANVAS_SIZE[1] * ss), COLOR_MARKER + (0,))
  draw = ImageDraw.Draw(overlay)
  ink = COLOR_MARKER + (255,)
  for x, y, width in marker_circle_path() + marker_arrow_path():
    radius = width / 2 * ss
    sx, sy = x * ss, y * ss
    draw.ellipse((sx - radius, sy - radius, sx + radius, sy + radius), fill=ink)
  return overlay.resize(CANVAS_SIZE, _LANCZOS)


def _draw_marker_overlay(canvas: Image.Image) -> None:
  """캐시된 #FF0000 마커 오버레이를 캔버스에 알파 합성한다."""
  small = _marker_overlay_image()
  canvas.paste(small.convert("RGB"), (0, 0), small)


@lru_cache(maxsize=1)
def _base_canvas_without_count() -> Image.Image:
  """배경 + 1.35x 좋아요 버튼/하트를 캐시한다 (숫자만 매번 덧그려 고속 렌더링)."""
  base = _render_background()
  _draw_like_button(base)
  return base


# ---------------------------------------------------------------------------
# 썸네일 렌더링
# ---------------------------------------------------------------------------


def _encode_jpeg(image: Image.Image) -> bytes:
  """quality=95, subsampling=0 (4:4:4) 고선명 베이스라인 JPEG 로 인코딩해 1.5MB 미만 첫 결과를 반환한다."""
  for quality in JPEG_QUALITY_STEPS:
    buffer = io.BytesIO()
    image.save(buffer, format="JPEG", quality=quality, subsampling=0, optimize=True)
    data = buffer.getvalue()
    if len(data) < JPEG_MAX_BYTES:
      return data
  raise RuntimeError("썸네일 JPEG 가 최저 품질에서도 1.5MB 이상입니다.")


def build_like_thumbnail_image(like_count: int) -> Image.Image:
  """v4 C안 초고대비 1.35x 확대 Shorts Heart UI 1080×1920 RGB 이미지를 만든다.

  글씨 0%, 흐린 하단 댓글 아이콘 0%(y=1480~1920 유튜브 제목 오버레이 보호), 1.35x 하트 + 초대형 숫자 + #FF0000 굵은 마커.
  """
  _require_pillow()
  if isinstance(like_count, bool) or not isinstance(like_count, int) or like_count < 0:
    raise ValueError("like_count 는 0 이상의 정수여야 합니다.")

  # 1) 캐시된 배경 + 좋아요 원형 버튼 + 하트 (1.35x 확대, 4x 슈퍼샘플) 복사
  canvas = _base_canvas_without_count().copy()

  # 2) 실시간 좋아요 수 (초대형 숫자 + 쉼표만, 자릿수 티어 + 500px 안전 클램프)
  draw = ImageDraw.Draw(canvas)
  count_text = f"{like_count:,}"
  count_font, _ = fit_count_font(like_count)
  _, _, count_w, count_h = _text_box(draw, count_text, count_font)
  _draw_text_ink_at(
    draw, COUNT_CENTER[0] - count_w / 2, COUNT_CENTER[1] - count_h / 2, count_text, count_font, COLOR_WHITE
  )

  # 3) 손그림 빨간 마커 원 + 화살표 (2x 슈퍼샘플 캐시 합성, 하단 y=1480~1920 비움)
  _draw_marker_overlay(canvas)
  return canvas


def render_like_thumbnail(like_count: int, out_path: Path) -> Path:
  """좋아요 수를 담은 1080×1920 v3-B Shorts Heart UI JPG 썸네일을 원자적으로 저장한다."""
  canvas = build_like_thumbnail_image(like_count)
  out_path = Path(out_path)

  # JPEG 인코딩 (1.5MB 미만 보장) → 원자적 저장
  data = _encode_jpeg(canvas)
  out_path.parent.mkdir(parents=True, exist_ok=True)
  tmp_path = out_path.parent / f".{out_path.name}.{secrets.token_hex(6)}.tmp"
  try:
    tmp_path.write_bytes(data)
    os.replace(str(tmp_path), str(out_path))
  finally:
    if tmp_path.exists():
      tmp_path.unlink()
  return out_path


# ---------------------------------------------------------------------------
# 제목
# ---------------------------------------------------------------------------


def get_title_template() -> str:
  raw = os.environ.get("EP03_TITLE_TEMPLATE", "")
  return raw if raw.strip() else DEFAULT_TITLE_TEMPLATE


def format_target_title(like_count: int, template: str = DEFAULT_TITLE_TEMPLATE) -> str:
  """템플릿에 좋아요 수를 넣고 제어 문자/꺾쇠를 제거한 뒤 100자 이하를 강제한다."""
  if isinstance(like_count, bool) or not isinstance(like_count, int) or like_count < 0:
    raise ValueError("like_count 는 0 이상의 정수여야 합니다.")
  if "{like_count" not in template:
    raise ValueError("제목 템플릿에 {like_count} 자리표시자가 없습니다.")
  try:
    title = template.format(like_count=like_count)
  except (KeyError, IndexError, ValueError):
    raise ValueError("제목 템플릿 형식이 올바르지 않습니다. {like_count} 또는 {like_count:,} 만 사용하세요.") from None
  title = CONTROL_CHARS_PATTERN.sub(" ", title)
  title = title.replace("<", "").replace(">", "")  # YouTube 제목 금지 문자
  title = re.sub(r"\s+", " ", title).strip()
  if not title:
    raise ValueError("생성된 제목이 비어 있습니다.")
  if len(title) > MAX_TITLE_LENGTH:
    raise ValueError(f"생성된 제목이 {MAX_TITLE_LENGTH}자를 넘습니다 ({len(title)}자). 템플릿을 줄이세요.")
  return title


# ---------------------------------------------------------------------------
# 쿼터 상태 파일
# ---------------------------------------------------------------------------


def _quota_tz() -> tzinfo:
  """태평양 시간대. zoneinfo/tzdata 를 못 쓰면 UTC-8 고정 오프셋."""
  try:
    from zoneinfo import ZoneInfo

    return ZoneInfo(QUOTA_TIMEZONE)
  except Exception:  # zoneinfo/tzdata 없음
    return timezone(timedelta(hours=-8))


def quota_today(now_epoch: Optional[float] = None) -> str:
  """YouTube 쿼터 기준일 (태평양 시간, YYYY-MM-DD)."""
  now = time.time() if now_epoch is None else float(now_epoch)
  return datetime.fromtimestamp(now, _quota_tz()).date().isoformat()


def seconds_until_pt_midnight(now_epoch: Optional[float] = None) -> float:
  """다음 태평양 시간 자정(= YouTube 쿼터 초기화, 17:00 KST / 서머타임 중 16:00 KST)까지 남은 초."""
  now = time.time() if now_epoch is None else float(now_epoch)
  tz = _quota_tz()
  local = datetime.fromtimestamp(now, tz)
  # 날짜별 오프셋(서머타임)을 반영하도록 다음 날 00:00 을 해당 tz 로 생성한 뒤 timestamp 차이를 구한다
  next_midnight = datetime.combine(local.date() + timedelta(days=1), dt_time(0, 0), tzinfo=tz)
  return max(0.0, next_midnight.timestamp() - now)


# ---------------------------------------------------------------------------
# 시간 파싱 + 적응형 다단계 스케줄러
# ---------------------------------------------------------------------------


def parse_iso8601_utc(raw: Any) -> Optional[datetime]:
  """ISO8601 문자열을 UTC datetime 으로 변환한다.

  Python 3.9 의 datetime.fromisoformat 은 'Z' 접미사를 받지 않으므로 '+00:00' 으로 바꿔 처리한다.
  타임존이 없는 값은 UTC 로 간주한다. 파싱할 수 없으면 None.
  """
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


def compute_age_hours(published_at: Optional[str], now_epoch: Optional[float] = None) -> Optional[float]:
  """게시 후 경과 시간(시간 단위, 0 이상). published_at 을 알 수 없으면 None."""
  dt = parse_iso8601_utc(published_at)
  if dt is None:
    return None
  now_ts = time.time() if now_epoch is None else float(now_epoch)
  return max(0.0, (now_ts - dt.timestamp()) / 3600.0)


def determine_adaptive_phase(
  age_hours: Optional[float],
  now_epoch: float,
  surge_until_epoch: float = 0.0,
) -> Tuple[int, int, int]:
  """(phase, interval_sec, max_ticks) 를 반환한다.

  Phase 1: Auto-Surge 중이거나 경과 시간 미상 또는 0–24h → (1, 60, 5)
  Phase 2: 24–48h → (2, 180, 2)
  Phase 3: 48–96h → (3, 300, 1)
  Phase 4: 96h 이상 → (4, 600, 1)
  """
  try:
    surge = float(surge_until_epoch or 0.0)
  except (TypeError, ValueError):
    surge = 0.0
  if float(now_epoch) < surge or age_hours is None or 0.0 <= age_hours < 24.0:
    return ADAPTIVE_PHASES[1]
  if age_hours < 0.0:  # 시계 오차로 음수가 들어와도 가장 촘촘한 단계로 처리
    return ADAPTIVE_PHASES[1]
  if age_hours < 48.0:
    return ADAPTIVE_PHASES[2]
  if age_hours < 96.0:
    return ADAPTIVE_PHASES[3]
  return ADAPTIVE_PHASES[4]


def _optional_float(value: Any) -> Optional[float]:
  if value is None or isinstance(value, bool):
    return None
  try:
    result = float(value)
  except (TypeError, ValueError):
    return None
  return result if math.isfinite(result) else None


def should_skip_adaptive_run(state: Dict[str, Any], video_id: str, now_epoch: float) -> Tuple[bool, str]:
  """사전 점검: API 호출(0 units) 없이 이번 적응형 실행을 건너뛸지 판단한다.

  1) 예약 공개 대기 중(scheduled_publish_at - 180초 이전)이고 초기 썸네일 반영이 이미 완료되었으면 (True, 사유).
  2) Phase 4(게시 후 96h+)이며 직전 점검 후 540초 미만이면 (True, 사유).
  """
  last_video_id = state.get("last_video_id")
  if last_video_id is not None and last_video_id != video_id:
    return False, "다른 영상의 상태 기록 — 새 영상으로 판단해 점검을 진행합니다."
  scheduled_dt = parse_iso8601_utc(state.get("scheduled_publish_at"))
  if scheduled_dt is not None and float(now_epoch) < scheduled_dt.timestamp() - SCHEDULED_PREWAKE_SEC:
    if _get_last_thumb_likes(state) is not None:
      mins_left = max(0.0, (scheduled_dt.timestamp() - float(now_epoch)) / 60.0)
      return True, (f"예약 공개 대기 중 ({state.get('scheduled_publish_at')}, 약 {mins_left:.0f}분 남음) — "
                    "초기 썸네일 동기화 완료 상태이므로 공개 3분 전까지 API 0 units 로 대기합니다.")
    return False, "예약 공개 대기 중이지만 초기 썸네일 미반영 상태여서 1회 점검을 진행합니다."
  published_at = state.get("published_at")
  age_hours = compute_age_hours(published_at, now_epoch)
  if age_hours is None:
    return False, "게시 시각(published_at) 미확인 — 점검을 진행합니다."
  surge = _optional_float(state.get("surge_until_epoch")) or 0.0
  phase, interval, _ = determine_adaptive_phase(age_hours, now_epoch, surge)
  if phase != 4:
    return False, f"Phase {phase} (게시 후 {age_hours:.1f}h, {interval}초 간격) — 점검을 진행합니다."
  last_check = _optional_float(state.get("last_check_epoch"))
  if last_check is None:
    return False, "Phase 4 이지만 직전 점검 기록이 없어 점검을 진행합니다."
  elapsed = float(now_epoch) - last_check
  if 0.0 <= elapsed < PHASE4_SKIP_WINDOW_SEC:
    return True, (f"Phase 4 (게시 후 {age_hours:.1f}h) — 직전 점검 후 {elapsed:.0f}초 < "
                  f"{PHASE4_SKIP_WINDOW_SEC:.0f}초이므로 API 0 units 로 건너뜁니다.")
  return False, f"Phase 4 — 직전 점검 후 {elapsed:.0f}초 경과, 점검을 진행합니다."


def effective_display_like_count(like_count: int) -> int:
  """콜드스타트 하한선: likeCount==0 이거나 예약 대기 중에도 최소 1('1개 / ♥ 1')을 유지한다."""
  return max(MIN_DISPLAY_LIKES, int(like_count))


def compute_velocity_poll_sec(
  like_delta: int,
  idle_streak: int = 0,
  *,
  has_prev: bool = True,
) -> Tuple[int, int]:
  """실시간 상승 속도(Velocity-Boost) + 무변화 미세 백오프(Idle Micro-Backoff) 주기를 계산한다.

  반환: (new_idle_streak, next_poll_sec)
  - 첫 점검(has_prev=False)        : (0, 30s)
  - 급상승(|delta| >= 2)            : (0, 20s) — 물 들어올 때 초고속 터보 가속
  - 일반 상승(|delta| == 1)         : (0, 30s) — 30초 초고속 유지
  - 무변화(delta == 0)              : 첫 4회(~2분)는 30s 유지 후 5회차부터 +10s씩 증가
                                      → 30s×4 → 40s, 50s, 60s ... 상한 240s
  """
  if not has_prev:
    return 0, BASE_POLL_SEC
  abs_delta = abs(int(like_delta))
  if abs_delta >= 2:
    return 0, TURBO_POLL_SEC
  if abs_delta == 1:
    return 0, BASE_POLL_SEC
  new_streak = max(0, int(idle_streak)) + 1
  if new_streak <= IDLE_GRACE_STREAK:
    return new_streak, BASE_POLL_SEC
  next_sec = min(MAX_IDLE_POLL_SEC, BASE_POLL_SEC + IDLE_BACKOFF_STEP_SEC * (new_streak - IDLE_GRACE_STREAK))
  return new_streak, next_sec


def compute_daemon_stepped_poll(
  like_delta: int,
  step_idx: int = 0,
  idle_streak: int = 0,
  *,
  has_prev: bool = True,
) -> Tuple[int, int, int]:
  """--daemon 전용 계단식 적응형 주기(Stepped Backoff & Step-Down)를 계산한다.

  단계: 3분(180s) → 5분(300s) → 10분(600s) → 15분(900s) → 20분(1200s) → 30분(1800s)
  반환: (new_step_idx, new_idle_streak, next_poll_sec)
  - 첫 점검(has_prev=False) : (0, 0, 180) — 3분으로 시작
  - 급변(|delta| >= 2)     : max(0, step_idx - 1), streak=0 — 한 단계 아래(더 짧은 간격)로 복귀
  - 소폭(|delta| == 1)     : step_idx 유지, streak=0 — 현재 단계 유지하며 카운터 리셋
  - 무변화(delta == 0)     : 3분 구간은 연속 2회, 5분+ 구간은 1회 무변화 시 다음 단계로 확장 (streak=0 리셋)
  """
  max_idx = len(DAEMON_STEPPED_POLL_SECS) - 1
  cur_step = max(0, min(max_idx, int(step_idx)))
  cur_streak = max(0, int(idle_streak))
  if not has_prev:
    return 0, 0, DAEMON_STEPPED_POLL_SECS[0]
  abs_delta = abs(int(like_delta))
  if abs_delta >= SURGE_MIN_DELTA:
    new_step = max(0, cur_step - 1)
    return new_step, 0, DAEMON_STEPPED_POLL_SECS[new_step]
  if abs_delta == 1:
    return cur_step, 0, DAEMON_STEPPED_POLL_SECS[cur_step]
  new_streak = cur_streak + 1
  threshold = DAEMON_FIRST_STEP_IDLE_THRESHOLD if cur_step == 0 else DAEMON_STEP_IDLE_THRESHOLD
  if new_streak >= threshold and cur_step < max_idx:
    new_step = cur_step + 1
    return new_step, 0, DAEMON_STEPPED_POLL_SECS[new_step]
  return cur_step, new_streak, DAEMON_STEPPED_POLL_SECS[cur_step]


def compute_cloud_stepped_poll(
  like_delta: int,
  step_idx: int = 0,
  idle_streak: int = 0,
  *,
  has_prev: bool = True,
  thumb_synced: bool = True,
) -> Tuple[int, int, int]:
  """클라우드 cron(--stepped) 전용 최대 6시간 계단식 적응형 주기를 계산한다.

  단계: 5분(300s) → 10분(600s) → 15분(900s) → 30분(1800s) → 1시간(3600s) → 2시간(7200s) → 3시간(10800s) → 6시간(21600s)
  반환: (new_step_idx, new_idle_streak, next_poll_sec)
  - 첫 점검(has_prev=False) : (cur_step, 0, CLOUD_STEPPED_POLL_SECS[cur_step])
  - 급변(|delta| >= 2)     : max(0, cur_step - 1), streak=0 — 바로 직전 1단계로만 단축 (예: 6h → 3h, 10m → 5m)
  - 소폭(|delta| == 1)     : cur_step 유지, streak=0 — 현재 주기 단계 그대로 유지 (예: 6h → 6h)
  - 무변화(delta == 0)     : +1단계 확장 (최대 6시간=21,600s)
  """
  del thumb_synced
  max_idx = len(CLOUD_STEPPED_POLL_SECS) - 1
  cur_step = max(0, min(max_idx, int(step_idx)))
  cur_streak = max(0, int(idle_streak))
  if not has_prev:
    return cur_step, 0, CLOUD_STEPPED_POLL_SECS[cur_step]
  abs_delta = abs(int(like_delta))
  if abs_delta >= SURGE_MIN_DELTA:
    new_step = max(0, cur_step - 1)
    return new_step, 0, CLOUD_STEPPED_POLL_SECS[new_step]
  if abs_delta == 1:
    return cur_step, 0, CLOUD_STEPPED_POLL_SECS[cur_step]
  new_streak = cur_streak + 1
  threshold = CLOUD_FIRST_STEP_IDLE_THRESHOLD if cur_step == 0 else CLOUD_STEP_IDLE_THRESHOLD
  if new_streak >= threshold and cur_step < max_idx:
    new_step = cur_step + 1
    return new_step, 0, CLOUD_STEPPED_POLL_SECS[new_step]
  return cur_step, new_streak, CLOUD_STEPPED_POLL_SECS[cur_step]


def should_skip_stepped_run(
  state: Dict[str, Any],
  video_id: str,
  now_epoch: float,
  *,
  quota_limit: int = DEFAULT_DAILY_QUOTA_LIMIT,
  grace_sec: float = CLOUD_CRON_GRACE_SEC,
) -> Tuple[bool, str]:
  """클라우드 cron 단발성 실행 전 API 호출(0 units) 없이 건너뛸지 판단한다."""
  last_video_id = state.get("last_video_id")
  if last_video_id is not None and last_video_id != video_id:
    return False, "다른 영상의 상태 기록 — 새 영상으로 판단해 점검을 진행합니다."
  scheduled_dt = parse_iso8601_utc(state.get("scheduled_publish_at"))
  if scheduled_dt is not None and float(now_epoch) < scheduled_dt.timestamp() - SCHEDULED_PREWAKE_SEC:
    if _get_last_thumb_likes(state) is not None:
      mins_left = max(0.0, (scheduled_dt.timestamp() - float(now_epoch)) / 60.0)
      return True, (
        f"예약 공개 대기 중 ({state.get('scheduled_publish_at')}, 약 {mins_left:.0f}분 남음) — "
        "초기 썸네일 동기화 완료 상태이므로 API 0 units 로 건너뜁니다."
      )
    return False, "예약 공개 대기 중이지만 초기 썸네일 미반영 상태여서 1회 점검을 진행합니다."

  if not quota_allows(state, COST_CHANNELS_LIST + COST_VIDEOS_LIST, quota_limit):
    eff_limit = min(int(quota_limit), HARD_MAX_DAILY_QUOTA)
    return True, (
      f"당일 Ep03 쿼터 한도 도달 ({state['units_used']}/{eff_limit} units) — "
      "PT 자정 초기화까지 API 0 units 로 건너뜁니다."
    )

  cooldown_until = _optional_float(state.get("cooldown_until_epoch")) or 0.0
  if cooldown_until > float(now_epoch):
    rem = cooldown_until - float(now_epoch)
    if rem > min(float(grace_sec), 30.0):
      return True, (
        f"쿼터 보호 쓰기 쿨다운 대기 중 (남은 {rem:.0f}초) — API 0 units 로 건너뜁니다."
      )

  last_like = state.get("last_like_count")
  last_thumb = _get_last_thumb_likes(state)
  if last_like is not None:
    try:
      expected_display = effective_display_like_count(int(last_like))
      if last_thumb != expected_display:
        return False, (
          f"썸네일 미동기화 상태(like={expected_display}, last_thumb_likes={last_thumb}) — 즉시 재점검합니다."
        )
    except (TypeError, ValueError):
      pass

  last_check = _optional_float(state.get("last_check_epoch"))
  if last_check is None:
    return False, "직전 점검 기록(last_check_epoch)이 없어 점검을 진행합니다."

  try:
    target_poll = int(state.get("next_poll_sec") or CLOUD_STEPPED_POLL_SECS[0])
  except (TypeError, ValueError):
    target_poll = CLOUD_STEPPED_POLL_SECS[0]
  target_poll = max(CLOUD_STEPPED_POLL_SECS[0], min(MAX_CLOUD_STEPPED_POLL_SEC, target_poll))
  eff_grace = min(max(0.0, float(grace_sec)), target_poll * 0.20)
  required_wait = max(0.0, float(target_poll) - eff_grace)
  elapsed = float(now_epoch) - last_check
  if 0.0 <= elapsed < required_wait:
    remaining = target_poll - elapsed
    return True, (
      f"클라우드 적응형 대기 중 (경과 {elapsed:.0f}초 < 목표 {target_poll:,}초 [유예 {eff_grace:.0f}초], "
      f"약 {remaining / 60.0:.1f}분 남음) — API 0 units 로 건너뜁니다."
    )
  return False, f"점검 시각 도래 (경과 {elapsed:.0f}초 / 목표 {target_poll:,}초) — 점검을 진행합니다."


def compute_viral_write_pacing(
  units_used: int,
  quota_limit: int,
  now_epoch: float,
  last_write_epoch: Optional[float],
  viral_threshold: int = DEFAULT_VIRAL_PACE_THRESHOLD,
  *,
  display_count: Optional[int] = None,
  like_delta: int = 0,
  adaptive_cooldown: bool = False,
  max_cooldown_sec: Optional[int] = None,
  poll_floor_sec: int = MAX_IDLE_POLL_SEC,
) -> Dict[str, Any]:
  """최후 쿼터 안전망 (당일 누적 사용량 >= viral_threshold 이상일 때 작동).

  threshold 미만 구간에서는 누적 좋아요 개수나 상승 속도와 무관하게 쓰기 지연을 걸지 않아
  Velocity-Boost(20s / 30s) 가 100% 자유롭게 즉시 반영된다.
  threshold 이상 도달 시 PT 자정 초기화까지 남은 쿼터로 1:1 원자적 쓰기 간격을 보호한다.
  """
  del display_count, like_delta, adaptive_cooldown  # 개수 비례 감속 폐지 (속도 기반 풀가동)
  limit = min(int(quota_limit), HARD_MAX_DAILY_QUOTA)
  used = int(units_used)
  seconds_left = seconds_until_pt_midnight(now_epoch)
  eff_poll_floor = max(60, int(poll_floor_sec))
  reserved_reads = max(0, int(math.ceil(seconds_left / float(eff_poll_floor))))
  headroom = limit - used - reserved_reads
  quota_tier_active = used >= int(viral_threshold)
  cooldown_cap = MAX_PACE_COOLDOWN_SEC if max_cooldown_sec is None else max(0, int(max_cooldown_sec))
  result: Dict[str, Any] = {
    "active": quota_tier_active,
    "quota_tier_active": quota_tier_active,
    "seconds_until_reset": seconds_left,
    "reserved_reads": reserved_reads,
    "headroom_units": headroom,
    "remaining_writes": None,
    "min_write_interval_sec": 0,
    "elapsed_since_write": None,
    "should_wait": False,
    "wait_sec": 0.0,
  }
  if not quota_tier_active:
    return result

  atomic_write_cost = COST_THUMBNAILS_SET + COST_VIDEOS_UPDATE
  remaining_writes = max(1, headroom // atomic_write_cost)
  raw_interval = seconds_left / remaining_writes
  min_interval = 0 if raw_interval <= 20.0 else min(cooldown_cap, int(math.ceil(raw_interval)))
  result["remaining_writes"] = remaining_writes
  result["min_write_interval_sec"] = min_interval

  last_write = _optional_float(last_write_epoch)
  if last_write is not None and min_interval > 0:
    elapsed = float(now_epoch) - last_write
    result["elapsed_since_write"] = elapsed
    if 0.0 <= elapsed < min_interval:
      result["should_wait"] = True
      result["wait_sec"] = min_interval - elapsed
  return result


def _kst_ts(now_epoch: Optional[float] = None) -> str:
  ts = time.time() if now_epoch is None else float(now_epoch)
  return datetime.fromtimestamp(ts, KST_TIMEZONE).strftime("%H:%M:%S KST")


def _get_last_thumb_likes(state: Dict[str, Any]) -> Optional[int]:
  """last_thumb_likes(우선) 또는 레거시 last_thumb_like_count 에서 마지막 성공 썸네일 좋아요 수를 읽는다."""
  for key in ("last_thumb_likes", "last_thumb_like_count"):
    raw = state.get(key)
    if raw is not None and not isinstance(raw, bool):
      try:
        return int(raw)
      except (TypeError, ValueError):
        continue
  return None


def _set_last_thumb_likes(state: Dict[str, Any], value: Optional[int]) -> None:
  """last_thumb_likes 와 하위 호환 키 last_thumb_like_count 를 함께 갱신한다."""
  state["last_thumb_likes"] = value
  state["last_thumb_like_count"] = value


def resolve_quota_state_path() -> Path:
  raw = os.environ.get("EP03_QUOTA_STATE_PATH", "").strip()
  path = Path(raw).expanduser() if raw else Path(DEFAULT_QUOTA_STATE_REL)
  if not path.is_absolute():
    path = STUDIO_ROOT / path
  try:
    path.parent.mkdir(parents=True, exist_ok=True)
    if os.access(str(path.parent), os.W_OK):
      return path
  except OSError:
    pass
  fallback = Path(tempfile.gettempdir()) / "theliar_ep03_quota_state.json"
  print(f"[경고] 쿼터 상태 경로에 쓸 수 없어 임시 경로를 사용합니다: {fallback}")
  return fallback


def reset_video_tracking(state: Dict[str, Any]) -> None:
  """영상별 추적 필드를 초기화한다 (date / units_used 는 유지)."""
  state.update(dict(VIDEO_TRACKING_DEFAULTS))


def _sanitize_tracking_fields(state: Dict[str, Any]) -> None:
  """새 추적 필드의 타입을 보정한다 (손상된 값은 기본값으로)."""
  published_at = state.get("published_at")
  state["published_at"] = published_at if isinstance(published_at, str) and published_at.strip() else None
  scheduled_at = state.get("scheduled_publish_at")
  state["scheduled_publish_at"] = scheduled_at if isinstance(scheduled_at, str) and scheduled_at.strip() else None
  state["last_check_epoch"] = _optional_float(state.get("last_check_epoch"))
  state["last_write_epoch"] = _optional_float(state.get("last_write_epoch"))
  state["surge_until_epoch"] = _optional_float(state.get("surge_until_epoch")) or 0.0
  state["cooldown_until_epoch"] = _optional_float(state.get("cooldown_until_epoch")) or 0.0
  try:
    state["last_like_delta"] = int(state.get("last_like_delta") or 0)
  except (TypeError, ValueError):
    state["last_like_delta"] = 0
  try:
    state["idle_streak"] = max(0, int(state.get("idle_streak") or 0))
  except (TypeError, ValueError):
    state["idle_streak"] = 0
  try:
    step = int(state.get("daemon_poll_step") or 0)
    state["daemon_poll_step"] = max(0, min(len(DAEMON_STEPPED_POLL_SECS) - 1, step))
  except (TypeError, ValueError):
    state["daemon_poll_step"] = 0
  try:
    cstep = int(state.get("cloud_poll_step") or 0)
    state["cloud_poll_step"] = max(0, min(len(CLOUD_STEPPED_POLL_SECS) - 1, cstep))
  except (TypeError, ValueError):
    state["cloud_poll_step"] = 0
  try:
    poll = int(state.get("next_poll_sec") or BASE_POLL_SEC)
    max_allowed = max(MAX_IDLE_POLL_SEC, MAX_DAEMON_PHASE_POLL_SEC, MAX_CLOUD_STEPPED_POLL_SEC)
    state["next_poll_sec"] = max(TURBO_POLL_SEC, min(max_allowed, poll))
  except (TypeError, ValueError):
    state["next_poll_sec"] = BASE_POLL_SEC


def load_quota_state(path: Path, now_epoch: Optional[float] = None) -> Dict[str, Any]:
  """상태를 읽는다. PT 날짜(America/Los_Angeles, 17:00 KST 초기화)가 바뀌었으면 units_used 만 0 으로 초기화한다."""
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
  _set_last_thumb_likes(state, _get_last_thumb_likes(saved))
  _sanitize_tracking_fields(state)
  if saved.get("date") == today:
    try:
      state["units_used"] = max(0, int(saved.get("units_used", 0)))
    except (TypeError, ValueError):
      # 손상된 값은 보수적으로 한도까지 사용한 것으로 간주
      state["units_used"] = HARD_MAX_DAILY_QUOTA
  return state


def save_quota_state(path: Path, state: Dict[str, Any]) -> None:
  """임시 파일 → os.replace 로 원자적 저장."""
  path = Path(path)
  path.parent.mkdir(parents=True, exist_ok=True)
  tmp_path = path.parent / f".{path.name}.{secrets.token_hex(6)}.tmp"
  try:
    with tmp_path.open("w", encoding="utf-8") as handle:
      json.dump(state, handle, ensure_ascii=False, indent=2)
      handle.flush()
      os.fsync(handle.fileno())
    os.replace(str(tmp_path), str(path))
  finally:
    if tmp_path.exists():
      tmp_path.unlink()


def quota_allows(state: Dict[str, Any], planned_units: int, quota_limit: int) -> bool:
  limit = min(quota_limit, HARD_MAX_DAILY_QUOTA)
  return int(state["units_used"]) + planned_units <= limit


def charge_quota(path: Path, state: Dict[str, Any], units: int) -> None:
  """호출 직후(성공/실패 무관) 사용량을 보수적으로 기록한다."""
  state["units_used"] = int(state["units_used"]) + units
  save_quota_state(path, state)


def resolve_quota_limit() -> int:
  """YT_DAILY_QUOTA_LIMIT 이 명시되면 그 값을(상한 10,000), 미설정이면 DEFAULT_DAILY_QUOTA_LIMIT(9,950) 을 반환한다."""
  raw = os.environ.get("YT_DAILY_QUOTA_LIMIT")
  if raw is not None and raw.strip():
    try:
      yt_auth = _import_yt_auth()
      return min(int(yt_auth.get_quota_limit()), HARD_MAX_DAILY_QUOTA)
    except ImportError:
      try:
        value = int(raw.strip())
      except ValueError:
        raise ValueError("YT_DAILY_QUOTA_LIMIT 는 양의 정수여야 합니다.") from None
      if value <= 0:
        raise ValueError("YT_DAILY_QUOTA_LIMIT 는 1 이상이어야 합니다.")
      return min(value, HARD_MAX_DAILY_QUOTA)
  return DEFAULT_DAILY_QUOTA_LIMIT


def resolve_thumb_conserve_threshold() -> int:
  """레거시 호환용 (1:1 동기화 원칙에 따라 썸네일 단독 스킵은 사용하지 않는다)."""
  return HARD_MAX_DAILY_QUOTA


def thumb_conserve_min_delta(like_count: int) -> int:
  """레거시 호환용 최소 변화폭 계산."""
  return max(THUMB_CONSERVE_MIN_DELTA, int(like_count) // THUMB_CONSERVE_RATIO_DIVISOR)


def should_conserve_thumbnail(state: Dict[str, Any], like_count: int, threshold: int) -> bool:
  """제목·썸네일 1:1 완전 동기화(0초 지연) 정책에 따라 썸네일 단독 절약 스킵을 영구 비활성화한다."""
  del state, like_count, threshold
  return False


def resolve_viral_pace_threshold(default: int = DEFAULT_VIRAL_PACE_THRESHOLD) -> int:
  """EP03_VIRAL_PACE_THRESHOLD 를 읽는다. 0 이상 정수만 허용하고 10,000 으로 상한을 둔다."""
  raw = os.environ.get("EP03_VIRAL_PACE_THRESHOLD", "").strip()
  if not raw:
    return min(max(0, int(default)), HARD_MAX_DAILY_QUOTA)
  try:
    value = int(raw)
  except ValueError:
    value = -1
  if value < 0:
    print(f"[경고] EP03_VIRAL_PACE_THRESHOLD 가 0 이상의 정수가 아니어서 기본값 "
          f"{default:,} 을 사용합니다.")
    return min(max(0, int(default)), HARD_MAX_DAILY_QUOTA)
  return min(value, HARD_MAX_DAILY_QUOTA)


def resolve_max_pace_cooldown_sec(default: int = MAX_PACE_COOLDOWN_SEC) -> int:
  """EP03_MAX_PACE_COOLDOWN_SEC 를 읽는다. 0 이상 정수만 허용하고 최대 3,600초(1시간)로 상한을 둔다."""
  raw = os.environ.get("EP03_MAX_PACE_COOLDOWN_SEC", "").strip()
  if not raw:
    return min(max(0, int(default)), 3600)
  try:
    value = int(raw)
  except ValueError:
    value = -1
  if value < 0:
    print(f"[경고] EP03_MAX_PACE_COOLDOWN_SEC 가 0 이상의 정수가 아니어서 기본값 "
          f"{default:,}초를 사용합니다.")
    return min(max(0, int(default)), 3600)
  return min(value, 3600)


# ---------------------------------------------------------------------------
# 인증 (로컬 / 클라우드)
# ---------------------------------------------------------------------------


def _import_yt_auth() -> Any:
  """engine/yt_auth.py 를 지연 임포트한다 (--preview-jpg 는 Google 라이브러리 없이도 동작)."""
  if str(ENGINE_DIR) not in sys.path:
    sys.path.insert(0, str(ENGINE_DIR))
  import yt_auth  # noqa: WPS433

  return yt_auth


def _write_private_file(path: Path, content: str) -> Path:
  """O_EXCL + 0o600 으로 새 파일을 만들어 내용을 기록한다."""
  fd = os.open(str(path), os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600)
  with os.fdopen(fd, "w", encoding="utf-8") as handle:
    handle.write(content)
    handle.flush()
    os.fsync(handle.fileno())
  return path


def _ensure_json(raw: str, label: str) -> None:
  """JSON 형식만 검사한다. 오류 메시지에 내용은 포함하지 않는다."""
  try:
    json.loads(raw)
  except (json.JSONDecodeError, ValueError):
    raise RuntimeError(f"{label} 환경변수가 올바른 JSON 이 아닙니다 (값은 출력하지 않습니다).") from None


_VERIFIED_SESSION_KEYS: set = set()


def _verify_channel_once(yt_auth: Any, service: Any, session_key: str) -> bool:
  """프로세스/토큰당 1회 channels.list(mine=True) 로 더라이어(UCqcM9K8tC2dUofyH7tdXUtA)를 하드 검증한다.

  반환값: 이번 호출에서 실제로 channels.list API 를 호출했으면 True, 캐시 히트면 False.
  """
  if session_key in _VERIFIED_SESSION_KEYS:
    return False
  yt_auth.assert_theliar_channel(service, expected_channel_id=EXPECTED_CHANNEL_ID, part="snippet")
  _VERIFIED_SESSION_KEYS.add(session_key)
  return True


@contextmanager
def youtube_service_context(state_path: Optional[Path] = None) -> Iterator[Any]:
  """인증된 YouTube 서비스를 제공한다. 클라우드 모드의 임시 시크릿 파일은 finally 에서 반드시 삭제한다."""
  import hashlib

  yt_auth = _import_yt_auth()
  token_json = os.environ.get("YT_TOKEN_JSON", "")
  if not token_json.strip():
    print("[auth] 로컬 모드 (.secrets 토큰, 비대화형)")
    service = yt_auth.get_youtube_service(interactive=False)
    session_key = "local:" + str(yt_auth.get_token_path())
    try:
      called = _verify_channel_once(yt_auth, service, session_key)
    finally:
      if state_path is not None:
        st = load_quota_state(state_path)
        charge_quota(state_path, st, COST_CHANNELS_LIST)
    del called
    yield service
    return

  print("[auth] 클라우드 모드 (YT_TOKEN_JSON, 비대화형)")
  tmp_dir = tempfile.mkdtemp(prefix="theliar_yt_")
  try:
    os.chmod(tmp_dir, 0o700)
    tmp_root = Path(tmp_dir)
    _ensure_json(token_json, "YT_TOKEN_JSON")
    token_path = _write_private_file(tmp_root / "token.json", token_json)

    secret_json = os.environ.get("YT_CLIENT_SECRET_JSON", "")
    # client secret 은 브라우저 재인증에만 쓰이므로(비대화형에선 미사용) 없으면 존재하지 않는 경로를 넘긴다.
    secret_path = tmp_root / "client_secret.json"
    if secret_json.strip():
      _ensure_json(secret_json, "YT_CLIENT_SECRET_JSON")
      _write_private_file(secret_path, secret_json)

    service = yt_auth.get_youtube_service(
      interactive=False,
      client_secret_path=secret_path,
      token_path=token_path,
    )
    session_key = "cloud:" + hashlib.sha256(token_json.encode("utf-8")).hexdigest()[:16]
    try:
      called = _verify_channel_once(yt_auth, service, session_key)
    except Exception:
      if state_path is not None:
        st = load_quota_state(state_path)
        charge_quota(state_path, st, COST_CHANNELS_LIST)
      raise
    if state_path is not None and called:
      st = load_quota_state(state_path)
      charge_quota(state_path, st, COST_CHANNELS_LIST)
    yield service
  finally:
    # 갱신된 토큰(save_token_atomic)까지 포함해 디렉터리째 삭제
    shutil.rmtree(tmp_dir, ignore_errors=True)
    if os.path.exists(tmp_dir):
      print("[경고] 임시 인증 디렉터리 삭제에 실패했습니다.")


# ---------------------------------------------------------------------------
# 중복 실행 잠금
# ---------------------------------------------------------------------------


@contextmanager
def single_instance_lock(lock_path: Path = LOCK_PATH) -> Iterator[bool]:
  """비차단 배타 잠금. 이미 실행 중이면 False 를 yield 한다."""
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
# 동기화 로직
# ---------------------------------------------------------------------------


def _http_status(exc: BaseException) -> str:
  return str(getattr(getattr(exc, "resp", None), "status", "?"))


def is_quota_exceeded_http_error(exc: BaseException) -> bool:
  """HTTP 403 + quotaExceeded/dailyLimitExceeded 여부를 메모리 안에서만 판별한다.

  응답 본문은 절대 출력/로그/예외 메시지에 포함하지 않는다 (판별 결과 bool 만 반환).
  """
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
  """403 quotaExceeded 감지 시 오늘 사용량을 하드 상한으로 마킹하고 quota_blocked 결과를 반환한다."""
  state["units_used"] = HARD_MAX_DAILY_QUOTA
  save_quota_state(state_file, state)
  print(f"[쿼터 가드] YouTube API HTTP 403 (quotaExceeded) 감지 — 오늘 사용량을 "
        f"{HARD_MAX_DAILY_QUOTA:,}/{HARD_MAX_DAILY_QUOTA:,} 으로 마킹하고 중단합니다.")
  result["status"] = "quota_blocked"
  return result


def _build_updated_snippet(snippet: Dict[str, Any], new_title: str) -> Dict[str, Any]:
  """videos.update(part=snippet) 는 누락 필드를 지우므로 기존 메타데이터를 그대로 보존한다."""
  category_id = snippet.get("categoryId")
  if not category_id:
    raise RuntimeError("기존 snippet 에 categoryId 가 없어 안전하게 업데이트할 수 없습니다.")
  updated: Dict[str, Any] = {"title": new_title, "categoryId": category_id}
  for key in ("description", "tags", "defaultLanguage", "defaultAudioLanguage"):
    if key in snippet and snippet[key] is not None:
      updated[key] = snippet[key]
  return updated


def sync_video_like_state(
  youtube: Any,
  video_id: str,
  *,
  apply: bool = False,
  title_only: bool = False,
  template: str = DEFAULT_TITLE_TEMPLATE,
  quota_limit: int = DEFAULT_DAILY_QUOTA_LIMIT,
  state_path: Optional[Path] = None,
  preview_out: Optional[Path] = None,
  thumb_conserve_threshold: Optional[int] = None,
  viral_pace_threshold: Optional[int] = None,
  adaptive_cooldown: bool = False,
  now_epoch: Optional[float] = None,
  max_pace_cooldown_sec: Optional[int] = None,
  fixed_schedule_poll: bool = False,
  cloud_stepped_poll: bool = False,
  reset_stepped: bool = False,
) -> Dict[str, Any]:
  """좋아요 수를 읽어 제목/썸네일을 동기화한다. 결과 요약 dict 를 반환한다.

  status: no_change | dry_run | write_cooldown | applied | quota_blocked
  likeCount == 0 이어도 최소 1('1개 / ♥ 1')을 유지하고, 실제 snippet.title 에 이미 목표 숫자가
  반영되어 있으면 중복 쓰기를 스킵하는 멱등성 가드를 적용한다.
  """
  dry_run = not apply
  now = time.time() if now_epoch is None else float(now_epoch)
  state_file = Path(state_path) if state_path is not None else resolve_quota_state_path()
  state = load_quota_state(state_file, now)
  limit = min(int(quota_limit), HARD_MAX_DAILY_QUOTA)
  ts = _kst_ts(now)
  del thumb_conserve_threshold  # 1:1 동기화 정책으로 썸네일 단독 절약 임계값은 미사용
  pace_threshold = (
    resolve_viral_pace_threshold()
    if viral_pace_threshold is None
    else max(0, min(int(viral_pace_threshold), HARD_MAX_DAILY_QUOTA))
  )
  result: Dict[str, Any] = {
    "status": None,
    "video_id": video_id,
    "like_count": None,
    "display_like_count": None,
    "like_delta": 0,
    "idle_streak": 0,
    "daemon_poll_step": 0,
    "cloud_poll_step": 0,
    "next_poll_sec": (CLOUD_STEPPED_POLL_SECS[0] if cloud_stepped_poll else BASE_POLL_SEC),
    "units_used_this_run": 0,
    "writes": 0,
    "title_updated": False,
    "thumbnail_updated": False,
    "thumb_conserved": False,
    "surge_triggered": False,
    "pacing": None,
  }

  # 0) 다른 영상의 추적 기록이면 영상별 필드만 초기화 (date / units_used 유지)
  prev_video_id = state.get("last_video_id")
  if prev_video_id is not None and prev_video_id != video_id:
    print("[상태] 대상 영상이 바뀌어 영상별 추적 필드를 초기화합니다 (오늘 쿼터 사용량은 유지).")
    reset_video_tracking(state)
    save_quota_state(state_file, state)

  # 1) videos.list (1 unit) — 호출 전 쿼터 확인
  if not quota_allows(state, COST_VIDEOS_LIST, limit):
    print(f"[쿼터 가드] 오늘 사용량 {state['units_used']}/{limit} units — videos.list 도 호출하지 않습니다.")
    result["status"] = "quota_blocked"
    return result
  try:
    try:
      response = youtube.videos().list(part="snippet,status,statistics,processingDetails", id=video_id).execute()
    finally:
      charge_quota(state_file, state, COST_VIDEOS_LIST)
      result["units_used_this_run"] += COST_VIDEOS_LIST
  except Exception as exc:
    if is_quota_exceeded_http_error(exc):
      return _mark_quota_exhausted(state_file, state, result)
    raise

  # 2) 응답 검증
  items = response.get("items") or []
  if not items:
    raise RuntimeError("영상을 찾지 못했습니다. video ID 와 인증 계정(채널 전용 비공개 OAuth 계정) 소유 여부를 확인하세요.")
  item = items[0]
  snippet = item.get("snippet") or {}
  snippet_channel_id = snippet.get("channelId")
  if snippet_channel_id and snippet_channel_id != EXPECTED_CHANNEL_ID:
    raise RuntimeError(
      f"채널 불일치로 즉시 중단합니다: video={video_id} channelId={snippet_channel_id} != {EXPECTED_CHANNEL_ID}"
    )
  status_obj = item.get("status") or {}
  statistics = item.get("statistics") or {}
  if "likeCount" not in statistics:
    raise RuntimeError("likeCount 를 읽을 수 없습니다 (좋아요 수 비공개 여부를 확인하세요).")
  try:
    like_count = int(statistics["likeCount"])
  except (TypeError, ValueError):
    raise RuntimeError("likeCount 값이 정수가 아닙니다.") from None
  if like_count < 0:
    raise RuntimeError("likeCount 값이 음수입니다.")
  display_count = effective_display_like_count(like_count)
  result["like_count"] = like_count
  result["display_like_count"] = display_count
  if like_count == 0:
    print(f"[{ts}] [안내] likeCount=0 → 콜드스타트 하한선 적용: 최소 '{display_count}개 / ♥ {display_count}' 유지")

  # 2-1) 점검 텔레메트리 + 라이브 제목 기반 Self-Healing 복구 + 예약 시각(publishAt) 감지
  current_title = snippet.get("title", "")
  title_match = TITLE_COUNT_PATTERN.search(current_title)
  current_title_count: Optional[int] = None
  if title_match:
    try:
      current_title_count = int(title_match.group(1).replace(",", ""))
    except ValueError:
      current_title_count = None

  prev_like_count = state.get("last_like_count")
  try:
    prev_value: Optional[int] = int(prev_like_count) if prev_like_count is not None else None
  except (TypeError, ValueError):
    prev_value = None
  if prev_value is None and current_title_count is not None:
    prev_value = current_title_count
    print(f"[{ts}] [Self-Heal] 상태 변수 부재 — 라이브 제목에서 직전 좋아요 수({current_title_count:,}) 자동 복원")
  like_delta = like_count - prev_value if prev_value is not None else 0
  result["like_delta"] = like_delta
  sched_publish_at = status_obj.get("publishAt")
  if isinstance(sched_publish_at, str) and sched_publish_at.strip():
    state["scheduled_publish_at"] = sched_publish_at
    state["published_at"] = sched_publish_at
  else:
    state["scheduled_publish_at"] = None
    published_at = snippet.get("publishedAt")
    if isinstance(published_at, str) and published_at.strip():
      state["published_at"] = published_at
  fixed_prev_step = int(state.get("daemon_poll_step") or 0)
  cloud_prev_step = int(state.get("cloud_poll_step") or 0)
  if fixed_schedule_poll:
    prev_streak = int(state.get("idle_streak") or 0)
    new_step, new_idle_streak, next_poll_sec = compute_daemon_stepped_poll(
      like_delta,
      fixed_prev_step,
      prev_streak,
      has_prev=(prev_value is not None),
    )
    state["daemon_poll_step"] = new_step
    result["daemon_poll_step"] = new_step
    if prev_value is not None and new_step > fixed_prev_step:
      prev_sec = DAEMON_STEPPED_POLL_SECS[fixed_prev_step]
      print(
        f"[{ts}] [계단식 주기] 무변화 {prev_streak + 1}회 확인 → "
        f"주기 확장: {prev_sec // 60}분({prev_sec}초) → {next_poll_sec // 60}분({next_poll_sec}초)"
      )
    elif prev_value is not None and new_step < fixed_prev_step:
      prev_sec = DAEMON_STEPPED_POLL_SECS[fixed_prev_step]
      print(
        f"[{ts}] [계단식 주기] 좋아요 급변 {like_delta:+d} (|Δ| >= {SURGE_MIN_DELTA}) → "
        f"주기 단축: {prev_sec // 60}분({prev_sec}초) → {next_poll_sec // 60}분({next_poll_sec}초)"
      )
  elif cloud_stepped_poll:
    if reset_stepped:
      cloud_prev_step = 0
      new_cstep = 0
      new_idle_streak = 0
      next_poll_sec = CLOUD_STEPPED_POLL_SECS[0]
      state["cloud_poll_step"] = new_cstep
      result["cloud_poll_step"] = new_cstep
      print(f"[{ts}] [클라우드 계단식 주기] 초기 첫 세팅 Step 0 ({next_poll_sec // 60}분/{next_poll_sec}초) 리셋 완료")
    else:
      prev_streak = int(state.get("idle_streak") or 0)
      new_cstep, new_idle_streak, next_poll_sec = compute_cloud_stepped_poll(
        like_delta,
        cloud_prev_step,
        prev_streak,
        has_prev=(prev_value is not None),
        thumb_synced=(prev_video_id == video_id and _get_last_thumb_likes(state) == display_count),
      )
      state["cloud_poll_step"] = new_cstep
      result["cloud_poll_step"] = new_cstep
      if prev_value is not None and new_cstep > cloud_prev_step:
        prev_sec = CLOUD_STEPPED_POLL_SECS[cloud_prev_step]
        print(
          f"[{ts}] [클라우드 계단식 주기] 무변화 {prev_streak + 1}회 확인 → "
          f"주기 확장: {prev_sec // 60}분({prev_sec:,}초) → {next_poll_sec // 60}분({next_poll_sec:,}초)"
        )
      elif prev_value is not None and new_cstep < cloud_prev_step:
        prev_sec = CLOUD_STEPPED_POLL_SECS[cloud_prev_step]
        print(
          f"[{ts}] [클라우드 계단식 주기] 좋아요 급변 {like_delta:+d} (|Δ| >= {SURGE_MIN_DELTA}) → "
          f"1단계 단축: {prev_sec // 60}분({prev_sec:,}초) → {next_poll_sec // 60}분({next_poll_sec:,}초)"
        )
  else:
    if prev_value is not None and abs(like_delta) >= SURGE_MIN_DELTA:
      existing_surge = _optional_float(state.get("surge_until_epoch")) or 0.0
      state["surge_until_epoch"] = max(existing_surge, now + SURGE_DURATION_SEC)
      result["surge_triggered"] = True
      print(f"[{ts}] [Velocity-Boost] 좋아요 급변 {like_delta:+d} (|Δ| >= {SURGE_MIN_DELTA}) — "
            f"다음 주기 {TURBO_POLL_SEC}초 초고속 터보 가동!")
    new_idle_streak, next_poll_sec = compute_velocity_poll_sec(
      like_delta,
      int(state.get("idle_streak") or 0),
      has_prev=(prev_value is not None),
    )
  result["idle_streak"] = new_idle_streak
  result["next_poll_sec"] = next_poll_sec
  state.update(
    last_check_epoch=now,
    last_like_count=like_count,
    last_like_delta=like_delta,
    idle_streak=new_idle_streak,
    next_poll_sec=next_poll_sec,
    last_video_id=video_id,
  )
  save_quota_state(state_file, state)

  # 3) 목표 제목 및 제목/썸네일 갱신 필요 여부 분리 판별 (상승·하락 양방향 + last_thumb_likes Self-Healing)
  target_title = format_target_title(display_count, template)
  title_has_target_token = (current_title == target_title) or (current_title_count == display_count)
  title_needs_update = not title_has_target_token
  last_thumb_val = _get_last_thumb_likes(state)
  thumb_synced_for_like = (prev_video_id == video_id) and (last_thumb_val == display_count)
  # Self-Healing: 라이브 제목이 이미 '{N}개입니다' 와 일치하더라도 last_thumb_likes != N 이면
  # 별도 생략/위조 없이 즉시 thumbnails.set 을 강제 보정 실행한다.
  thumb_needs_update = (not title_only) and (not thumb_synced_for_like)

  # 4) 제목·썸네일 모두 이미 동기화됨 → 즉시 종료
  if not title_needs_update and not thumb_needs_update:
    step_note = (
      f" | 다음 점검 {int(state.get('next_poll_sec') or CLOUD_STEPPED_POLL_SECS[0]) // 60}분(step {int(state.get('cloud_poll_step') or 0)})"
      if cloud_stepped_poll else ""
    )
    print(f"[{ts}] [No change] likeCount={like_count:,} (표시={display_count:,}) | 제목·썸네일 동일(last_thumb_likes={last_thumb_val}) | "
          f"1 unit 사용, 쓰기 0회 (오늘 {state['units_used']}/{limit}{step_note})")
    state["last_title"] = current_title
    state["cooldown_until_epoch"] = 0.0
    save_quota_state(state_file, state)
    result["status"] = "no_change"
    return result

  # 5) 처리 상태 확인 — succeeded 가 아니면 thumbnails.set 금지
  processing_status = (item.get("processingDetails") or {}).get("processingStatus")
  thumb_eligible = thumb_needs_update and processing_status == "succeeded"
  if thumb_needs_update and processing_status != "succeeded":
    print(f"[{ts}] [안전 경고] processingStatus={processing_status!r} — 처리 완료 전에는 thumbnails.set 을 건너뜁니다.")

  # 5-1) Tier 3 최후 쿼터 페이서 (9,000+ units 이상에서만 작동, 썸네일 단독 생략 없음)
  pacing = compute_viral_write_pacing(
    int(state["units_used"]),
    limit,
    now,
    state.get("last_write_epoch"),
    pace_threshold,
    display_count=display_count,
    like_delta=like_delta,
    adaptive_cooldown=adaptive_cooldown,
    max_cooldown_sec=max_pace_cooldown_sec,
    poll_floor_sec=(CLOUD_STEPPED_POLL_SECS[0] if cloud_stepped_poll else MAX_IDLE_POLL_SEC),
  )
  result["pacing"] = pacing
  if pacing["active"] and (title_needs_update or thumb_eligible):
    if pacing.get("quota_tier_active"):
      print(f"[{ts}] [바이럴 페이서] 오늘 사용량 {int(state['units_used']):,} >= {pace_threshold:,} units — "
            f"PT 자정까지 {pacing['seconds_until_reset']:.0f}초, 읽기 예약 {pacing['reserved_reads']} units, "
            f"남은 1:1 쓰기 {pacing['remaining_writes']}회 → 최소 쓰기 간격 {pacing['min_write_interval_sec']}초")
    elif adaptive_cooldown:
      print(f"[{ts}] [적응형 쿨다운] 좋아요={display_count:,} · 오늘={int(state['units_used']):,}/{limit:,} → "
            f"쓰기 최소 간격 {pacing['min_write_interval_sec']}초")

  # 6) dry-run: 쓰기 0회
  if dry_run:
    print("[dry-run] 쓰기 호출 없음 (videos.update / thumbnails.set 0회)")
    print(f"  현재 제목     : {current_title}")
    print(f"  목표 제목     : {target_title}")
    print(f"  제목 갱신     : {'예정' if title_needs_update else '생략 (이미 동일)'}")
    print(f"  likeCount     : {like_count:,} (표시={display_count:,}, last_thumb_likes={last_thumb_val})")
    print(f"  processing    : {processing_status}")
    print(f"  썸네일 갱신   : {'예정 (선행 업로드)' if thumb_eligible else '건너뜀'}"
          f"{' (--title-only)' if title_only else ''}")
    planned = (COST_THUMBNAILS_SET if thumb_eligible else 0) + (COST_VIDEOS_UPDATE if title_needs_update else 0)
    print(f"  --apply 예상  : {planned} units (오늘 {state['units_used']}/{limit})")
    if pacing["should_wait"] and (title_needs_update or thumb_eligible):
      print(f"  쓰기 대기     : --apply 였다면 write_cooldown ({pacing['wait_sec']:.0f}초 남음)")
    if preview_out is not None:
      saved = render_like_thumbnail(display_count, Path(preview_out))
      print(f"  미리보기 JPG  : {saved}")
    result["status"] = "dry_run"
    return result

  # 6-0) 가드(processing) 적용 후 실제로 쓸 항목이 없으면 쓰기 없이 종료
  if not title_needs_update and not thumb_eligible:
    print(f"[{ts}] [No change] likeCount={like_count:,} (표시={display_count:,}) | 제목 동일 · 썸네일 보류 — 쓰기 0회 "
          f"(오늘 {state['units_used']}/{limit})")
    state["last_title"] = current_title
    save_quota_state(state_file, state)
    result["status"] = "no_change"
    return result

  # 6-1) Tier 3 쓰기 쿨다운: 읽기(텔레메트리)는 이미 저장됨, 쓰기만 다음 점검으로 미룬다
  if pacing["should_wait"]:
    state["cooldown_until_epoch"] = now + float(pacing["wait_sec"])
    save_quota_state(state_file, state)
    print(f"[{ts}] [write_cooldown] 직전 쓰기 후 {pacing['elapsed_since_write']:.0f}초 < "
          f"{pacing['min_write_interval_sec']}초 — 1:1 쓰기를 건너뜁니다 ({pacing['wait_sec']:.0f}초 후 최신 숫자로 반영). "
          f"likeCount={like_count:,} (표시={display_count:,}, 오늘 {state['units_used']}/{limit})")
    result["status"] = "write_cooldown"
    return result

  # 7) apply: 1:1 원자적 쿼터 확인 (제목+썸네일 동시 필요 시 100 units 모두 가능해야 실행 — 제목만 단독 강등 금지)
  required_write_units = (
    (COST_THUMBNAILS_SET if thumb_eligible else 0) + (COST_VIDEOS_UPDATE if title_needs_update else 0)
  )
  if required_write_units > 0 and not quota_allows(state, required_write_units, limit):
    print(f"[{ts}] [쿼터 가드] 오늘 사용량 {state['units_used']}/{limit} units (필요 {required_write_units}) — "
          f"1:1 동기화 쓰기를 건너뜁니다.")
    result["status"] = "quota_blocked"
    return result

  updated_snippet = _build_updated_snippet(snippet, target_title) if title_needs_update else None

  # 썸네일은 쓰기 전에 미리 렌더링 (실패 시 예외를 전파해 제목만 단독 변경되는 불일치 방지)
  tmp_jpg: Optional[Path] = None
  try:
    if thumb_eligible:
      fd, tmp_name = tempfile.mkstemp(prefix="theliar_ep03_thumb_", suffix=".jpg")
      os.close(fd)
      tmp_jpg = Path(tmp_name)
      render_like_thumbnail(display_count, tmp_jpg)

    # 7-1) thumbnails.set (50 units) 선행 호출 — 이미지 CDN/트랜스코딩을 먼저 시작시킨 직후 videos.update 실행
    if thumb_eligible and tmp_jpg is not None:
      from googleapiclient.http import MediaFileUpload

      try:
        try:
          youtube.thumbnails().set(
            videoId=video_id,
            media_body=MediaFileUpload(str(tmp_jpg), mimetype="image/jpeg", resumable=False),
          ).execute()
        finally:
          charge_quota(state_file, state, COST_THUMBNAILS_SET)
          result["units_used_this_run"] += COST_THUMBNAILS_SET
      except Exception as exc:
        if is_quota_exceeded_http_error(exc):
          return _mark_quota_exhausted(state_file, state, result)
        raise
      result["writes"] += 1
      result["thumbnail_updated"] = True
      _set_last_thumb_likes(state, display_count)
      state["last_write_epoch"] = now
      save_quota_state(state_file, state)
      print(f"[{ts}] [apply] 썸네일 선행 업로드 완료 (likeCount={like_count:,}, 표시={display_count:,})")

    # 7-2) videos.update (50 units) — thumbnails.set 직후 0초 지연으로 즉시 호출
    if title_needs_update and updated_snippet is not None:
      try:
        try:
          youtube.videos().update(part="snippet", body={"id": video_id, "snippet": updated_snippet}).execute()
        finally:
          charge_quota(state_file, state, COST_VIDEOS_UPDATE)
          result["units_used_this_run"] += COST_VIDEOS_UPDATE
      except Exception as exc:
        if is_quota_exceeded_http_error(exc):
          return _mark_quota_exhausted(state_file, state, result)
        raise
      result["writes"] += 1
      result["title_updated"] = True
      state.update(last_title=target_title, last_write_epoch=now)
      save_quota_state(state_file, state)
      print(f"[{ts}] [apply] 제목 즉시 동기화 완료: {current_title!r} → {target_title!r}")
    else:
      state["last_title"] = current_title
      save_quota_state(state_file, state)
      print(f"[{ts}] [apply] 제목이 이미 동일해 videos.update (50 units) 를 생략하고 썸네일만 단독 보정했습니다.")
  finally:
    if tmp_jpg is not None:
      try:
        tmp_jpg.unlink()
      except OSError:
        pass

  if fixed_schedule_poll and result["writes"] > 0 and like_delta == 0:
    # Self-Healing 쓰기(예: 87→91)로 처음 반영된 직후에는 현재 단계 내 무변화 카운터를 0부터 다시 시작
    step_keep = max(0, min(len(DAEMON_STEPPED_POLL_SECS) - 1, fixed_prev_step))
    poll_keep = DAEMON_STEPPED_POLL_SECS[step_keep]
    state["daemon_poll_step"] = step_keep
    state["idle_streak"] = 0
    state["next_poll_sec"] = poll_keep
    result["daemon_poll_step"] = step_keep
    result["idle_streak"] = 0
    result["next_poll_sec"] = poll_keep
    save_quota_state(state_file, state)
  elif cloud_stepped_poll and result["writes"] > 0 and like_delta == 0:
    # Self-Healing 쓰기 시에도 Step 0(15분) 강제 초기화 없이 현재 단계 내 무변화 카운터만 0으로 리셋
    step_keep = max(0, min(len(CLOUD_STEPPED_POLL_SECS) - 1, cloud_prev_step))
    poll_keep = CLOUD_STEPPED_POLL_SECS[step_keep]
    state["cloud_poll_step"] = step_keep
    state["idle_streak"] = 0
    state["next_poll_sec"] = poll_keep
    result["cloud_poll_step"] = step_keep
    result["idle_streak"] = 0
    result["next_poll_sec"] = poll_keep
    save_quota_state(state_file, state)

  state["cooldown_until_epoch"] = 0.0
  save_quota_state(state_file, state)

  step_note = (
    f" | 다음 점검 {int(state.get('next_poll_sec') or CLOUD_STEPPED_POLL_SECS[0]) // 60}분(step {int(state.get('cloud_poll_step') or 0)})"
    if cloud_stepped_poll else ""
  )
  print(f"[{ts}] [apply] 이번 실행 {result['units_used_this_run']} units, 쓰기 {result['writes']}회 "
        f"(오늘 {state['units_used']}/{limit}{step_note})")
  result["status"] = "applied"
  return result


# ---------------------------------------------------------------------------
# 적응형 다단계 루프
# ---------------------------------------------------------------------------


def _aggregate_adaptive_status(statuses: List[str]) -> Optional[str]:
  """틱별 상태를 하나로 요약한다 (quota_blocked > applied > 마지막 상태)."""
  if not statuses:
    return None
  if "quota_blocked" in statuses:
    return "quota_blocked"
  if "applied" in statuses:
    return "applied"
  return statuses[-1]


def run_adaptive_loop(
  youtube_factory: Callable[[], ContextManager[Any]],
  video_id: str,
  *,
  apply: bool = False,
  title_only: bool = False,
  template: str = DEFAULT_TITLE_TEMPLATE,
  quota_limit: int = DEFAULT_DAILY_QUOTA_LIMIT,
  state_path: Path,
  thumb_conserve_threshold: Optional[int] = None,
  viral_pace_threshold: Optional[int] = None,
  window_sec: float = ADAPTIVE_WINDOW_SEC,
  now_fn: Callable[[], float] = time.time,
  monotonic_fn: Callable[[], float] = time.monotonic,
  sleep_fn: Callable[[float], None] = time.sleep,
) -> Dict[str, Any]:
  """5분 cron 1회 안에서 Phase 에 맞춰 여러 번 점검한다 (최대 window_sec, 기본 240초).

  - 하나의 youtube 서비스 컨텍스트를 모든 틱에서 재사용한다.
  - 매 틱 이후 상태 파일을 다시 읽어 Phase 를 재평가한다 → Auto-Surge 가 발동하면 즉시 Phase 1 로 승격.
  - quota_blocked 이면 즉시 중단한다.
  - now_fn / monotonic_fn / sleep_fn 을 주입하면 실제 대기 없이 결정적으로 테스트할 수 있다.
  """
  state_file = Path(state_path)
  start = monotonic_fn()
  tick_offsets: List[float] = []
  phases: List[int] = []
  results: List[Dict[str, Any]] = []

  with youtube_factory() as youtube:
    scheduled = 0.0
    while True:
      # 예정 시각까지 대기 (예정 시각 기준으로 다음 틱을 계산해 누적 지연을 막는다)
      elapsed = monotonic_fn() - start
      if elapsed < scheduled:
        sleep_fn(scheduled - elapsed)
      offset = monotonic_fn() - start
      tick_offsets.append(round(offset, 3))

      result = sync_video_like_state(
        youtube,
        video_id,
        apply=apply,
        title_only=title_only,
        template=template,
        quota_limit=quota_limit,
        state_path=state_file,
        thumb_conserve_threshold=thumb_conserve_threshold,
        viral_pace_threshold=viral_pace_threshold,
        adaptive_cooldown=True,
        now_epoch=now_fn(),
      )
      results.append(result)
      if result.get("status") == "quota_blocked":
        phases.append(phases[-1] if phases else 0)
        print("[adaptive] quota_blocked — 루프를 즉시 중단합니다.")
        break

      # 틱 이후 Phase 재평가 (예약 대기 중이면 1틱 후 즉시 종료, 공개 3분 전부터 Phase 1 가동)
      now = now_fn()
      state = load_quota_state(state_file, now)
      sched_dt = parse_iso8601_utc(state.get("scheduled_publish_at"))
      if sched_dt is not None and now < sched_dt.timestamp() - SCHEDULED_PREWAKE_SEC:
        phases.append(0)
        print(f"[adaptive] 예약 공개 대기 중 ({state.get('scheduled_publish_at')}) — 1회 점검 후 루프를 마칩니다.")
        break
      age_hours = compute_age_hours(state.get("published_at"), now)
      phase, phase_interval, max_ticks = determine_adaptive_phase(
        age_hours, now, _optional_float(state.get("surge_until_epoch")) or 0.0
      )
      # Velocity-Boost & Idle Micro-Backoff 적용 (Phase 1/Auto-Surge 에서 20s 터보 / 30s 기본 / 4회 후 +10s)
      velocity_interval = int(result.get("next_poll_sec") or BASE_POLL_SEC)
      if phase == 1:
        interval = velocity_interval
        max_ticks = max(max_ticks, int(window_sec // TURBO_POLL_SEC) + 1)
      else:
        interval = max(phase_interval, velocity_interval)
      phases.append(phase)
      next_scheduled = scheduled + interval
      if len(tick_offsets) >= max_ticks or next_scheduled > window_sec:
        break
      print(f"[adaptive] tick {len(tick_offsets)} 완료 — Phase {phase} ({interval}초 간격, "
            f"idle_streak={result.get('idle_streak', 0)}), 다음 점검 t={next_scheduled:.0f}s")
      scheduled = next_scheduled

  statuses = [str(item.get("status")) for item in results]
  summary: Dict[str, Any] = {
    "status": _aggregate_adaptive_status(statuses),
    "ticks": len(results),
    "tick_offsets": tick_offsets,
    "phases": phases,
    "statuses": statuses,
    "results": results,
    "units_used_this_run": sum(int(item.get("units_used_this_run", 0)) for item in results),
  }
  print(f"[adaptive] 완료 — {summary['ticks']}틱, 오프셋 {tick_offsets}, Phase {phases}, "
        f"이번 실행 {summary['units_used_this_run']} units")
  return summary


def _sleep_interruptible(seconds: float, stop_flag: List[bool], sleep_fn: Callable[[float], None] = time.sleep) -> None:
  """SIGINT/SIGTERM 에 즉시 반응할 수 있도록 최대 10초 단위로 쪼개어 대기한다."""
  remaining = max(0.0, float(seconds))
  while remaining > 0.0 and not stop_flag[0]:
    chunk = min(10.0, remaining)
    sleep_fn(chunk)
    remaining -= chunk


def _daemon_poll_interval(
  state: Dict[str, Any],
  now_epoch: float,
  base_poll_sec: int = DEFAULT_DAEMON_FALLBACK_POLL_SEC,
) -> int:
  """--daemon 전용 계단식 적응형 주기(3분 → 5분 → 10분 → 15분 → 20분 → 30분)를 반환한다.

  상태 필드의 daemon_poll_step(0..5) 를 기반으로 현재 단계 주기를 반환한다.
  """
  del now_epoch, base_poll_sec
  max_idx = len(DAEMON_STEPPED_POLL_SECS) - 1
  try:
    step_idx = int(state.get("daemon_poll_step") or 0)
  except (TypeError, ValueError):
    step_idx = 0
  return DAEMON_STEPPED_POLL_SECS[max(0, min(max_idx, step_idx))]


def run_local_daemon(
  youtube_factory: Callable[[], ContextManager[Any]],
  video_id: str,
  *,
  apply: bool = True,
  title_only: bool = False,
  template: str = DEFAULT_TITLE_TEMPLATE,
  quota_limit: int = DEFAULT_DAILY_QUOTA_LIMIT,
  state_path: Path,
  thumb_conserve_threshold: Optional[int] = None,
  viral_pace_threshold: Optional[int] = None,
  max_pace_cooldown_sec: Optional[int] = None,
  poll_sec: int = DEFAULT_DAEMON_POLL_SEC,
  max_ticks: Optional[int] = None,
  now_fn: Callable[[], float] = time.time,
  sleep_fn: Callable[[float], None] = time.sleep,
) -> int:
  """로컬 맥북 상주 데몬 (caffeinate 와 함께 24/7 무제한 적응형 동기화)."""
  stop_flag: List[bool] = [False]
  state_file = Path(state_path)

  def _handle_signal(signum: int, _frame: Any) -> None:
    print(f"\n[daemon] 종료 신호({signum}) 수신 — 현재 틱 완료 후 안전하게 종료합니다.")
    stop_flag[0] = True

  old_sigint = signal.getsignal(signal.SIGINT)
  old_sigterm = signal.getsignal(signal.SIGTERM)
  try:
    signal.signal(signal.SIGINT, _handle_signal)
    signal.signal(signal.SIGTERM, _handle_signal)
  except ValueError:
    pass  # 비메인 스레드 호출(테스트 등) 허용

  ticks = 0
  print(
    f"[{_kst_ts(now_fn())}] [daemon] 로컬 상주 감시 시작 (video={video_id}, "
    f"주기 규칙=계단식 적응형 3분×2회→5분→10분→15분→20분→30분 [|Δ|>=2 시 1단계 단축], apply={apply})",
    flush=True,
  )
  try:
    while not stop_flag[0]:
      if max_ticks is not None and ticks >= max_ticks:
        break
      now = now_fn()
      state = load_quota_state(state_file, now)

      # 예약 공개 대기 중(공개 3분 전 이전) + 초기 ♥ 1 썸네일 반영 완료 시 API 0 units 로 슬립
      sched_dt = parse_iso8601_utc(state.get("scheduled_publish_at"))
      if (
        sched_dt is not None
        and state.get("last_video_id") == video_id
        and _get_last_thumb_likes(state) is not None
        and now < sched_dt.timestamp() - SCHEDULED_PREWAKE_SEC
      ):
        wake_in = (sched_dt.timestamp() - SCHEDULED_PREWAKE_SEC) - now
        print(f"[{_kst_ts(now)}] [daemon] 예약 공개({state.get('scheduled_publish_at')}) 3분 전까지 API 0 units 대기 ({wake_in:.0f}초)", flush=True)
        _sleep_interruptible(min(wake_in, 60.0), stop_flag, sleep_fn)
        continue

      ticks += 1
      tick_status: Optional[str] = None
      if not quota_allows(state, COST_VIDEOS_LIST, quota_limit):
        eff_limit = min(int(quota_limit), HARD_MAX_DAILY_QUOTA)
        print(
          f"[{_kst_ts(now)}] [쿼터 가드] 오늘 사용량 {state['units_used']}/{eff_limit} units — "
          f"API 호출(인증 포함) 없이 PT 자정까지 대기합니다.",
          flush=True,
        )
        tick_status = "quota_blocked"
      else:
        try:
          with single_instance_lock() as acquired:
            if not acquired:
              print("[daemon] 다른 프로세스가 락 보유 중 — 다음 주기로 건너뜁니다.", flush=True)
            else:
              with youtube_factory() as youtube:
                res = sync_video_like_state(
                  youtube,
                  video_id,
                  apply=apply,
                  title_only=title_only,
                  template=template,
                  quota_limit=quota_limit,
                  state_path=state_file,
                  thumb_conserve_threshold=thumb_conserve_threshold,
                  viral_pace_threshold=viral_pace_threshold,
                  adaptive_cooldown=True,
                  now_epoch=now_fn(),
                  max_pace_cooldown_sec=max_pace_cooldown_sec,
                  fixed_schedule_poll=True,
                )
              tick_status = res.get("status")
        except Exception as exc:
          if is_quota_exceeded_http_error(exc):
            _mark_quota_exhausted(state_file, state, {"status": None})
            tick_status = "quota_blocked"
          else:
            print(f"[daemon 경고] 일시적 오류 ({type(exc).__name__}, HTTP {_http_status(exc)}) — 다음 주기에 재시도합니다.", flush=True)

      sys.stdout.flush()
      if stop_flag[0] or (max_ticks is not None and ticks >= max_ticks):
        break

      now_after = now_fn()
      if tick_status == "quota_blocked":
        wait_pt = seconds_until_pt_midnight(now_after) + 5.0
        print(f"[daemon] 일일 쿼터 보호 대기 — PT 자정 초기화까지 {wait_pt / 60.0:.1f}분 슬립 후 자동 재개합니다.", flush=True)
        _sleep_interruptible(wait_pt, stop_flag, sleep_fn)
      else:
        latest_state = load_quota_state(state_file, now_after)
        next_poll = _daemon_poll_interval(latest_state, now_after, poll_sec)
        _sleep_interruptible(float(next_poll), stop_flag, sleep_fn)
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


def _non_negative_int(raw: str) -> int:
  try:
    value = int(raw)
  except ValueError:
    raise argparse.ArgumentTypeError("0 이상의 정수여야 합니다.") from None
  if value < 0:
    raise argparse.ArgumentTypeError("0 이상의 정수여야 합니다.")
  return value


def build_parser() -> argparse.ArgumentParser:
  parser = argparse.ArgumentParser(
    description="더라이어 Ep 3 실시간 좋아요 제목 + C안 쇼츠 하트 UI 썸네일 업데이터 (채널 전용 비공개 OAuth 계정)",
  )
  parser.add_argument("--preview-jpg", type=_non_negative_int, metavar="N",
                      help="오프라인 썸네일 샘플 생성 (0 units, 네트워크 없음)")
  parser.add_argument("--out", type=Path, metavar="PATH",
                      help="--preview-jpg 출력 경로 (기본 runs/ep03/sample_thumb_{N}.jpg) 또는 --dry-run 미리보기 경로")
  parser.add_argument("--video-id", metavar="ID", help="대상 영상 ID (없으면 EP03_VIDEO_ID 환경변수)")
  mode = parser.add_mutually_exclusive_group()
  mode.add_argument("--dry-run", action="store_true", help="읽기 전용 점검 (1 unit, 쓰기 0회) [기본값]")
  mode.add_argument("--apply", action="store_true", help="videos.update (+ thumbnails.set) 실제 반영")
  parser.add_argument("--title-only", action="store_true", help="thumbnails.set 생략 (제목만)")
  parser.add_argument("--skip-if-no-video-id", action="store_true",
                      help="영상 ID 가 없으면 안내 후 0 으로 종료 (Ep 3 업로드 전 CI 용)")
  loop_group = parser.add_mutually_exclusive_group()
  loop_group.add_argument("--adaptive", action="store_true",
                          help="적응형 다단계 루프 (Phase 1: 1분 / 2: 3분 / 3: 5분 / 4: 10분, 최대 240초 창)")
  loop_group.add_argument("--daemon", action="store_true",
                          help="로컬 상주 데몬 (3분→30분 계단식, 24시간 무제한)")
  loop_group.add_argument("--stepped", action="store_true",
                          help="클라우드 단발성 최대 6시간(5m→10m→15m→30m→1h→2h→3h→6h) 계단식 적응형 주기")
  parser.add_argument("--respect-schedule", action="store_true",
                      help="--stepped 전용: quota_state 의 last_check_epoch + next_poll_sec 미도래 시 API 0 units 스킵")
  parser.add_argument("--reset-stepped", action="store_true",
                      help="--stepped 전용: 완료 후 cloud_poll_step=0(5분/300초)으로 초기 리셋")
  parser.add_argument("--precheck-only", action="store_true",
                      help="Google SDK/API 호출 없이 스케줄·쿼터 사전 점검만 수행하고 종료 (GITHUB_OUTPUT 지원)")
  parser.add_argument("--poll-sec", type=int, default=DEFAULT_DAEMON_POLL_SEC,
                      help="--daemon 기본 읽기 주기(초, 기본 180)")
  return parser


def _write_github_output(key: str, value: str) -> None:
  gh_out = os.environ.get("GITHUB_OUTPUT", "").strip()
  if not gh_out:
    return
  try:
    with open(gh_out, "a", encoding="utf-8") as handle:
      handle.write(f"{key}={value}\n")
  except OSError:
    pass


def run_preview(like_count: int, out: Optional[Path]) -> int:
  out_path = out if out is not None else Path(f"runs/ep03/sample_thumb_{like_count}.jpg")
  if not out_path.is_absolute():
    out_path = (Path.cwd() / out_path) if out is not None else (STUDIO_ROOT / out_path)
  saved = render_like_thumbnail(like_count, out_path)
  with Image.open(saved) as image:
    size = image.size
  print(f"[preview] {saved} | {size[0]}×{size[1]} | {saved.stat().st_size:,} bytes | 0 API units")
  return 0


def main(argv: Optional[list] = None) -> int:
  parser = build_parser()
  args = parser.parse_args(argv)

  if args.preview_jpg is not None:
    if args.apply or args.dry_run or args.video_id or args.title_only or args.adaptive or args.daemon or args.stepped or args.precheck_only:
      parser.error("--preview-jpg 는 오프라인 전용이라 --video-id/--dry-run/--apply/--title-only/--adaptive/--daemon/--stepped 와 "
                   "함께 쓸 수 없습니다.")
    try:
      return run_preview(args.preview_jpg, args.out)
    except (OSError, ValueError, RuntimeError) as exc:
      print(f"[실패] 썸네일 생성 오류: {exc}")
      return 1

  video_id = (args.video_id or os.environ.get("EP03_VIDEO_ID", "")).strip()
  if not video_id:
    if args.skip_if_no_video_id:
      print("[skip] EP03_VIDEO_ID 가 비어 있습니다 (Ep 3 업로드 전). API 호출 없이 종료합니다.")
      _write_github_output("should_run", "false")
      return 0
    parser.error("--video-id 또는 EP03_VIDEO_ID 가 필요합니다.")
  if not VIDEO_ID_PATTERN.match(video_id):
    print("[실패] 영상 ID 형식이 올바르지 않습니다 (11자 영숫자/-/_).")
    return 1

  apply = bool(args.apply)
  adaptive = bool(args.adaptive)
  daemon = bool(args.daemon)
  stepped = bool(args.stepped)
  respect_schedule = bool(args.respect_schedule)
  reset_stepped = bool(args.reset_stepped)
  precheck_only = bool(args.precheck_only)

  if precheck_only:
    state_path = resolve_quota_state_path()
    quota_limit = resolve_quota_limit()
    now = time.time()
    state = load_quota_state(state_path, now)
    if reset_stepped:
      print("[precheck] --reset-stepped 요청 — 즉시 실행합니다.")
      _write_github_output("should_run", "true")
      return 0
    if respect_schedule:
      skip, reason = should_skip_stepped_run(state, video_id, now, quota_limit=quota_limit)
      print(f"[precheck] {reason}")
      _write_github_output("should_run", "false" if skip else "true")
      return 0
    if not quota_allows(state, COST_CHANNELS_LIST + COST_VIDEOS_LIST, quota_limit):
      eff_limit = min(int(quota_limit), HARD_MAX_DAILY_QUOTA)
      print(f"[precheck] 당일 Ep03 쿼터 한도 도달 ({state['units_used']}/{eff_limit}) — API 0 units 스킵")
      _write_github_output("should_run", "false")
      return 0
    print("[precheck] 실행 필요 — 진행합니다.")
    _write_github_output("should_run", "true")
    return 0

  print(f"[ep03] 모드: {'APPLY (실제 반영)' if apply else 'DRY-RUN (쓰기 0회)'}"
        f"{' + title-only' if args.title_only else ''}{' + adaptive' if adaptive else ''}"
        f"{' + daemon' if daemon else ''}{' + stepped' if stepped else ''}"
        f"{' + respect-schedule' if respect_schedule else ''} | video={video_id}")

  if daemon:
    try:
      from google.auth.exceptions import GoogleAuthError
      from googleapiclient.errors import HttpError
    except ImportError:
      print("[실패] google-api-python-client / google-auth 패키지가 필요합니다.")
      return 1
    try:
      template = get_title_template()
      format_target_title(1, template)
      quota_limit = resolve_quota_limit()
      state_path = resolve_quota_state_path()
      return run_local_daemon(
        youtube_service_context,
        video_id,
        apply=apply,
        title_only=args.title_only,
        template=template,
        quota_limit=quota_limit,
        state_path=state_path,
        thumb_conserve_threshold=resolve_thumb_conserve_threshold(),
        viral_pace_threshold=resolve_viral_pace_threshold(DEFAULT_DAEMON_VIRAL_PACE_THRESHOLD),
        max_pace_cooldown_sec=resolve_max_pace_cooldown_sec(DEFAULT_DAEMON_MAX_PACE_COOLDOWN_SEC),
        poll_sec=max(20, int(args.poll_sec)),
      )
    except (HttpError, GoogleAuthError, RuntimeError, ValueError, OSError) as exc:
      print(f"[실패] 데몬 시작 오류: {type(exc).__name__}")
      return 1

  with single_instance_lock() as acquired:
    if not acquired:
      print("[lock] 다른 ep03 실행이 진행 중입니다. 충돌을 피하기 위해 이번 실행은 건너뜁니다.")
      return 0

    # 사전 점검: 인증/라이브러리 로드 및 API 호출 전에 판단 (건너뛰면 0 units)
    state_path = resolve_quota_state_path()
    quota_limit = resolve_quota_limit()
    now = time.time()
    pre_state = load_quota_state(state_path, now)
    if adaptive:
      skip, reason = should_skip_adaptive_run(pre_state, video_id, now)
      print(f"[adaptive] {reason}")
      if skip:
        return 0
    if respect_schedule and not reset_stepped:
      skip, reason = should_skip_stepped_run(pre_state, video_id, now, quota_limit=quota_limit)
      print(f"[stepped] {reason}")
      if skip:
        return 0
    if not quota_allows(pre_state, COST_CHANNELS_LIST + COST_VIDEOS_LIST, quota_limit):
      eff_limit = min(int(quota_limit), HARD_MAX_DAILY_QUOTA)
      print(f"[쿼터 가드] 오늘 사용량 {pre_state['units_used']}/{eff_limit} units — API 호출 없이 종료합니다.")
      return 0

    try:
      from google.auth.exceptions import GoogleAuthError
      from googleapiclient.errors import HttpError
    except ImportError:
      print("[실패] google-api-python-client / google-auth 패키지가 필요합니다.")
      return 1

    try:
      template = get_title_template()
      format_target_title(0, template)  # 템플릿 사전 검증 (API 호출 전)
      if adaptive:
        result = run_adaptive_loop(
          youtube_service_context,
          video_id,
          apply=apply,
          title_only=args.title_only,
          template=template,
          quota_limit=quota_limit,
          state_path=state_path,
          thumb_conserve_threshold=resolve_thumb_conserve_threshold(),
          viral_pace_threshold=resolve_viral_pace_threshold(),
        )
      else:
        with youtube_service_context(state_path=state_path) as youtube:
          result = sync_video_like_state(
            youtube,
            video_id,
            apply=apply,
            title_only=args.title_only,
            template=template,
            quota_limit=quota_limit,
            state_path=state_path,
            preview_out=args.out,
            thumb_conserve_threshold=resolve_thumb_conserve_threshold(),
            viral_pace_threshold=resolve_viral_pace_threshold(),
            adaptive_cooldown=stepped,
            max_pace_cooldown_sec=resolve_max_pace_cooldown_sec(),
            cloud_stepped_poll=stepped,
            reset_stepped=reset_stepped,
          )
    except HttpError as exc:
      if is_quota_exceeded_http_error(exc):
        _mark_quota_exhausted(state_path, load_quota_state(state_path), {})
        return 0
      # 응답 본문/헤더에는 민감 정보가 있을 수 있어 상태 코드만 출력
      print(f"[실패] YouTube API 오류 (HTTP {_http_status(exc)}). 응답 본문은 출력하지 않습니다.")
      return 1
    except GoogleAuthError as exc:
      print(f"[실패] 인증 오류 ({type(exc).__name__}). 토큰 갱신이 필요할 수 있습니다.")
      return 1
    except (RuntimeError, ValueError, OSError) as exc:
      print(f"[실패] {exc}")
      return 1

  ok_statuses = ("no_change", "dry_run", "write_cooldown", "applied", "quota_blocked")
  return 0 if result.get("status") in ok_statuses else 1


if __name__ == "__main__":
  sys.exit(main())
