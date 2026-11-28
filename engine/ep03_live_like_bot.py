#!/usr/bin/env python3
"""
yt-meta-sync Ep 3 — 실시간 좋아요 수 제목 + 다크 시네마 썸네일 자동 업데이터.

계정 범위: owner-account 전용 (engine/yt_auth.py 재사용)

사용법:
  # 오프라인 썸네일 샘플 (0 units, 네트워크 없음)
  .venv/bin/python engine/ep03_live_like_bot.py --preview-jpg 15 --out runs/ep03/sample_thumb_15.jpg

  # 읽기 전용 점검 (videos.list 1 unit, 쓰기 0회) [기본값]
  .venv/bin/python engine/ep03_live_like_bot.py --video-id <ID> --dry-run

  # 실제 반영 (제목 50 units + 썸네일 50 units)
  .venv/bin/python engine/ep03_live_like_bot.py --video-id <ID> --apply [--title-only]

인증 모드:
  - 클라우드(GitHub Actions): YT_TOKEN_JSON(+선택 YT_CLIENT_SECRET_JSON) 환경변수 → 0o700 임시 디렉터리의
    0o600 파일로 기록 → 비대화형 인증 → finally 에서 반드시 삭제
  - 로컬: .secrets/yt_client_secret.json + .secrets/yt_token.json (yt_auth 기본 경로)

쿼터 가드:
  - videos.list 1 / videos.update 50 / thumbnails.set 50 units
  - 일일 누적 사용량을 상태 파일(runs/ep03/quota_state.json)에 PT 날짜 기준으로 기록하고
    units_used + 예정 units 가 한도(YT_DAILY_QUOTA_LIMIT, 기본 9,000, 하드 상한 10,000)를 넘으면 호출하지 않는다.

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
import sys
import tempfile
from contextlib import contextmanager
from datetime import datetime, timedelta, timezone
from functools import lru_cache
from pathlib import Path
from typing import Any, Dict, Iterator, Optional, Tuple

try:
  import fcntl  # POSIX 전용 (macOS / Linux)
except ImportError:  # pragma: no cover - Windows 는 지원 대상 아님
  fcntl = None  # type: ignore[assignment]

from PIL import Image, ImageChops, ImageDraw, ImageFont

# ---------------------------------------------------------------------------
# 경로 및 상수
# ---------------------------------------------------------------------------

ENGINE_DIR = Path(__file__).resolve().parent
STUDIO_ROOT = ENGINE_DIR.parent
FONT_DIR = STUDIO_ROOT / "video/public/fonts"

DEFAULT_TITLE_TEMPLATE = "이 영상의 좋아요는 {like_count:,}개입니다. #shorts"
MAX_TITLE_LENGTH = 100

COST_VIDEOS_LIST = 1
COST_VIDEOS_UPDATE = 50
COST_THUMBNAILS_SET = 50
HARD_MAX_DAILY_QUOTA = 10000
DEFAULT_DAILY_QUOTA_LIMIT = 9000

LOCK_PATH = Path(tempfile.gettempdir()) / "yt_meta_sync.lock"
DEFAULT_QUOTA_STATE_REL = "runs/ep03/quota_state.json"
QUOTA_TIMEZONE = "America/Los_Angeles"  # YouTube 쿼터는 태평양 시간 자정에 초기화

# YouTube 영상 ID 형식 (11자, URL-safe base64 문자)
VIDEO_ID_PATTERN = re.compile(r"^[A-Za-z0-9_-]{11}$")
# 제목에 넣으면 안 되는 제어 문자 (개행 포함)
CONTROL_CHARS_PATTERN = re.compile(r"[\x00-\x1f\x7f-\x9f  ]")

# --- 썸네일 사양 ---
CANVAS_SIZE = (1080, 1920)
JPEG_MAX_BYTES = 1_500_000
JPEG_QUALITY_STEPS = (92, 88, 84, 80, 76, 72)  # 92 → 88 → 84 → 80 (76/72 는 최후 안전망)

SAFE_TOP = 340
SAFE_BOTTOM = 1460
SAFE_MARGIN_X = 90
HERO_MAX_WIDTH = 860
HERO_START_SIZE = 280
HERO_MIN_SIZE = 64
HERO_SIZE_STEP = 4

COLOR_EDGE = (0x08, 0x08, 0x0A)       # 옵시디언 외곽
COLOR_CORE = (0x16, 0x04, 0x06)       # 다크 크림슨-차콜 코어 글로우
COLOR_LETTERBOX = (0x00, 0x00, 0x00)
COLOR_HAIRLINE = (0x1E, 0x1E, 0x22)
COLOR_BRACKET = (0x8A, 0x12, 0x1B)
COLOR_BRACKET_DIM = (0x6B, 0x0F, 0x16)
COLOR_OFFWHITE = (0xEA, 0xEC, 0xEF)
COLOR_WHITE = (0xFF, 0xFF, 0xFF)
COLOR_CRIMSON = (0xE5, 0x09, 0x14)    # Blood Crimson
COLOR_HERO_SHADOW = (0x4A, 0x07, 0x0C)

LETTERBOX_HEIGHT = 150
HERO_SHADOW_OFFSET = 8
GRAIN_SEED = 20260303  # 결정적 그레인 (같은 입력 → 같은 출력)

SERIF_VF = "NotoSerifKR-VF.ttf"
SERIF_FALLBACK = "NanumMyeongjo-Bold.ttf"
DISPLAY_FONT = "Pretendard-Black.otf"

try:
  _BICUBIC = Image.Resampling.BICUBIC  # Pillow >= 9.1
except AttributeError:  # pragma: no cover
  _BICUBIC = Image.BICUBIC  # type: ignore[attr-defined]


# ---------------------------------------------------------------------------
# 폰트
# ---------------------------------------------------------------------------


def _font_path(name: str) -> Path:
  path = FONT_DIR / name
  if not path.is_file():
    raise FileNotFoundError(f"폰트 파일이 없습니다: {path}")
  return path


@lru_cache(maxsize=64)
def load_serif_font(size: int, weight: int) -> ImageFont.FreeTypeFont:
  """NotoSerifKR-VF 를 지정 굵기로 로드한다.

  Pillow 는 이 가변 폰트를 기본 200(ExtraLight)으로 렌더링하므로 반드시 wght 축을 명시한다.
  가변 폰트 미지원(FreeType 빌드) 등으로 실패하면 NanumMyeongjo-Bold 로 대체한다.
  """
  try:
    font = ImageFont.truetype(str(_font_path(SERIF_VF)), size)
    font.set_variation_by_axes([weight])
    return font
  except (AttributeError, OSError, ValueError):
    return ImageFont.truetype(str(_font_path(SERIF_FALLBACK)), size)


@lru_cache(maxsize=128)
def load_display_font(size: int) -> ImageFont.FreeTypeFont:
  return ImageFont.truetype(str(_font_path(DISPLAY_FONT)), size)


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


def fit_hero_font(draw: ImageDraw.ImageDraw, text: str) -> ImageFont.FreeTypeFont:
  """280px 부터 4px 씩 줄여 잉크 폭이 860px 이하가 되는 첫 크기를 찾는다 (최소 64px)."""
  size = HERO_START_SIZE
  while True:
    font = load_display_font(size)
    _, _, width, _ = _text_box(draw, text, font)
    if width <= HERO_MAX_WIDTH or size <= HERO_MIN_SIZE:
      return font
    size = max(HERO_MIN_SIZE, size - HERO_SIZE_STEP)


# ---------------------------------------------------------------------------
# 배경 (비네트 + 35mm 그레인)
# ---------------------------------------------------------------------------


def _smoothstep(value: float) -> float:
  value = min(1.0, max(0.0, value))
  return value * value * (3.0 - 2.0 * value)


@lru_cache(maxsize=1)
def _vignette_background() -> Image.Image:
  """135×240 저해상도에서 타원형 비네트를 계산한 뒤 BICUBIC 으로 1080×1920 확대 (numpy 불필요)."""
  low_w, low_h = 135, 240
  center_x, center_y = 0.5, 0.47
  radius_x, radius_y = 0.78, 0.50
  pixels = []
  for y in range(low_h):
    ny = ((y + 0.5) / low_h - center_y) / radius_y
    for x in range(low_w):
      nx = ((x + 0.5) / low_w - center_x) / radius_x
      dist = math.sqrt(nx * nx + ny * ny)
      glow = (1.0 - _smoothstep(dist)) ** 1.4
      pixels.append(tuple(round(e + (c - e) * glow) for e, c in zip(COLOR_EDGE, COLOR_CORE)))
  low = Image.new("RGB", (low_w, low_h))
  low.putdata(pixels)
  return low.resize(CANVAS_SIZE, _BICUBIC)


@lru_cache(maxsize=1)
def _grain_layers() -> Tuple[Image.Image, Image.Image]:
  """결정적 단색 그레인 (밝게/어둡게 두 레이어). 평균이 0 이라 배경 톤을 들뜨게 하지 않는다."""
  patch_w, patch_h = 270, 480
  rng = random.Random(GRAIN_SEED)
  light = bytearray(patch_w * patch_h)
  dark = bytearray(patch_w * patch_h)
  for i in range(patch_w * patch_h):
    noise = max(-12, min(12, int(round(rng.gauss(0.0, 4.5)))))
    if noise > 0:
      light[i] = noise
    elif noise < 0:
      dark[i] = -noise

  def _tile(raw: bytearray) -> Image.Image:
    # 2배 확대로 35mm 특유의 덩어리진 입자감 → 2×2 타일링으로 전체 캔버스 채움
    patch = Image.frombytes("L", (patch_w, patch_h), bytes(raw)).resize((patch_w * 2, patch_h * 2), _BICUBIC)
    full = Image.new("L", CANVAS_SIZE)
    for ty in range(0, CANVAS_SIZE[1], patch.height):
      for tx in range(0, CANVAS_SIZE[0], patch.width):
        full.paste(patch, (tx, ty))
    return Image.merge("RGB", (full, full, full))

  return _tile(light), _tile(dark)


def _draw_frame(draw: ImageDraw.ImageDraw) -> None:
  """시네마 레터박스 + 감시 카메라풍 0px 코너 브래킷."""
  width, height = CANVAS_SIZE
  # 상/하단 순흑 레터박스 + 1px 헤어라인
  draw.rectangle((0, 0, width - 1, LETTERBOX_HEIGHT - 1), fill=COLOR_LETTERBOX)
  draw.rectangle((0, height - LETTERBOX_HEIGHT, width - 1, height - 1), fill=COLOR_LETTERBOX)
  draw.line((0, LETTERBOX_HEIGHT, width - 1, LETTERBOX_HEIGHT), fill=COLOR_HAIRLINE, width=1)
  draw.line((0, height - LETTERBOX_HEIGHT - 1, width - 1, height - LETTERBOX_HEIGHT - 1), fill=COLOR_HAIRLINE, width=1)

  # 세이프존을 감싸는 [  ] 브래킷 (바깥 진한 크림슨 + 안쪽 1px 어두운 크림슨 이중선)
  left, right = SAFE_MARGIN_X, width - SAFE_MARGIN_X - 1
  top, bottom = SAFE_TOP - 24, SAFE_BOTTOM + 24
  arm, thick = 64, 5
  for cx, cy, dx, dy in (
    (left, top, 1, 1),
    (right, top, -1, 1),
    (left, bottom, 1, -1),
    (right, bottom, -1, -1),
  ):
    # 가로 팔
    x_end = cx + dx * (arm - 1)
    y_end = cy + dy * (thick - 1)
    draw.rectangle((min(cx, x_end), min(cy, y_end), max(cx, x_end), max(cy, y_end)), fill=COLOR_BRACKET)
    # 세로 팔
    x_end = cx + dx * (thick - 1)
    y_end = cy + dy * (arm - 1)
    draw.rectangle((min(cx, x_end), min(cy, y_end), max(cx, x_end), max(cy, y_end)), fill=COLOR_BRACKET)
    # 안쪽 1px 보조선
    ix, iy = cx + dx * (thick + 4), cy + dy * (thick + 4)
    draw.line((ix, iy, ix + dx * (arm - thick - 18), iy), fill=COLOR_BRACKET_DIM, width=1)
    draw.line((ix, iy, ix, iy + dy * (arm - thick - 18)), fill=COLOR_BRACKET_DIM, width=1)


# ---------------------------------------------------------------------------
# 썸네일 렌더링
# ---------------------------------------------------------------------------


def _encode_jpeg(image: Image.Image) -> bytes:
  """quality 92 부터 단계적으로 낮춰 1.5MB 미만이 되는 첫 결과를 반환한다."""
  for quality in JPEG_QUALITY_STEPS:
    buffer = io.BytesIO()
    image.save(buffer, format="JPEG", quality=quality, optimize=True, progressive=True)
    data = buffer.getvalue()
    if len(data) < JPEG_MAX_BYTES:
      return data
  raise RuntimeError("썸네일 JPEG 가 최저 품질에서도 1.5MB 이상입니다.")


def render_like_thumbnail(like_count: int, out_path: Path) -> Path:
  """좋아요 수를 담은 1080×1920 다크 시네마 JPG 썸네일을 만든다."""
  if isinstance(like_count, bool) or not isinstance(like_count, int) or like_count < 0:
    raise ValueError("like_count 는 0 이상의 정수여야 합니다.")
  out_path = Path(out_path)

  # 1) 배경: 비네트 + 그레인
  light, dark = _grain_layers()
  canvas = ImageChops.subtract(ImageChops.add(_vignette_background(), light), dark)
  draw = ImageDraw.Draw(canvas)

  # 2) 프레임: 레터박스 + 코너 브래킷
  _draw_frame(draw)

  # 3) 타이포그래피 측정
  width = CANVAS_SIZE[0]
  top_text = "이 영상의 좋아요는"
  hero_text = f"{like_count:,}개"
  stamp_text = "입니다."

  top_font = load_serif_font(66, 700)
  hero_font = fit_hero_font(draw, hero_text)
  stamp_font = load_serif_font(74, 800)

  _, _, top_w, top_h = _text_box(draw, top_text, top_font)
  _, _, hero_w, hero_h = _text_box(draw, hero_text, hero_font)
  _, _, stamp_w, stamp_h = _text_box(draw, stamp_text, stamp_font)

  divider_w, divider_h = 140, 4
  gap_top_divider, gap_divider_hero, gap_hero_stamp = 36, 64, 84
  stamp_pad_x, stamp_pad_y = 56, 28
  stamp_box_w = stamp_w + stamp_pad_x * 2
  stamp_box_h = stamp_h + stamp_pad_y * 2

  total_h = (
    top_h + gap_top_divider + divider_h + gap_divider_hero
    + hero_h + HERO_SHADOW_OFFSET + gap_hero_stamp + stamp_box_h
  )
  # 세이프존(340..1460) 정중앙에 블록 전체를 배치
  y = SAFE_TOP + max(0, (SAFE_BOTTOM - SAFE_TOP - total_h) // 2)

  # 4) 상단 문구 (세리프 700, 오프화이트)
  _draw_text_ink_at(draw, (width - top_w) / 2, y, top_text, top_font, COLOR_OFFWHITE)
  y += top_h + gap_top_divider

  # 5) 크림슨 헤어라인 디바이더
  divider_left = (width - divider_w) // 2
  draw.rectangle((divider_left, y, divider_left + divider_w - 1, y + divider_h - 1), fill=COLOR_CRIMSON)
  y += divider_h + gap_divider_hero

  # 6) 히어로 숫자 (크림슨 하드 섀도 + 순백)
  hero_left = (width - hero_w - HERO_SHADOW_OFFSET) / 2
  _draw_text_ink_at(
    draw, hero_left + HERO_SHADOW_OFFSET, y + HERO_SHADOW_OFFSET, hero_text, hero_font, COLOR_HERO_SHADOW
  )
  _draw_text_ink_at(draw, hero_left, y, hero_text, hero_font, COLOR_WHITE)
  y += hero_h + HERO_SHADOW_OFFSET + gap_hero_stamp

  # 7) 하단 Blood Crimson 0px 스탬프 + 순백 세리프 800
  box_left = (width - stamp_box_w) // 2
  draw.rectangle((box_left, y, box_left + stamp_box_w - 1, y + stamp_box_h - 1), fill=COLOR_CRIMSON)
  _draw_text_ink_at(
    draw, box_left + (stamp_box_w - stamp_w) / 2, y + (stamp_box_h - stamp_h) / 2, stamp_text, stamp_font, COLOR_WHITE
  )

  # 8) JPEG 인코딩 (1.5MB 미만 보장) → 원자적 저장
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


def quota_today() -> str:
  """YouTube 쿼터 기준일 (태평양 시간). zoneinfo 를 못 쓰면 UTC-8 고정 오프셋."""
  try:
    from zoneinfo import ZoneInfo

    return datetime.now(ZoneInfo(QUOTA_TIMEZONE)).date().isoformat()
  except Exception:  # zoneinfo/tzdata 없음
    return datetime.now(timezone(timedelta(hours=-8))).date().isoformat()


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
  fallback = Path(tempfile.gettempdir()) / "yt_meta_sync_quota.json"
  print(f"[경고] 쿼터 상태 경로에 쓸 수 없어 임시 경로를 사용합니다: {fallback}")
  return fallback


def load_quota_state(path: Path) -> Dict[str, Any]:
  """상태를 읽는다. 날짜가 바뀌었으면 units_used 만 0 으로 초기화하고 last_* 값은 유지한다."""
  today = quota_today()
  state: Dict[str, Any] = {
    "date": today,
    "units_used": 0,
    "last_like_count": None,
    "last_title": None,
    "last_video_id": None,
  }
  try:
    with Path(path).open("r", encoding="utf-8") as handle:
      saved = json.load(handle)
  except (OSError, json.JSONDecodeError, UnicodeDecodeError):
    return state
  if not isinstance(saved, dict):
    return state
  for key in ("last_like_count", "last_title", "last_video_id"):
    if key in saved:
      state[key] = saved[key]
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
  """yt_auth.get_quota_limit() 를 사용하되 하드 상한 10,000 을 한 번 더 강제한다."""
  yt_auth = _import_yt_auth()
  return min(int(yt_auth.get_quota_limit()), HARD_MAX_DAILY_QUOTA)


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


@contextmanager
def youtube_service_context() -> Iterator[Any]:
  """인증된 YouTube 서비스를 제공한다. 클라우드 모드의 임시 시크릿 파일은 finally 에서 반드시 삭제한다."""
  yt_auth = _import_yt_auth()
  token_json = os.environ.get("YT_TOKEN_JSON", "")
  if not token_json.strip():
    print("[auth] 로컬 모드 (.secrets 토큰, 비대화형)")
    yield yt_auth.get_youtube_service(interactive=False)
    return

  print("[auth] 클라우드 모드 (YT_TOKEN_JSON, 비대화형)")
  tmp_dir = tempfile.mkdtemp(prefix="yt_sync_")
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

    yield yt_auth.get_youtube_service(
      interactive=False,
      client_secret_path=secret_path,
      token_path=token_path,
    )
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
) -> Dict[str, Any]:
  """좋아요 수를 읽어 제목/썸네일을 동기화한다. 결과 요약 dict 를 반환한다.

  status: no_change | dry_run | applied | quota_blocked
  """
  dry_run = not apply
  state_file = Path(state_path) if state_path is not None else resolve_quota_state_path()
  state = load_quota_state(state_file)
  limit = min(int(quota_limit), HARD_MAX_DAILY_QUOTA)
  result: Dict[str, Any] = {
    "status": None,
    "video_id": video_id,
    "like_count": None,
    "units_used_this_run": 0,
    "writes": 0,
    "thumbnail_updated": False,
  }

  # 1) videos.list (1 unit) — 호출 전 쿼터 확인
  if not quota_allows(state, COST_VIDEOS_LIST, limit):
    print(f"[쿼터 가드] 오늘 사용량 {state['units_used']}/{limit} units — videos.list 도 호출하지 않습니다.")
    result["status"] = "quota_blocked"
    return result
  try:
    response = youtube.videos().list(part="snippet,statistics,processingDetails", id=video_id).execute()
  finally:
    charge_quota(state_file, state, COST_VIDEOS_LIST)
    result["units_used_this_run"] += COST_VIDEOS_LIST

  # 2) 응답 검증
  items = response.get("items") or []
  if not items:
    raise RuntimeError("영상을 찾지 못했습니다. video ID 와 인증 계정(owner-account) 소유 여부를 확인하세요.")
  item = items[0]
  snippet = item.get("snippet") or {}
  statistics = item.get("statistics") or {}
  if "likeCount" not in statistics:
    raise RuntimeError("likeCount 를 읽을 수 없습니다 (좋아요 수 비공개 여부를 확인하세요).")
  try:
    like_count = int(statistics["likeCount"])
  except (TypeError, ValueError):
    raise RuntimeError("likeCount 값이 정수가 아닙니다.") from None
  if like_count < 0:
    raise RuntimeError("likeCount 값이 음수입니다.")
  result["like_count"] = like_count

  # 3) 목표 제목
  target_title = format_target_title(like_count, template)
  current_title = snippet.get("title", "")

  # 4) 변경 없음 → 즉시 종료
  if current_title == target_title:
    print(f"[No change] likeCount={like_count:,} | 제목 동일 | 1 unit 사용, 쓰기 0회 "
          f"(오늘 {state['units_used']}/{limit})")
    state.update(last_like_count=like_count, last_title=current_title, last_video_id=video_id)
    save_quota_state(state_file, state)
    result["status"] = "no_change"
    return result

  # 5) 처리 상태 확인 — succeeded 가 아니면 thumbnails.set 금지
  processing_status = (item.get("processingDetails") or {}).get("processingStatus")
  thumb_eligible = processing_status == "succeeded" and not title_only
  if processing_status != "succeeded":
    print(f"[안전 경고] processingStatus={processing_status!r} — 처리 완료 전에는 thumbnails.set 을 건너뜁니다.")

  # 6) dry-run: 쓰기 0회
  if dry_run:
    print("[dry-run] 쓰기 호출 없음 (videos.update / thumbnails.set 0회)")
    print(f"  현재 제목     : {current_title}")
    print(f"  목표 제목     : {target_title}")
    print(f"  likeCount     : {like_count:,}")
    print(f"  processing    : {processing_status}")
    print(f"  썸네일 갱신   : {'예정' if thumb_eligible else '건너뜀'}"
          f"{' (--title-only)' if title_only else ''}")
    planned = COST_VIDEOS_UPDATE + (COST_THUMBNAILS_SET if thumb_eligible else 0)
    print(f"  --apply 예상  : {planned} units (오늘 {state['units_used']}/{limit})")
    if preview_out is not None:
      saved = render_like_thumbnail(like_count, Path(preview_out))
      print(f"  미리보기 JPG  : {saved}")
    result["status"] = "dry_run"
    return result

  # 7) apply: 쓰기 쿼터 재확인 (썸네일 불가 시 제목만으로 강등)
  if thumb_eligible and not quota_allows(state, COST_VIDEOS_UPDATE + COST_THUMBNAILS_SET, limit):
    print("[쿼터 가드] 썸네일까지 반영할 쿼터가 부족해 제목만 업데이트합니다.")
    thumb_eligible = False
  if not quota_allows(state, COST_VIDEOS_UPDATE, limit):
    print(f"[쿼터 가드] 오늘 사용량 {state['units_used']}/{limit} units — 쓰기 호출을 건너뜁니다.")
    result["status"] = "quota_blocked"
    return result

  updated_snippet = _build_updated_snippet(snippet, target_title)

  # 썸네일은 쓰기 전에 미리 렌더링 (폰트 누락 등 실패 시 제목만 반영)
  tmp_jpg: Optional[Path] = None
  try:
    if thumb_eligible:
      fd, tmp_name = tempfile.mkstemp(prefix="yt_thumb_", suffix=".jpg")
      os.close(fd)
      tmp_jpg = Path(tmp_name)
      try:
        render_like_thumbnail(like_count, tmp_jpg)
      except (OSError, ValueError, RuntimeError) as exc:
        print(f"[경고] 썸네일 렌더링 실패로 제목만 업데이트합니다: {type(exc).__name__}")
        thumb_eligible = False

    # videos.update (50 units)
    try:
      youtube.videos().update(part="snippet", body={"id": video_id, "snippet": updated_snippet}).execute()
    finally:
      charge_quota(state_file, state, COST_VIDEOS_UPDATE)
      result["units_used_this_run"] += COST_VIDEOS_UPDATE
    result["writes"] += 1
    state.update(last_like_count=like_count, last_title=target_title, last_video_id=video_id)
    save_quota_state(state_file, state)
    print(f"[apply] 제목 업데이트 완료: {current_title!r} → {target_title!r}")

    # thumbnails.set (50 units)
    if thumb_eligible and tmp_jpg is not None:
      from googleapiclient.http import MediaFileUpload

      try:
        youtube.thumbnails().set(
          videoId=video_id,
          media_body=MediaFileUpload(str(tmp_jpg), mimetype="image/jpeg"),
        ).execute()
      finally:
        charge_quota(state_file, state, COST_THUMBNAILS_SET)
        result["units_used_this_run"] += COST_THUMBNAILS_SET
      result["writes"] += 1
      result["thumbnail_updated"] = True
      print(f"[apply] 썸네일 업데이트 완료 (likeCount={like_count:,})")
  finally:
    if tmp_jpg is not None:
      try:
        tmp_jpg.unlink()
      except OSError:
        pass

  print(f"[apply] 이번 실행 {result['units_used_this_run']} units, 쓰기 {result['writes']}회 "
        f"(오늘 {state['units_used']}/{limit})")
  result["status"] = "applied"
  return result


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
    description="yt-meta-sync Ep 3 실시간 좋아요 제목 + 다크 시네마 썸네일 업데이터 (owner-account 전용)",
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
  return parser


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
    if args.apply or args.dry_run or args.video_id or args.title_only:
      parser.error("--preview-jpg 는 오프라인 전용이라 --video-id/--dry-run/--apply/--title-only 와 함께 쓸 수 없습니다.")
    try:
      return run_preview(args.preview_jpg, args.out)
    except (OSError, ValueError, RuntimeError) as exc:
      print(f"[실패] 썸네일 생성 오류: {exc}")
      return 1

  video_id = (args.video_id or os.environ.get("EP03_VIDEO_ID", "")).strip()
  if not video_id:
    if args.skip_if_no_video_id:
      print("[skip] EP03_VIDEO_ID 가 비어 있습니다 (Ep 3 업로드 전). API 호출 없이 종료합니다.")
      return 0
    parser.error("--video-id 또는 EP03_VIDEO_ID 가 필요합니다.")
  if not VIDEO_ID_PATTERN.match(video_id):
    print("[실패] 영상 ID 형식이 올바르지 않습니다 (11자 영숫자/-/_).")
    return 1

  apply = bool(args.apply)
  print(f"[ep03] 모드: {'APPLY (실제 반영)' if apply else 'DRY-RUN (쓰기 0회)'}"
        f"{' + title-only' if args.title_only else ''} | video={video_id}")

  with single_instance_lock() as acquired:
    if not acquired:
      print("[lock] 다른 ep03 실행이 진행 중입니다. 충돌을 피하기 위해 이번 실행은 건너뜁니다.")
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
      quota_limit = resolve_quota_limit()
      state_path = resolve_quota_state_path()
      with youtube_service_context() as youtube:
        result = sync_video_like_state(
          youtube,
          video_id,
          apply=apply,
          title_only=args.title_only,
          template=template,
          quota_limit=quota_limit,
          state_path=state_path,
          preview_out=args.out,
        )
    except HttpError as exc:
      # 응답 본문/헤더에는 민감 정보가 있을 수 있어 상태 코드만 출력
      print(f"[실패] YouTube API 오류 (HTTP {_http_status(exc)}). 응답 본문은 출력하지 않습니다.")
      return 1
    except GoogleAuthError as exc:
      print(f"[실패] 인증 오류 ({type(exc).__name__}). 토큰 갱신이 필요할 수 있습니다.")
      return 1
    except (RuntimeError, ValueError, OSError) as exc:
      print(f"[실패] {exc}")
      return 1

  return 0 if result.get("status") in ("no_change", "dry_run", "applied", "quota_blocked") else 1


if __name__ == "__main__":
  sys.exit(main())
