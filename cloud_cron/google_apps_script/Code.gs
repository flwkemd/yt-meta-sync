/**
 * 더라이어(@theliarkr) 24/7 MacBook-OFF 독립 클라우드 스케줄러 — Google Apps Script (완제품)
 *
 * 특징 (기존 minute % 15 방식의 지터 누락 버그 해결):
 * - 1분 트리거(doTick) 1개만 등록하면 내부 PropertiesService 슬롯 잠금으로:
 *   1) Ep08: 매 15분 정각 슬롯(Math.floor(nowMs / 900000))당 정확히 1회 발화
 *      (Apps Script 가 15:00:40 이나 15:01:10 에 깨어나도 해당 정각 슬롯을 절대 누락하지 않음)
 *   2) Ep03: 직전 발화 후 270초(5분 주기 + GAS 1분 지터 여유) 경과 시마다 발화 (클라우드 precheck 가 5m→10m→15m→30m→1h→2h→3h→6h 제어)
 *
 * 설치(1회):
 * 1) https://script.google.com → 새 프로젝트 생성 후 본 코드 붙여넣기
 * 2) 프로젝트 설정 → 스크립트 속성 → 속성 추가: GH_PAT = <flwkemd/yt-meta-sync Actions R/W Fine-grained PAT>
 * 3) 상단 함수 선택 `installTriggers` → 실행 (권한 허용 1회)
 */
const GH_REPO = 'flwkemd/yt-meta-sync';

function _ghDispatch(workflowFile, inputs) {
  const pat = PropertiesService.getScriptProperties().getProperty('GH_PAT');
  if (!pat) throw new Error('GH_PAT script property missing');
  const url = 'https://api.github.com/repos/' + GH_REPO + '/actions/workflows/' + workflowFile + '/dispatches';
  const resp = UrlFetchApp.fetch(url, {
    method: 'post',
    contentType: 'application/json',
    muteHttpExceptions: true,
    headers: {
      Accept: 'application/vnd.github+json',
      Authorization: 'Bearer ' + pat,
      'X-GitHub-Api-Version': '2022-11-28',
    },
    payload: JSON.stringify({ ref: 'main', inputs: inputs }),
  });
  const code = resp.getResponseCode();
  if (code < 200 || code >= 300) {
    throw new Error(workflowFile + ' dispatch HTTP ' + code);
  }
}

function doTick() {
  const lock = LockService.getScriptLock();
  if (!lock.tryLock(10000)) return;
  try {
    const props = PropertiesService.getScriptProperties();
    const nowSec = Math.floor(Date.now() / 1000);

    // 1) Ep08: 15분 정각 슬롯 (900초 단위) — 슬롯이 바뀌면 즉시 1회 발화 (지터 누락 0%)
    const currentSlot = Math.floor(nowSec / 900);
    const lastSlot = Number(props.getProperty('EP08_LAST_SLOT') || '0');
    if (currentSlot > lastSlot) {
      _ghDispatch('ep08_throne_thumb.yml', { mode: 'apply', force: 'false' });
      props.setProperty('EP08_LAST_SLOT', String(currentSlot));
    }

    // 2) Ep03: 시계 정각 무관 5분(270초+GAS 1분 지터 여유) 간격 체크 → 클라우드 precheck 가 5m→6h 제어
    const lastEp03 = Number(props.getProperty('EP03_LAST_EPOCH') || '0');
    if (nowSec - lastEp03 >= 270) {
      _ghDispatch('ep03_live_like.yml', { mode: 'apply', respect_schedule: 'true' });
      props.setProperty('EP03_LAST_EPOCH', String(nowSec));
    }
  } finally {
    lock.releaseLock();
  }
}

function installTriggers() {
  for (const trig of ScriptApp.getProjectTriggers()) {
    if (trig.getHandlerFunction() === 'doTick') {
      ScriptApp.deleteTrigger(trig);
    }
  }
  ScriptApp.newTrigger('doTick').timeBased().everyMinutes(1).create();
  doTick();
}
