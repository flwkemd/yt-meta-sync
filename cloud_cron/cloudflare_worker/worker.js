/**
 * 더라이어(@theliarkr) 24/7 MacBook-OFF 독립 클라우드 스케줄러 — Cloudflare Workers
 *
 * 배포(1회):
 *   npx wrangler login
 *   npx wrangler secret put GH_PAT   # flwkemd/yt-meta-sync Actions Read&Write Fine-grained PAT
 *   npx wrangler deploy
 */
const REPO = "flwkemd/yt-meta-sync";

async function dispatchWorkflow(env, workflowFile, inputs) {
  const url = `https://api.github.com/repos/${REPO}/actions/workflows/${workflowFile}/dispatches`;
  const resp = await fetch(url, {
    method: "POST",
    headers: {
      Accept: "application/vnd.github+json",
      Authorization: `Bearer ${env.GH_PAT}`,
      "X-GitHub-Api-Version": "2022-11-28",
      "Content-Type": "application/json",
      "User-Agent": "theliar-cf-cron/2.0",
    },
    body: JSON.stringify({ ref: "main", inputs }),
  });
  if (!resp.ok) {
    throw new Error(`GitHub dispatch ${workflowFile} failed: HTTP ${resp.status}`);
  }
}

export default {
  async scheduled(event, env, ctx) {
    // 00/15/30/45 정각에는 Cloudflare 가 두 cron 식을 각각 별도 이벤트(event.cron)로 호출하므로 상호 중복되지 않는다.
    const cron = event.cron || "";
    const tasks = [];
    if (cron === "0,15,30,45 * * * *") {
      tasks.push(dispatchWorkflow(env, "ep08_throne_thumb.yml", { mode: "apply", force: "false" }));
    } else if (cron === "*/5 * * * *") {
      tasks.push(dispatchWorkflow(env, "ep03_live_like.yml", { mode: "apply", respect_schedule: "true" }));
    } else {
      // 수동 테스트 등 cron 미지정 이벤트일 때만 현재 KST 분 기준으로 중복 없이 1회 분기
      const minuteUtc = new Date(event.scheduledTime || Date.now()).getUTCMinutes();
      tasks.push(dispatchWorkflow(env, "ep03_live_like.yml", { mode: "apply", respect_schedule: "true" }));
      if (minuteUtc % 15 === 0) {
        tasks.push(dispatchWorkflow(env, "ep08_throne_thumb.yml", { mode: "apply", force: "false" }));
      }
    }
    ctx.waitUntil(Promise.all(tasks));
  },

  async fetch() {
    return new Response("theliar cloud cron active", { status: 200 });
  },
};
