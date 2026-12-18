/**
 * Unsolved Science — External Cron Heartbeat (Cloudflare Worker, free tier).
 *
 * GitHub Actions throttles or drops high-frequency `schedule` triggers on busy
 * public repositories. This Worker runs every 15 minutes (96 invocations/day vs.
 * Cloudflare's 100,000/day free-tier limit), checks GitHub's rate limit, and
 * dispatches `auto-merge-submissions.yml` and `live-counter.yml` via
 * `workflow_dispatch`.
 *
 * Required Worker secret:
 *   GITHUB_DISPATCH_TOKEN — fine-grained PAT scoped ONLY to this repository
 *                           with Actions: Read and write (no contents write).
 */

const DEFAULT_REPO = "Okidoki9903/unsolved-science";
const DEFAULT_REF = "main";
const DEFAULT_MIN_RATE_LIMIT = 300;
const DEFAULT_WORKFLOWS = ["auto-merge-submissions.yml", "live-counter.yml"];
const API_BASE = "https://api.github.com";

function parseWorkflows(raw) {
  if (!raw || typeof raw !== "string") return DEFAULT_WORKFLOWS;
  const list = raw
    .split(",")
    .map((s) => s.trim())
    .filter(Boolean);
  return list.length > 0 ? list : DEFAULT_WORKFLOWS;
}

function githubHeaders(token) {
  return {
    Authorization: `Bearer ${token}`,
    Accept: "application/vnd.github+json",
    "X-GitHub-Api-Version": "2022-11-28",
    "User-Agent": "unsolved-science-heartbeat/1.0",
  };
}

export async function checkRateLimit(token, minRemaining, fetchImpl = fetch) {
  const resp = await fetchImpl(`${API_BASE}/rate_limit`, {
    method: "GET",
    headers: githubHeaders(token),
  });
  if (!resp.ok) {
    return {
      ok: false,
      reason: `rate_limit precheck failed with HTTP ${resp.status}`,
      core: null,
      graphql: null,
    };
  }
  const data = await resp.json();
  const core = Number(data?.resources?.core?.remaining ?? 0);
  const graphql = Number(data?.resources?.graphql?.remaining ?? 0);
  if (core < minRemaining || graphql < minRemaining) {
    return {
      ok: false,
      reason: `rate limit below threshold ${minRemaining} (core=${core}, graphql=${graphql})`,
      core,
      graphql,
    };
  }
  return { ok: true, core, graphql };
}

export async function dispatchWorkflow(repo, ref, workflow, token, fetchImpl = fetch) {
  const url = `${API_BASE}/repos/${repo}/actions/workflows/${encodeURIComponent(workflow)}/dispatches`;
  const resp = await fetchImpl(url, {
    method: "POST",
    headers: {
      ...githubHeaders(token),
      "Content-Type": "application/json",
    },
    body: JSON.stringify({ ref }),
  });
  return {
    workflow,
    status: resp.status,
    ok: resp.status === 204 || resp.ok,
  };
}

export async function runHeartbeat(env, fetchImpl = fetch) {
  const token = String(env?.GITHUB_DISPATCH_TOKEN || "").trim();
  const repo = String(env?.GITHUB_REPO || DEFAULT_REPO).trim();
  const ref = String(env?.GITHUB_REF || DEFAULT_REF).trim();
  const minRemaining = Math.max(100, Number(env?.MIN_RATE_LIMIT || DEFAULT_MIN_RATE_LIMIT) || DEFAULT_MIN_RATE_LIMIT);
  const workflows = parseWorkflows(env?.WORKFLOWS);

  if (!token) {
    return { ok: false, skipped: true, reason: "GITHUB_DISPATCH_TOKEN secret not configured", results: [] };
  }

  const rl = await checkRateLimit(token, minRemaining, fetchImpl);
  if (!rl.ok) {
    return { ok: true, skipped: true, reason: rl.reason, rate_limit: rl, results: [] };
  }

  const results = [];
  for (const wf of workflows) {
    const res = await dispatchWorkflow(repo, ref, wf, token, fetchImpl);
    results.push(res);
  }
  const allOk = results.every((r) => r.ok);
  return { ok: allOk, skipped: false, rate_limit: rl, results };
}

export default {
  async scheduled(event, env, ctx) {
    const summary = await runHeartbeat(env);
    console.log(JSON.stringify({ cron: event?.cron || "*/15 * * * *", ...summary }));
  },

  async fetch(request, env) {
    const workflows = parseWorkflows(env?.WORKFLOWS);
    return new Response(
      JSON.stringify({
        ok: true,
        service: "unsolved-science-heartbeat",
        repo: String(env?.GITHUB_REPO || DEFAULT_REPO),
        ref: String(env?.GITHUB_REF || DEFAULT_REF),
        workflows,
        token_configured: Boolean(String(env?.GITHUB_DISPATCH_TOKEN || "").trim()),
      }),
      {
        status: 200,
        headers: { "content-type": "application/json; charset=utf-8" },
      }
    );
  },
};
