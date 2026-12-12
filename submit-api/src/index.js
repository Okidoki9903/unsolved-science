/**
 * Cloudflare Worker: SSH-signed submissions API for Unsolved Science.
 *
 * Public endpoints:
 *   POST /submit       - Verify GitHub SSH signature + safeguards and enqueue submission
 *   GET  /status/:id   - Return current status (pending | needs_review | rejected | legacy accepted)
 *   GET  /health       - Liveness check
 *
 * Internal batch-ingest endpoints (Bearer token = INGEST_API_TOKEN):
 *   GET  /internal/pending?limit=50  - Fetch pending submissions
 *   POST /internal/resolve           - Hold for review or record a validation rejection, never accept
 */

import { canonicalJson, canonicalSigningPayload, sha256Hex } from "./canonical.js";
import { REQUIRED_NAMESPACE, verifySshSignature } from "./sshsig.js";

const GITHUB_USER_RE = /^[A-Za-z0-9](?:[A-Za-z0-9-]{0,37}[A-Za-z0-9])?$/;
const PROBLEM_ID_RE = /^[A-Z]{2,10}-[0-9]{1,8}$/;
const NONCE_RE = /^[A-Za-z0-9._-]{8,128}$/;
const SUBMISSION_ID_RE = /^[a-f0-9-]{8,64}$/i;

const DEFAULT_MAX_PAYLOAD_BYTES = 262144; // 256 KB
const DEFAULT_RATE_LIMIT_PER_HOUR = 200;
const DEFAULT_MAX_SKEW_SECONDS = 600; // 10 minutes
const DEFAULT_MIN_ACCOUNT_AGE_DAYS = 7;
const DEFAULT_KEYS_TTL_SECONDS = 3600; // 1 hour
const DEFAULT_NONCE_TTL_SECONDS = 900; // 15 minutes
const DEFAULT_CATALOG_TTL_SECONDS = 3600; // 1 hour
const USER_META_TTL_SECONDS = 21600; // 6 hours

const TEXT_ENCODER = new TextEncoder();

function jsonResponse(data, status = 200, extraHeaders = {}) {
  return new Response(JSON.stringify(data), {
    status,
    headers: {
      "Content-Type": "application/json; charset=utf-8",
      "Cache-Control": "no-store",
      "Access-Control-Allow-Origin": "*",
      ...extraHeaders,
    },
  });
}

function intEnv(env, key, fallback) {
  const raw = env?.[key];
  const parsed = Number.parseInt(String(raw ?? ""), 10);
  return Number.isFinite(parsed) && parsed > 0 ? parsed : fallback;
}

/**
 * Constant-time token comparison using Web Crypto SHA-256 digest comparison.
 */
async function constantTimeEqual(a, b) {
  if (typeof a !== "string" || typeof b !== "string" || !a || !b) return false;
  const [da, db] = await Promise.all([
    crypto.subtle.digest("SHA-256", TEXT_ENCODER.encode(a)),
    crypto.subtle.digest("SHA-256", TEXT_ENCODER.encode(b)),
  ]);
  const ba = new Uint8Array(da);
  const bb = new Uint8Array(db);
  let diff = 0;
  for (let i = 0; i < ba.length; i += 1) {
    diff |= ba[i] ^ bb[i];
  }
  return diff === 0;
}

async function readBoundedText(request, maxBytes) {
  const cl = request.headers.get("content-length");
  if (cl !== null) {
    const declared = Number.parseInt(cl, 10);
    if (Number.isFinite(declared) && declared > maxBytes) {
      return { tooLarge: true, text: null };
    }
  }
  if (!request.body) {
    return { tooLarge: false, text: "" };
  }
  const reader = request.body.getReader();
  const chunks = [];
  let total = 0;
  while (true) {
    const { done, value } = await reader.read();
    if (done) break;
    total += value.byteLength;
    if (total > maxBytes) {
      try {
        await reader.cancel();
      } catch {
        // ignore cancel error
      }
      return { tooLarge: true, text: null };
    }
    chunks.push(value);
  }
  const merged = new Uint8Array(total);
  let offset = 0;
  for (const chunk of chunks) {
    merged.set(chunk, offset);
    offset += chunk.byteLength;
  }
  return { tooLarge: false, text: new TextDecoder("utf-8").decode(merged) };
}

function hourBucket(nowMs) {
  const d = new Date(nowMs);
  const yyyy = d.getUTCFullYear();
  const mm = String(d.getUTCMonth() + 1).padStart(2, "0");
  const dd = String(d.getUTCDate()).padStart(2, "0");
  const hh = String(d.getUTCHours()).padStart(2, "0");
  return `${yyyy}${mm}${dd}${hh}`;
}

async function checkAndIncrementRateLimit(env, githubUser, nowMs) {
  const limit = intEnv(env, "RATE_LIMIT_PER_HOUR", DEFAULT_RATE_LIMIT_PER_HOUR);
  const key = `rl:${githubUser.toLowerCase()}:${hourBucket(nowMs)}`;
  const raw = await env.SUBMIT_KV.get(key);
  const count = raw ? Number.parseInt(raw, 10) || 0 : 0;
  if (count >= limit) {
    return { allowed: false, limit, remaining: 0 };
  }
  await env.SUBMIT_KV.put(key, String(count + 1), { expirationTtl: 3700 });
  return { allowed: true, limit, remaining: Math.max(0, limit - (count + 1)) };
}

async function fetchGithubKeysCached(env, githubUser, fetchImpl) {
  const ttl = intEnv(env, "SSH_KEYS_CACHE_TTL_SECONDS", DEFAULT_KEYS_TTL_SECONDS);
  const cacheKey = `ghkeys:${githubUser.toLowerCase()}`;
  const cached = await env.SUBMIT_KV.get(cacheKey);
  if (cached !== null) {
    return { ok: true, keysText: cached };
  }
  const res = await fetchImpl(`https://github.com/${encodeURIComponent(githubUser)}.keys`, {
    headers: { "User-Agent": "unsolved-submit-api/1.0" },
  });
  if (res.status === 404) {
    return { ok: false, status: 403, error: "GitHub user not found or has no public SSH keys" };
  }
  if (!res.ok) {
    return { ok: false, status: 502, error: `Failed to fetch GitHub SSH keys (HTTP ${res.status})` };
  }
  const keysText = await res.text();
  if (!keysText.trim()) {
    return { ok: false, status: 403, error: "GitHub account has no public SSH keys configured" };
  }
  await env.SUBMIT_KV.put(cacheKey, keysText, { expirationTtl: ttl });
  return { ok: true, keysText };
}

async function checkGithubAccountAge(env, githubUser, nowMs, fetchImpl) {
  const minDays = intEnv(env, "MIN_GITHUB_ACCOUNT_AGE_DAYS", DEFAULT_MIN_ACCOUNT_AGE_DAYS);
  const cacheKey = `ghuser:${githubUser.toLowerCase()}`;
  let meta = null;
  const cached = await env.SUBMIT_KV.get(cacheKey);
  if (cached) {
    try {
      meta = JSON.parse(cached);
    } catch {
      meta = null;
    }
  }
  if (!meta) {
    const headers = {
      Accept: "application/vnd.github+json",
      "User-Agent": "unsolved-submit-api/1.0",
    };
    if (env.GITHUB_API_TOKEN) {
      headers.Authorization = `Bearer ${env.GITHUB_API_TOKEN}`;
    }
    const res = await fetchImpl(`https://api.github.com/users/${encodeURIComponent(githubUser)}`, {
      headers,
    });
    if (res.status === 404) {
      return { ok: false, status: 403, error: "GitHub user does not exist" };
    }
    if (!res.ok) {
      return { ok: false, status: 502, error: `Failed to verify GitHub account age (HTTP ${res.status})` };
    }
    const body = await res.json();
    if (!body?.created_at) {
      return { ok: false, status: 502, error: "GitHub user profile missing created_at" };
    }
    meta = { created_at: body.created_at, login: body.login || githubUser };
    await env.SUBMIT_KV.put(cacheKey, JSON.stringify(meta), { expirationTtl: USER_META_TTL_SECONDS });
  }
  const createdMs = Date.parse(meta.created_at);
  if (!Number.isFinite(createdMs)) {
    return { ok: false, status: 502, error: "Invalid GitHub account creation date" };
  }
  const ageDays = (nowMs - createdMs) / (1000 * 60 * 60 * 24);
  if (ageDays < minDays) {
    return {
      ok: false,
      status: 403,
      error: `GitHub account must be at least ${minDays} days old to submit via API`,
    };
  }
  return { ok: true, ageDays };
}

async function problemExistsInCatalog(env, problemId, fetchImpl) {
  const ttl = intEnv(env, "CATALOG_CACHE_TTL_SECONDS", DEFAULT_CATALOG_TTL_SECONDS);
  const cacheKey = "catalog:problem_ids";
  let ids = null;
  const cached = await env.SUBMIT_KV.get(cacheKey);
  if (cached) {
    try {
      ids = JSON.parse(cached);
    } catch {
      ids = null;
    }
  }
  if (!Array.isArray(ids)) {
    const base = (env.CATALOG_BASE_URL || "https://unsolvedscience.org").replace(/\/+$/, "");
    const manifestRes = await fetchImpl(`${base}/data/catalog_manifest.json`, {
      headers: { "User-Agent": "unsolved-submit-api/1.0" },
    });
    if (!manifestRes.ok) {
      return { ok: false, status: 502, error: `Failed to fetch problem catalog manifest (HTTP ${manifestRes.status})` };
    }
    const manifest = await manifestRes.json();
    const shardPaths = (manifest.shards || []).map((s) => s.path).filter(Boolean);
    if (manifest.flagship_path) {
      shardPaths.push(manifest.flagship_path);
    }
    const idSet = new Set();
    for (const relPath of shardPaths) {
      const cleanRel = String(relPath).replace(/^\.\//, "");
      const shardRes = await fetchImpl(`${base}/${cleanRel}`, {
        headers: { "User-Agent": "unsolved-submit-api/1.0" },
      });
      if (!shardRes.ok) {
        return { ok: false, status: 502, error: `Failed to fetch catalog shard ${cleanRel} (HTTP ${shardRes.status})` };
      }
      const items = await shardRes.json();
      if (Array.isArray(items)) {
        for (const item of items) {
          if (item && typeof item.id === "string") {
            idSet.add(item.id.toUpperCase());
          }
        }
      }
    }
    ids = [...idSet];
    await env.SUBMIT_KV.put(cacheKey, JSON.stringify(ids), { expirationTtl: ttl });
  }
  if (!ids.includes(problemId.toUpperCase())) {
    return { ok: false, status: 400, error: `Unknown problem_id '${problemId}'` };
  }
  return { ok: true };
}

async function requireInternalAuth(request, env) {
  const expected = env.INGEST_API_TOKEN;
  if (!expected) {
    return { ok: false, status: 503, error: "Internal ingest endpoint is not configured" };
  }
  const auth = request.headers.get("authorization") || "";
  if (!auth.startsWith("Bearer ")) {
    return { ok: false, status: 401, error: "Missing Bearer token" };
  }
  const token = auth.slice("Bearer ".length).trim();
  const match = await constantTimeEqual(token, expected);
  if (!match) {
    return { ok: false, status: 403, error: "Invalid Bearer token" };
  }
  return { ok: true };
}

async function handleSubmit(request, env, options = {}) {
  const nowMs = typeof options.now === "function" ? options.now() : Date.now();
  const fetchImpl = options.fetchImpl || fetch;
  const maxBytes = intEnv(env, "MAX_PAYLOAD_BYTES", DEFAULT_MAX_PAYLOAD_BYTES);

  const { tooLarge, text } = await readBoundedText(request, maxBytes);
  if (tooLarge) {
    return jsonResponse(
      { error: `Request body exceeds maximum size of ${maxBytes} bytes` },
      413
    );
  }

  let body;
  try {
    body = JSON.parse(text);
  } catch {
    return jsonResponse({ error: "Invalid JSON request body" }, 400);
  }
  if (!body || typeof body !== "object" || Array.isArray(body)) {
    return jsonResponse({ error: "Request body must be a JSON object" }, 400);
  }

  const { github_user, problem_id, payload, timestamp, nonce, signature } = body;

  if (typeof github_user !== "string" || !GITHUB_USER_RE.test(github_user)) {
    return jsonResponse({ error: "Invalid or missing 'github_user'" }, 400);
  }
  if (typeof problem_id !== "string" || !PROBLEM_ID_RE.test(problem_id)) {
    return jsonResponse({ error: "Invalid or missing 'problem_id'" }, 400);
  }
  if (!payload || typeof payload !== "object" || Array.isArray(payload)) {
    return jsonResponse({ error: "Missing or invalid 'payload' object" }, 400);
  }
  if (typeof timestamp !== "number" || !Number.isInteger(timestamp)) {
    return jsonResponse({ error: "Invalid or missing integer Unix 'timestamp' (seconds)" }, 400);
  }
  if (typeof nonce !== "string" || !NONCE_RE.test(nonce)) {
    return jsonResponse({ error: "Invalid or missing 'nonce' (8-128 chars: [A-Za-z0-9._-])" }, 400);
  }
  if (typeof signature !== "string" || !signature.includes("BEGIN SSH SIGNATURE")) {
    return jsonResponse({ error: "Missing or malformed SSH 'signature'" }, 400);
  }

  // 1. Timestamp freshness check (default +/- 10 minutes)
  const maxSkew = intEnv(env, "TIMESTAMP_MAX_SKEW_SECONDS", DEFAULT_MAX_SKEW_SECONDS);
  const nowSec = Math.floor(nowMs / 1000);
  if (Math.abs(nowSec - timestamp) > maxSkew) {
    return jsonResponse(
      { error: `Timestamp outside allowed +/-${maxSkew}s window (anti-replay)` },
      400
    );
  }

  // 2. Per-account rate limit (checked early before external fetches)
  const rl = await checkAndIncrementRateLimit(env, github_user, nowMs);
  if (!rl.allowed) {
    return jsonResponse(
      { error: `Rate limit exceeded (${rl.limit} submissions/hour per GitHub account)` },
      429,
      { "Retry-After": "3600" }
    );
  }

  // 3. Anti-replay nonce check
  const nonceKey = `nonce:${github_user.toLowerCase()}:${nonce}`;
  const existingNonce = await env.SUBMIT_KV.get(nonceKey);
  if (existingNonce !== null) {
    return jsonResponse({ error: "Nonce already used (replay rejected)" }, 409);
  }

  // 4. Problem existence check against catalog
  const probCheck = await problemExistsInCatalog(env, problem_id, fetchImpl);
  if (!probCheck.ok) {
    return jsonResponse({ error: probCheck.error }, probCheck.status);
  }

  // 5. GitHub account age check (>= 7 days)
  const ageCheck = await checkGithubAccountAge(env, github_user, nowMs, fetchImpl);
  if (!ageCheck.ok) {
    return jsonResponse({ error: ageCheck.error }, ageCheck.status);
  }

  // 6. Fetch GitHub SSH keys (1h cache) & verify SSHSIG over canonical JSON (without signature)
  const keysResult = await fetchGithubKeysCached(env, github_user, fetchImpl);
  if (!keysResult.ok) {
    return jsonResponse({ error: keysResult.error }, keysResult.status);
  }

  const signingMessage = canonicalSigningPayload({
    github_user,
    problem_id,
    payload,
    timestamp,
    nonce,
  });
  const sigResult = await verifySshSignature(
    signingMessage,
    signature,
    keysResult.keysText,
    REQUIRED_NAMESPACE
  );
  if (!sigResult.valid) {
    return jsonResponse({ error: sigResult.reason || "Invalid SSH signature" }, 401);
  }

  // 7. Record nonce to block replays
  const nonceTtl = intEnv(env, "NONCE_TTL_SECONDS", DEFAULT_NONCE_TTL_SECONDS);
  await env.SUBMIT_KV.put(nonceKey, "1", { expirationTtl: nonceTtl });

  // 8. Exact duplicate rejection by canonical payload hash
  const payloadCanonical = canonicalJson(payload);
  const payloadHash = await sha256Hex(`${problem_id.toUpperCase()}:${payloadCanonical}`);
  const dupRow = await env.SUBMIT_DB.prepare(
    "SELECT id, status, reason FROM submissions WHERE problem_id = ? AND payload_sha256 = ? LIMIT 1"
  )
    .bind(problem_id.toUpperCase(), payloadHash)
    .first();
  if (dupRow) {
    return jsonResponse(
      {
        error: "Duplicate submission: identical payload already exists for this problem",
        existing_submission_id: dupRow.id,
        existing_status: queueStatus(dupRow),
      },
      409
    );
  }

  // 9. Enqueue submission in D1 with status `pending`
  const submissionId = crypto.randomUUID();
  const nowIso = new Date(nowMs).toISOString();
  await env.SUBMIT_DB.prepare(
    `INSERT INTO submissions
       (id, github_user, problem_id, payload_sha256, payload_json, key_type, status, reason, commit_sha, created_at, updated_at)
     VALUES (?, ?, ?, ?, ?, ?, 'pending', NULL, NULL, ?, ?)`
  )
    .bind(
      submissionId,
      github_user,
      problem_id.toUpperCase(),
      payloadHash,
      payloadCanonical,
      sigResult.keyType,
      nowIso,
      nowIso
    )
    .run();

  const origin = new URL(request.url).origin;
  return jsonResponse(
    {
      submission_id: submissionId,
      status: "pending",
      status_url: `${origin}/status/${submissionId}`,
      github_user,
      problem_id: problem_id.toUpperCase(),
      key_type: sigResult.keyType,
    },
    202
  );
}

// Keep the existing D1 CHECK constraint. A held item retains its authenticated
// payload and is excluded from the pending page until a separately approved review.
const HOLD = "needs_review";
function queueStatus(row) {
  return row.status === "pending" && row.reason === HOLD ? HOLD : row.status;
}

async function handleStatus(submissionId, env) {
  if (!SUBMISSION_ID_RE.test(submissionId)) {
    return jsonResponse({ error: "Invalid submission_id format" }, 400);
  }
  const row = await env.SUBMIT_DB.prepare(
    `SELECT id, github_user, problem_id, status, reason, commit_sha, created_at, updated_at
     FROM submissions WHERE id = ? LIMIT 1`
  )
    .bind(submissionId)
    .first();
  if (!row) {
    return jsonResponse({ error: "Submission not found" }, 404);
  }
  return jsonResponse({
    submission_id: row.id,
    github_user: row.github_user,
    problem_id: row.problem_id,
    status: queueStatus(row),
    reason: row.reason === HOLD ? "Awaiting maintainer review. No scientific decision yet." : row.reason ?? null,
    commit_sha: row.commit_sha ?? null,
    created_at: row.created_at,
    updated_at: row.updated_at,
  });
}

async function handleInternalPending(request, env) {
  const auth = await requireInternalAuth(request, env);
  if (!auth.ok) {
    return jsonResponse({ error: auth.error }, auth.status);
  }
  const url = new URL(request.url);
  const rawLimit = Number.parseInt(url.searchParams.get("limit") || "50", 10);
  const limit = Number.isFinite(rawLimit) ? Math.min(Math.max(rawLimit, 1), 200) : 50;

  const review = url.searchParams.get("state") === HOLD;
  const after = url.searchParams.get("after") || "";
  if (after && (!review || !SUBMISSION_ID_RE.test(after))) {
    return jsonResponse({ error: "Invalid review cursor" }, 400);
  }
  // Intake and the read-only review list have separate pages. Held rows
  // cannot starve later arrivals, including a page full of long-lived holds.
  const result = await env.SUBMIT_DB.prepare(
    `SELECT id, github_user, problem_id, payload_sha256, payload_json, key_type, created_at
     FROM submissions
     WHERE status = 'pending' AND ${review ? "reason = 'needs_review' AND id > ?" : "reason IS NULL"}
     ORDER BY ${review ? "id" : "created_at, id"} ASC
     LIMIT ?`
  )
    .bind(...(review ? [after, limit] : [limit]))
    .all();

  const submissions = (result.results || []).map((row) => ({
    submission_id: row.id,
    github_user: row.github_user,
    problem_id: row.problem_id,
    payload_sha256: row.payload_sha256,
    payload: JSON.parse(row.payload_json),
    key_type: row.key_type,
    created_at: row.created_at,
  }));

  return jsonResponse({
    count: submissions.length,
    submissions,
    next_after: review && submissions.length === limit ? submissions.at(-1).submission_id : null,
  });
}

async function handleInternalResolve(request, env, options = {}) {
  const auth = await requireInternalAuth(request, env);
  if (!auth.ok) {
    return jsonResponse({ error: auth.error }, auth.status);
  }
  let body;
  try {
    body = await request.json();
  } catch {
    return jsonResponse({ error: "Invalid JSON body" }, 400);
  }
  const updates = Array.isArray(body?.updates) ? body.updates : null;
  if (!updates || updates.length === 0) {
    return jsonResponse({ error: "Expected non-empty 'updates' array" }, 400);
  }
  const nowIso = new Date(typeof options.now === "function" ? options.now() : Date.now()).toISOString();
  // Validate the whole request before the first write. Never accept a commit
  // assertion from the intake endpoint, even with a valid intake credential.
  if (updates.some((item) => !item || typeof item.submission_id !== "string"
      || !SUBMISSION_ID_RE.test(item.submission_id)
      || ![HOLD, "rejected"].includes(item.status) || item.commit_sha != null)) {
    return jsonResponse({ error: "Expected needs_review or rejected without a commit" }, 400);
  }
  let updated = 0;
  for (const item of updates) {
    const held = item.status === HOLD;
    const result = await env.SUBMIT_DB.prepare(
      `UPDATE submissions
       SET status = ?, reason = ?, commit_sha = ?, updated_at = ?
       WHERE id = ? AND status = 'pending' AND reason IS NULL`
    )
      .bind(held ? "pending" : "rejected", held ? HOLD : String(item.reason || "Invalid input").slice(0, 1000),
        null, nowIso, item.submission_id)
      .run();
    updated += result.meta.changes;
  }
  return jsonResponse({ ok: true, updated });
}

export function createApp(options = {}) {
  return {
    async fetch(request, env) {
      if (request.method === "OPTIONS") {
        return new Response(null, {
          status: 204,
          headers: {
            "Access-Control-Allow-Origin": "*",
            "Access-Control-Allow-Methods": "GET, POST, OPTIONS",
            "Access-Control-Allow-Headers": "Content-Type, Authorization",
          },
        });
      }

      const url = new URL(request.url);
      const pathname = url.pathname.replace(/\/+$/, "") || "/";

      if (request.method === "GET" && pathname === "/health") {
        return jsonResponse({ ok: true, service: "unsolved-submit-api" });
      }
      if (request.method === "POST" && pathname === "/submit") {
        return handleSubmit(request, env, options);
      }
      if (request.method === "GET" && pathname.startsWith("/status/")) {
        const id = decodeURIComponent(pathname.slice("/status/".length));
        return handleStatus(id, env);
      }
      if (request.method === "GET" && pathname === "/internal/pending") {
        return handleInternalPending(request, env);
      }
      if (request.method === "POST" && pathname === "/internal/resolve") {
        return handleInternalResolve(request, env, options);
      }
      return jsonResponse({ error: "Not found" }, 404);
    },
  };
}

export default createApp();
