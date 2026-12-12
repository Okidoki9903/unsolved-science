import test from "node:test";
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";

import { canonicalSigningPayload } from "../src/canonical.js";
import { verifySshSignature } from "../src/sshsig.js";
import { createApp } from "../src/index.js";

/** In-memory KV mock matching Cloudflare KV namespace interface. */
class MemoryKV {
  constructor() {
    this.store = new Map();
  }
  async get(key) {
    return this.store.has(key) ? this.store.get(key) : null;
  }
  async put(key, value) {
    this.store.set(key, String(value));
  }
}

/** In-memory D1 mock supporting the exact prepared queries used by submit-api. */
class MemoryD1 {
  constructor() {
    this.rows = [];
  }
  prepare(sql) {
    const db = this;
    return {
      _args: [],
      bind(...args) {
        this._args = args;
        return this;
      },
      async first() {
        const s = sql.replace(/\s+/g, " ").trim();
        if (s.startsWith("SELECT id, status, reason FROM submissions WHERE problem_id = ? AND payload_sha256 = ?")) {
          const [pid, hash] = this._args;
          return db.rows.find((r) => r.problem_id === pid && r.payload_sha256 === hash) || null;
        }
        if (s.startsWith("SELECT id, github_user, problem_id, status, reason, commit_sha, created_at, updated_at FROM submissions WHERE id = ?")) {
          const [id] = this._args;
          return db.rows.find((r) => r.id === id) || null;
        }
        throw new Error(`Unsupported D1 first() query: ${s}`);
      },
      async all() {
        const s = sql.replace(/\s+/g, " ").trim();
        if (s.includes("FROM submissions WHERE status = 'pending'")) {
          const review = s.includes("reason = 'needs_review' AND id > ?");
          const limit = this._args.at(-1);
          const results = db.rows
            .filter((r) => r.status === "pending" && (review
              ? r.reason === "needs_review" && r.id > this._args[0] : r.reason === null))
            .sort((a, b) => review ? a.id.localeCompare(b.id) : a.created_at.localeCompare(b.created_at))
            .slice(0, limit);
          return { results };
        }
        throw new Error(`Unsupported D1 all() query: ${s}`);
      },
      async run() {
        const s = sql.replace(/\s+/g, " ").trim();
        if (s.startsWith("INSERT INTO submissions")) {
          const [id, github_user, problem_id, payload_sha256, payload_json, key_type, created_at, updated_at] = this._args;
          db.rows.push({
            id,
            github_user,
            problem_id,
            payload_sha256,
            payload_json,
            key_type,
            status: "pending",
            reason: null,
            commit_sha: null,
            created_at,
            updated_at,
          });
          return { success: true };
        }
        if (s.startsWith("UPDATE submissions SET status = ?, reason = ?, commit_sha = ?, updated_at = ?")) {
          const [status, reason, commit_sha, updated_at, id] = this._args;
          assert.match(s, /AND reason IS NULL/);
          const row = db.rows.find((r) => r.id === id && r.status === "pending" && r.reason === null);
          if (row) {
            row.status = status;
            row.reason = reason;
            row.commit_sha = commit_sha;
            row.updated_at = updated_at;
          }
          return { success: true, meta: { changes: row ? 1 : 0 } };
        }
        throw new Error(`Unsupported D1 run() query: ${s}`);
      },
    };
  }
}

function generateSshKeypair(dir, name, type, extraArgs = []) {
  const priv = join(dir, name);
  execFileSync("ssh-keygen", ["-t", type, ...extraArgs, "-N", "", "-f", priv, "-q"], {
    stdio: "pipe",
  });
  const pub = readFileSync(`${priv}.pub`, "utf8").trim();
  return { priv, pub };
}

function sshSignMessage(dir, privPath, message, namespace = "unsolvedscience") {
  const msgPath = join(dir, `msg-${Math.random().toString(16).slice(2)}.json`);
  writeFileSync(msgPath, message, "utf8");
  execFileSync("ssh-keygen", ["-Y", "sign", "-f", privPath, "-n", namespace, msgPath], {
    stdio: "pipe",
  });
  return readFileSync(`${msgPath}.sig`, "utf8");
}

function makeMockFetch({ keysByUser = {}, usersByName = {}, problemIds = ["CS-0001", "PHYS-0001"] }) {
  return async (url) => {
    const u = String(url);
    const keysMatch = u.match(/^https:\/\/github\.com\/([^/]+)\.keys$/);
    if (keysMatch) {
      const user = decodeURIComponent(keysMatch[1]);
      if (!(user in keysByUser)) {
        return new Response("Not Found", { status: 404 });
      }
      return new Response(keysByUser[user], { status: 200 });
    }
    const apiMatch = u.match(/^https:\/\/api\.github\.com\/users\/([^/]+)$/);
    if (apiMatch) {
      const user = decodeURIComponent(apiMatch[1]);
      if (!(user in usersByName)) {
        return new Response(JSON.stringify({ message: "Not Found" }), { status: 404 });
      }
      return new Response(JSON.stringify(usersByName[user]), {
        status: 200,
        headers: { "Content-Type": "application/json" },
      });
    }
    if (u.endsWith("/data/catalog_manifest.json")) {
      return new Response(
        JSON.stringify({ shards: [{ path: "./data/shards/test.json" }] }),
        { status: 200, headers: { "Content-Type": "application/json" } }
      );
    }
    if (u.endsWith("/data/shards/test.json")) {
      return new Response(
        JSON.stringify(problemIds.map((id) => ({ id }))),
        { status: 200, headers: { "Content-Type": "application/json" } }
      );
    }
    return new Response("Not Found", { status: 404 });
  };
}

function makeSignedEnvelope(dir, privPath, overrides = {}, namespace = "unsolvedscience") {
  const envelope = {
    github_user: "alice-dev",
    problem_id: "CS-0001",
    payload: {
      contribution_type: "solution",
      summary: "Exact Strassen-like decomposition candidate for verification test.",
      verifier_payload: { n: 2, rank: 7 },
    },
    timestamp: Math.floor(Date.now() / 1000),
    nonce: `nonce-${Math.random().toString(16).slice(2)}-${Date.now()}`,
    ...overrides,
  };
  const canonical = canonicalSigningPayload(envelope);
  const signature = sshSignMessage(dir, privPath, canonical, namespace);
  return { ...envelope, signature };
}

test("SSH-signed submissions API end-to-end (real ssh-keygen Ed25519 + RSA + all safeguards)", async (t) => {
  const tmp = mkdtempSync(join(tmpdir(), "unsolved-submit-api-"));
  t.after(() => rmSync(tmp, { recursive: true, force: true }));

  const ed = generateSshKeypair(tmp, "id_ed25519", "ed25519");
  const rsa = generateSshKeypair(tmp, "id_rsa", "rsa", ["-b", "2048"]);
  const attacker = generateSshKeypair(tmp, "id_attacker", "ed25519");

  const fixedNowMs = Date.parse("2026-12-05T12:00:00Z");
  const fixedNowSec = Math.floor(fixedNowMs / 1000);

  const mockFetch = makeMockFetch({
    keysByUser: {
      "alice-dev": `${ed.pub}\n${rsa.pub}\n`,
      "bob-new": `${ed.pub}\n`,
      "no-keys": "",
    },
    usersByName: {
      "alice-dev": { login: "alice-dev", created_at: "2024-01-10T00:00:00Z" },
      "bob-new": { login: "bob-new", created_at: "2026-12-03T00:00:00Z" }, // 2 days old (< 7 days)
      "no-keys": { login: "no-keys", created_at: "2023-05-01T00:00:00Z" },
    },
    problemIds: ["CS-0001", "PHYS-0001"],
  });

  function freshContext(envOverrides = {}) {
    const env = {
      SUBMIT_KV: new MemoryKV(),
      SUBMIT_DB: new MemoryD1(),
      CATALOG_BASE_URL: "https://unsolvedscience.org",
      MAX_PAYLOAD_BYTES: "262144",
      RATE_LIMIT_PER_HOUR: "200",
      TIMESTAMP_MAX_SKEW_SECONDS: "600",
      MIN_GITHUB_ACCOUNT_AGE_DAYS: "7",
      INGEST_API_TOKEN: "test-ingest-secret-token",
      ...envOverrides,
    };
    const app = createApp({ fetchImpl: mockFetch, now: () => fixedNowMs });
    return { app, env };
  }

  async function postSubmit(app, env, body) {
    const req = new Request("https://submit.unsolvedscience.org/submit", {
      method: "POST",
      headers: { "Content-Type": "application/json" },
      body: typeof body === "string" ? body : JSON.stringify(body),
    });
    const res = await app.fetch(req, env);
    return { status: res.status, json: await res.json() };
  }

  await t.test("valid Ed25519 signature -> 202 pending, GET /status/:id, internal pending & resolve", async () => {
    const { app, env } = freshContext();
    const envBody = makeSignedEnvelope(tmp, ed.priv, { timestamp: fixedNowSec, nonce: "ed25519-nonce-0001" });
    const res = await postSubmit(app, env, envBody);
    assert.equal(res.status, 202, JSON.stringify(res.json));
    assert.equal(res.json.status, "pending");
    assert.equal(res.json.key_type, "ssh-ed25519");
    assert.ok(res.json.submission_id);
    assert.equal(res.json.status_url, `https://submit.unsolvedscience.org/status/${res.json.submission_id}`);

    // GET /status/:id
    const stRes = await app.fetch(new Request(res.json.status_url), env);
    assert.equal(stRes.status, 200);
    const stJson = await stRes.json();
    assert.equal(stJson.status, "pending");
    assert.equal(stJson.github_user, "alice-dev");
    assert.equal(stJson.problem_id, "CS-0001");

    // Unauthorized internal pending -> 401
    const unauth = await app.fetch(new Request("https://submit.unsolvedscience.org/internal/pending"), env);
    assert.equal(unauth.status, 401);

    // Authorized internal pending -> returns queued submission
    const pendRes = await app.fetch(
      new Request("https://submit.unsolvedscience.org/internal/pending", {
        headers: { Authorization: "Bearer test-ingest-secret-token" },
      }),
      env
    );
    assert.equal(pendRes.status, 200);
    const pendJson = await pendRes.json();
    assert.equal(pendJson.count, 1);
    assert.equal(pendJson.submissions[0].submission_id, res.json.submission_id);

    // The former direct acceptance protocol must fail closed.
    const resvRes = await app.fetch(
      new Request("https://submit.unsolvedscience.org/internal/resolve", {
        method: "POST",
        headers: {
          "Content-Type": "application/json",
          Authorization: "Bearer test-ingest-secret-token",
        },
        body: JSON.stringify({
          updates: [{ submission_id: res.json.submission_id, status: "accepted", commit_sha: "abc12345" }],
        }),
      }),
      env
    );
    assert.equal(resvRes.status, 400);
    const resolve = (status) => app.fetch(new Request("https://submit.unsolvedscience.org/internal/resolve", {
      method: "POST",
      headers: { "Content-Type": "application/json", Authorization: "Bearer test-ingest-secret-token" },
      body: JSON.stringify({ updates: [{ submission_id: res.json.submission_id, status }] }),
    }), env);
    assert.equal((await (await resolve("needs_review")).json()).updated, 1);
    assert.equal((await (await resolve("needs_review")).json()).updated, 0);
    assert.equal((await (await resolve("rejected")).json()).updated, 0);
    const stAfter = await (await app.fetch(new Request(res.json.status_url), env)).json();
    assert.equal(stAfter.status, "needs_review");
    assert.equal(stAfter.commit_sha, null);
    const remaining = await app.fetch(new Request("https://submit.unsolvedscience.org/internal/pending", {
      headers: { Authorization: "Bearer test-ingest-secret-token" },
    }), env);
    assert.equal((await remaining.json()).count, 0);
    const page = async (after) => (await app.fetch(new Request(
      "https://submit.unsolvedscience.org/internal/pending?state=needs_review&limit=1&after=" + after,
      { headers: { Authorization: "Bearer test-ingest-secret-token" } },
    ), env)).json();
    const held = await page("");
    assert.equal(held.next_after, res.json.submission_id);
    assert.deepEqual(held.submissions[0].payload, pendJson.submissions[0].payload);
    assert.equal((await page(held.next_after)).count, 0);
  });

  await t.test("valid RSA (2048-bit) signature -> 202 pending", async () => {
    const { app, env } = freshContext();
    const envBody = makeSignedEnvelope(tmp, rsa.priv, {
      timestamp: fixedNowSec,
      nonce: "rsa-nonce-0001",
      problem_id: "PHYS-0001",
    });
    const res = await postSubmit(app, env, envBody);
    assert.equal(res.status, 202, JSON.stringify(res.json));
    assert.equal(res.json.key_type, "ssh-rsa");
  });

  await t.test("forged signature (wrong key or tampered payload or wrong namespace) -> 401", async () => {
    const { app, env } = freshContext();
    // Wrong key (attacker key not on alice-dev's GitHub .keys)
    const badKey = makeSignedEnvelope(tmp, attacker.priv, { timestamp: fixedNowSec, nonce: "bad-key-0001" });
    const r1 = await postSubmit(app, env, badKey);
    assert.equal(r1.status, 401);

    // Tampered payload after signing
    const tampered = makeSignedEnvelope(tmp, ed.priv, { timestamp: fixedNowSec, nonce: "tampered-0001" });
    tampered.payload.summary = "Tampered summary after signing!";
    const r2 = await postSubmit(app, env, tampered);
    assert.equal(r2.status, 401);

    // Wrong namespace
    const badNs = makeSignedEnvelope(tmp, ed.priv, { timestamp: fixedNowSec, nonce: "wrong-ns-0001" }, "other-namespace");
    const r3 = await postSubmit(app, env, badNs);
    assert.equal(r3.status, 401);
    assert.match(r3.json.error, /namespace/i);
  });

  await t.test("replayed nonce -> 409 Conflict", async () => {
    const { app, env } = freshContext();
    const first = makeSignedEnvelope(tmp, ed.priv, { timestamp: fixedNowSec, nonce: "same-nonce-0001" });
    assert.equal((await postSubmit(app, env, first)).status, 202);

    const replay = makeSignedEnvelope(tmp, ed.priv, {
      timestamp: fixedNowSec,
      nonce: "same-nonce-0001",
      payload: { summary: "Different payload with reused nonce" },
    });
    const r2 = await postSubmit(app, env, replay);
    assert.equal(r2.status, 409);
    assert.match(r2.json.error, /replay/i);
  });

  await t.test("exact duplicate payload hash -> 409 Conflict", async () => {
    const { app, env } = freshContext();
    const payload = { summary: "Exact duplicate payload test", value: 42 };
    const first = makeSignedEnvelope(tmp, ed.priv, { timestamp: fixedNowSec, nonce: "dup-nonce-0001", payload });
    assert.equal((await postSubmit(app, env, first)).status, 202);

    const dup = makeSignedEnvelope(tmp, ed.priv, { timestamp: fixedNowSec, nonce: "dup-nonce-0002", payload });
    const r2 = await postSubmit(app, env, dup);
    assert.equal(r2.status, 409);
    assert.match(r2.json.error, /duplicate/i);
  });

  await t.test("expired timestamp (> 10 minutes old) -> 400", async () => {
    const { app, env } = freshContext();
    const old = makeSignedEnvelope(tmp, ed.priv, { timestamp: fixedNowSec - 601, nonce: "old-ts-0001" });
    const res = await postSubmit(app, env, old);
    assert.equal(res.status, 400);
    assert.match(res.json.error, /timestamp/i);
  });

  await t.test("GitHub account younger than 7 days -> 403", async () => {
    const { app, env } = freshContext();
    const young = makeSignedEnvelope(tmp, ed.priv, {
      github_user: "bob-new",
      timestamp: fixedNowSec,
      nonce: "young-acct-0001",
    });
    const res = await postSubmit(app, env, young);
    assert.equal(res.status, 403);
    assert.match(res.json.error, /7 days/i);
  });

  await t.test("GitHub account with no SSH keys -> 403", async () => {
    const { app, env } = freshContext();
    const nokeys = makeSignedEnvelope(tmp, ed.priv, {
      github_user: "no-keys",
      timestamp: fixedNowSec,
      nonce: "no-keys-0001",
    });
    const res = await postSubmit(app, env, nokeys);
    assert.equal(res.status, 403);
  });

  await t.test("unknown problem_id -> 400", async () => {
    const { app, env } = freshContext();
    const badProb = makeSignedEnvelope(tmp, ed.priv, {
      problem_id: "FAKE-9999",
      timestamp: fixedNowSec,
      nonce: "bad-prob-0001",
    });
    const res = await postSubmit(app, env, badProb);
    assert.equal(res.status, 400);
    assert.match(res.json.error, /Unknown problem_id/);
  });

  await t.test("payload larger than MAX_PAYLOAD_BYTES -> 413", async () => {
    const { app, env } = freshContext({ MAX_PAYLOAD_BYTES: "256" });
    const big = makeSignedEnvelope(tmp, ed.priv, {
      timestamp: fixedNowSec,
      nonce: "big-body-0001",
      payload: { blob: "x".repeat(400) },
    });
    const res = await postSubmit(app, env, big);
    assert.equal(res.status, 413);
  });

  await t.test("rate limit exceeded -> 429", async () => {
    const { app, env } = freshContext({ RATE_LIMIT_PER_HOUR: "2" });
    for (let i = 1; i <= 2; i += 1) {
      const req = makeSignedEnvelope(tmp, ed.priv, {
        timestamp: fixedNowSec,
        nonce: `rl-nonce-000${i}`,
        payload: { idx: i },
      });
      assert.equal((await postSubmit(app, env, req)).status, 202);
    }
    const third = makeSignedEnvelope(tmp, ed.priv, {
      timestamp: fixedNowSec,
      nonce: "rl-nonce-0003",
      payload: { idx: 3 },
    });
    const r3 = await postSubmit(app, env, third);
    assert.equal(r3.status, 429);
  });

  await t.test("direct verifySshSignature rejects malformed armor", async () => {
    const r = await verifySshSignature("hello", "not-a-signature", ed.pub);
    assert.equal(r.valid, false);
  });
});
