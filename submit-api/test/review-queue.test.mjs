// Exercise the real Worker queries against the checked-in D1 schema when
// node:sqlite is available. Older Node versions still run the MemoryD1 suite.
import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { createApp } from "../src/index.js";

const sqlite = await import("node:sqlite").catch((error) => {
  if (error.code !== "ERR_UNKNOWN_BUILTIN_MODULE") throw error;
  return null;
});

test("held items survive interrupted updates without starving new arrivals", { skip: !sqlite }, async (t) => {
  const db = new sqlite.DatabaseSync(":memory:");
  t.after(() => db.close());
  db.exec(readFileSync(new URL("../schema.sql", import.meta.url), "utf8"));
  const insert = db.prepare("INSERT INTO submissions VALUES (?,?,?,?,?,?,'pending',NULL,NULL,?,?)");
  for (let i = 0; i < 56; i++) {
    insert.run(String(10000000 + i), "alice", "CS-0001", String(i), "{}", "test", "2026-12-10", "2026-12-10");
  }
  const env = {
    INGEST_API_TOKEN: "fixture",
    SUBMIT_DB: {
      prepare(sql) {
        const q = db.prepare(sql);
        return {
          bind(...params) {
            return {
              first: () => q.get(...params),
              all: () => ({ results: q.all(...params) }),
              run: () => ({ meta: q.run(...params) }),
            };
          },
        };
      },
    },
  };
  const app = createApp();
  async function send(route, updates, expected = 200) {
    const res = await app.fetch(new Request("https://example.invalid/" + route, {
      headers: { Authorization: "Bearer fixture" },
      method: updates ? "POST" : "GET",
      body: updates ? JSON.stringify({ updates }) : undefined,
    }), env);
    assert.equal(res.status, expected);
    return res.json();
  }
  const pending = await send("internal/pending");
  assert.equal(pending.count, 50);
  const updates = pending.submissions.map(({ submission_id }) => ({ submission_id, status: "needs_review" }));
  await send("internal/resolve", [updates[0], { submission_id: "10000002", status: "accepted" }], 400);
  assert.equal((await send("internal/resolve", updates.slice(0, 12))).updated, 12);
  assert.equal((await send("internal/resolve", updates)).updated, 38);
  assert.equal((await send("internal/pending")).count, 6);
  const held = "internal/pending?state=needs_review&limit=30";
  const page = await send(held);
  assert.equal(page.count, 30);
  assert.equal((await send(held + "&after=" + page.next_after)).count, 20);
  assert.equal((await send("internal/resolve", updates)).updated, 0);
  assert.equal((await send("status/10000001")).status, "needs_review");
  assert.equal((await send("internal/resolve", [{ submission_id: "10000055", status: "rejected" }])).updated, 1);
  assert.equal(db.prepare("SELECT COUNT(*) AS n FROM submissions WHERE commit_sha IS NOT NULL").get().n, 0);
});
