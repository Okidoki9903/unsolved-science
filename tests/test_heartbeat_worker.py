#!/usr/bin/env python3
"""Tests for the Cloudflare Worker external cron heartbeat and docs/ops.md (no network)."""
from __future__ import annotations

import json
import pathlib
import shutil
import subprocess
import unittest

ROOT = pathlib.Path(__file__).resolve().parent.parent
WORKER_DIR = ROOT / "infra" / "heartbeat-worker"
WRANGLER_TOML = WORKER_DIR / "wrangler.toml"
INDEX_JS = WORKER_DIR / "src" / "index.js"
OPS_DOC = ROOT / "docs" / "ops.md"


class HeartbeatWorkerTests(unittest.TestCase):
    def test_files_exist(self) -> None:
        self.assertTrue(WRANGLER_TOML.is_file(), "missing wrangler.toml")
        self.assertTrue(INDEX_JS.is_file(), "missing src/index.js")
        self.assertTrue(OPS_DOC.is_file(), "missing docs/ops.md")

    def test_wrangler_config_has_15_min_cron_and_rate_limit(self) -> None:
        text = WRANGLER_TOML.read_text(encoding="utf-8")
        self.assertIn('crons = ["*/15 * * * *"]', text)
        self.assertIn('MIN_RATE_LIMIT = "300"', text)
        self.assertIn("auto-merge-submissions.yml", text)
        self.assertIn("live-counter.yml", text)

    def test_worker_js_checks_rate_limit_and_dispatches_workflows(self) -> None:
        src = INDEX_JS.read_text(encoding="utf-8")
        self.assertIn("/rate_limit", src)
        self.assertIn("/dispatches", src)
        self.assertIn("GITHUB_DISPATCH_TOKEN", src)
        self.assertIn("async scheduled(", src)
        self.assertNotIn("pull_request_target", src)

    def test_worker_js_runtime_behavior_with_node_if_available(self) -> None:
        node = shutil.which("node")
        if not node:
            self.skipTest("node not installed")
        # Syntax check
        chk = subprocess.run([node, "--check", str(INDEX_JS)], capture_output=True, text=True)
        self.assertEqual(chk.returncode, 0, chk.stderr)

        # Functional test with mocked fetch (low rate limit skips; healthy rate limit dispatches both)
        driver = """
import { runHeartbeat } from %s;

const calls = [];
const lowFetch = async (url) => {
  calls.push(url);
  return { ok: true, status: 200, json: async () => ({ resources: { core: { remaining: 250 }, graphql: { remaining: 4000 } } }) };
};
const rLow = await runHeartbeat({ GITHUB_DISPATCH_TOKEN: "tok", MIN_RATE_LIMIT: "300" }, lowFetch);
if (!rLow.skipped || calls.length !== 1) {
  throw new Error("Expected skip on low rate limit: " + JSON.stringify({ rLow, calls }));
}

const okCalls = [];
const okFetch = async (url, opts) => {
  okCalls.push({ url, method: opts?.method || "GET" });
  if (url.endsWith("/rate_limit")) {
    return { ok: true, status: 200, json: async () => ({ resources: { core: { remaining: 4500 }, graphql: { remaining: 4900 } } }) };
  }
  return { ok: true, status: 204, json: async () => ({}) };
};
const rOk = await runHeartbeat({ GITHUB_DISPATCH_TOKEN: "tok", MIN_RATE_LIMIT: "300" }, okFetch);
if (rOk.skipped || !rOk.ok || rOk.results.length !== 2 || okCalls.length !== 3) {
  throw new Error("Expected 2 dispatches: " + JSON.stringify({ rOk, okCalls }));
}
console.log(JSON.stringify({ lowSkipped: rLow.skipped, dispatched: rOk.results.map(r => r.workflow) }));
""" % json.dumps(INDEX_JS.as_uri())

        res = subprocess.run([node, "--input-type=module", "-e", driver], capture_output=True, text=True)
        self.assertEqual(res.returncode, 0, res.stderr + res.stdout)
        parsed = json.loads(res.stdout.strip())
        self.assertTrue(parsed["lowSkipped"])
        self.assertEqual(parsed["dispatched"], ["auto-merge-submissions.yml", "live-counter.yml"])

    def test_ops_doc_covers_diagnosis_and_token_scope(self) -> None:
        doc = OPS_DOC.read_text(encoding="utf-8")
        self.assertIn("GITHUB_DISPATCH_TOKEN", doc)
        self.assertIn("actions:write" if "actions:write" in doc else "Actions", doc)
        self.assertIn("live.json", doc)
        self.assertIn("auto-merge-submissions.yml", doc)
        self.assertIn("live-counter.yml", doc)


if __name__ == "__main__":
    unittest.main(verbosity=2)
