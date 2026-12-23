#!/usr/bin/env python3
"""Tests for catalog statement_status='missing' tagging and progress accounting (audit item 11)."""
from __future__ import annotations

import json
import pathlib
import sys
import unittest

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tools"))
sys.path.insert(0, str(ROOT / "scripts"))

import build_community as bc  # noqa: E402
import submission_lib as sl  # noqa: E402
import validate_problems as vp  # noqa: E402


class CatalogStatementStatusTests(unittest.TestCase):
    def test_every_template_entry_is_marked_missing(self) -> None:
        cat = sl.catalog()
        manifest = json.loads((ROOT / "web/data/catalog_manifest.json").read_text(encoding="utf-8"))
        self.assertTrue(cat)
        self.assertEqual(len(cat), manifest["total_problems"])
        self.assertEqual(len(cat), sum(shard["count"] for shard in manifest["shards"]))
        self.assertEqual(len(cat), sum(manifest["by_source"].values()))
        for pid, prob in cat.items():
            stmt = str(prob.get("statement") or "")
            if vp.is_template_statement(stmt):
                self.assertEqual(prob.get("statement_status"), "missing", pid)

    def test_progress_summary_excludes_missing_statements_from_open(self) -> None:
        summary = bc.progress_summary([], [])
        # With no submissions or dead ends, only external resolutions take
        # precedence over missing statements. Check both overlapping sets.
        cat = sl.catalog()
        missing = {pid for pid, p in cat.items() if p.get("statement_status") == "missing"}
        external = {pid for pid, p in cat.items() if p.get("status") == "resolved_elsewhere"
                    or (p.get("status") == "solved" and (p.get("resolution") or {}).get("type") == "external")}
        self.assertEqual(summary["total_problems"], len(cat))
        self.assertEqual(summary["statement_missing_total"], len(missing))
        self.assertEqual(summary["statement_missing"], len(missing - external))
        self.assertEqual(summary["solved_externally"], len(external))
        self.assertEqual(
            summary["solved"]
            + summary["solved_externally"]
            + summary["in_progress"]
            + summary["statement_missing"]
            + summary["open"],
            summary["total_problems"],
        )
        # Only problems with actual written statements count as open
        self.assertEqual(summary["open"], len(set(cat) - missing - external))
        self.assertIn("statement_missing", summary["definitions"])

    def test_frontend_stub_badge_present(self) -> None:
        app = (ROOT / "web" / "assets" / "app.js").read_text(encoding="utf-8")
        styles = (ROOT / "web" / "assets" / "styles.css").read_text(encoding="utf-8")
        self.assertIn("function statementMissingBadge(", app)
        self.assertIn("Statement missing", app)
        self.assertIn(".stub-badge", styles)


class CatalogBrowserTests(unittest.TestCase):
    def test_retry_follows_unresolved_shared_id_outside_the_filter(self) -> None:
        import subprocess

        app = (ROOT / "web" / "assets" / "app.js").read_text(encoding="utf-8")
        functions = app[app.index("function catalogFailures("):app.index("function catalogText(")]
        self.assertIn("const failed = catalogFailures(domains);", app)
        subprocess.run(["node", "-e", functions + """
            const assert = require("node:assert/strict");
            const health = "Health Sciences", formal = "Formal Sciences";
            const state = {ready:true, domain:health, failedShards:new Set([formal]), allLoaded:[]};
            const location = {hash:""};
            const catalogDomains = () => state.domain ? [state.domain] : [health, formal];
            const $ = () => ({focus:()=>{}});
            const render = () => {};
            const calls = [];
            const streamAllShards = domains => calls.push(domains);
            retryCatalog();
            assert.deepEqual(calls, []);
            location.hash = "#wet-lab";
            assert.deepEqual(catalogFailures(), []);
            location.hash = "#FORM-21939";
            assert.deepEqual(catalogFailures(), [formal]);
            retryCatalog();
            retryCatalog();
            assert.deepEqual(calls, [[formal]]);
            assert.equal(state.domain, health);
            state.failedShards.add(formal);
            state.allLoaded.push({id:"FORM-21939"});
            assert.deepEqual(catalogFailures(), []);
            state.failedShards.add(health);
            assert.deepEqual(catalogFailures(), [health]);
            state.domain = "";
            assert.deepEqual(catalogFailures(), [health, formal]);
        """], check=True)

    def test_card_consumes_enter_before_focusing_the_dialog(self) -> None:
        import subprocess

        app = (ROOT / "web" / "assets" / "app.js").read_text(encoding="utf-8")
        self.assertIn('onkeydown="onProblemCardKey(event, this)"', app)
        handler = app[app.index("function onProblemCardKey("):app.index("function problemCard(")]
        subprocess.run(["node", "-e", handler + """
            const assert = require("node:assert/strict");
            const card = {dataset: {id: "FORM-21939"}};
            const actions = [];
            const openProblemModal = id => actions.push(id);
            const key = {key: "Enter", target: card, preventDefault: () => actions.push("prevent")};
            onProblemCardKey({...key, target: {}}, card);
            onProblemCardKey({...key, key: "Tab"}, card);
            assert.deepEqual(actions, []);
            onProblemCardKey(key, card);
            assert.deepEqual(actions, ["prevent", "FORM-21939"]);
            onProblemCardKey({...key, repeat: true}, card);
            assert.deepEqual(actions, ["prevent", "FORM-21939", "prevent"]);
        """], check=True)

    def test_catalog_uses_localized_names_and_versioned_assets(self) -> None:
        page = (ROOT / "web" / "problems" / "index.html").read_text(encoding="utf-8")
        for key in ("prob_search_label", "map_tiers", "prob_lens_label", "wlp_kicker"):
            self.assertIn(f'="{key}"', page)
        for asset in ("app.js", "styles.css"):
            self.assertIn(f'"/assets/{asset}?v=', page)

    def test_catalog_count_handles_one_result(self) -> None:
        import re
        import subprocess

        app = (ROOT / "web" / "assets" / "app.js").read_text(encoding="utf-8")
        counts = re.findall(r"^    showing_problems: (.*),$", app, flags=re.M)
        self.assertGreaterEqual(len(counts), 2)
        script = """
            const assert = require("node:assert/strict");
            const en = %s, fr = %s;
            assert.equal(en(1, 1), "Showing 1 of 1 catalog entry");
            assert.equal(fr(1, 1), "1 sur 1 fiche du catalogue");
            assert.equal(en(1, 2), "Showing 1 of 2 catalog entries");
            assert.equal(fr(1, 2), "1 sur 2 fiches du catalogue");
        """ % tuple(counts[:2])
        subprocess.run(["node", "-e", script], check=True)
    def test_incomplete_shards_recovery_and_localized_search(self) -> None:
        import subprocess

        app = (ROOT / "web" / "assets" / "app.js").read_text(encoding="utf-8")
        page = (ROOT / "web" / "problems" / "index.html").read_text(encoding="utf-8")
        self.assertIn('id="retry-catalog"', page)
        self.assertIn('id="catalog-message" role="status"', page)
        script = "\n".join([
            app[app.index("function ensureShard("):app.index("// ---------- Shared chrome")],
            app[app.index("function catalogText("):app.index("function render() {")],
            r"""
            const assert = require("node:assert/strict");
            const location = {hash:""}, render = () => {}, rebuildAllLoaded = () => {};
            const names = ["Physical Sciences", "Health Sciences", "Formal Sciences"];
            const state = {
              domain: "", lang: "fr", manifest: {shards: names.map(domain => ({domain,path:domain,count:2}))},
              shardPromises: {}, loadedShards: new Set(), failedShards: new Set(), byDomain: {}
            };
            const t = () => ({domains: {"Health Sciences": state.lang === "fr" ? "Sciences de la santé" : "Health Sciences"}});
            const calls = [], warnings = [];
            console.warn = message => warnings.push(message);
            const row = (id, domain) => ({id, title: "Bound", domain, verification: {tier:"tier1_formal"}});
            let failed = true;
            async function getJSON(path) {
              calls.push(path);
              if (failed && path === names[0]) throw new Error("fixture outage");
              if (failed && path === names[1]) return [];
              return [row("FORM-21939",path),row("FORM-22222",path)];
            }
            async function run() {
              const pair = [ensureShard(names[2]), ensureShard(names[2])];
              assert.equal(pair[0], pair[1]);
              await Promise.all(pair);
              await streamAllShards();
              assert.equal(calls.length, 3);
              assert.deepEqual([...state.loadedShards], [names[2]]);
              assert.equal(state.failedShards.size, 2);
              assert.equal(warnings.length, 2);
              assert.equal(state.shardPromises[names[0]], undefined);
              assert.equal(state.shardPromises[names[1]], undefined);
              failed = false;
              const retry = [...state.failedShards];
              state.failedShards.clear();
              await streamAllShards(retry);
              assert.equal(calls.length, 5);
              assert.equal(state.loadedShards.size, 3);
              state.domain = names[1];
              assert.deepEqual(catalogDomains(), [names[1]]);
              const item = state.byDomain[names[1]][0];
              assert.ok(matchesCatalog(item, catalogText("Sciences de la sante")));
              assert.ok(matchesCatalog(item, catalogText("Sciences de la santé")));
              assert.ok(matchesCatalog(item, catalogText("FORM 21939")));
              assert.ok(!matchesCatalog(item, "undefined"));
              state.lang = "en";
              assert.ok(!matchesCatalog(item, "sciences de la sante"));
              assert.ok(matchesCatalog(item, "health sciences"));
              for (const bad of [null, {}, [item, item], [item, {}], [item, row("X-1",names[0])]]) {
                delete state.shardPromises[names[1]];
                state.loadedShards.delete(names[1]);
                getJSON = async () => bad;
                await assert.rejects(ensureShard(names[1]), /Incomplete catalog/);
                assert.ok(!state.loadedShards.has(names[1]));
              }
            }
            run().catch(error => { console.error(error); process.exitCode = 1; });
            """,
        ])
        subprocess.run(["node", "-"], input=script, text=True, check=True)


if __name__ == "__main__":
    unittest.main()
