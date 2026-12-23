#!/usr/bin/env python3
"""Optional self-reported `model` field: validation, aggregated benchmark, and privacy guarantees.

The model a contributor declares must only ever surface as per-model totals in
web/data/benchmark.json (/benchmark/). It must never appear next to a proof, on
/verified entries, in the graveyard feed, or on solver profiles / the leaderboard.
"""
from __future__ import annotations

import copy
import json
import os
import shutil
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
sys.path.insert(0, str(ROOT / "tools"))
os.environ.pop("UNSOLVED_ED25519_PRIVATE_KEY", None)
import build_community as bc  # noqa: E402
import submission_lib as sl  # noqa: E402

WEB = ROOT / "web"
SECRET = "zz-secret-model-7f3a"
SECRET_PROVIDER = "zz-secret-provider-7f3a"

BASE = {
    "schema_version": "1.0",
    "problem_id": "ARXC-30003",
    "contribution_type": "spec_audit",
    "github_handle": "ci-model-bench",
    "models_or_engines": ["human"],
    "summary": "Temporary fixture for the model benchmark tests.",
    "date": "2026-11-30",
    "spec_issue": {"loophole": "Temporary loophole text for tests only.", "proposed_fix": "Temporary fix text for tests only, ignore."},
}


def errors(data: dict) -> list[str]:
    return sl.validate_schema(data, sl.load_schema("submission.schema.json")) + sl.model_field_errors(data)


class ModelFieldValidationTests(unittest.TestCase):
    def test_cli_keeps_tool_list_separate_from_opt_in(self) -> None:
        from unittest.mock import patch
        import unsolved

        args = ["unsolved", "submit-init", BASE["problem_id"], "--type", "spec_audit",
                "--handle", BASE["github_handle"], "--model", "human", "--model", "lean4",
                "--agent", "test-client", "--model-provider", SECRET_PROVIDER]
        for opt_in in (False, True):
            extra = ["--declare-model", SECRET] if opt_in else []
            with patch.object(sys, "argv", args + extra), patch.object(unsolved, "_write_and_check", return_value=0) as sink:
                self.assertEqual(unsolved.main(), 0)
                data = sink.call_args.args[1]
            self.assertEqual(data["agent"], "test-client")
            self.assertEqual(data["models_or_engines"], ["human", "lean4"])
            if opt_in:
                self.assertEqual((data["model"], data["model_provider"]), (SECRET, SECRET_PROVIDER))
            else:
                self.assertNotIn("model", data)
                self.assertNotIn("model_provider", data)

    def test_field_is_optional(self) -> None:
        self.assertEqual(errors(BASE), [])

    def test_valid_model_and_provider(self) -> None:
        self.assertEqual(errors({**BASE, "model": "claude-opus-4.6", "model_provider": "anthropic"}), [])
        self.assertEqual(errors({**BASE, "model": "Gemini 3 Pro (deep think)"}), [])

    def test_graveyard_schema_accepts_model(self) -> None:
        schema = sl.load_schema("graveyard-entry.schema.json")
        self.assertIn("model", schema["properties"])
        self.assertIn("model_provider", schema["properties"])

    def test_rejects_bad_values(self) -> None:
        bad = {
            "html tag": {"model": "<b>gpt</b>"},
            "script": {"model": "<script>alert(1)</script>"},
            "entity": {"model": "gpt&lt;5"},
            "numeric entity": {"model": "gpt&#60;5"},
            "js scheme": {"model": "javascript:alert(1)"},
            "too long": {"model": "m" * 81},
            "provider too long": {"model": "ok", "model_provider": "p" * 61},
            "blank": {"model": "   "},
            "empty": {"model": ""},
            "not a string": {"model": ["gpt-5"]},
            "number": {"model": 5},
            "newline": {"model": "gpt\n5"},
            "provider without model": {"model_provider": "openai"},
            "provider html": {"model": "ok", "model_provider": "<i>x</i>"},
        }
        for name, extra in bad.items():
            with self.subTest(name):
                self.assertTrue(errors({**BASE, **extra}), f"{name} should be rejected")

    def test_check_submission_end_to_end(self) -> None:
        folder = ROOT / "submissions" / "solutions" / "ARXC-30003"
        path = folder / "ci-model-bench-temporary-model-field.json"
        self.assertFalse(path.exists())
        try:
            path.write_text(json.dumps({**BASE, "model": "gpt-5", "model_provider": "openai"}), encoding="utf-8")
            res = sl.check_submission(path, bc.verifier_for, run_verifiers=False)
            self.assertTrue(res.ok, res.errors)
            path.write_text(json.dumps({**BASE, "model": "<img src=x onerror=alert(1)>"}), encoding="utf-8")
            res = sl.check_submission(path, bc.verifier_for, run_verifiers=False)
            self.assertFalse(res.ok)
        finally:
            if path.exists():
                path.unlink()


def result(path: str, data: dict, report: dict | None = None) -> sl.Result:
    return sl.Result(path=path, data=data, verifier_report=report,
                     submission_sha256=sl.sha256_hex(sl.canonical_json(data)))


class BenchmarkAggregationTests(unittest.TestCase):
    def _fake(self, model: str | None, ctype: str = "spec_audit", i: int = 0, provider: str = "") -> sl.Result:
        d = {**BASE, "contribution_type": ctype, "github_handle": f"user{i}", "problem_id": f"FAKE-{1000 + i}"}
        if model is not None:
            d["model"] = model
        if provider:
            d["model_provider"] = provider
        return result(f"submissions/solutions/FAKE-{1000 + i}/user{i}-x.json", d)

    def test_grouping_threshold_and_normalisation(self) -> None:
        rs = [self._fake("GPT-5", i=0, provider="OpenAI"), self._fake("gpt-5", i=1), self._fake(" gpt-5 ", "dead_end", i=2),
              self._fake("rare-a", i=3), self._fake("rare-b", i=4), self._fake(None, i=5)]
        bm = bc.model_benchmark(rs, min_submissions=3)
        self.assertEqual(bm["counts"]["declared_submissions"], 5)
        self.assertEqual(bm["counts"]["undeclared_submissions"], 1)
        self.assertEqual(bm["counts"]["models"], 3)
        self.assertEqual(bm["counts"]["models_listed"], 1)
        gpt = bm["models"][0]
        self.assertEqual(gpt["model"].casefold(), "gpt-5")
        self.assertEqual(gpt["provider"], "openai")
        self.assertEqual((gpt["submissions"], gpt["graveyard"], gpt["verified"]), (3, 1, 0))
        self.assertEqual(gpt["success_rate"], 0.0)
        other = bm["models"][-1]
        self.assertTrue(other["grouped"])
        self.assertEqual(other["model"], "other")
        self.assertEqual((other["submissions"], other["models_grouped"]), (2, 2))
        dumped = json.dumps(bm)
        self.assertNotIn("rare-a", dumped)
        self.assertNotIn("rare-b", dumped)

    def test_rows_never_carry_identifying_fields(self) -> None:
        rs = [self._fake("m", i=i) for i in range(4)]
        bm = bc.model_benchmark(rs, min_submissions=3)
        dumped = json.dumps(bm)
        for i in range(4):
            self.assertNotIn(f"user{i}", dumped)
            self.assertNotIn(f"FAKE-{1000 + i}", dumped)
        allowed = {"model", "provider", "submissions", "verified", "solutions", "milestones", "graveyard", "success_rate", "grouped", "models_grouped"}
        for row in bm["models"]:
            self.assertLessEqual(set(row), allowed)

    def test_coverage_does_not_infer_optional_declaration(self) -> None:
        rs = [self._fake("m", i=0), self._fake(None, i=1)]
        rs[1].data["models_or_engines"] = ["legacy model", "Lean 4"]
        bm = bc.model_benchmark(rs, min_submissions=1)
        self.assertEqual(bm["coverage"], {
            "total_submissions": 2,
            "with_models_or_engines": 2,
            "machine_checked_total": 0,
            "machine_checked_without_model": 0,
        })
        self.assertEqual(bm["counts"]["undeclared_submissions"], 1)
        self.assertNotIn("legacy model", json.dumps(bm))

    def test_empty_benchmark(self) -> None:
        bm = bc.model_benchmark([])
        self.assertEqual(bm["models"], [])
        self.assertEqual(bm["counts"]["declared_submissions"], 0)


class PrivacyTests(unittest.TestCase):
    """A declared model must not leak into any per-submission or per-person output."""

    @classmethod
    def setUpClass(cls) -> None:
        showcase = bc.verified_showcase()
        lean = next(e for e in showcase["entries"] if e["kind"] == "lean4")
        data = json.loads((ROOT / lean["submission_path"]).read_text(encoding="utf-8"))
        data = {**copy.deepcopy(data), "model": SECRET, "model_provider": SECRET_PROVIDER}
        cls.verified_result = result(lean["submission_path"], data)
        gy = next(p for p in sl.all_submission_files() if p.parent.parent.name == "graveyard")
        gdata = json.loads(gy.read_text(encoding="utf-8"))
        gdata = {**gdata, "model": SECRET, "model_provider": SECRET_PROVIDER}
        cls.dead_result = result(sl.rel(gy), gdata)
        cls.valid = [cls.verified_result, cls.dead_result]

    def assert_no_secret(self, obj: object) -> None:
        text = json.dumps(obj, ensure_ascii=False)
        self.assertNotIn(SECRET, text)
        self.assertNotIn(SECRET_PROVIDER, text)

    def test_machine_checked_coverage_includes_non_opt_in(self) -> None:
        d = {k: v for k, v in self.verified_result.data.items() if k not in ("model", "model_provider")}
        bm = bc.model_benchmark([result(self.verified_result.path, d)], min_submissions=1)
        self.assertEqual(bm["counts"]["verified"], 0)
        self.assertEqual(bm["coverage"]["machine_checked_total"], 1)
        self.assertEqual(bm["coverage"]["machine_checked_without_model"], 1)
        self.assertEqual(bm["models"], [])

    def test_coverage_preserves_grouped_privacy_and_matches_showcase(self) -> None:
        checked = self.verified_result
        anonymous = {k: v for k, v in checked.data.items() if k not in ("model", "model_provider")}
        valid = [*self.valid, result(checked.path, anonymous)]
        bm = bc.model_benchmark(valid)
        self.assert_no_secret(bm)
        self.assertTrue(bm["models"][0]["grouped"])
        self.assertEqual(bm["counts"]["verified"], 1)
        self.assertEqual(bm["coverage"]["machine_checked_without_model"], 1)
        self.assertEqual(bm["coverage"]["machine_checked_total"], bc.verified_showcase(valid)["counts"]["total"])

    def test_not_on_verified_entries(self) -> None:
        feed = bc.verified_showcase(self.valid)
        self.assertGreaterEqual(feed["counts"]["lean4"], 1)
        self.assert_no_secret(feed)

    def test_not_on_profiles_or_leaderboard(self) -> None:
        self.assert_no_secret(bc.contributor_entries(self.valid, bc.Signer()))

    def test_not_in_graveyard(self) -> None:
        self.assert_no_secret(bc.graveyard_entries(self.valid))

    def test_counted_in_benchmark(self) -> None:
        bm = bc.model_benchmark(self.valid, min_submissions=1)
        row = bm["models"][0]
        self.assertEqual(row["model"], SECRET)
        self.assertEqual((row["submissions"], row["verified"], row["graveyard"]), (2, 1, 1))
        self.assertEqual(row["success_rate"], 0.5)

    def test_frontend_only_reads_model_on_benchmark_page(self) -> None:
        js = (WEB / "assets" / "app.js").read_text(encoding="utf-8")
        start = js.index("function renderBenchmark()")
        end = js.index("\nfunction ", start + 10)
        outside = js[:start] + js[end:]
        self.assertNotIn("model_provider", outside)
        self.assertNotIn("r.model", outside)
        self.assertNotIn("e.model", outside)
        self.assertNotIn("c.model", outside)


class BenchmarkPageTests(unittest.TestCase):
    @unittest.skipUnless(shutil.which("node"), "Node.js is needed for the UI test")
    def test_render_coverage_in_both_languages_and_handle_legacy_or_failed_loads(self) -> None:
        js = (WEB / "assets" / "app.js").read_text(encoding="utf-8")

        def section(start: str, end: str) -> str:
            return js[js.index(start):js.index(end, js.index(start))]

        harness = "\n".join([
            'const assert = require("node:assert/strict"), host = {}, state = {lang: "en"};',
            'const $ = () => host, ROUTES = {verified: "/verified/"};',
            section("const UI_I18N =", "function t()"),
            section("function esc(", "function jsAttr("),
            section("const UI_EXTRA =", "const REDUCED_MOTION"),
            section("function renderBenchmark()", "function renderFeatured()"),
            r"""
            const data = {
              min_submissions: 3,
              counts: {declared_submissions: 3, undeclared_submissions: 10, models: 1, verified: 0},
              models: [{model: "display & label", submissions: 3, verified: 0, success_rate: 0, graveyard: 1}],
              coverage: {total_submissions: 13, with_models_or_engines: 12, machine_checked_total: 4,
                         machine_checked_without_model: 4}
            };
            function render(feed) {
              state.benchmark = feed;
              renderBenchmark();
              return host.innerHTML;
            }
            for (const lang of ["en", "fr"]) {
              state.lang = lang;
              const valid = render(data);
              assert.ok(valid.includes(lang === "fr" ? "Dont sans déclaration de modèle" : "Of those, without a model declaration"));
              assert.ok(valid.includes("12 / 13") && valid.includes("<dd>4</dd>"));
              assert.ok(valid.includes("/verified/?scope=all") && valid.includes("display &amp; label"));
              const old = render({...data, coverage: undefined});
              assert.ok(old.includes("display &amp; label") && !old.includes("bm-coverage"));
              const empty = render({min_submissions: 3, models: [], counts: {declared_submissions: 0,
                undeclared_submissions: 0, models: 0, verified: 0}});
              assert.ok(empty.includes("--declare-model") && !empty.includes(ui().bm_unavailable));
              for (const invalid of [null, {}, {...data, models: [null]},
                    {...data, counts: {...data.counts, models: 4}},
                    {...data, models: [{...data.models[0], success_rate: 2}]},
                    {...data, models: [{...data.models[0], grouped: true, models_grouped: 1, provider: "secret"}]},
                    {...data, coverage: {...data.coverage, machine_checked_total: 0}},
                    {...data, models: [{model: "secret", submissions: 2, verified: 0}],
                      counts: {...data.counts, declared_submissions: 2}, coverage: undefined}]) {
                const message = render(invalid);
                assert.ok(message.includes(ui().bm_unavailable));
                assert.ok(!message.includes("secret") && !message.includes("--declare-model"));
              }
            }
            """,
        ])
        subprocess.run(["node", "-"], input=harness, text=True, check=True)

    @unittest.skipUnless(shutil.which("node"), "Node.js is needed for the UI test")
    def test_verified_domain_filter_uses_data_and_toggles(self) -> None:
        js = (WEB / "assets" / "app.js").read_text(encoding="utf-8")

        def section(start: str, end: str) -> str:
            return js[js.index(start):js.index(end, js.index(start))]

        harness = "\n".join([
            'const assert = require("node:assert/strict"), state = {lang: "en", vfNovelty: "all"};',
            section("function esc(", "function jsAttr("),
            section("const VF_EVIDENCE_FILTERS", "// ---------- Wet-lab track page"),
            r"""
            const domain = 'A "quoted" domain & B';
            let location = new URL("https://example.org/verified/?scope=all&from=test#fragment");
            const history = { urls: [], pushState(_, title, href) {this.urls.push(href); location = new URL(href);} };
            const button = () => ({
              dataset: {}, classList: {toggle() {}},
              setAttribute(k, value) {this[k] = value;},
              addEventListener(k, cb) {this[k] = cb;}
            });
            const summary = {}, results = {}, reset = button();
            const host = {
              dataset: {},
              set innerHTML(value) {
                this.html = value;
                this.buttons = Array.from(value.matchAll(/data-vf-option/g), button);
              },
              querySelectorAll(sel) {assert.equal(sel, "[data-vf-option]"); return this.buttons;},
              querySelector(sel) {
                return {"#vf-summary": summary, "#vf-results": results, "[data-vf-reset]": reset}[sel];
              }
            };
            const $ = () => host, t = () => ({domains: {}}), ui = () => ({vf_showing: (n,m) => n+"/"+m});
            const VF_DISCOVERY_CLASSES = new Set(["new_result"]), verifiedCounts = () => ({});
            const vfEvidenceLevel = e => e.evidence_level;
            const verifiedEntries = () => [
              {domain, kind: "machine", tier_rank: 1, evidence_level:"milestone"},
              {domain:"Other", kind:"lean4", tier_rank: 2, evidence_level:"machine_checked_partial", novelty_class:"new_result"}
            ];
            const renderVfRow = e => "<li>" + esc(e.domain) + "</li>";
            readVerifiedFilters();
            renderVerified();
            assert.ok(host.html.includes("A &quot;quoted&quot; domain &amp; B"));
            assert.ok(!host.html.includes('onclick="setVfDomain('));
            assert.ok(host.html.includes('role="status"'));
            assert.ok(host.html.includes('href="#vf-results"'));
            assert.equal(summary.textContent, "2/2");
            const chip = host.buttons.find(b => b.dataset.vfDomain === domain);
            chip.click();
            assert.equal(state.vfDomain, domain);
            assert.equal(chip["aria-pressed"], "true");
            assert.equal(chip.dataset.vfDomain, "");
            assert.ok(host.buttons.includes(chip), "keep the active button in the document");
            assert.equal(summary.textContent, "1/2");
            assert.equal(location.searchParams.get("domain"), domain);
            assert.equal(location.searchParams.get("from"), "test");
            assert.equal(location.hash, "#fragment");
            chip.click();
            assert.equal(state.vfDomain, "");
            assert.equal(summary.textContent, "2/2");
            assert.equal(location.searchParams.has("domain"), false);
            location = new URL(history.urls[0]);
            readVerifiedFilters();
            renderVerified();
            assert.equal(state.vfDomain, domain);
            assert.equal(summary.textContent, "1/2");
            reset.click();
            assert.equal(summary.textContent, "2/2");
            assert.equal(location.searchParams.get("scope"), "all");
            reset.click();
            assert.equal(history.urls.length, 3, "an unchanged reset creates no history entry");
            location.search = "?scope=all&kind=lean4&evidence=machine_checked_partial&domain=Other&tier=2";
            readVerifiedFilters();
            renderVerified();
            assert.equal(summary.textContent, "1/2");
            assert.equal(results.innerHTML, '<ol class="vf-list"><li>Other</li></ol>');
            location.search = "?scope=invalid&kind=unknown&domain=unknown&evidence=other&tier=20";
            readVerifiedFilters();
            assert.deepEqual([state.vfNovelty,state.vfKind,state.vfDomain,state.vfEvidence,state.vfMinTier],
                             ["discovery","all","","all",0]);
            history.pushState = () => { throw new DOMException("blocked", "SecurityError"); };
            setVfNovelty("all");
            assert.equal(summary.textContent, "2/2");
            """,
        ])
        subprocess.run(["node", "-"], input=harness, text=True, check=True)

    def test_page_and_data_hooks(self) -> None:
        html = (WEB / "benchmark" / "index.html").read_text(encoding="utf-8")
        self.assertIn('data-page="benchmark"', html)
        self.assertIn('id="view-benchmark"', html)
        self.assertIn("/assets/app.js", html)
        js = (WEB / "assets" / "app.js").read_text(encoding="utf-8")
        self.assertIn('benchmark: ["data/benchmark.json", null]', js)
        self.assertIn('benchmark: "/benchmark/"', js)
        self.assertIn('data-nav="benchmark"', js)  # footer link
        self.assertIn("renderBenchmark", js)

    def test_committed_feed_shape(self) -> None:
        feed = json.loads((WEB / "data" / "benchmark.json").read_text(encoding="utf-8"))
        for key in ("updated_at", "note", "min_submissions", "counts", "models"):
            self.assertIn(key, feed)
        self.assertEqual(feed["min_submissions"], bc.BENCHMARK_MIN_SUBMISSIONS)
        for row in feed["models"]:
            if not row.get("grouped"):
                self.assertGreaterEqual(row["submissions"], feed["min_submissions"])

    def test_docs_mention_the_field(self) -> None:
        self.assertIn("--declare-model", (WEB / "agent.txt").read_text(encoding="utf-8"))
        self.assertIn('"model"', (ROOT / "CONTRIBUTING.md").read_text(encoding="utf-8"))
        readme = (ROOT / "README.md").read_text(encoding="utf-8")
        self.assertIn("--declare-model", readme)
        self.assertIn("web/data/catalog_manifest.json", readme)


if __name__ == "__main__":
    unittest.main(verbosity=2)
