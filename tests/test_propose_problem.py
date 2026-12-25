#!/usr/bin/env python3
"""Unit tests for the community problem-proposal pipeline (no network)."""

from __future__ import annotations

import json
import shutil
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / ".github" / "scripts"))
import propose_problem as pp  # noqa: E402

# Auto-merge eligibility: community catalog PRs must never qualify.
sys.path.insert(0, str(ROOT / ".github" / "scripts"))
import auto_merge_submissions as am  # noqa: E402


def _form(**overrides: str) -> str:
    fields = {
        "Problem Title": "A constructive bound for the Tripod packing constant",
        "Domain": "Formal Sciences",
        "Field": "Formal Sciences / Mathematics",
        "Exact Problem Statement": (
            "Determine whether a packing of tripods of order n in a discrete torus "
            "can exceed density 4/9 for some n > 10, and give a constructive "
            "certificate that can be machine-checked."
        ),
        "Verification Tier": "Lean 4 / formal proof",
        "Authoritative Source": "https://arxiv.org/abs/2301.12345",
        "Optional Notes / Known Partial Progress": "Subfield: Discrete Mathematics & Combinatorics",
    }
    fields.update(overrides)
    parts = []
    for label, value in fields.items():
        parts.append(f"### {label}\n\n{value}\n")
    return "\n".join(parts)


def _problem(pid: str, title: str, domain: str = "Formal Sciences") -> dict:
    return {
        "id": pid,
        "title": title,
        "domain": domain,
        "field": "Mathematics",
        "subfield": "Discrete Mathematics & Combinatorics",
        "scinet_subfield_id": "mathematics__discrete-mathematics-combinatorics",
        "status": "open",
        "statement": "Existing catalog statement for " + title,
        "verification": {
            "tier": "tier1_formal",
            "adapter": "lean4",
            "criteria": "A Lean 4 proof.",
        },
        "sources": [{"label": "arXiv", "url": "https://arxiv.org/abs/1200.0001"}],
    }


class ParseIssueFormTests(unittest.TestCase):
    def test_parses_standard_github_form(self) -> None:
        fields = pp.parse_issue_form(_form())
        self.assertEqual(fields["title"], "A constructive bound for the Tripod packing constant")
        self.assertEqual(fields["domain"], "Formal Sciences")
        self.assertEqual(fields["field"], "Formal Sciences / Mathematics")
        self.assertIn("tripods of order n", fields["statement"])
        self.assertEqual(fields["verification_tier"], "Lean 4 / formal proof")
        self.assertEqual(fields["source"], "https://arxiv.org/abs/2301.12345")
        self.assertIn("Discrete Mathematics", fields["notes"])

    def test_strips_placeholders_and_html_comments(self) -> None:
        body = _form(**{
            "Optional Notes / Known Partial Progress": "<!-- leave blank -->\n_No response_\n",
        })
        fields = pp.parse_issue_form(body)
        self.assertEqual(fields.get("notes", ""), "")

    def test_handles_crlf_and_unknown_headings(self) -> None:
        body = "### Problem Title\r\n\r\nHello World Title\r\n\r\n### Not A Field\r\n\r\nignored\r\n"
        fields = pp.parse_issue_form(body)
        self.assertEqual(fields["title"], "Hello World Title")
        self.assertNotIn("not a field", {k.lower() for k in fields})

    def test_empty_body(self) -> None:
        self.assertEqual(pp.parse_issue_form(""), {})
        self.assertEqual(pp.parse_issue_form(None), {})


class SourceExtractionTests(unittest.TestCase):
    def test_arxiv_url(self) -> None:
        sources = pp.extract_sources("See https://arxiv.org/abs/2301.12345 for the statement.")
        self.assertEqual(sources[0]["url"], "https://arxiv.org/abs/2301.12345")

    def test_doi_without_url(self) -> None:
        sources = pp.extract_sources("Documented as 10.1038/s41586-020-2649-2 in Nature.")
        self.assertTrue(sources[0]["url"].endswith("10.1038/s41586-020-2649-2"))
        self.assertTrue(sources[0]["url"].startswith("https://doi.org/"))

    def test_bare_citation_is_accepted(self) -> None:
        sources = pp.extract_sources(
            "Erdős, P. & Graham, R.L., Old and new problems and results in combinatorial number theory (1980)."
        )
        self.assertEqual(len(sources), 1)
        self.assertIn("scholar.google.com", sources[0]["url"])
        self.assertIn("1980", sources[0]["label"])

    def test_rejects_empty_or_noise(self) -> None:
        self.assertEqual(pp.extract_sources(""), [])
        self.assertEqual(pp.extract_sources("asdf"), [])
        self.assertEqual(pp.extract_sources("please google it"), [])


class ValidationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.taxonomy = pp.Taxonomy.load(ROOT)

    def test_valid_proposal_resolves_taxonomy(self) -> None:
        errors, payload = pp.validate_proposal(pp.parse_issue_form(_form()), self.taxonomy)
        self.assertEqual(errors, [])
        self.assertEqual(payload["domain"], "Formal Sciences")
        self.assertEqual(payload["field"], "Mathematics")
        self.assertEqual(payload["subfield"], "Combinatorics & Discrete Mathematics")
        self.assertEqual(payload["scinet_subfield_id"], "mathematics__combinatorics-discrete-mathematics")
        self.assertEqual(payload["tier_key"], "lean4")
        self.assertTrue(payload["sources"])

    def test_rejects_missing_source(self) -> None:
        errors, _ = pp.validate_proposal(
            pp.parse_issue_form(_form(**{"Authoritative Source": "not a real citation"})),
            self.taxonomy,
        )
        self.assertTrue(any("source" in e.lower() for e in errors))

    def test_rejects_one_liner_statement(self) -> None:
        errors, _ = pp.validate_proposal(
            pp.parse_issue_form(_form(**{"Exact Problem Statement": "Solve it."})),
            self.taxonomy,
        )
        self.assertTrue(any("statement" in e.lower() for e in errors))

    def test_rejects_domain_field_mismatch(self) -> None:
        errors, _ = pp.validate_proposal(
            pp.parse_issue_form(_form(**{
                "Domain": "Physical Sciences",
                "Field": "Formal Sciences / Mathematics",
            })),
            self.taxonomy,
        )
        self.assertTrue(any("doesn't match" in e for e in errors))

    def test_code_and_hybrid_tiers(self) -> None:
        for label, key, tier in (
            ("Code / computational verifier", "code", "tier2_simulation"),
            ("Hybrid / wet lab", "hybrid", "tier3_hybrid_lab"),
        ):
            errors, payload = pp.validate_proposal(
                pp.parse_issue_form(_form(**{"Verification Tier": label})),
                self.taxonomy,
            )
            self.assertEqual(errors, [], label)
            self.assertEqual(payload["tier_key"], key)
            problem = pp.build_problem(payload, "FORM-50001")
            self.assertEqual(problem["verification"]["tier"], tier)


class DedupAndIdTests(unittest.TestCase):
    def setUp(self) -> None:
        self.catalog = [
            _problem("MATH-10170", "A constructive bound for the Tripod packing constant"),
            _problem("PHYS-10005", "Theory of everything"),
            _problem("CS-0001", "Constructive tensor-rank breakthroughs for fast small-matrix multiplication"),
        ]

    def test_identical_title_is_duplicate(self) -> None:
        hits = pp.find_duplicates(
            "A constructive bound for the Tripod packing constant",
            "anything",
            self.catalog,
        )
        self.assertTrue(hits)
        self.assertEqual(hits[0].problem_id, "MATH-10170")
        self.assertEqual(hits[0].score, 1.0)

    def test_fuzzy_title_is_duplicate(self) -> None:
        hits = pp.find_duplicates(
            "constructive bounds for the tripod packing constant",
            "x",
            self.catalog,
        )
        self.assertTrue(hits)
        self.assertEqual(hits[0].problem_id, "MATH-10170")

    def test_unrelated_title_is_unique(self) -> None:
        hits = pp.find_duplicates(
            "Room-temperature muon-catalyzed fusion without external confinement",
            "A clearly different open problem in plasma physics with a long distinctive title.",
            self.catalog,
        )
        self.assertEqual(hits, [])

    def test_assign_id_uses_issue_number_in_community_range(self) -> None:
        existing = {"PHYS-0001", "PHYS-21527", "FORM-22108"}
        self.assertEqual(pp.assign_community_id("PHYS", existing, 42), "PHYS-50042")
        self.assertEqual(pp.assign_community_id("FORM", existing, 7), "FORM-50007")

    def test_assign_id_skips_collisions_and_fills_next(self) -> None:
        existing = {"PHYS-50042", "PHYS-50043"}
        self.assertEqual(pp.assign_community_id("PHYS", existing, 42), "PHYS-50044")
        self.assertEqual(pp.assign_community_id("LIFE", existing, None), "LIFE-50001")
        self.assertEqual(pp.assign_community_id("PHYS", existing, None), "PHYS-50044")


class SchemaAndCatalogTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.taxonomy = pp.Taxonomy.load(ROOT)
        cls.schema = json.loads((ROOT / "schemas" / "problem.schema.json").read_text(encoding="utf-8"))

    def _valid_payload(self) -> dict:
        errors, payload = pp.validate_proposal(pp.parse_issue_form(_form()), self.taxonomy)
        self.assertEqual(errors, [])
        return payload

    def test_generated_entry_matches_schema_required_fields(self) -> None:
        problem = pp.build_problem(self._valid_payload(), "FORM-50123", issue_number=123)
        self.assertTrue(pp.ID_RE.match(problem["id"]))
        for key in self.schema["required"]:
            self.assertIn(key, problem, key)
        self.assertEqual(problem["status"], "open")
        self.assertEqual(problem["source_type"], "community_proposal")
        self.assertEqual(problem["verification"]["tier"], "tier1_formal")
        self.assertEqual(problem["verification"]["adapter"], "lean4")
        self.assertTrue(problem["verification"]["criteria"])
        self.assertEqual(problem["domain"], "Formal Sciences")
        self.assertEqual(problem["sources"][0]["url"], "https://arxiv.org/abs/2301.12345")
        # Adapter / tier must be values the catalog validator accepts.
        self.assertIn(problem["verification"]["tier"], {"tier1_formal", "tier2_simulation", "tier3_hybrid_lab"})
        self.assertIn(problem["verification"]["adapter"], {
            "lean4", "coq_isabelle", "exact_numeric_verifier",
            "docker_benchmark", "python_simulator", "protocol_peer_review",
        })

    def test_add_problem_appends_to_domain_shard_and_updates_manifest(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            tmp_root = Path(tmp)
            web = tmp_root / "web" / "data" / "shards"
            web.mkdir(parents=True)
            shutil.copy(ROOT / "web" / "data" / "catalog_manifest.json", tmp_root / "web" / "data" / "catalog_manifest.json")
            # Minimal shard files so we don't rewrite multi-megabyte fixtures.
            manifest = json.loads((tmp_root / "web" / "data" / "catalog_manifest.json").read_text(encoding="utf-8"))
            seed = [_problem("FORM-0001", "Placeholder formal problem")]
            seed[0]["source_type"] = "curated_flagship"
            for shard in manifest["shards"]:
                path = tmp_root / "web" / str(shard["path"]).lstrip("./")
                path.parent.mkdir(parents=True, exist_ok=True)
                payload = seed if shard["domain"] == "Formal Sciences" else []
                path.write_text(json.dumps(payload, ensure_ascii=False, separators=(",", ":")), encoding="utf-8")
                shard["count"] = len(payload)
                shard["bytes"] = path.stat().st_size
            manifest["total_problems"] = 1
            # Counts must describe the temporary seed, independent of additions on main.
            manifest["by_source"] = {"curated_flagship": 1}
            manifest["by_tier"] = {"tier1_formal": 1}
            manifest["by_impact"] = {"frontier": 1}
            manifest["by_real_world_impact"] = {"high": 0, "other": 1, "by_area": {}}
            manifest["by_domain"] = {shard["domain"]: shard["count"] for shard in manifest["shards"]}
            (tmp_root / "web" / "data" / "catalog_manifest.json").write_text(
                json.dumps(manifest, indent=2) + "\n", encoding="utf-8"
            )

            problem = pp.build_problem(self._valid_payload(), "FORM-50123", issue_number=123)
            shard_path = pp.add_problem_to_catalog(tmp_root, problem)
            written = json.loads(shard_path.read_text(encoding="utf-8"))
            self.assertEqual(len(written), 2)
            self.assertEqual(written[-1]["id"], "FORM-50123")
            # Compact catalog encoding used by existing shards.
            raw = shard_path.read_bytes()
            self.assertFalse(raw.endswith(b"\n"))
            self.assertNotIn(b'": "', raw)
            self.assertNotIn(b'", "', raw)

            updated = json.loads((tmp_root / "web" / "data" / "catalog_manifest.json").read_text(encoding="utf-8"))
            self.assertEqual(updated["total_problems"], 2)
            self.assertEqual(updated["by_domain"]["Formal Sciences"], 2)
            self.assertEqual(updated["by_source"], {"curated_flagship": 1, "community_proposal": 1})
            self.assertEqual(updated["by_tier"], {"tier1_formal": 2})
            form_shard = next(s for s in updated["shards"] if s["domain"] == "Formal Sciences")
            self.assertEqual(form_shard["count"], 2)
            self.assertEqual(form_shard["bytes"], shard_path.stat().st_size)

    def test_add_problem_counts_real_world_impact(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            shard_path = root / "web" / "data" / "shards" / "formal.json"
            shard_path.parent.mkdir(parents=True)
            shard_path.write_text("[]", encoding="utf-8")
            manifest_path = shard_path.parent.parent / "catalog_manifest.json"
            manifest = {
                "shards": [{"domain": "Formal Sciences", "path": "./data/shards/formal.json", "count": 0}],
                "by_real_world_impact": {"high": 0, "other": 0, "by_area": {}},
            }
            manifest_path.write_text(json.dumps(manifest), encoding="utf-8")

            payload = self._valid_payload()
            applied = pp.build_problem(
                payload | {"title": "Bounds for solid-state electrolyte simulation"}, "FORM-50123"
            )
            foundational = pp.build_problem(payload, "FORM-50124")
            pp.add_problem_to_catalog(root, applied)
            pp.add_problem_to_catalog(root, foundational)

            updated = json.loads(manifest_path.read_text(encoding="utf-8"))
            self.assertEqual(updated["by_real_world_impact"], {
                "high": 1, "other": 1, "by_area": {"energy_materials": 1},
            })

    def test_evaluate_issue_opens_propose_for_unique_valid_form(self) -> None:
        catalog = [_problem("PHYS-10005", "Theory of everything", "Physical Sciences")]
        result = pp.evaluate_issue(
            _form(),
            root=ROOT,
            issue_number=99,
            catalog=catalog,
            taxonomy=self.taxonomy,
        )
        self.assertEqual(result.status, "propose")
        self.assertEqual(result.problem_id, "FORM-50099")
        self.assertIsNotNone(result.problem)
        self.assertEqual(result.problem["id"], "FORM-50099")

    def test_evaluate_issue_flags_duplicates_without_building_an_id(self) -> None:
        catalog = [_problem("MATH-10170", "A constructive bound for the Tripod packing constant")]
        result = pp.evaluate_issue(
            _form(),
            root=ROOT,
            issue_number=99,
            catalog=catalog,
            taxonomy=self.taxonomy,
        )
        self.assertEqual(result.status, "duplicate")
        self.assertIsNone(result.problem)
        self.assertEqual(result.duplicates[0].problem_id, "MATH-10170")
        self.assertIn("MATH-10170", result.comment)

    def test_evaluate_issue_rejects_invalid_source(self) -> None:
        result = pp.evaluate_issue(
            _form(**{"Authoritative Source": "hi"}),
            root=ROOT,
            issue_number=99,
            catalog=[],
            taxonomy=self.taxonomy,
        )
        self.assertEqual(result.status, "invalid")
        self.assertTrue(result.errors)


class IssueFormAndSafetyTests(unittest.TestCase):
    def test_workflow_routes_unlabeled_issue_form_titles(self) -> None:
        form = (ROOT / ".github" / "ISSUE_TEMPLATE" / "propose-problem.yml").read_text()
        prefix = next(
            line.split('"')[1].rstrip() for line in form.splitlines() if line.startswith("title:")
        )
        workflow = (ROOT / ".github" / "workflows" / "propose-problem.yml").read_text()
        self.assertIn(f"|| startsWith(github.event.issue.title, '{prefix}')", " ".join(workflow.split()))

    def test_process_issue_routes_by_label_or_form_title(self) -> None:
        cases = (
            ("[New problem]: Tripod packing", "open", [], "propose"),
            ("[new problem]: Tripod packing", "open", [], "propose"),
            ("Tripod packing", "open", ["new-problem"], "propose"),
            ("Re: [New problem]: Tripod packing", "open", [], "skipped"),
            ("Tripod packing", "open", ["not-new-problem"], "skipped"),
            ("[New problem]: Tripod packing", "closed", [], "skipped"),
        )
        for title, state, labels, expected in cases:
            with self.subTest(title=title, state=state, labels=labels):
                with patch.object(pp, "GitHubClient") as github, patch.object(
                    pp, "load_catalog", return_value=[]
                ):
                    client = github.return_value
                    client.get_issue.return_value = {
                        "title": title,
                        "state": state,
                        "labels": [{"name": label} for label in labels],
                        "body": _form(),
                    }
                    result = pp.process_issue(
                        root=ROOT, issue_number=99, repo="owner/repo", token="fake",
                        commit_and_pr=False,
                    )
                    self.assertEqual(result.status, expected)
                    if expected == "propose" and not labels:
                        client.add_label.assert_called_once_with(99, "new-problem")
                    else:
                        client.add_label.assert_not_called()

    def test_issue_form_domains_and_fields_match_taxonomy(self) -> None:
        form = (ROOT / ".github" / "ISSUE_TEMPLATE" / "propose-problem.yml").read_text(encoding="utf-8")
        taxonomy = pp.Taxonomy.load(ROOT)
        for domain in pp.DOMAINS:
            self.assertIn(f"- {domain}", form)
        expected = {f"{domain} / {field}" for domain, fields in taxonomy.fields_by_domain.items() for field in fields}
        for label in expected:
            self.assertIn(f"- {label}", form)
        self.assertEqual(len(expected), 34)

    def test_required_form_labels_are_present(self) -> None:
        form = (ROOT / ".github" / "ISSUE_TEMPLATE" / "propose-problem.yml").read_text(encoding="utf-8")
        for label in (
            "Problem Title",
            "Domain",
            "Exact Problem Statement",
            "Verification Tier",
            "Authoritative Source",
            "Optional Notes / Known Partial Progress",
        ):
            self.assertIn(f"label: {label}", form)
        self.assertIn("new-problem", form)
        self.assertIn("Lean 4 / formal proof", form)
        self.assertIn("Code / computational verifier", form)
        self.assertIn("Hybrid / wet lab", form)

    def test_site_and_docs_point_at_the_form(self) -> None:
        url = "https://github.com/Okidoki9903/unsolved-science/issues/new?template=propose-problem.yml"
        problems = (ROOT / "web" / "problems" / "index.html").read_text(encoding="utf-8")
        self.assertIn(url, problems)
        self.assertIn("data-ui=\"suggest_problem\"", problems)
        contributing = (ROOT / "CONTRIBUTING.md").read_text(encoding="utf-8")
        self.assertIn(url, contributing)
        app = (ROOT / "web" / "assets" / "app.js").read_text(encoding="utf-8")
        self.assertIn("template=propose-problem.yml", app)
        self.assertIn("community_proposal", app)
        self.assertIn("src_community", app)
        css = (ROOT / "web" / "assets" / "styles.css").read_text(encoding="utf-8")
        self.assertIn(".suggest-problem-link", css)
        workflow = (ROOT / ".github" / "workflows" / "verify-pr.yml").read_text(encoding="utf-8")
        self.assertIn("tests/test_propose_problem.py", workflow)

    def test_unique_proposal_against_live_catalog(self) -> None:
        taxonomy = pp.Taxonomy.load(ROOT)
        catalog = pp.load_catalog(ROOT)
        body = _form(**{
            "Problem Title": "Zzyzx-Waldo conjecture on pretzels in six-dimensional soap foam",
            "Exact Problem Statement": (
                "Prove or disprove that every piecewise-smooth pretzel immersion in a "
                "six-dimensional soap foam admits a finite soap-film calibration whose "
                "area is strictly less than the Haefliger–Waldo bound published in 1974."
            ),
        })
        result = pp.evaluate_issue(
            body, root=ROOT, issue_number=88, catalog=catalog, taxonomy=taxonomy,
        )
        self.assertEqual(result.status, "propose", result.comment)
        self.assertEqual(result.problem_id, "FORM-50088")

    def test_new_problem_paths_are_not_auto_merged(self) -> None:
        modified = [
            {"filename": "web/data/shards/formal-sciences.json", "status": "modified", "sha": "abc"},
            {"filename": "web/data/catalog_manifest.json", "status": "modified", "sha": "def"},
        ]
        modified_decision = am.evaluate_files(modified)
        self.assertFalse(modified_decision.eligible)
        self.assertTrue(
            "modified" in modified_decision.reason or "submissions/" in modified_decision.reason,
            modified_decision.reason,
        )
        added = [
            {"filename": "web/data/shards/formal-sciences.json", "status": "added", "sha": "abc"},
        ]
        added_decision = am.evaluate_files(added)
        self.assertFalse(added_decision.eligible)
        self.assertIn("submissions/", added_decision.reason)


class ProposalReplayTests(unittest.TestCase):
    def setUp(self):
        from unittest.mock import patch
        self.client = pp.GitHubClient("owner/repo", "unused")
        self.api = self.enterContext(patch.object(self.client, "_request", side_effect=self.request))
        self.enterContext(patch.object(pp, "GitHubClient", return_value=self.client))
        self.enterContext(patch.object(pp, "load_catalog", return_value=[]))
        self.push = self.enterContext(patch.object(pp, "commit_and_push_problem",
                                                  side_effect=["a" * 40, "b" * 40]))
        self.labels = {pp.NEW_PROBLEM_LABEL}
        self.comments = [dict(user={"login": "alice"}, id=17, body=pp.MARKER + " human comment")]
        self.body = _form()
        self.review = None
        self.writes = []

    def request(self, method, path, body=None, **kwargs):
        path = path.removeprefix("/repos/owner/repo").split("?")[0]
        if method != "GET":
            self.writes.append((method, path))
        if method == "GET" and path.startswith("/labels/"):
            return {}
        if method == "GET" and path == "/issues/99":
            return {"title": "[New problem]: Tripod", "state": "open", "body": self.body,
                    "labels": [{"name": name} for name in self.labels]}
        if method == "GET" and path == "/pulls":
            return [self.review] if self.review else []
        if method == "GET" and path == "/issues/99/comments":
            return self.comments
        if method == "POST" and path == "/issues/99/comments":
            self.comments.append(dict(body, user={"login": "github-actions[bot]"}, id=23))
            return self.comments[-1]
        if method == "PATCH" and path == "/issues/comments/23":
            self.comments[-1].update(body)
            return self.comments[-1]
        if method == "POST" and path == "/issues/99/labels":
            self.labels.update(body["labels"])
            return {}
        if method == "DELETE" and path == "/issues/99/labels/duplicate-candidate":
            self.labels.remove(pp.DUPLICATE_LABEL)
            return {}
        if method == "POST" and path == "/pulls":
            self.review = dict(body, state="open", number=101, user={"login": "github-actions[bot]"},
                               html_url="https://example.org/pull/101", base={"ref": body["base"]},
                               head={"ref": body["head"], "sha": "a" * 40, "repo": {"full_name": "owner/repo"}})
            return self.review
        if method == "PATCH" and path == "/pulls/101":
            self.assertEqual(set(body), {"title", "body"})
            self.review.update(body)
            if self.push.call_count == 2:
                self.review["head"]["sha"] = "b" * 40
            return self.review
        if method == "POST" and path == "/actions/workflows/verify-pr.yml/dispatches":
            return {}
        self.fail((method, path))

    def process(self):
        return pp.process_issue(root=ROOT, issue_number=99, repo="owner/repo",
                                token="unused", commit_and_pr=True)

    def test_open_label_and_edit_replays_do_not_duplicate_writes(self):
        self.assertEqual(self.process().status, "propose")
        self.assertEqual(self.writes, [("POST", "/pulls"),
                                       ("POST", "/actions/workflows/verify-pr.yml/dispatches"),
                                       ("POST", "/issues/99/comments")])
        self.writes.clear()
        self.review["body"] = self.review["body"].replace("\n", "\r\n")
        self.comments[-1]["body"] = self.comments[-1]["body"].replace("\n", "\r\n")
        self.assertEqual(self.process().pr_url, self.review["html_url"])
        self.assertEqual(self.writes, [])
        self.assertEqual(self.push.call_count, 1)
        self.assertEqual(self.comments[0]["body"], pp.MARKER + " human comment")

    def test_new_valid_statement_updates_only_generated_snapshot_once(self):
        self.process()
        self.writes.clear()
        self.body = self.body.replace("n > 10", "n > 20")
        self.process()
        self.assertEqual(self.push.call_args.args[-1], "a" * 40)
        self.assertEqual(self.writes, [("PATCH", "/pulls/101"),
                                       ("POST", "/actions/workflows/verify-pr.yml/dispatches")])
        self.writes.clear()
        self.process()
        self.assertEqual(self.writes, [])
        self.assertEqual(self.push.call_count, 2)

    def test_closed_human_or_changed_review_is_not_overwritten(self):
        self.process()
        self.writes.clear()
        for change in ({"state": "closed"}, {"title": "Reviewer edit"}, {"user": {"login": "alice"}},
                       {"body": self.review["body"] + " notes"}, {"head": dict(self.review["head"], sha="b" * 40)}):
            old = self.review
            self.review = dict(old, **change)
            self.assertEqual(self.process().status, "skipped")
            self.review = old
        self.assertEqual(self.push.call_count, 1)
        self.assertEqual(self.writes, [])

    def test_invalid_edit_warns_once_without_closing_and_recovers(self):
        self.process()
        self.body = ""
        self.writes.clear()
        self.assertEqual(self.process().status, "invalid")
        self.assertTrue(self.review["body"].startswith(pp.REVIEW_WARNING))
        self.assertEqual(self.review["state"], "open")
        self.writes.clear()
        self.process()
        self.assertEqual(self.writes, [])
        self.body = _form()
        self.assertEqual(self.process().status, "propose")
        self.assertFalse(self.review["body"].startswith(pp.REVIEW_WARNING))
        self.assertEqual(self.push.call_count, 1)

    def test_duplicate_does_not_close_or_repeat_the_label(self):
        from unittest.mock import patch
        self.process()
        duplicate = pp.ProcessResult(status="duplicate", comment=pp.MARKER + " inspect potential match")
        with patch.object(pp, "evaluate_issue", return_value=duplicate):
            self.process()
            self.assertIn(pp.DUPLICATE_LABEL, self.labels)
            self.assertEqual(self.review["state"], "open")
            self.writes.clear()
            self.process()
            self.assertEqual(self.writes, [])
        self.assertEqual(self.push.call_count, 1)


if __name__ == "__main__":
    unittest.main()
