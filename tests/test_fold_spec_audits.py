#!/usr/bin/env python3
"""Tests for folding merged spec audits back into the problem records (#4, #23)."""
from __future__ import annotations

import contextlib
import io
import json
import pathlib
import sys
import tempfile
import unittest
from unittest import mock

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

import fold_spec_audits as fa  # noqa: E402


def audit(pid: str, handle: str, date: str) -> dict:
    return {"problem_id": pid, "contribution_type": "spec_audit", "github_handle": handle, "date": date}


class CollectTests(unittest.TestCase):
    def setUp(self) -> None:
        self.tmp = tempfile.TemporaryDirectory()
        self.dir = pathlib.Path(self.tmp.name)

    def tearDown(self) -> None:
        self.tmp.cleanup()

    def write(self, name: str, data: object) -> pathlib.Path:
        path = self.dir / name
        path.write_text(data if isinstance(data, str) else json.dumps(data), encoding="utf-8")
        return path

    def test_keeps_spec_audits_only_sorted_by_date(self) -> None:
        files = [
            self.write("b.json", audit("X-1", "bob", "2026-12-01")),
            self.write("a.json", audit("x-1", "alice", "2026-11-30")),
            self.write("s.json", {"problem_id": "X-1", "contribution_type": "solution", "github_handle": "carol", "date": "2026-11-29"}),
        ]
        got = fa.collect_audits(files)
        self.assertEqual([e["by"] for e in got["X-1"]], ["alice", "bob"])

    def test_conflicting_credit_has_priority_over_self_report_and_keeps_provenance(self) -> None:
        data = dict(audit("X-1", "writer", "2026-12-03"), attribution_verified=True,
                    pr_author="someone-else", model="optional", models_or_engines=["engine"],
                    triage={"status": "retracted", "reason": "fixture"})
        source = self.write("submission.json", data)
        before = source.read_bytes()
        refs = fa.collect_audits([source])
        self.assertEqual(refs, {"X-1": [{"path": fa.sl.rel(source), "by": "unattributed",
                                         "date": data["date"], "status": "retracted"}]})
        self.assertEqual(source.read_bytes(), before)

    def test_explicit_denial_wins_even_if_handles_match(self) -> None:
        data = dict(audit("X-1", "writer", "2026-12-03"), attribution_verified=False, pr_author="WRITER")
        entry = fa.collect_audits([self.write("source.json", data)])["X-1"][0]
        self.assertEqual(entry["by"], "unattributed")

    def test_malformed_files_are_skipped(self) -> None:
        files = [self.write("bad.json", "{not json"), self.write("nodate.json", audit("X-2", "dave", "")),
                 self.write("baddate.json", audit("X-3", "erin", "2026/12/01"))]
        self.assertEqual(fa.collect_audits(files), {})


class FoldTests(unittest.TestCase):
    INDEX = {"A": [{"path": "p", "by": "alice", "date": "2026-11-30"}]}

    def test_only_the_audit_list_changes(self) -> None:
        items = [{"id": "A", "status": "open", "spec_audit": "community_audit_needed"}]
        self.assertEqual(fa.fold(items, self.INDEX), 1)
        self.assertEqual(items[0], {"id": "A", "status": "open", "spec_audit": "community_audit_needed", "spec_audits": self.INDEX["A"]})

    def test_rerun_is_a_no_op_and_a_removed_audit_is_dropped(self) -> None:
        items = [{"id": "A"}, {"id": "B", "spec_audits": [{"path": "p", "by": "x", "date": "d"}]}]
        self.assertEqual(fa.fold(items, self.INDEX), 2)
        self.assertEqual(fa.fold(items, self.INDEX), 0)
        self.assertEqual(items[1], {"id": "B"})


class IntegrityTests(unittest.TestCase):
    def setUp(self) -> None:
        work = tempfile.TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.root = pathlib.Path(work.name)
        self.manifest = self.root / "web/data/catalog_manifest.json"
        self.shard = self.root / "web/data/shards/formal-sciences.json"
        self.flagship = self.shard.with_name("flagship.json")
        self.src = self.root / "submissions/solutions/X-1/alice-audit.json"
        self.shard.parent.mkdir(parents=True)
        self.src.parent.mkdir(parents=True)
        self.data = audit("X-1", "alice", "2026-01-02")
        self.write(self.src, self.data)
        for f in (self.shard, self.flagship):
            self.write(f, [{"id": "X-1", "domain": "Formal Sciences", "status": "open"}])
        self.meta = {"total_problems": 1, "flagship_path": "./data/shards/flagship.json",
                     "shards": [{"path": "./data/shards/formal-sciences.json", "count": 1,
                                 "slug": "formal-sciences", "domain": "Formal Sciences", "bytes": 0}]}
        self.write(self.manifest, self.meta)
        for target, key, value in [
            (fa, "ROOT", self.root), (fa, "MANIFEST", self.manifest),
            (fa.sl, "ROOT", self.root), (fa.sl, "SOLUTIONS_DIR", self.src.parent.parent),
            (fa.sl, "all_submission_files", lambda: [self.src]),
            (fa.bc, "load_maintainers", lambda: ({"project-user"}, "the maintainers")),
        ]:
            p = mock.patch.object(target, key, value)
            p.start()
            self.addCleanup(p.stop)

    @staticmethod
    def write(f: pathlib.Path, data: object) -> None:
        f.write_text(json.dumps(data), encoding="utf-8")

    def entry(self, **updates: object) -> dict:
        self.write(self.src, {**self.data, **updates})
        self.assertEqual(fa.sync(check=False, quiet=True), 0)
        records = [json.loads(f.read_bytes())[0] for f in (self.shard, self.flagship)]
        self.assertEqual(records[0], records[1])
        self.assertEqual(records[0]["status"], "open")
        self.assertEqual(fa.sync(check=True, quiet=True), 0)
        return records[0]["spec_audits"][0]

    def test_unverified_credit(self) -> None:
        self.assertEqual(self.entry(attribution_verified=False)["by"], "unattributed")

    def test_conflicting_pr_author(self) -> None:
        self.assertEqual(self.entry(pr_author="other")["by"], "unattributed")
        self.assertEqual(self.entry(pr_author="ALICE")["by"], "alice")

    def test_maintainer_credit(self) -> None:
        with mock.patch.object(fa.bc, "load_maintainers", return_value=({"alice"}, "the maintainers")):
            self.assertEqual(self.entry()["by"], "the maintainers")

    def test_retraction_preserves_reference(self) -> None:
        ordinary = self.entry()
        revised = self.entry(triage={"status": "retracted"})
        self.assertEqual(revised, {**ordinary, "status": "retracted"})

    def test_invalid_date_does_not_write(self) -> None:
        before = self.flagship.read_bytes()
        self.write(self.src, {**self.data, "date": "2026-02-31"})
        with self.assertRaises(ValueError):
            fa.sync(check=False, quiet=True)
        self.assertEqual(self.flagship.read_bytes(), before)

    def test_unknown_problem_does_not_write(self) -> None:
        before = self.flagship.read_bytes()
        self.write(self.src, {**self.data, "problem_id": "Y-1"})
        with self.assertRaises(ValueError):
            fa.sync(check=False, quiet=True)
        self.assertEqual(self.flagship.read_bytes(), before)

    def test_missing_domain_in_manifest_stops_before_writes(self) -> None:
        self.write(self.manifest, {**self.meta, "shards": []})
        before = self.shard.read_bytes()
        with self.assertRaises(ValueError):
            fa.sync(check=False, quiet=True)
        self.assertEqual(self.shard.read_bytes(), before)

    def test_stale_bytes_are_detected_and_repaired(self) -> None:
        self.entry()
        self.write(self.manifest, self.meta)
        before = self.manifest.read_bytes()
        self.assertEqual(fa.sync(check=True, quiet=True), 1)
        self.assertEqual(self.manifest.read_bytes(), before)
        self.assertEqual(fa.sync(check=False, quiet=True), 0)
        self.assertEqual(json.loads(self.manifest.read_bytes())["shards"][0]["bytes"], self.shard.stat().st_size)

    def test_cli_check_then_rebuild_after_credit_invalidation(self) -> None:
        initial = self.entry(pr_author="ALICE")
        revised = {**self.data, "attribution_verified": False, "pr_author": "ALICE"}
        self.write(self.src, revised)
        source = self.src.read_bytes()
        files = (self.shard, self.flagship, self.manifest)

        def snapshot():
            return [f.read_bytes() for f in files]

        def cli(*options):
            with mock.patch.object(sys, "argv", ["fold_spec_audits.py", *options]), \
                    contextlib.redirect_stdout(io.StringIO()):
                return fa.main()

        before = snapshot()
        self.assertEqual(cli("--check"), 1)
        self.assertEqual(snapshot(), before)
        self.assertEqual(cli(), 0)
        after = snapshot()
        for f in files[:2]:
            self.assertEqual(json.loads(f.read_bytes())[0]["spec_audits"], [{**initial, "by": "unattributed"}])
        self.assertEqual(cli("--check"), 0)
        self.assertEqual(cli(), 0)
        self.assertEqual(snapshot(), after)
        self.assertEqual(self.src.read_bytes(), source)

    def test_same_date_preserves_two_sources_and_omits_optional_models(self) -> None:
        second = self.src.with_name("z-attachment.json")
        self.write(second, {**self.data, "github_handle": "another", "pr_author": "other",
                            "model": "optional", "models_or_engines": ["service"]})
        with mock.patch.object(fa.sl, "all_submission_files", return_value=[second, self.src]):
            self.assertEqual(fa.sync(check=False, quiet=True), 0)
        refs = json.loads(self.shard.read_bytes())[0]["spec_audits"]
        self.assertEqual(refs, [{"path": fa.sl.rel(f), "by": by, "date": self.data["date"]}
                                for f, by in [(self.src, "alice"), (second, "unattributed")]])
        self.assertEqual(json.loads(self.flagship.read_bytes())[0]["spec_audits"], refs)

    def test_invalid_provenance_and_missing_registry_fail_without_writes(self) -> None:
        baseline = self.entry()
        files = (self.shard, self.flagship, self.manifest)
        before = [f.read_bytes() for f in files]
        for fields in ({"attribution_verified": "false"}, {"attribution_verified": 0},
                       {"pr_author": []}, {"pr_author": " "}):
            with self.subTest(fields=fields):
                self.write(self.src, {**self.data, **fields})
                with self.assertRaises(ValueError):
                    fa.sync(check=False, quiet=True)
        self.write(self.src, self.data)
        with mock.patch.object(fa.bc, "load_maintainers", return_value=(set(), "the maintainers")):
            with self.assertRaises(ValueError):
                fa.sync(check=False, quiet=True)
        self.assertEqual([f.read_bytes() for f in files], before)
        self.assertEqual(self.entry(), baseline)

    def test_duplicate_or_wrong_credits_even_in_flagship(self) -> None:
        normal = self.entry()
        for malformed in (normal, [normal, normal], [{**normal, "by": "someone"}]):
            row = json.loads(self.flagship.read_bytes())[0]
            self.write(self.flagship, [{**row, "spec_audits": malformed}])
            self.assertEqual(fa.sync(check=True, quiet=True), 1)
            self.assertEqual(fa.sync(check=False, quiet=True), 0)
            self.assertEqual(json.loads(self.flagship.read_bytes())[0], row)


if __name__ == "__main__":
    unittest.main()
