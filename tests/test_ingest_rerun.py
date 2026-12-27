#!/usr/bin/env python3
"""A re-run of the importer adds new problems only: existing records, ids, statuses and audit fields stay as they are."""
from __future__ import annotations

import copy
import json
import os
import subprocess
import pathlib
import sys
import tempfile
import unittest
from unittest import mock

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

import ingest_massive as im  # noqa: E402


def problem(pid: str, title: str, url: str, **extra: object) -> dict:
    return {
        "id": pid, "title": title, "domain": "Formal Sciences", "field": "Mathematics", "subfield": "Number Theory",
        "scinet_subfield_id": "mathematics__number-theory", "status": "open", "spec_audit": "community_audit_needed",
        "source_type": "openalex_literature", "statement": "s",
        "verification": {"tier": "tier1_formal", "adapter": "lean4", "criteria": "offline test",
                         "verifier_repo": f"verifiers/pending/{pid.lower()}"},
        "agent_prompt_hint": f"Audit & formalize open problem {pid}.",
        "sources": [{"label": "x", "url": url}], **extra,
    }


class RerunTests(unittest.TestCase):
    def setUp(self) -> None:
        self.tmp = tempfile.TemporaryDirectory()
        d = pathlib.Path(self.tmp.name)
        self.saved = (im.SHARDS_DIR, im.MANIFEST_FILE, im.REPORT_FILE)
        im.SHARDS_DIR, im.MANIFEST_FILE, im.REPORT_FILE = d / "shards", d / "manifest.json", d / "report.json"
        self.existing = [
            problem("FORM-20001", "Open problems in sieve theory", "https://doi.org/10.1/abc",
                    status="resolved_elsewhere", resolved_elsewhere={"reason": "r", "source": "s", "marked_on": "2026-12-01"}),
            problem("FORM-20007", "Open questions on prime gaps", "https://openalex.org/W1",
                    spec_audits=[{"path": "p", "by": "alice", "date": "2026-11-30"}]),
        ]
        im.SHARDS_DIR.mkdir()
        shards = []
        for dom, slug in im.DOMAIN_SLUGS.items():
            items = self.existing if dom == "Formal Sciences" else []
            (im.SHARDS_DIR / f"{slug}.json").write_text(json.dumps(items, separators=(",", ":")), encoding="utf-8")
            shards.append({"domain": dom, "slug": slug, "path": f"./data/shards/{slug}.json",
                           "count": len(items), "bytes": (im.SHARDS_DIR / f"{slug}.json").stat().st_size})
        (im.SHARDS_DIR / "flagship.json").write_text("[]", encoding="utf-8")
        manifest = {"shards": shards, "flagship_path": "./data/shards/flagship.json",
                    "total_problems": 2, "domains_covered": 1, "fields_covered": 1, "subfields_covered": 1,
                    "by_domain": {s["domain"]: s["count"] for s in shards},
                    "by_tier": {"tier1_formal": 2}, "by_source": {"openalex_literature": 2}}
        im.MANIFEST_FILE.write_text(json.dumps(manifest), encoding="utf-8")
        im.merge_and_write([], [])
        self.before = self.snapshot()

    def tearDown(self) -> None:
        im.SHARDS_DIR, im.MANIFEST_FILE, im.REPORT_FILE = self.saved
        self.tmp.cleanup()

    def snapshot(self) -> dict[str, bytes]:
        return {p.name: p.read_bytes() for p in im.SHARDS_DIR.iterdir()} | {"manifest": im.MANIFEST_FILE.read_bytes()}

    def shard(self) -> list[dict]:
        return json.loads((im.SHARDS_DIR / "formal-sciences.json").read_text(encoding="utf-8"))

    def test_refetching_the_same_sources_changes_nothing(self) -> None:
        refetched = [problem("FORM-20001", "Open Problems in Sieve Theory.", "https://doi.org/10.1/ABC/"),
                     problem("FORM-20002", "Renamed upstream", "https://openalex.org/W1")]
        im.merge_and_write([], refetched)
        self.assertEqual(self.snapshot(), self.before)

    def test_new_problem_gets_the_next_free_id_even_when_the_fetcher_reused_one(self) -> None:
        im.merge_and_write([], [problem("FORM-20001", "A survey of open problems in additive combinatorics", "https://doi.org/10.1/new")])
        shard = self.shard()
        self.assertEqual(shard[:2], self.existing)
        self.assertEqual(shard[2]["id"], "FORM-20008")
        self.assertEqual(shard[2]["verification"]["verifier_repo"], "verifiers/pending/form-20008")
        self.assertIn("FORM-20008", shard[2]["agent_prompt_hint"])
        self.assertEqual(shard[2]["tags"], ["survey"])

    def test_new_seed_record_is_kept_even_if_its_title_exists(self) -> None:
        seed = problem("NT-0001", "Open questions on prime gaps", "https://example.org/seed")
        im.merge_and_write([seed], [])
        self.assertIn("NT-0001", [p["id"] for p in self.shard()])
        flagship = json.loads((im.SHARDS_DIR / "flagship.json").read_text(encoding="utf-8"))
        self.assertEqual([p["id"] for p in flagship], ["NT-0001"])

    def test_dry_run_writes_nothing(self) -> None:
        im.merge_and_write([], [problem("FORM-20003", "Open problems in sumsets", "https://doi.org/10.1/x")], dry_run=True)
        self.assertEqual(self.snapshot(), self.before)

    def test_missing_shard_stops_the_run(self) -> None:
        (im.SHARDS_DIR / "formal-sciences.json").unlink()
        with self.assertRaises(SystemExit):
            im.merge_and_write([], [])

    def test_missing_manifest_with_shards_stops_the_run(self) -> None:
        im.MANIFEST_FILE.unlink()
        with self.assertRaises(SystemExit):
            im.merge_and_write([], [])

    def test_unknown_domain_stops_the_run(self) -> None:
        with self.assertRaises(SystemExit):
            im.merge_and_write([], [problem("X-20001", "Open problems in alchemy", "https://doi.org/10.1/al", domain="Alchemy")])
        self.assertEqual(self.snapshot(), self.before)

    def test_full_range_stops_the_run(self) -> None:
        with self.assertRaises(SystemExit):
            im.assign_ids([problem("FORM-20001", "t", "u")], {"FORM-29999"})

    def disk(self) -> dict[str, bytes]:
        root = im.MANIFEST_FILE.parent
        return {p.relative_to(root).as_posix(): p.read_bytes() for p in root.rglob("*") if p.is_file()}

    def assert_refused(self, seed=None, fetched=None) -> None:
        before = self.disk()
        for dry in (True, False):
            with self.assertRaises(SystemExit):
                im.merge_and_write(seed or [], fetched or [], dry_run=dry)
            self.assertEqual(self.disk(), before)

    def test_unlisted_present_shard_never_becomes_empty(self) -> None:
        m = json.loads(im.MANIFEST_FILE.read_bytes())
        m["shards"] = [s for s in m["shards"] if s["domain"] != "Formal Sciences"]
        im.MANIFEST_FILE.write_text(json.dumps(m), encoding="utf-8")
        self.assert_refused()
        self.assertEqual(self.shard(), self.existing)

    def test_missing_or_inconsistent_manifest_fields_abort_before_writes(self) -> None:
        original = im.MANIFEST_FILE.read_bytes()
        for key, value in (
            ("total_problems", 1), ("domains_covered", True), ("fields_covered", 9),
            ("subfields_covered", 4), ("by_source", {}), ("by_tier", {}), ("by_domain", {}),
            ("flagship_path", "./data/shards/formal-sciences.json"),
            ("by_impact", {"frontier": 3}), ("fast_track_count", 1),
        ):
            with self.subTest(key=key):
                m = json.loads(original)
                m[key] = value
                im.MANIFEST_FILE.write_text(json.dumps(m), encoding="utf-8")
                self.assert_refused()
        for key, value in (("slug", "other"), ("path", "../outside.json"), ("domain", "Other"),
                           ("count", 9), ("bytes", 1), ("bytes", False)):
            with self.subTest(field=key):
                m = json.loads(original)
                m["shards"][0][key] = value
                im.MANIFEST_FILE.write_text(json.dumps(m), encoding="utf-8")
                self.assert_refused()

    def test_repeated_domain_or_json_key(self) -> None:
        m = json.loads(im.MANIFEST_FILE.read_bytes())
        m["shards"].append(m["shards"][-1])
        im.MANIFEST_FILE.write_text(json.dumps(m), encoding="utf-8")
        self.assert_refused()
        m["shards"].pop()
        im.MANIFEST_FILE.write_text('{"shards":[],' + json.dumps(m)[1:], encoding="utf-8")
        self.assert_refused()

    def test_unexpected_files_and_links_are_not_imported(self) -> None:
        extra = im.SHARDS_DIR / "unexpected.json"
        extra.write_text("[]")
        self.assert_refused()
        extra.unlink()
        actual = im.SHARDS_DIR / "formal-sciences.json"
        backup = actual.rename(actual.parent.parent / "outside.json")
        actual.symlink_to(backup)
        self.assert_refused()
        self.assertTrue(actual.is_symlink())

    def test_matching_file_size_does_not_hide_invalid_data(self) -> None:
        shard = im.SHARDS_DIR / "formal-sciences.json"
        for fields in ({"domain": "Social Sciences"}, {"id": self.existing[0]["id"]},
                       {"sources": []}, {"status": "resolved_elsewhere"}, {"id": "not-an-id"}):
            with self.subTest(keys=list(fields)):
                records = [self.existing[0], {**self.existing[1], **fields}]
                shard.write_bytes(json.dumps(records).encode())
                meta = json.loads(im.MANIFEST_FILE.read_bytes())
                row = next(s for s in meta["shards"] if s["domain"] == "Formal Sciences")
                row["bytes"] = shard.stat().st_size
                im.MANIFEST_FILE.write_bytes(json.dumps(meta).encode())
                self.assert_refused()

    def test_orphan_duplicate_or_inconsistent_flagship(self) -> None:
        current = self.existing[0]
        for copies in ([{**current, "id": "NT-5555"}], [current, current], [{**current, "status": "solved"}]):
            (im.SHARDS_DIR / "flagship.json").write_bytes(json.dumps(copies).encode())
            self.assert_refused()

    def test_conflicting_seed_and_duplicate_seed(self) -> None:
        for key, new_value in (("title", "Different problem"), ("sources", [{"url": "https://example.invalid/2"}])):
            self.assert_refused(seed=[{**self.existing[0], key: new_value}])
        seed = problem("NEW-0001", "Additional seed question", "https://example.invalid/3")
        self.assert_refused(seed=[seed, seed])

    def test_secondary_urls_and_fragments_do_not_duplicate_a_record(self) -> None:
        a = copy.deepcopy(self.existing[0])
        a["sources"].append({"url": "https://openalex.org/W22"})
        b = problem("FORM-20002", "New title", "https://openalex.org/W22#details")
        c = problem("FORM-20003", "Updated title", "https://doi.org/10.1/ABC#section")
        self.assertEqual(im.new_records([a], [b, c]), [])

    def test_dry_run_has_exact_plan_and_does_not_mutate_its_inputs(self) -> None:
        row = problem("FORM-20001", "A survey of open questions on arithmetic", "https://doi.org/10.1/new")
        original = copy.deepcopy(row)
        before = self.disk()
        preview = im.merge_and_write([], [row], dry_run=True)
        self.assertEqual(row, original)
        self.assertEqual(before, self.disk())
        actual = im.merge_and_write([], [row])
        self.assertEqual(row, original)
        self.assertEqual(preview, actual)
        self.assertEqual(actual, json.loads(im.REPORT_FILE.read_bytes()))
        self.assertEqual(actual, json.loads(im.MANIFEST_FILE.read_bytes()))
        self.assertEqual(self.shard()[:2], self.existing)
        written = self.disk()
        im.merge_and_write([], [row])
        self.assertEqual(written, self.disk())

    def test_manifest_extensions_and_existing_source_and_correction_fields_survive(self) -> None:
        meta = json.loads(im.MANIFEST_FILE.read_bytes())
        meta["future"] = {"v": 1}
        for v in meta["shards"]:
            v["extra"] = v["slug"]
        meta["shards"].reverse()
        im.MANIFEST_FILE.write_bytes(json.dumps(meta).encode())
        updated = im.merge_and_write([], [problem("FORM-20002", "Open question", "https://doi.org/10.1/new")])
        self.assertEqual(updated["future"], meta["future"])
        self.assertEqual([s.get("extra") for s in updated["shards"]], [s["slug"] for s in meta["shards"]])
        self.assertEqual(self.shard()[:2], self.existing)
        self.assertEqual(self.shard()[0]["resolved_elsewhere"], self.existing[0]["resolved_elsewhere"])
        self.assertEqual(self.shard()[1]["spec_audits"], self.existing[1]["spec_audits"])

    def test_importer_lock_blocks_another_writer_and_a_preview(self) -> None:
        with im.catalog_files().lock():
            self.assert_refused()

    def test_output_cannot_overwrite_a_late_edit(self) -> None:
        files = im.catalog_files()
        initial = files.start()
        changed = dict(initial)
        changed[im.REPORT_FILE] = b"{}"
        im.MANIFEST_FILE.write_bytes(im.MANIFEST_FILE.read_bytes() + b"\n")
        before = self.disk()
        with files.lock(), self.assertRaises(RuntimeError):
            files.publish(initial, changed)
        self.assertEqual(self.disk(), before)

    def test_clean_bootstrap_then_no_op(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            with mock.patch.multiple(im, SHARDS_DIR=root/"shards", MANIFEST_FILE=root/"catalog_manifest.json",
                                     REPORT_FILE=root/"ingestion_report.json"):
                seed = [problem("NT-0001", "New seed", "https://example.invalid/test")]
                dry = im.merge_and_write(seed, [], dry_run=True)
                self.assertEqual(list(root.iterdir()), [])
                result = im.merge_and_write(seed, [])
                self.assertEqual(dry, result)
                self.assertEqual(len(list(im.SHARDS_DIR.iterdir())), len(im.DOMAIN_SLUGS)+1)
                self.assertEqual(im.load_catalog()[0], seed)
                before = self.disk()
                self.assertEqual(im.merge_and_write(seed, []), result)
                self.assertEqual(self.disk(), before)

    def test_each_replacement_failure_rolls_back_exactly(self) -> None:
        seed = problem("NT-0002", "Additional seed question", "https://example.invalid/3")
        # Exercise both creating a report and replacing an existing one.
        for report_exists in (False, True):
            if report_exists:
                im.REPORT_FILE.write_bytes(b'{"previous":true}\n')
            for target in ("formal-sciences.json", "flagship.json", im.REPORT_FILE.name,
                           im.MANIFEST_FILE.name, "commit-point"):
                with self.subTest(destination=target, report=report_exists):
                    before = self.disk()
                    original = os.replace
                    hits = []

                    def fail_once(src, dst):
                        is_commit = pathlib.Path(src).name == ".catalog-import.pending"
                        if not hits and (pathlib.Path(dst).name == target or (target == "commit-point" and is_commit)):
                            hits.append(target)
                            raise OSError("injected local I/O fault")
                        return original(src, dst)

                    with mock.patch("os.replace", side_effect=fail_once), self.assertRaises(SystemExit):
                        im.merge_and_write([seed], [])
                    self.assertEqual(hits, [target])
                    self.assertEqual(self.disk(), before)
                    self.assertFalse(im.catalog_files().pending.exists())

    def test_staging_error_never_reaches_published_files(self) -> None:
        before = self.disk()
        with mock.patch("catalog_transaction._write", side_effect=OSError("full disk")), self.assertRaises(SystemExit):
            im.merge_and_write([], [problem("FORM-20001", "Other question", "https://example.invalid/new")])
        self.assertEqual(self.disk(), before)
        self.assertFalse(im.catalog_files().pending.exists())

    def interrupt(self, *, during_recovery: bool = False) -> None:
        # Terminate a sandboxed subprocess only, just after the first shard replacement.
        snippet = """
import json, os, pathlib, sys
sys.path.insert(0, sys.argv[1])
import ingest_massive as im
im.SHARDS_DIR, im.MANIFEST_FILE, im.REPORT_FILE = map(pathlib.Path, sys.argv[2:5])
replace = os.replace
def interrupted(src, dst):
    replace(src, dst)
    if pathlib.Path(dst).name == 'formal-sciences.json':
        os._exit(73)
os.replace = interrupted
if sys.argv[6] == "recover":
    im.catalog_files().recover()
else:
    im.merge_and_write([json.loads(sys.argv[5])], [])
"""
        result = subprocess.run([sys.executable, "-B", "-c", snippet, str(ROOT / "scripts"),
                                 str(im.SHARDS_DIR), str(im.MANIFEST_FILE), str(im.REPORT_FILE),
                                 json.dumps(problem("NT-0003", "New seed question", "https://example.invalid/4")),
                                 "recover" if during_recovery else "publish"],
                                capture_output=True, text=True, timeout=20)
        self.assertEqual(result.returncode, 73, result.stderr)
        self.assertTrue(im.catalog_files().pending.is_dir())
        self.assertEqual(len(self.shard()), 2 if during_recovery else 3)

    def test_restart_after_recovery_interruption_cleans_its_staging_area(self) -> None:
        before = self.disk()
        self.interrupt()
        self.interrupt(during_recovery=True)
        files = im.catalog_files()
        self.assertTrue(files.recover())
        self.assertEqual(self.disk(), before)
        self.assertEqual(list(files.private.glob(".catalog-*")), [])

    def test_damaged_plan_is_rejected_before_any_restore(self) -> None:
        before = self.disk()
        self.interrupt()
        files = im.catalog_files()
        plan = files.pending / "plan.json"
        good = plan.read_bytes()
        missing = json.loads(good)
        missing.pop("had_shards_dir")
        for broken in (json.dumps(missing).encode(), good + b" "):
            plan.write_bytes(broken)
            interrupted = self.disk()
            with self.assertRaises(ValueError):
                files.recover()
            self.assertEqual(self.disk(), interrupted)
        plan.write_bytes(good)
        self.assertTrue(files.recover())
        self.assertEqual(self.disk(), before)

    def test_missing_curated_flagship_copy_stops_the_run(self) -> None:
        seed = problem("NT-0004", "Curated fixture", "https://example.invalid/4", source_type="curated_flagship")
        im.merge_and_write([seed], [])
        (im.SHARDS_DIR / "flagship.json").write_bytes(b"[]")
        self.assert_refused(seed=[seed])

    def test_invalid_append_cannot_be_published(self) -> None:
        candidate = problem("FORM-20003", "New offline fixture", "https://example.invalid/test")
        for key in ("adapter", "criteria", "tier"):
            with self.subTest(field=key):
                row = copy.deepcopy(candidate)
                row["verification"].pop(key)
                self.assert_refused(fetched=[row])
        candidate.pop("statement")
        self.assert_refused(fetched=[candidate])

    def test_seed_identity_includes_subfield_and_source_kind(self) -> None:
        for name in ("subfield", "source_type"):
            self.assert_refused(seed=[{**self.existing[0], name: "other"}])

    def test_report_extensions_survive_and_corrupt_report_is_not_overwritten(self) -> None:
        seed = problem("NT-0005", "Curated fixture", "https://example.invalid/5")
        im.REPORT_FILE.write_bytes(b'{"history":"preserved","total_problems":1}')
        result = im.merge_and_write([seed], [])
        self.assertEqual(json.loads(im.REPORT_FILE.read_bytes()), {"history": "preserved", **result})
        im.REPORT_FILE.write_bytes(b'{"truncated":')
        self.assert_refused(fetched=[problem("FORM-20010", "Extra item", "https://example.invalid/6")])

    def test_crash_requires_recovery_then_replay_is_idempotent(self) -> None:
        before = self.disk()
        self.interrupt()
        self.assert_refused()
        with mock.patch.object(sys, "argv", ["ingest_massive.py", "--recover"]):
            im.main()
            im.main()
        self.assertEqual(self.disk(), before)
        self.assertFalse(im.catalog_files().pending.exists())
        seed = problem("NT-0003", "New seed question", "https://example.invalid/4")
        im.merge_and_write([seed], [])
        im.merge_and_write([seed], [])
        self.assertEqual(self.shard(), self.existing + [seed])

    def test_corrupt_backup_and_external_edit_block_recovery_without_overwriting(self) -> None:
        before = self.disk()
        self.interrupt()
        files = im.catalog_files()
        backup = next(files.pending.glob("*.old"))
        for path in (backup, im.MANIFEST_FILE):
            initial = path.read_bytes()
            path.write_bytes(b"changed by another writer")
            guarded = self.disk()
            with self.assertRaises(ValueError):
                files.recover()
            self.assertEqual(guarded, self.disk())
            path.write_bytes(initial)
        self.assertTrue(files.recover())
        self.assertEqual(self.disk(), before)


class KeyAndTitleTests(unittest.TestCase):
    def test_arxiv_doi_abs_and_pdf_links_are_the_same_paper(self) -> None:
        keys = {im.source_key(problem("X-1", "t", u)) for u in (
            "https://doi.org/10.48550/arXiv.2101.00001", "http://arxiv.org/abs/2101.00001v2", "https://arxiv.org/pdf/2101.00001v1.pdf")}
        self.assertEqual(keys, {"arxiv:2101.00001"})

    def test_result_titles_anywhere_in_the_title(self) -> None:
        for bad in (
            "A FORMAL PROOF OF THE KEPLER CONJECTURE",
            "A Simple Proof of the A2 Conjecture",
            "Induced subgraphs of hypercubes and a proof of the Sensitivity Conjecture",
            "The ternary Goldbach conjecture is true",
            "Solutions to four open problems on quorum colorings of graphs",
            "Disproving the Peres conjecture by showing Bell nonlocality from bound entanglement",
            "Steering Bound Entangled States: A Counterexample to the Stronger Peres Conjecture",
        ):
            self.assertTrue(im.is_solution_announcing_title(bad), bad)

    def test_open_problem_titles_are_kept(self) -> None:
        for ok in (
            "Towards a proof of the Riemann hypothesis",
            "Partial solutions to the Erdos unit distance problem",
            "Open problems and solutions for graph colouring",
            "Polynomials with solutions of bounded height",
            "Consequences if the Riemann hypothesis is true",
            "Super-resolution for microscopy: open problems",
            "Solving the happy ending problem for arbitrary n",
            "Review: solutions for grand challenges in goat and sheep production",
            "Open problems in deep learning: solutions for the next decade",
            "Counterexamples for machine learning: open questions",
            "Proof of concept for a quantum memory: open problems",
            "Type I error control when the null hypothesis is true",
            "A tool for protein design and a proof of principle of its use",
        ):
            self.assertFalse(im.is_solution_announcing_title(ok), ok)


if __name__ == "__main__":
    unittest.main()
