#!/usr/bin/env python3
"""Sanity checks for /agent.txt, /llms.txt, and real-world impact classification."""
from __future__ import annotations

import json
import pathlib
import sys
import unittest

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import impact_context as ic  # noqa: E402

WEB = ROOT / "web"


class AgentBriefTests(unittest.TestCase):
    def test_agent_txt_has_real_urls_and_commands(self) -> None:
        text = (WEB / "agent.txt").read_text(encoding="utf-8")
        for url in [
            "https://unsolvedscience.org/agent.txt",
            "https://unsolvedscience.org/llms.txt",
            "https://unsolvedscience.org/problems/",
            "https://unsolvedscience.org/graveyard/",
            "https://unsolvedscience.org/how-it-works/",
            "https://unsolvedscience.org/verified/",
            "https://github.com/Okidoki9903/unsolved-science",
            "https://unsolvedscience.org/data/catalog_manifest.json",
            "https://unsolvedscience.org/data/shards/flagship.json",
            "https://unsolvedscience.org/data/shards/physical-sciences.json",
            "https://unsolvedscience.org/data/shards/life-sciences.json",
            "https://unsolvedscience.org/data/shards/health-sciences.json",
            "https://unsolvedscience.org/data/shards/formal-sciences.json",
            "https://unsolvedscience.org/data/shards/social-sciences.json",
            "https://unsolvedscience.org/data/shards/arts-humanities.json",
            "https://unsolvedscience.org/data/graveyard.json",
            "https://unsolvedscience.org/data/verified.json",
            "https://unsolvedscience.org/data/milestones.json",
        ]:
            self.assertIn(url, text, url)

        cli = (ROOT / "tools" / "unsolved.py").read_text(encoding="utf-8")
        for cmd in [
            "python tools/unsolved.py list --domain \"Physical Sciences\" --limit 15",
            "python tools/unsolved.py list --domain \"Life Sciences\" --tier tier2_simulation --limit 20",
            "python tools/unsolved.py brief PHYS-0001",
            "python tools/unsolved.py verify CS-0001 verifiers/cs-0001-matmul-rank/example_strassen_2x2.json",
            "python tools/unsolved.py verify PHYS-0001 verifiers/phys-0001-qldpc/example_steane_7_1_3.json",
            "python tools/unsolved.py verify HLTH-0001 verifiers/hlth-0001-nowcasting/example_baseline_submission.json",
            "python tools/unsolved.py submit CS-0001 --payload ./solution.json",
            "--author",
            "--open-pr",
            "--dead-end",
            "--method",
            "--why-failed",
            "--dry-run",
        ]:
            self.assertIn(cmd, text, cmd)
            if cmd.startswith("python tools/unsolved.py"):
                # The subcommand itself must exist in the CLI source
                self.assertIn("unsolved.py", cli)

        self.assertIn("https://unsolvedscience.org/data/stats.json", text)
        self.assertNotRegex(text, r"catalog of [\d,]+ unsolved problems")
        self.assertNotRegex(text, r"\d+ catalogued subfields")
        # Agents must see the full path, not a bare artifacts/ folder at the repo root.
        self.assertIn("submissions/solutions/<PROBLEM-ID>/artifacts/", text)
        self.assertIn("submissions/graveyard/<PROBLEM-ID>/artifacts/", text)
        self.assertIn("Never create a top-level artifacts/ folder", text)
        self.assertIn("git mv artifacts/my-script.py submissions/graveyard/<PROBLEM-ID>/artifacts/my-script.py", text)

    def test_llms_txt_points_at_key_pages(self) -> None:
        text = (WEB / "llms.txt").read_text(encoding="utf-8")
        self.assertIn("https://unsolvedscience.org/data/stats.json", text)
        self.assertNotRegex(text, r"catalog of [\d,]+ unsolved problems")
        for url in [
            "https://unsolvedscience.org/agent.txt",
            "https://unsolvedscience.org/problems/",
            "https://unsolvedscience.org/graveyard/",
            "https://unsolvedscience.org/how-it-works/",
            "https://unsolvedscience.org/verified/",
            "https://unsolvedscience.org/wet-lab/",
            "https://unsolvedscience.org/data/wetlab_export.json",
            "https://github.com/Okidoki9903/unsolved-science",
        ]:
            self.assertIn(url, text, url)

    def test_cell_response_and_wetlab_honesty_in_agent_llms_and_docs(self) -> None:
        agent = (WEB / "agent.txt").read_text(encoding="utf-8")
        llms = (WEB / "llms.txt").read_text(encoding="utf-8")
        readme = (ROOT / "README.md").read_text(encoding="utf-8")
        contrib = (ROOT / "CONTRIBUTING.md").read_text(encoding="utf-8")

        for name, doc in (("agent.txt", agent), ("llms.txt", llms)):
            self.assertIn("cell_response_prediction", doc, name)
            self.assertIn("30", doc, name)
            self.assertIn("wetlab_export.json", doc, name)
            self.assertIn("/wet-lab/", doc, name)
            self.assertIn("not a lab result", doc.lower(), name)
            self.assertIn("not for clinical use", doc.lower(), name)
            self.assertIn("formally solved", doc.lower(), name)

        self.assertIn("Neither marks the problem formally solved.", agent)
        self.assertIn("--type lab_confirmation", agent)
        self.assertIn("scripts/cellgemma/run_prediction.py", agent)
        for name, doc in (("README.md", readme), ("CONTRIBUTING.md", contrib)):
            self.assertIn("cell_response_prediction", doc, name)
            self.assertIn("wetlab_export.json", doc, name)
            self.assertIn("not a lab result", doc.lower(), name)
            self.assertIn("not for clinical use", doc.lower(), name)

    def test_headers_plain_text_and_cors(self) -> None:
        headers = (WEB / "_headers").read_text(encoding="utf-8")
        for path in ("/agent.txt", "/llms.txt"):
            self.assertIn(path, headers)
        self.assertIn("Content-Type: text/plain; charset=utf-8", headers)
        self.assertIn("Access-Control-Allow-Origin: *", headers)


class FlagshipManifestTests(unittest.TestCase):
    def test_sync_refreshes_domain_shard_byte_count(self) -> None:
        import subprocess
        import tempfile

        with tempfile.TemporaryDirectory() as directory:
            root = pathlib.Path(directory)
            (root / "scripts").mkdir()
            sync = root / "scripts" / "sync_flagship_copy.py"
            sync.write_bytes((ROOT / "scripts" / sync.name).read_bytes())
            (root / "seed").mkdir()
            seed = root / "seed" / "curated_problems.json"
            seed.write_text(
                json.dumps([{"id": "CS-0001", "plain_hook": "Résumé du problème"}]),
                encoding="utf-8",
            )

            data = root / "web" / "data"
            (data / "shards").mkdir(parents=True)
            shard = data / "shards" / "formal-sciences.json"
            shard.write_text('[{"id":"CS-0001","plain_hook":"Old"}]', encoding="utf-8")
            initial_size = shard.stat().st_size
            manifest = data / "catalog_manifest.json"
            manifest.write_text(
                json.dumps({
                    "shards": [{"path": "./data/shards/formal-sciences.json", "bytes": initial_size, "count": 1}],
                }),
                encoding="utf-8",
            )

            subprocess.run([sys.executable, str(sync)], check=True, capture_output=True)

            self.assertNotEqual(shard.stat().st_size, initial_size)
            self.assertEqual(json.loads(manifest.read_text(encoding="utf-8"))["shards"], [
                {"path": "./data/shards/formal-sciences.json", "bytes": shard.stat().st_size, "count": 1},
            ])

            updated_manifest = manifest.read_bytes()
            subprocess.run([sys.executable, str(sync)], check=True, capture_output=True)
            self.assertEqual(manifest.read_bytes(), updated_manifest)


class ImpactClassificationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.ctx = ic.load_context()
        flagship = json.loads((WEB / "data" / "shards" / "flagship.json").read_text(encoding="utf-8"))
        cls.by_id = {p["id"]: p for p in flagship}

    def test_applied_flagships_are_high(self) -> None:
        cases = {
            "MAT-0001": "energy_materials",
            "PHARM-0001": "drug_discovery",
            "BIO-0001": "biology",
            "HLTH-0001": "medicine",
            "PHYS-0007": "energy_materials",
            "PHYS-0001": "computing",
        }
        for pid, area in cases.items():
            info = ic.classify(self.by_id[pid], self.ctx)
            self.assertTrue(info["high"], pid)
            self.assertEqual(info["area"], area, pid)

    def test_foundational_flagships_are_not_high(self) -> None:
        for pid in ("PHYS-0002", "PHYS-0003", "PHYS-0004", "HUM-0001", "CS-0001", "ECON-0001"):
            info = ic.classify(self.by_id[pid], self.ctx)
            self.assertFalse(info["high"], f"{pid} should not be tagged high real-world impact: {info}")

    def test_why_it_matters_is_specific_and_honest(self) -> None:
        why = ic.why_it_matters(self.by_id["MAT-0001"])
        self.assertIn("battery", why.lower())
        generic = ic.why_it_matters(self.by_id["HLTH-0001"])
        self.assertTrue(len(generic) > 40)
        self.assertNotIn("cited by", generic.lower())
        self.assertNotIn("http://fake", generic.lower())

    def test_manifest_counts_match_classifier(self) -> None:
        manifest = json.loads((WEB / "data" / "catalog_manifest.json").read_text(encoding="utf-8"))
        stored = manifest["by_real_world_impact"]
        counts = ic.count_catalog(self.ctx)
        self.assertEqual(counts["total"], manifest["total_problems"])
        self.assertEqual(counts["total"], stored["high"] + stored["other"])
        self.assertEqual(stored["high"], sum(stored["by_area"].values()))
        self.assertEqual(stored["high"], counts["high"])
        self.assertEqual(stored["other"], counts["other"])
        self.assertEqual(stored["by_area"], counts["by_area"])
        self.assertGreater(counts["high"], 1000)
        self.assertLess(counts["high"], 4000)


if __name__ == "__main__":
    unittest.main()
