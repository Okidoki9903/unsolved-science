#!/usr/bin/env python3
"""SOC-20781 exact IRR-bound verifier (verifiers/soc-20781-irr-bound/verify.py), checked on the
fixtures of PR #261 (jakeybakeypants-irr-certificate.py) and on random pure-investment partitions."""
from __future__ import annotations

import importlib.util
import json
import pathlib
import random
import subprocess
import sys
import tempfile
import unittest
from fractions import Fraction as Q
from unittest.mock import patch

ROOT = pathlib.Path(__file__).resolve().parent.parent
VDIR = ROOT / "verifiers" / "soc-20781-irr-bound"
spec = importlib.util.spec_from_file_location("irr_verify", VDIR / "verify.py")
irr = importlib.util.module_from_spec(spec)
spec.loader.exec_module(irr)


def payload(cash, blocks, **extra):
    return {"cashflows": [str(Q(x)) for x in cash],
            "blocks": [{"length": n, "rate": str(Q(g))} for n, g in blocks], **extra}


S = Q(1, 3)
CERT = [a * S ** i for i, a in enumerate([-1, 15, -86, 240, -359, 345, -274, 120])]
FIXTURES = {  # label: (cashflows, blocks, exact positive-root count)
    "one pure investment": ([-4, 0, 0, Q(1, 2)], [(4, Q(1, 2))], 1),
    "all roots coincide": ([-1, 5, -10, 10, -5, 1], [(2, 5), (2, 1), (2, Q(1, 5))], 5),
    "repeated roots and a negative net rate": ([-1, 4, -5, 0, 5, -4, 1], [(2, 4), (3, 1), (2, Q(1, 4))], 5),
    "five distinct roots and a complex pair": (
        CERT, [(2, 15 * S), (2, Q(120, 43) * S), (2, Q(345, 359) * S), (2, Q(60, 137) * S)], 5),
}


def random_instance(rng):
    """Pure blocks built from discounted flows with nonpositive prefixes, total 0, positive end."""
    blocks, cash = [], []
    rate = Q(rng.randint(8, 30), rng.randint(1, 6))
    for _ in range(rng.randint(1, 3)):
        d = rng.randint(1, 4)
        v = [-Q(rng.randint(1, 5))] + [Q(rng.randint(-3, 1)) for _ in range(d - 1)]
        pre = []
        for x in v:
            pre.append((pre[-1] if pre else 0) + x)
            if pre[-1] > 0:
                v[len(pre) - 1] -= pre[-1]
                pre[-1] = 0
        v.append(-sum(v))
        if v[-1] <= 0:
            continue
        cash += [x * rate ** j for j, x in enumerate(v)]
        blocks.append((len(v), rate))
        rate = rate / rng.randint(2, 5)
    return cash, blocks


class IrrBoundTests(unittest.TestCase):
    def test_pr261_fixtures(self) -> None:
        for label, (cash, blocks, r) in FIXTURES.items():
            ok, rep = irr.verify_irr_bound(payload(cash, blocks, claimed_positive_roots=r))
            self.assertTrue(ok, (label, rep))
            self.assertEqual(rep["positive_roots_with_multiplicity"], r, label)
            self.assertEqual(rep["mean_product_bound"], "verified", label)

    def test_shipped_examples_and_cli(self) -> None:
        for name in ("example_five_equal_roots.json", "example_five_distinct_roots.json"):
            out = subprocess.run([sys.executable, "-I", str(VDIR / "verify.py"), str(VDIR / name)],
                                 capture_output=True, text=True)
            self.assertEqual(out.returncode, 0, out.stdout + out.stderr)
            self.assertEqual(json.loads(out.stdout)["positive_roots_with_multiplicity"], 5)

    def test_registered_cli(self) -> None:
        example = VDIR / "example_five_equal_roots.json"
        out = subprocess.run(
            [sys.executable, str(ROOT / "tools" / "unsolved.py"), "verify", "SOC-20781",
             str(example)],
            capture_output=True, text=True,
        )
        self.assertEqual(out.returncode, 0, out.stdout + out.stderr)
        report = json.loads(out.stdout)
        self.assertEqual(report["problem_id"], "SOC-20781")
        self.assertEqual(report["mean_product_bound"], "verified")

    def test_cli_does_not_verify_another_problem(self) -> None:
        data = json.loads((VDIR / "example_five_equal_roots.json").read_text())
        data["verifier"] = "soc-20781-irr-bound"
        with tempfile.TemporaryDirectory() as tmp:
            example = pathlib.Path(tmp) / "cashflows.json"
            example.write_text(json.dumps(data))
            out = subprocess.run(
                [sys.executable, str(ROOT / "tools" / "unsolved.py"), "verify", "SOC-20782",
                 str(example)],
                capture_output=True, text=True,
            )
        self.assertEqual(out.returncode, 1, out.stdout + out.stderr)
        self.assertIn("No local verifier registered yet for SOC-20782", out.stderr)

    def test_refinement_excludes_left_endpoint(self) -> None:
        # The interval (1, 3] contains 3/2. The root at 1 belongs to the preceding interval.
        poly = [Q(2), Q(-5), Q(3)]
        lo, hi = irr.refine(poly, [Q(1), Q(3)])
        self.assertLessEqual(lo, Q(3, 2))
        self.assertGreaterEqual(hi, Q(3, 2))

    def test_unresolved_mean_product_does_not_pass(self) -> None:
        cash, blocks, _ = FIXTURES["five distinct roots and a complex pair"]
        with patch.object(irr, "refine", side_effect=lambda poly, interval: interval):
            ok, report = irr.verify_irr_bound(payload(cash, blocks))
        self.assertFalse(ok)
        self.assertTrue(report["outer_bound_verified"])
        self.assertFalse(report["exact_identity_verified"])
        self.assertEqual(report["mean_product_bound"], "inconclusive")

    def test_small_single_root(self) -> None:
        rate = Q(1, 10**100)
        lo, hi = irr.refine([Q(1), -rate], [Q(0), Q(1, 10**12)])
        self.assertLessEqual(lo, rate)
        self.assertGreaterEqual(hi, rate)
        ok, report = irr.verify_irr_bound(payload([-1, rate], [(2, rate)]))
        self.assertTrue(ok, report)
        self.assertEqual(report["mean_product_bound"], "verified")

    def test_random_partitions_satisfy_the_bound(self) -> None:
        rng, seen = random.Random(20781), 0
        for _ in range(300):
            cash, blocks = random_instance(rng)
            if len(blocks) == 0 or not cash[0] < 0 < cash[-1]:
                continue
            ok, rep = irr.verify_irr_bound(payload(cash, blocks))
            self.assertTrue(ok, (cash, blocks, rep))
            self.assertEqual(rep["positive_roots_with_multiplicity"] % 2, 1)  # a_0 < 0 < a_n
            seen += 1
        self.assertGreater(seen, 100)

    def test_rejections(self) -> None:
        cash, blocks, _ = FIXTURES["all roots coincide"]
        bad = {
            "wrong claimed r": payload(cash, blocks, claimed_positive_roots=3),
            "block rate not the discount rate": payload(cash, [(2, 5), (2, 1), (2, Q(1, 4))]),
            "rates not decreasing": payload(cash, [(2, 1), (2, 5), (2, Q(1, 5))]),
            "lengths do not add up": payload(cash, [(2, 5), (2, 1), (1, Q(1, 5))]),
            "fractional length": payload(cash, [(2.5, 5), (2, 1), (2, Q(1, 5))]),
            "a_0 not negative": payload([1] + cash[1:], blocks),
            "prefix positive": payload([-1, 5, -10, 10, -5, 1], [(6, 1)]),
            "float rate": {**payload(cash, blocks), "blocks": [{"length": 6, "rate": 1.0}]},
            "cashflows object": {"cashflows": {"-1": 0, "2": 0},
                                 "blocks": [{"length": 2, "rate": "2"}]},
            "missing blocks": {"cashflows": ["-1", "2"]},
        }
        for label, p in bad.items():
            ok, rep = irr.verify_irr_bound(p)
            self.assertFalse(ok, label)
            self.assertFalse(rep["exact_identity_verified"], label)

    def test_near_coincident_roots_counted_exactly(self) -> None:
        eps = Q(1, 10 ** 9)  # roots 1, 1, 1 + eps of -(x-1)^2 (x-1-eps): a double and a simple root
        poly = [Q(1)]
        for root in (1, 1, 1 + eps):
            poly = [a - root * b for a, b in zip(poly + [Q(0)], [Q(0)] + poly)]
        parts = irr.squarefree_parts(poly)
        self.assertEqual(sorted(parts), [1, 2])
        self.assertEqual([len(irr.isolate(parts[k])) for k in (1, 2)], [1, 1])


if __name__ == "__main__":
    unittest.main()
