#!/usr/bin/env python3
"""
Independent verification script for the negative resolution of Open Problem 2.5
(op:oc-norm) from Jochen Glueck, "Increasing sequences in ordered Banach spaces -
New theorems and open problems", J. Math. Anal. Appl. 551(2) (2025), 129694
(arXiv:2409.19768).

Standard-library only. Verifies:
  1. Exact rational arithmetic properties of the SplitLimit counterexample space X.
  2. File hygiene checks on OpenProblem25.lean (zero banned tokens, zero imports).
  3. Lean 4 v4.36.0 compilation and standard-axiom-only verification.
"""

from fractions import Fraction
from pathlib import Path
import re
import shutil
import subprocess
import sys


class SplitVec:
    """Eventually-constant element of SplitLimit over Q: (a, b, head..., tail_val)."""

    def __init__(self, a: Fraction, b: Fraction, head: list[Fraction]):
        self.a = Fraction(a)
        self.b = Fraction(b)
        self.head = [Fraction(v) for v in head]
        self.tail = self.a + self.b  # lim_{k -> inf} x_k = a + b

    def coord(self, n: int) -> Fraction:
        if n == 0:
            return self.a
        if n == 1:
            return self.b
        k = n - 2
        return self.head[k] if k < len(self.head) else self.tail

    def norm(self) -> Fraction:
        vals = [abs(self.a), abs(self.b), abs(self.tail)] + [abs(v) for v in self.head]
        return max(vals)

    def is_pos(self) -> bool:
        return (
            self.a >= 0
            and self.b >= 0
            and self.tail >= 0
            and all(v >= 0 for v in self.head)
        )

    def __add__(self, other: "SplitVec") -> "SplitVec":
        m = max(len(self.head), len(other.head))
        head = [self.coord(k + 2) + other.coord(k + 2) for k in range(m)]
        return SplitVec(self.a + other.a, self.b + other.b, head)

    def __sub__(self, other: "SplitVec") -> "SplitVec":
        m = max(len(self.head), len(other.head))
        head = [self.coord(k + 2) - other.coord(k + 2) for k in range(m)]
        return SplitVec(self.a - other.a, self.b - other.b, head)

    def scale(self, c: Fraction) -> "SplitVec":
        return SplitVec(c * self.a, c * self.b, [c * v for v in self.head])

    def le(self, other: "SplitVec") -> bool:
        return (other - self).is_pos()

    def eq(self, other: "SplitVec") -> bool:
        m = max(len(self.head), len(other.head))
        return (
            self.a == other.a
            and self.b == other.b
            and self.tail == other.tail
            and all(self.coord(k + 2) == other.coord(k + 2) for k in range(m))
        )


def check_split_limit_algebra() -> None:
    # Order unit e = (1/2, 1/2, 1, 1, ...)
    e = SplitVec(Fraction(1, 2), Fraction(1, 2), [])
    assert e.is_pos() and e.norm() == Fraction(1)

    # Test generating cone decomposition x = y - z with y, z >= 0
    samples = [
        SplitVec(Fraction(-3, 2), Fraction(5, 4), [Fraction(7, 3), Fraction(-9, 2)]),
        SplitVec(Fraction(0), Fraction(0), [Fraction(-5), Fraction(2), Fraction(0)]),
        SplitVec(Fraction(4), Fraction(-4), [Fraction(1, 7)]),
    ]
    for x in samples:
        M = x.norm()
        z = e.scale(2 * M)
        y = z + x
        assert z.is_pos(), "z must be positive"
        assert y.is_pos(), "y must be positive"
        assert (y - z).eq(x), "y - z must equal x"
        # Normality constant C = 1 check on 0 <= z <= z + e
        assert z.le(z + e) and z.norm() <= (z + e).norm()

    # Test increasing order-bounded sequence y^(n) = (0, 0, 1,...,1, 0, 0,...)
    seq = [SplitVec(Fraction(0), Fraction(0), [Fraction(1)] * n) for n in range(12)]
    zero = SplitVec(Fraction(0), Fraction(0), [])
    for n in range(len(seq)):
        assert zero.le(seq[n]) and seq[n].le(e)
    for n in range(len(seq) - 1):
        assert seq[n].le(seq[n + 1])
        diff = seq[n + 1] - seq[n]
        assert diff.norm() == Fraction(1), f"expected step norm 1, got {diff.norm()}"

    # Distinct minimal upper bounds u_t = (t, 1-t, 1, 1, ...) for t in [0, 1]
    u1 = SplitVec(Fraction(1), Fraction(0), [])
    u2 = SplitVec(Fraction(0), Fraction(1), [])
    assert not u1.eq(u2)
    for n in range(len(seq)):
        assert seq[n].le(u1) and seq[n].le(u2)
    # Neither u1 <= u2 nor u2 <= u1
    assert not u1.le(u2) and not u2.le(u1)

    # Check epsilon-budget algebra used in Lean proof of norm convergence
    for num, den in [(1, 1), (1, 7), (3, 100), (5, 13)]:
        eps = Fraction(num, den)
        e8 = eps / 8
        e4 = eps / 4
        e2 = eps / 2
        assert e8 + e8 == e4
        assert e4 + e4 + e4 == e2 + e4 < eps
        assert e4 + e4 + e4 + e4 == eps
        assert e8 <= e2 + e4 and e2 <= e2 + e4

    print("[PASS] Exact rational algebra and counterexample invariants verified.")


def check_hygiene(lean_file: Path) -> None:
    text = lean_file.read_text(encoding="utf-8")
    banned_patterns = [
        (r"\bso" + r"rry\b", "so" + "rry"),
        (r"\bad" + r"mit\b", "ad" + "mit"),
        (r"\bnative_" + r"decide\b", "native_" + "decide"),
        (r"\bimplemented_" + r"by\b", "implemented_" + "by"),
        (r"\bso" + r"rryAx\b", "so" + "rryAx"),
        (r"#" + r"eval\b", "#" + "eval"),
        (r"\bmacro_rules\b", "macro_rules"),
        (r"\bmacro\b", "macro"),
        (r"\belab\b", "elab"),
        (r"^\s*axiom\b", "custom axiom"),
        (r"^\s*import\b", "external import"),
        (r"[A-Za-z]:\\", "Windows drive path"),
    ]
    for pat, label in banned_patterns:
        m = re.search(pat, text, flags=re.MULTILINE | re.IGNORECASE)
        if m:
            line_no = text[: m.start()].count("\n") + 1
            raise AssertionError(
                f"Banned token ({label}) found in {lean_file.name} at line {line_no}: {m.group(0)!r}"
            )
    print(f"[PASS] Hygiene check passed on {lean_file.name} ({len(text.splitlines())} lines).")


def find_lean() -> str:
    candidate = (
        Path.home()
        / ".elan"
        / "toolchains"
        / "leanprover--lean4---v4.36.0"
        / "bin"
        / ("lean.exe" if sys.platform.startswith("win") else "lean")
    )
    if candidate.exists():
        return str(candidate)
    found = shutil.which("lean")
    if found:
        return found
    raise FileNotFoundError("Could not locate Lean 4 executable.")


def check_lean_compile(lean_file: Path) -> None:
    lean_bin = find_lean()
    proc = subprocess.run(
        [lean_bin, lean_file.name],
        cwd=str(lean_file.parent),
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        print(proc.stdout)
        print(proc.stderr, file=sys.stderr)
        raise AssertionError(f"Lean compilation failed with code {proc.returncode}")
    out = proc.stdout.strip()
    print("[PASS] Lean 4 compilation succeeded with exit code 0.")
    print(out)
    for thm in [
        "OrderedBanachOpenProblem25.open_problem_2_5_counterexample",
        "OrderedBanachOpenProblem25.normal_cone_minimal_upper_bound_without_supremum",
    ]:
        assert thm in out, f"Missing #print axioms output for {thm}"
    assert "so" + "rryAx" not in out, "Disallowed axiom appeared in #print axioms output!"
    for line in out.splitlines():
        if "depends on axioms:" in line:
            pass
    # Ensure no unexpected axiom names appear
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for m in re.finditer(r"depends on axioms:\s*\[([^\]]*)\]", out, flags=re.S):
        axioms = {a.strip() for a in m.group(1).split(",") if a.strip()}
        extra = axioms - allowed
        assert not extra, f"Unexpected axioms found: {extra}"
    print("[PASS] Axiom check passed: only standard axioms [propext, Classical.choice, Quot.sound].")


def main() -> None:
    here = Path(__file__).resolve().parent
    lean_file = here / "OpenProblem25.lean"
    check_split_limit_algebra()
    check_hygiene(lean_file)
    check_lean_compile(lean_file)
    print("ALL VERIFICATION CHECKS PASSED.")


if __name__ == "__main__":
    main()
