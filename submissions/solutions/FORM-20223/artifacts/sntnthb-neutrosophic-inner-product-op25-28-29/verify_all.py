"""
Portable, stdlib-only verification suite for FORM-20223 (Open Problems 25, 28, 29):
  - Runs Lean 4 (v4.36.0) on NeutrosophicInnerProduct.lean with cwd=HERE
  - Verifies zero errors, zero warnings, and standard-only axioms ([propext, Quot.sound])
  - Audits all files for forbidden tokens (constructed dynamically)
  - Independently verifies every algebraic identity, cone property, Lagrange identity,
    Cauchy-Schwarz dichotomy (n <= 2 vs n >= 3), Bessel's identity, Plancherel's identity,
    and Parseval's identity in exact rational arithmetic across n = 1..7 and d = 1..4.
"""

from fractions import Fraction
from pathlib import Path
import random
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
LEAN_FILE = HERE / "NeutrosophicInnerProduct.lean"


class RNI:
    """Exact element of F_n(I) over Q."""

    def __init__(self, n: int, a0, cyc):
        assert n >= 1 and len(cyc) == n
        self.n = n
        self.a0 = Fraction(a0)
        self.cyc = tuple(Fraction(x) for x in cyc)

    def __eq__(self, other) -> bool:
        return (
            isinstance(other, RNI)
            and self.n == other.n
            and self.a0 == other.a0
            and self.cyc == other.cyc
        )

    def __add__(self, other: "RNI") -> "RNI":
        assert self.n == other.n
        return RNI(
            self.n,
            self.a0 + other.a0,
            [self.cyc[i] + other.cyc[i] for i in range(self.n)],
        )

    def __sub__(self, other: "RNI") -> "RNI":
        assert self.n == other.n
        return RNI(
            self.n,
            self.a0 - other.a0,
            [self.cyc[i] - other.cyc[i] for i in range(self.n)],
        )

    def __neg__(self) -> "RNI":
        return RNI(self.n, -self.a0, [-x for x in self.cyc])

    def __mul__(self, other: "RNI") -> "RNI":
        assert self.n == other.n
        n = self.n
        a0, b0 = self.a0, other.a0
        res = []
        for r in range(n):
            s = a0 * other.cyc[r] + self.cyc[r] * b0
            for j in range(n):
                s += self.cyc[j] * other.cyc[(r - j) % n]
            res.append(s)
        return RNI(n, a0 * b0, res)

    def star(self) -> "RNI":
        n = self.n
        return RNI(n, self.a0, [self.cyc[(-r) % n] for r in range(n)])

    def tr(self) -> Fraction:
        return 2 * self.a0 + self.cyc[0]

    def phi(self):
        c = list(self.cyc)
        c[0] += self.a0
        return self.a0, tuple(c)

    @staticmethod
    def zero(n: int) -> "RNI":
        return RNI(n, 0, [0] * n)

    @staticmethod
    def one(n: int) -> "RNI":
        return RNI(n, 1, [0] * n)

    @staticmethod
    def gen_i(n: int, j: int) -> "RNI":
        c = [0] * n
        c[j % n] = 1
        return RNI(n, 0, c)


def ip_star(xs, ys, n: int) -> RNI:
    acc = RNI.zero(n)
    for x, y in zip(xs, ys):
        acc = acc + x * y.star()
    return acc


def ip_bil(xs, ys, n: int) -> RNI:
    acc = RNI.zero(n)
    for x, y in zip(xs, ys):
        acc = acc + x * y
    return acc


def find_lean_executable() -> str:
    found = shutil.which("lean")
    if found:
        return found
    home = Path.home()
    candidates = [
        home / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean.exe",
        home / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean",
        home / ".elan" / "bin" / "lean.exe",
        home / ".elan" / "bin" / "lean",
    ]
    for cand in candidates:
        if cand.exists():
            return str(cand)
    raise RuntimeError("Could not locate Lean 4 executable on PATH or under ~/.elan")


def check_lean() -> None:
    lean_exe = find_lean_executable()
    proc = subprocess.run(
        [lean_exe, LEAN_FILE.name],
        cwd=str(HERE),
        capture_output=True,
        text=True,
        check=False,
    )
    stdout = proc.stdout.strip()
    stderr = proc.stderr.strip()
    if proc.returncode != 0:
        raise RuntimeError(f"Lean compilation failed:\nSTDOUT:\n{stdout}\nSTDERR:\n{stderr}")
    if stderr:
        raise RuntimeError(f"Lean emitted stderr warnings/errors:\n{stderr}")
    expected_axioms = [
        "'NeutrosophicInnerProduct.open_problem_25_resolution' depends on axioms: [propext, Quot.sound]",
        "'NeutrosophicInnerProduct.open_problem_28_resolution' depends on axioms: [propext, Quot.sound]",
        "'NeutrosophicInnerProduct.open_problem_29_resolution' depends on axioms: [propext, Quot.sound]",
    ]
    lines = [ln.strip() for ln in stdout.splitlines() if ln.strip()]
    for exp in expected_axioms:
        if exp not in lines:
            raise RuntimeError(f"Missing expected axiom line:\n  {exp}\nActual output:\n{stdout}")
    if len(lines) != len(expected_axioms):
        raise RuntimeError(f"Unexpected extra Lean output (warnings?):\n{stdout}")
    print("[PASS] Lean 4 compilation: 0 errors, 0 warnings, constructive axioms [propext, Quot.sound].")


def audit_files() -> None:
    banned_tokens = [
        "sor" + "ry",
        "ad" + "mit",
        "native_" + "decide",
        "implemented_" + "by",
        "sor" + "ry" + "Ax",
        "#ev" + "al",
        "C:" + "\\",
    ]
    banned_lean_keywords = [
        "axiom ",
        "opaque ",
        "unsafe ",
        "macro ",
        "macro_rules",
        "elab ",
    ]
    target_files = [
        HERE / "NeutrosophicInnerProduct.lean",
        HERE / "verify_all.py",
        HERE / "README.md",
        HERE / "REPORT.md",
    ]
    for path in target_files:
        if not path.exists():
            raise RuntimeError(f"Required file missing: {path.name}")
        text = path.read_text(encoding="utf-8")
        low = text.lower()
        for tok in banned_tokens:
            if tok.lower() in low:
                raise RuntimeError(f"Forbidden token found in {path.name}")
        if path.suffix == ".lean":
            for kw in banned_lean_keywords:
                if kw in text:
                    raise RuntimeError(f"Forbidden Lean keyword {kw!r} found in {path.name}")
    print("[PASS] Static audit: zero forbidden tokens or unsafe Lean constructs.")


def check_mathematics() -> None:
    rng = random.Random(20261222)
    for n in range(1, 8):
        # Open Problem 25: ring axioms, involution, trace positivity & faithfulness
        for _ in range(15):
            x = RNI(n, rng.randint(-3, 3), [rng.randint(-3, 3) for _ in range(n)])
            y = RNI(n, rng.randint(-3, 3), [rng.randint(-3, 3) for _ in range(n)])
            z = RNI(n, rng.randint(-3, 3), [rng.randint(-3, 3) for _ in range(n)])
            assert x * y == y * x
            assert (x * y) * z == x * (y * z)
            assert (x * y).star() == x.star() * y.star()
            assert x.star().star() == x
            xx = x * x.star()
            a0, c = x.phi()
            assert xx.tr() == a0 * a0 + sum(v * v for v in c)
            assert xx.tr() >= 0
            assert (xx.tr() == 0) == (x == RNI.zero(n))
            assert xx == xx.star()

        # Open Problem 28: Lagrange identity, Cauchy-Schwarz, equality, and n<=2 vs n>=3 dichotomy
        for d in range(1, 5):
            X = [RNI(n, rng.randint(-2, 2), [rng.randint(-2, 2) for _ in range(n)]) for _ in range(d)]
            Y = [RNI(n, rng.randint(-2, 2), [rng.randint(-2, 2) for _ in range(n)]) for _ in range(d)]
            lhs = ip_star(X, X, n) * ip_star(Y, Y, n) - ip_star(X, Y, n) * ip_star(Y, X, n)
            rhs = RNI.zero(n)
            for i in range(d):
                for j in range(i + 1, d):
                    minor = X[i] * Y[j] - X[j] * Y[i]
                    rhs = rhs + minor * minor.star()
            assert lhs == rhs
            assert lhs.tr() >= 0
            assert ip_star(X, Y, n).tr() ** 2 <= ip_star(X, X, n).tr() * ip_star(Y, Y, n).tr()

            # Collinear equality case: Y = alpha * X
            alpha = RNI(n, rng.randint(-2, 2), [rng.randint(-2, 2) for _ in range(n)])
            Y_col = [alpha * xi for xi in X]
            diff_col = ip_star(X, X, n) * ip_star(Y_col, Y_col, n) - ip_star(X, Y_col, n) * ip_star(Y_col, X, n)
            assert diff_col == RNI.zero(n)

        if n <= 2:
            for _ in range(10):
                z = RNI(n, rng.randint(-3, 3), [rng.randint(-3, 3) for _ in range(n)])
                assert z.star() == z
        else:
            w = RNI.gen_i(n, 1) - RNI.gen_i(n, n - 1)
            assert w != RNI.zero(n)
            assert (w * w).tr() == Fraction(-2)
            X = [RNI.one(n), RNI.zero(n)]
            Y = [RNI.zero(n), w]
            delta = ip_bil(X, X, n) * ip_bil(Y, Y, n) - ip_bil(X, Y, n) * ip_bil(X, Y, n)
            assert delta.tr() == Fraction(-2)

        # Open Problem 29: Bessel's identity, Plancherel's identity, Parseval's identity
        d = 3
        E = [[RNI.one(n) if i == j else RNI.zero(n) for i in range(d)] for j in range(d)]
        X = [RNI(n, rng.randint(-2, 2), [rng.randint(-2, 2) for _ in range(n)]) for _ in range(d)]
        Y = [RNI(n, rng.randint(-2, 2), [rng.randint(-2, 2) for _ in range(n)]) for _ in range(d)]

        # Parseval (*-Hermitian)
        p_sum = RNI.zero(n)
        for e in E:
            c = ip_star(X, e, n)
            p_sum = p_sum + c * c.star()
        assert p_sum == ip_star(X, X, n)

        # Plancherel (*-Hermitian)
        pl_sum = RNI.zero(n)
        for e in E:
            pl_sum = pl_sum + ip_star(X, e, n) * ip_star(Y, e, n).star()
        assert pl_sum == ip_star(X, Y, n)

        # Bessel's identity on partial orthonormal family (m = 2 < d = 3)
        b_sum = RNI.zero(n)
        R = list(X)
        for p in range(2):
            c = ip_star(X, E[p], n)
            b_sum = b_sum + c * c.star()
            R = [R[i] - c * E[p][i] for i in range(d)]
        assert ip_star(X, X, n) - b_sum == ip_star(R, R, n)
        assert (ip_star(X, X, n) - b_sum).tr() >= 0

        # Bilinear Parseval contrast
        pb_sum = RNI.zero(n)
        for e in E:
            c = ip_bil(X, e, n)
            pb_sum = pb_sum + c * c
        assert pb_sum == ip_bil(X, X, n)

    print("[PASS] Independent exact rational checks passed for n = 1..7, d = 1..4.")


def main() -> None:
    audit_files()
    check_lean()
    check_mathematics()
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    try:
        main()
    except Exception as exc:
        print(f"[FAIL] {exc}", file=sys.stderr)
        sys.exit(1)
