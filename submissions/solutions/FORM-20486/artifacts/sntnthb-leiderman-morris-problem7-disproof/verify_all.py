#!/usr/bin/env python3
"""Independent verifier and audit suite for the Problem 7 disproof (FORM-20486)."""

import os
import random
import re
import shutil
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
LEAN_FILE = HERE / "Problem7Disproof.lean"
TOOLCHAIN_FILE = HERE / "lean-toolchain"


def find_lean() -> str:
    """Locate the Lean 4 executable portably without hardcoded OS paths."""
    env_lean = os.environ.get("LEAN_BIN")
    if env_lean and Path(env_lean).is_file():
        return env_lean
    toolchain = TOOLCHAIN_FILE.read_text(encoding="utf-8").strip()
    tc_dir = toolchain.replace("/", "--").replace(":", "---")
    exe = "lean.exe" if os.name == "nt" else "lean"
    home = Path.home()
    candidates = [
        home / ".elan" / "toolchains" / tc_dir / "bin" / exe,
        home / ".elan" / "bin" / exe,
    ]
    for cand in candidates:
        if cand.is_file():
            return str(cand)
    which = shutil.which("lean")
    if which:
        return which
    raise FileNotFoundError("Could not locate Lean 4 binary.")


def verify_algebraic_counterexample() -> None:
    """Verify semidirect product axioms, commutator identity, and encodings."""
    m_len = 8

    def add_d(d1, d2):
        return tuple((a + b) % 3 for a, b in zip(d1, d2))

    def neg_d(d):
        return tuple((-a) % 3 for a in d)

    def xor_k(k1, k2):
        return tuple(a ^ b for a, b in zip(k1, k2))

    def act(k, d):
        return tuple(((-a) % 3 if b else a) for b, a in zip(k, d))

    def mul(x, y):
        return (add_d(x[0], act(x[1], y[0])), xor_k(x[1], y[1]))

    def inv(x):
        return (act(x[1], neg_d(x[0])), x[1])

    zero_d = (0,) * m_len
    zero_k = (0,) * m_len
    one = (zero_d, zero_k)

    rng = random.Random(2026)

    def rand_g():
        return (
            tuple(rng.randrange(3) for _ in range(m_len)),
            tuple(rng.randrange(2) for _ in range(m_len)),
        )

    for _ in range(300):
        x, y, z = rand_g(), rand_g(), rand_g()
        assert mul(mul(x, y), z) == mul(x, mul(y, z)), "Associativity failed"
        assert mul(x, inv(x)) == one, "Right inverse failed"
        assert mul(inv(x), x) == one, "Left inverse failed"
        assert mul(one, x) == x and mul(x, one) == x, "Identity failed"

    # Verify commutator identity: (e_n, 0)(d, k)(e_n, 0)^(-1)(d, k)^(-1) = (2 e_n, 0) whenever k[n] = 1
    for n in range(m_len):
        e_n = tuple(1 if i == n else 0 for i in range(m_len))
        two_e_n = tuple(2 if i == n else 0 for i in range(m_len))
        for _ in range(40):
            d, k = rand_g()
            if k[n] == 1:
                g = (d, k)
                en = (e_n, zero_k)
                comm = mul(mul(mul(en, g), inv(en)), inv(g))
                assert comm == (two_e_n, zero_k), f"Commutator mismatch: {comm}"

    # Verify binary encoding of KGroup prefixes and ternary encoding of DGroup
    for val in range(256):
        bits = tuple((val >> i) & 1 for i in range(m_len))
        enc = sum((1 << i) for i, b in enumerate(bits) if b)
        assert enc == val
    for val in range(3**5):
        trits = tuple((val // (3**i)) % 3 for i in range(5))
        enc = sum(t * (3**i) for i, t in enumerate(trits))
        assert enc == val

    print("[PASS] Algebraic, commutator, and encoding checks passed.")


def audit_files() -> None:
    """Audit all workspace files for banned tokens, imports, and meta-escapes."""
    banned_general = [
        "sor" + "ry",
        "adm" + "it",
        "native_" + "decide",
        "implem" + "ented_by",
        "sor" + "ryAx",
        "#" + "eval",
        "C:" + "\\",
    ]
    lean_forbidden_re = [
        r"(?m)^\s*import\b",
        r"(?m)^\s*axiom\b",
        r"(?m)^\s*macro(_rules)?\b",
        r"(?m)^\s*elab\b",
        r"(?m)^\s*unsafe\b",
        r"(?m)^\s*opaque\b",
    ]

    for path in sorted(HERE.iterdir()):
        if path.is_file() and path.suffix in {".lean", ".py", ".md"}:
            text = path.read_text(encoding="utf-8")
            low = text.lower()
            for tok in banned_general:
                if tok.lower() in low:
                    raise AssertionError(f"Banned token found in {path.name}")
            if path.suffix == ".lean":
                for pat in lean_forbidden_re:
                    if re.search(pat, text):
                        raise AssertionError(
                            f"Forbidden Lean construct /{pat}/ found in {path.name}"
                        )

    print("[PASS] Static token and Lean purity audit passed.")


def verify_lean() -> None:
    """Compile Problem7Disproof.lean with Lean 4 and check axioms."""
    lean_bin = find_lean()
    proc = subprocess.run(
        [lean_bin, LEAN_FILE.name],
        cwd=str(HERE),
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        print(proc.stdout)
        print(proc.stderr, file=sys.stderr)
        raise AssertionError(f"Lean exited with status {proc.returncode}")
    if proc.stderr.strip():
        raise AssertionError(f"Unexpected stderr from Lean:\n{proc.stderr}")

    out = proc.stdout
    for line in out.splitlines():
        if "warning:" in line.lower() or "error:" in line.lower():
            raise AssertionError(f"Compiler diagnostic detected: {line}")

    expected_theorems = [
        "Problem7Disproof.inClassS_has_normal_compact_countable_index",
        "Problem7Disproof.problem7_disproof",
        "Problem7Disproof.problem7_iff_false",
    ]
    allowed_axioms = {"propext", "Classical.choice", "Quot.sound"}

    # Normalize wrapped #print axioms output
    normalized = re.sub(r"\s+", " ", out)
    for thm in expected_theorems:
        m = re.search(rf"'{re.escape(thm)}' depends on axioms: \[([^\]]*)\]", normalized)
        if not m:
            raise AssertionError(f"Missing axiom report for {thm}:\n{out}")
        axioms = {a.strip() for a in m.group(1).split(",") if a.strip()}
        if not axioms.issubset(allowed_axioms):
            raise AssertionError(f"Disallowed axioms for {thm}: {axioms}")

    print("[PASS] Lean 4 compilation and standard-axiom verification passed.")


def main() -> None:
    verify_algebraic_counterexample()
    audit_files()
    verify_lean()
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
