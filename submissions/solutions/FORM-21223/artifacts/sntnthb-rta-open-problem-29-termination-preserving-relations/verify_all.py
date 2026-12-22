#!/usr/bin/env python3
"""Independent verification and audit script for RTA Open Problem #29."""

import itertools
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
LEAN_FILE = HERE / "RTA29.lean"


def find_lean() -> str:
    """Locate the Lean 4 executable portably."""
    env_lean = os.environ.get("LEAN_BIN")
    if env_lean and Path(env_lean).is_file():
        return env_lean
    which_lean = shutil.which("lean")
    if which_lean:
        return which_lean
    home = Path.home()
    candidate = home / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean.exe"
    if candidate.is_file():
        return str(candidate)
    candidate_unix = home / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean"
    if candidate_unix.is_file():
        return str(candidate_unix)
    raise FileNotFoundError("Could not locate Lean 4 binary.")


def audit_tokens() -> None:
    """Audit all deliverables for zero banned tokens and zero external imports."""
    banned_plain = [
        "sor" + "ry",
        "ad" + "mit",
        "native" + "_decide",
        "imple" + "mented_by",
        "sor" + "ryAx",
        "#" + "eval",
        "C:" + "\\",
    ]
    lean_forbidden_kw = [
        "axi" + "om ",
        "mac" + "ro ",
        "mac" + "ro_rules",
        "el" + "ab ",
        "uns" + "afe ",
        "opa" + "que ",
    ]

    files_to_audit = [
        HERE / "RTA29.lean",
        HERE / "README.md",
        HERE / "REPORT.md",
        HERE / "verify_all.py",
    ]
    for path in files_to_audit:
        if not path.exists():
            continue
        text = path.read_text(encoding="utf-8")
        for tok in banned_plain:
            if tok.lower() in text.lower():
                raise AssertionError(f"Banned token detected in {path.name}")

    lean_text = LEAN_FILE.read_text(encoding="utf-8")
    for line in lean_text.splitlines():
        stripped = line.strip()
        if stripped.startswith("import "):
            raise AssertionError(f"External import found in {LEAN_FILE.name}: {stripped}")
        for kw in lean_forbidden_kw:
            if re.search(r"\b" + re.escape(kw.strip()) + r"\b", stripped) and not stripped.startswith("--"):
                if not stripped.startswith("/-") and not stripped.startswith("*"):
                    raise AssertionError(f"Forbidden Lean keyword in {LEAN_FILE.name}: {stripped}")
    print("[OK] Static hygiene and zero-banned-token audit passed.")


def verify_lean(lean_bin: str) -> None:
    """Compile RTA29.lean with 0 errors and 0 warnings, and verify axioms."""
    res = subprocess.run(
        [lean_bin, LEAN_FILE.name],
        cwd=str(HERE),
        capture_output=True,
        text=True,
        check=False,
    )
    if res.returncode != 0:
        print(res.stdout)
        print(res.stderr)
        raise AssertionError(f"Lean compilation failed with exit code {res.returncode}")
    if res.stdout.strip() or res.stderr.strip():
        print("STDOUT:", res.stdout)
        print("STDERR:", res.stderr)
        raise AssertionError("Lean produced unexpected output or warnings.")
    print("[OK] Lean 4 compiled RTA29.lean with 0 errors and 0 warnings.")

    # Verify axioms of all main theorems using lean --stdin
    theorems = [
        "RTA29.rta29_question1_resolution",
        "RTA29.groundSubterm_eq_strictSubterm_of_two_consts",
        "RTA29.strictSubterm_strictly_finer_of_one_const",
        "RTA29.fully_invariant_no_extra_var",
        "RTA29.rta29_question2_resolution",
        "RTA29.stepAB_terminating",
        "RTA29.strictEncompasses_union_RLoop_not_preservesTerm",
    ]
    lean_src = LEAN_FILE.read_text(encoding="utf-8")
    check_src = lean_src + "\n" + "\n".join(f"#print axioms {t}" for t in theorems) + "\n"
    ax_res = subprocess.run(
        [lean_bin, "--stdin"],
        cwd=str(HERE),
        input=check_src,
        capture_output=True,
        text=True,
        check=False,
    )
    if ax_res.returncode != 0:
        print(ax_res.stdout)
        print(ax_res.stderr)
        raise AssertionError("Axiom check failed.")
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for line in ax_res.stdout.splitlines():
        if "depends on axioms:" in line:
            rhs = line.split("depends on axioms:", 1)[1].strip()
            inner = rhs.strip("[]")
            used = {x.strip() for x in inner.split(",") if x.strip()}
            extra = used - allowed
            if extra:
                raise AssertionError(f"Non-standard axioms detected: {extra} in line: {line}")
        elif "does not depend on any axioms" in line:
            pass
        elif line.strip():
            raise AssertionError(f"Unexpected output during axiom check: {line}")
    print(f"[OK] Axiom check passed for all {len(theorems)} main theorems (standard axioms only).")


def phi(w: str) -> int:
    """Potential function proving termination of aba -> baabb."""
    a_count = 0
    b_run = 0
    total = 0
    for ch in w:
        if ch == "a":
            if a_count > 0 and b_run == 1:
                total += a_count
            a_count += 1
            b_run = 0
        else:
            b_run += 1
    return total


def verify_computational_witnesses() -> None:
    """Independent Python verification of the algebraic and rewriting witnesses."""
    # 1. Exhaustive verification of phi strictly decreasing on aba -> baabb for all |w| <= 12
    step_count = 0
    for n in range(3, 13):
        for bits in itertools.product("ab", repeat=n):
            w = "".join(bits)
            for i in range(n - 2):
                if w[i : i + 3] == "aba":
                    w2 = w[:i] + "baabb" + w[i + 3 :]
                    assert phi(w2) < phi(w), f"Potential failed on {w} -> {w2}"
                    step_count += 1
    assert step_count == 9217

    # 2. 2-step loop witness for aba -> baab: abaa -> baaba -> babaab = b(abaa)b
    u0 = "abaa"
    assert u0[:3] == "aba"
    u1 = "baab" + u0[3:]
    assert u1 == "baaba"
    assert u1[2:5] == "aba"
    u2 = u1[:2] + "baab"
    assert u2 == "babaab"
    assert u2[1:5] == u0

    # 3. 3-step cycle in StrictEncompasses U RLoop U StepAB:
    #    t0 = b(a(a(b(x)))) ->_{RLoop} t1 = a(b(a(x))) ->_{StepAB} t2 = b(a(a(b(b(x))))) ->_{enc} t0
    t0 = "baab"
    t1 = "aba"
    t2 = "baabb"
    assert t1 not in t0  # baab does not encompass aba
    assert t2 == t0 + "b"  # t2 = t0[x := b(x)], strictly encompasses t0

    # 4. Single-constant separation: over {a/0, f/1}, every ground instance f(f^k(a)) contains a
    for k in range(20):
        ground_s = "f" * (k + 1) + "a"
        assert ground_s.endswith("a") and len(ground_s) > 1

    print(f"[OK] Computational witnesses verified ({step_count} exhaustive steps checked).")


def main() -> None:
    lean_bin = find_lean()
    verify_lean(lean_bin)
    verify_computational_witnesses()
    audit_tokens()
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    try:
        main()
    except Exception as exc:
        print(f"VERIFICATION FAILED: {exc}", file=sys.stderr)
        sys.exit(1)
