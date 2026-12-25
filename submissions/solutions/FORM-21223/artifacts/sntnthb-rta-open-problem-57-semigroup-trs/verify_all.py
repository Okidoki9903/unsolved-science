#!/usr/bin/env python3
"""
Standalone verification suite for RTA Open Problem #57 (FORM-21223).

Checks:
  1. Compiles RTA57.lean with Lean 4 (v4.36.0) from HERE, verifying 0 errors,
     0 warnings, and strictly standard axioms only.
  2. Audits all project files for forbidden tokens, meta-programming constructs,
     and non-portable paths.
  3. Independently verifies the unary-projection loop obstruction and both
     tightness witnesses (ba -> abb with constants; (x*x)*x -> x*(x*(x*x))
     without associativity) computationally in pure Python.
"""

from __future__ import annotations

import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
LEAN_FILE = HERE / "RTA57.lean"

EXPECTED_THEOREMS = [
    "RTA57.assoc_trs_strictly_length_decreasing",
    "RTA57.rta57_plain_trs_structural",
    "RTA57.rta57_plain_trs_reduced",
    "RTA57.rta57_plain_trs_right_reduced",
    "RTA57.with_constants_length_increasing_witness",
    "RTA57.non_assoc_length_increasing_witness",
]

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def find_lean() -> str:
    env_lean = os.environ.get("LEAN_BIN")
    if env_lean and Path(env_lean).is_file():
        return env_lean
    which_lean = shutil.which("lean")
    if which_lean:
        return which_lean
    home = Path.home()
    candidate = home / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / (
        "lean.exe" if os.name == "nt" else "lean"
    )
    if candidate.is_file():
        return str(candidate)
    raise FileNotFoundError("Could not locate Lean 4 executable; set LEAN_BIN or put lean on PATH.")


def check_lean() -> None:
    lean_bin = find_lean()
    proc = subprocess.run(
        [lean_bin, LEAN_FILE.name],
        cwd=str(HERE),
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        print("LEAN COMPILATION FAILED:")
        print(proc.stdout)
        print(proc.stderr)
        sys.exit(1)
    if proc.stderr.strip():
        print("LEAN PRODUCED STDERR OUTPUT:")
        print(proc.stderr)
        sys.exit(1)

    lines = [ln.strip() for ln in proc.stdout.splitlines() if ln.strip()]
    for ln in lines:
        if "warning:" in ln.lower() or "error:" in ln.lower():
            print("LEAN WARNING/ERROR DETECTED:", ln)
            sys.exit(1)

    found: dict[str, set[str]] = {}
    pat = re.compile(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$")
    for ln in lines:
        m = pat.match(ln)
        if m:
            thm = m.group(1)
            axs = {a.strip() for a in m.group(2).split(",") if a.strip()}
            found[thm] = axs

    for thm in EXPECTED_THEOREMS:
        if thm not in found:
            print(f"MISSING AXIOM REPORT FOR: {thm}")
            sys.exit(1)
        bad = found[thm] - ALLOWED_AXIOMS
        if bad:
            print(f"NON-STANDARD AXIOMS IN {thm}: {sorted(bad)}")
            sys.exit(1)

    print(f"[PASS] Lean 4 compiled {LEAN_FILE.name} cleanly (0 errors, 0 warnings, {len(EXPECTED_THEOREMS)} theorems verified).")


def check_hygiene() -> None:
    # Build audit tokens dynamically so this script contains zero literal banned tokens.
    banned_everywhere = [
        "sor" + "ry",
        "adm" + "it",
        "native_" + "decide",
        "implem" + "ented_by",
        "sor" + "ryAx",
        "#ev" + "al",
        "C:" + "\\",
    ]
    banned_lean_only = [
        "axi" + "om ",
        "mac" + "ro ",
        "mac" + "ro_rules",
        "el" + "ab ",
        "uns" + "afe ",
        "opa" + "que ",
    ]

    files_to_audit = [
        HERE / "RTA57.lean",
        HERE / "README.md",
        HERE / "REPORT.md",
        HERE / "verify_all.py",
    ]
    for path in files_to_audit:
        if not path.is_file():
            print(f"MISSING REQUIRED FILE: {path.name}")
            sys.exit(1)
        text = path.read_text(encoding="utf-8")
        low = text.lower()
        for tok in banned_everywhere:
            if tok.lower() in low:
                print(f"FORBIDDEN TOKEN DETECTED in {path.name}")
                sys.exit(1)
        if path.suffix == ".lean":
            for ln in text.splitlines():
                stripped = ln.strip()
                if stripped.startswith("--") or stripped.startswith("/-"):
                    continue
                for tok in banned_lean_only:
                    if stripped.startswith(tok) or f" {tok}" in stripped:
                        print(f"FORBIDDEN LEAN CONSTRUCT DETECTED in {path.name}: {ln}")
                        sys.exit(1)
                if stripped.startswith("import "):
                    print(f"EXTERNAL IMPORT DETECTED in {path.name}: {ln}")
                    sys.exit(1)

    print(f"[PASS] Hygiene audit passed across {len(files_to_audit)} files.")


def check_computational_witnesses() -> None:
    # 1. Verify ba -> abb termination measure and confluence on all words of length <= 8
    def ba_eval(w: tuple[int, ...]) -> int:
        x = 0
        for c in w:
            if c == 0:
                x = 3 * x
            elif c == 1:
                x = x + 1
        return x

    def ba_steps(w: tuple[int, ...]) -> list[tuple[int, ...]]:
        res = []
        for i in range(len(w) - 1):
            if w[i] == 1 and w[i + 1] == 0:
                res.append(w[:i] + (0, 1, 1) + w[i + 2 :])
        return res

    for n in range(1, 9):
        for mask in range(1 << n):
            w = tuple((mask >> i) & 1 for i in range(n))
            ev = ba_eval(w)
            nxt = ba_steps(w)
            for v in nxt:
                assert ba_eval(v) < ev, f"Measure failed on {w} -> {v}"
            # Diamond property check
            for i in range(len(nxt)):
                for j in range(i + 1, len(nxt)):
                    common = set(ba_steps(nxt[i])) & set(ba_steps(nxt[j]))
                    assert common, f"Diamond failed on {w} -> {nxt[i]}, {nxt[j]}"

    # 2. Verify (x*x)*x -> x*(x*(x*x)) polynomial interpretation and local confluence
    def phi(t) -> int:
        if isinstance(t, int):
            return 1
        return 3 * phi(t[0]) + phi(t[1])

    def tlen(t) -> int:
        if isinstance(t, int):
            return 1
        return tlen(t[0]) + tlen(t[1])

    def nonassoc_steps(t) -> list:
        if isinstance(t, int):
            return []
        a, b = t
        res = []
        if isinstance(a, tuple) and a[0] == a[1] and a[0] == b:
            x = b
            res.append((x, (x, (x, x))))
        for a2 in nonassoc_steps(a):
            res.append((a2, b))
        for b2 in nonassoc_steps(b):
            res.append((a, b2))
        return res

    def normal_form(t):
        cur = t
        while True:
            st = nonassoc_steps(cur)
            if not st:
                return cur
            for nxt in st:
                assert phi(nxt) < phi(cur)
            cur = st[0]

    # Enumerate all binary trees over {0, 1} of length <= 5
    trees_by_len: dict[int, list] = {1: [0, 1]}
    for k in range(2, 6):
        cur = []
        for i in range(1, k):
            for l in trees_by_len[i]:
                for r in trees_by_len[k - i]:
                    cur.append((l, r))
        trees_by_len[k] = cur

    tested = 0
    for k in range(1, 6):
        for t in trees_by_len[k]:
            st = nonassoc_steps(t)
            for s in st:
                assert phi(s) < phi(t)
            if len(st) >= 2:
                nfs = {normal_form(s) for s in st}
                assert len(nfs) == 1, f"Confluence failed on {t}"
            tested += 1

    # Verify rule lengths
    l_rule = ((0, 0), 0)
    r_rule = (0, (0, (0, 0)))
    assert tlen(l_rule) == 3 and tlen(r_rule) == 4 and phi(l_rule) == 13 and phi(r_rule) == 10
    assert nonassoc_steps(r_rule) == []

    print(f"[PASS] Independent Python verification passed ({tested} terms + all binary words of length <= 8).")


def main() -> None:
    check_lean()
    check_hygiene()
    check_computational_witnesses()
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
