#!/usr/bin/env python3
"""
Independent verification suite for Shtawzen (2022) Open Problem 2:
"Describe MA-group F_G for any abelian group G" (GJMSA 1(1), p. 34).

Checks:
1. Algebraic verification of Theorems 1-3 across finite abelian p-groups (odd p, p=2 mult >= 2, p=2 mult = 1).
2. Algebraic verification of Theorem 2 (Hom-orthogonal / coprime direct product decomposition).
3. Verification of refutations of Shtawzen's p. 33 claims at Z_2 and Z_2 x Z_3 = Z_6.
4. Live Lean 4 (v4.36.0) compilation & axiom check on ShtawzenMAGroupAbelian.lean.
5. Hygiene check across all deliverables.
"""

import itertools
import os
import pathlib
import shutil
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
LEAN_FILE = HERE / "ShtawzenMAGroupAbelian.lean"
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def enumerate_auts(invariants):
    """Return (elements, automorphisms) for G = Z_{n1} x ... x Z_{nk}."""
    k = len(invariants)
    elems = list(itertools.product(*[range(n) for n in invariants]))
    valid_imgs = []
    for j in range(k):
        nj = invariants[j]
        valid_imgs.append(
            [v for v in elems if all((nj * v[i]) % invariants[i] == 0 for i in range(k))]
        )
    auts = []
    for cols in itertools.product(*valid_imgs):
        mp = {}
        seen = set()
        ok = True
        for x in elems:
            y = tuple(
                sum(x[j] * cols[j][i] for j in range(k)) % invariants[i]
                for i in range(k)
            )
            if y in seen:
                ok = False
                break
            seen.add(y)
            mp[x] = y
        if ok:
            auts.append(mp)
    return elems, auts


def compute_ma_group_stats(invariants):
    """Return (num_orbits, |F_G|, |G^Aut|, all_match_thm3) for G = Z_{n1} x ... x Z_{nk}."""
    k = len(invariants)
    elems, auts = enumerate_auts(invariants)

    def add(x, y):
        return tuple((x[i] + y[i]) % invariants[i] for i in range(k))

    g_aut = {y for y in elems if all(f[y] == y for f in auts)}

    unvisited = set(elems)
    orbits = []
    while unvisited:
        x = min(unvisited)
        orb = sorted({f[x] for f in auts})
        orbits.append(orb)
        unvisited -= set(orb)

    total_order = 1
    all_match = True
    for orb in orbits:
        x = orb[0]
        stab = [f for f in auts if f[x] == x]
        fixed = {y for y in elems if all(f[y] == y for f in stab)}
        total_order *= len(fixed)

        sub_x = set()
        cur = tuple(0 for _ in range(k))
        while cur not in sub_x:
            sub_x.add(cur)
            cur = add(cur, x)
        predicted = {add(a, b) for a in sub_x for b in g_aut}
        if fixed != predicted:
            all_match = False

    return len(orbits), total_order, len(g_aut), all_match


def verify_pgroups():
    print("[1/5] Verifying Theorem 3 (P^{Stab(x)} = <x> + P^{Aut(P)}) on finite abelian p-groups...")
    cases = [
        # (invariants, expected |P^Aut(P)|)
        ((2,), 2),
        ((4,), 2),
        ((8,), 2),
        ((2, 2), 1),
        ((2, 2, 2), 1),
        ((2, 4), 2),
        ((4, 4), 1),
        ((2, 8), 2),
        ((4, 8), 2),
        ((2, 2, 4), 2),
        ((2, 4, 4), 1),
        ((3,), 1),
        ((9,), 1),
        ((3, 3), 1),
        ((3, 9), 1),
        ((5,), 1),
        ((5, 5), 1),
    ]
    for inv, exp_aut in cases:
        n_orb, order_fg, size_gaut, ok = compute_ma_group_stats(inv)
        assert size_gaut == exp_aut, f"G={inv}: |G^Aut|={size_gaut}, expected {exp_aut}"
        assert ok, f"G={inv}: Theorem 3 mismatch!"
        print(f"  PASS G={inv}: #orbits={n_orb}, |G^Aut|={size_gaut}, |F_G|={order_fg}")


def verify_coprime_products():
    print("[2/5] Verifying Theorem 2 (F_{A x B} = F_A^{|O_B|} x F_B^{|O_A|}) on coprime products...")
    pairs = [
        ((2,), (3,)),
        ((2, 2), (3,)),
        ((4,), (3,)),
        ((2, 2), (5,)),
        ((2,), (3, 3)),
    ]
    for A, B in pairs:
        oA, fA, _, _ = compute_ma_group_stats(A)
        oB, fB, _, _ = compute_ma_group_stats(B)
        oAB, fAB, _, _ = compute_ma_group_stats(A + B)
        assert oAB == oA * oB, f"Orbit count mismatch for {A} x {B}"
        assert fAB == (fA ** oB) * (fB ** oA), f"|F_G| mismatch for {A} x {B}"
        print(f"  PASS {A} x {B}: #orbits={oAB}={oA}*{oB}, |F_G|={fAB}={fA}^{oB}*{fB}^{oA}")


def verify_refutations():
    print("[3/5] Verifying refutations of Shtawzen (2022) p. 33 claims at Z_2 and Z_6...")
    _, f_z2, _, _ = compute_ma_group_stats((2,))
    assert f_z2 == 4, f"Expected |F_{{Z_2}}| = 4, got {f_z2}"
    _, f_z6, _, _ = compute_ma_group_stats((2, 3))
    assert f_z6 == 144, f"Expected |F_{{Z_2 x Z_3}}| = 144, got {f_z6}"
    print(f"  PASS |F_{{Z_2}}| = {f_z2} (refutes claimed order 2); |F_{{Z_6}}| = {f_z6} (refutes claimed order 6)")


def find_lean():
    home = pathlib.Path.home()
    for name in ("lean.exe", "lean"):
        cand = home / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / name
        if cand.exists():
            return str(cand)
    exe = shutil.which("lean")
    if exe:
        return exe
    raise RuntimeError("Could not locate Lean 4 executable (v4.36.0).")


def verify_lean():
    print("[4/5] Compiling ShtawzenMAGroupAbelian.lean and checking axioms...")
    lean_exe = find_lean()
    res = subprocess.run(
        [lean_exe, str(LEAN_FILE)],
        cwd=str(HERE),
        capture_output=True,
        text=True,
        check=False,
    )
    if res.returncode != 0:
        print(res.stdout)
        print(res.stderr)
        raise RuntimeError(f"Lean compilation failed with exit code {res.returncode}")

    expected_theorems = [
        "ShtawzenMA.maGroup_iso_prodFixed",
        "ShtawzenMA.stabFixed_iso_of_orbitRel",
        "ShtawzenMA.maGroup_prod_iso",
        "ShtawzenMA.maGroup_coprime_prod_iso",
        "ShtawzenMA.finite_pgroup_odd_stabFixed",
        "ShtawzenMA.finite_2group_mult_ge2_stabFixed",
        "ShtawzenMA.finite_2group_mult_eq1_stabFixed",
        "ShtawzenMA.finite_pgroup_stabFixed_unified",
        "ShtawzenMA.maGroup_freeAbelian_iso",
        "ShtawzenMA.maGroup_Z2_iso",
        "ShtawzenMA.maGroup_Z2_prod_Z3_iso",
    ]
    found = {}
    for line in res.stdout.splitlines():
        line = line.strip()
        if " does not depend on any axioms" in line:
            name = line.split("'")[1]
            found[name] = set()
        elif " depends on axioms: [" in line:
            name = line.split("'")[1]
            inside = line.split("[", 1)[1].rsplit("]", 1)[0]
            axs = {a.strip() for a in inside.split(",") if a.strip()}
            found[name] = axs

    for thm in expected_theorems:
        assert thm in found, f"Missing #print axioms output for {thm}"
        bad = found[thm] - STANDARD_AXIOMS
        assert not bad, f"Non-standard axioms in {thm}: {bad}"
        print(f"  PASS {thm}: {sorted(found[thm])}")


def verify_hygiene():
    print("[5/5] Running hygiene audit across all deliverables...")
    banned_all = [
        "sor" + "ry",
        "adm" + "it",
        "native_" + "decide",
        "implemented" + "_by",
        "sor" + "ryAx",
        "#" + "eval",
        "assumed_core" + "_step",
        "C:" + "\\",
    ]
    banned_lean_only = [
        "\naxiom ",
        "\nunsafe ",
        "\nopaque ",
        "\nmacro ",
        "\nmacro_rules",
        "\nelab ",
    ]
    for path in sorted(HERE.iterdir()):
        if path.suffix not in {".lean", ".py", ".md"}:
            continue
        text = path.read_text(encoding="utf-8")
        low = text.lower()
        for tok in banned_all:
            if tok.lower() in low:
                raise RuntimeError(f"Banned token {tok!r} found in {path.name}")
        if path.suffix == ".lean":
            for tok in banned_lean_only:
                if tok in text:
                    raise RuntimeError(f"Banned Lean keyword {tok.strip()!r} found in {path.name}")
            for line in text.splitlines():
                if line.strip().startswith("import "):
                    raise RuntimeError(f"External import found in {path.name}: {line}")
    print("  PASS hygiene audit clean across all .lean, .py, .md files.")


def main():
    verify_pgroups()
    verify_coprime_products()
    verify_refutations()
    verify_lean()
    verify_hygiene()
    print("\nALL CHECKS PASSED")


if __name__ == "__main__":
    main()
