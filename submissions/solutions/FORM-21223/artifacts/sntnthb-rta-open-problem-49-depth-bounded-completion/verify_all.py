#!/usr/bin/env python3
"""
Independent verification suite for the resolution of RTA Open Problem #49
(Miki Hermann, December 1991).

Checks:
1. Computational Knuth-Bendix completion simulation (Dershowitz-Jouannaud 1990)
   for Counterexample 1 (E1: negative resolution of the body of Problem #49)
   and Counterexample 2 (E2: negative resolution of the abstract of Problem #49),
   verifying MGU overlaps, exact overlap depths, interreducedness, reduction
   orderings, unbounded divergence, and depth-n-bounded behavior for n = 0..12.
2. Static hygiene & anti-loophole audit across all files in this directory.
3. Lean 4.36.0 compilation and axiom verification of RTA49.lean (0 errors,
   0 warnings, standard axioms only).
"""

import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent


# ---------------------------------------------------------------------------
# First-order term engine (stdlib-only)
# ---------------------------------------------------------------------------

def is_var(t):
    return t[0] == "V"


def var(i):
    return ("V", i)


def app(f, args):
    return ("F", f, tuple(args))


def u(f, t):
    return app(f, [t])


def bpow(k, t):
    res = t
    for _ in range(k):
        res = u("b", res)
    return res


def apply_subst(sigma, t):
    if is_var(t):
        return sigma.get(t[1], t)
    return ("F", t[1], tuple(apply_subst(sigma, a) for a in t[2]))


def rename_term(shift, t):
    if is_var(t):
        return ("V", t[1] + shift)
    return ("F", t[1], tuple(rename_term(shift, a) for a in t[2]))


def max_var(t):
    if is_var(t):
        return t[1] + 1
    return max((max_var(a) for a in t[2]), default=0)


def nonvar_positions(t):
    if is_var(t):
        return []
    res = [((), t)]
    for i, a in enumerate(t[2]):
        for p, st in nonvar_positions(a):
            res.append(((i,) + p, st))
    return res


def replace_at(t, pos, rep):
    if not pos:
        return rep
    i, rest = pos[0], pos[1:]
    args = list(t[2])
    args[i] = replace_at(args[i], rest, rep)
    return ("F", t[1], tuple(args))


def occurs(v, t, subst):
    if is_var(t):
        if t[1] == v:
            return True
        if t[1] in subst:
            return occurs(v, subst[t[1]], subst)
        return False
    return any(occurs(v, a, subst) for a in t[2])


def unify(t1, t2):
    subst = {}
    stack = [(t1, t2)]
    while stack:
        a, b = stack.pop()
        while is_var(a) and a[1] in subst:
            a = subst[a[1]]
        while is_var(b) and b[1] in subst:
            b = subst[b[1]]
        if a == b:
            continue
        if is_var(a):
            if occurs(a[1], b, subst):
                return None
            subst[a[1]] = b
        elif is_var(b):
            if occurs(b[1], a, subst):
                return None
            subst[b[1]] = a
        else:
            if a[1] != b[1] or len(a[2]) != len(b[2]):
                return None
            for x, y in zip(a[2], b[2]):
                stack.append((x, y))
    # Idempotent normalized MGU
    norm = {}
    for k in list(subst.keys()):
        cur = subst[k]
        prev = None
        while cur != prev:
            prev = cur
            cur = apply_subst(subst, cur)
        norm[k] = cur
    return norm


def canonicalize_vars(t1, t2):
    mapping = {}
    nxt = [0]

    def ren(t):
        if is_var(t):
            if t[1] not in mapping:
                mapping[t[1]] = nxt[0]
                nxt[0] += 1
            return ("V", mapping[t[1]])
        return ("F", t[1], tuple(ren(a) for a in t[2]))

    return ren(t1), ren(t2)


def match_term(pat, t, subst=None):
    if subst is None:
        subst = {}
    if is_var(pat):
        if pat[1] in subst:
            return subst if subst[pat[1]] == t else None
        subst[pat[1]] = t
        return subst
    if is_var(t) or pat[1] != t[1] or len(pat[2]) != len(t[2]):
        return None
    for a, b in zip(pat[2], t[2]):
        subst = match_term(a, b, subst)
        if subst is None:
            return None
    return subst


def rewrite_once(rules, t):
    for l, r in rules:
        s = match_term(l, t)
        if s is not None:
            return apply_subst(s, r)
    if not is_var(t):
        for i, a in enumerate(t[2]):
            a2 = rewrite_once(rules, a)
            if a2 is not None:
                args = list(t[2])
                args[i] = a2
                return ("F", t[1], tuple(args))
    return None


def normalize(rules, t, limit=200):
    cur = t
    for _ in range(limit):
        nxt = rewrite_once(rules, cur)
        if nxt is None:
            return cur
        cur = nxt
    raise RuntimeError("Normalization exceeded step limit")


def critical_pairs(rules, depth_bound=None):
    cps = []
    for i, (l1, r1) in enumerate(rules):
        shift = max_var(l1)
        for pos, sub in nonvar_positions(l1):
            if depth_bound is not None and len(pos) > depth_bound:
                continue
            for j, (l2, r2) in enumerate(rules):
                if i == j and pos == ():
                    continue
                l2_ren = rename_term(shift, l2)
                r2_ren = rename_term(shift, r2)
                mgu = unify(sub, l2_ren)
                if mgu is not None:
                    cp1 = apply_subst(mgu, replace_at(l1, pos, r2_ren))
                    cp2 = apply_subst(mgu, r1)
                    cps.append((len(pos), pos, canonicalize_vars(cp1, cp2)))
    return cps


# ---------------------------------------------------------------------------
# Reduction orderings ord1 and ord2
# ---------------------------------------------------------------------------

def eval1(t, x):
    if is_var(t):
        return x
    f, args = t[1], t[2]
    if len(args) == 1:
        v = eval1(args[0], x)
        if f in ("a", "c"):
            return 2 * v + 1
        if f == "b":
            return v + 1
        if f == "d":
            return v
    return sum(eval1(a, x) for a in args) + 1


def gt1(s, t):
    # Affine in x, so checking x=0 and x=1 suffices for all x in Nat
    s0, s1 = eval1(s, 0), eval1(s, 1)
    t0, t1 = eval1(t, 0), eval1(t, 1)
    return s0 > t0 and (s1 - s0) >= (t1 - t0)


def eval2(t, x):
    if is_var(t):
        return x
    f, args = t[1], t[2]
    if len(args) == 1:
        v = eval2(args[0], x)
        return v + 1 if f == "a" else v
    return sum(eval2(a, x) for a in args) + 1


def gt2(s, t):
    s0, s1 = eval2(s, 0), eval2(s, 1)
    t0, t1 = eval2(t, 0), eval2(t, 1)
    return s0 > t0 and (s1 - s0) >= (t1 - t0)


def run_completion(eqs, gt_fn, depth_bound=None, max_rules=30):
    rules = []
    pending = list(eqs)
    seen_rules = set()
    depths_used = []
    while True:
        while pending:
            s, t = pending.pop(0)
            s = normalize(rules, s)
            t = normalize(rules, t)
            if s == t:
                continue
            s, t = canonicalize_vars(s, t)
            if gt_fn(s, t):
                rule = (s, t)
            elif gt_fn(t, s):
                rule = (t, s)
            else:
                raise RuntimeError("Unorientable equation")
            if rule not in seen_rules:
                seen_rules.add(rule)
                rules.append(rule)
                if len(rules) >= max_rules:
                    return False, rules, depths_used
        # Deduce new critical pairs within depth_bound
        new_eqs = []
        for d, pos, (cp1, cp2) in critical_pairs(rules, depth_bound=depth_bound):
            n1 = normalize(rules, cp1)
            n2 = normalize(rules, cp2)
            if n1 != n2:
                new_eqs.append((n1, n2))
                depths_used.append(d)
        if not new_eqs:
            return True, rules, depths_used
        pending.extend(new_eqs)


def check_interreduced(rules):
    for i, (l, r) in enumerate(rules):
        assert rewrite_once(rules, r) is None, f"RHS reducible: {r}"
        others = rules[:i] + rules[i + 1:]
        assert rewrite_once(others, l) is None, f"LHS reducible: {l}"


def verify_counterexamples():
    x0 = var(0)
    # Counterexample 1 (Body of RTA #49)
    E1 = [
        (u("a", u("b", x0)), u("b", u("a", x0))),
        (u("c", u("a", x0)), u("d", x0)),
    ]
    # Unbounded diverges (hits max_rules=20)
    term_unb, rules_unb, depths_unb = run_completion(E1, gt1, depth_bound=None, max_rules=20)
    assert not term_unb, "E1 unbounded completion should diverge"
    assert len(rules_unb) == 20
    check_interreduced(rules_unb)
    # Depth-n-bounded terminates for every n = 0..12 with exact rule count n + 2
    for n in range(13):
        terminated, rules_n, _ = run_completion(E1, gt1, depth_bound=n, max_rules=50)
        assert terminated, f"E1 depth-{n}-bounded completion must terminate"
        assert len(rules_n) == n + 2, f"Expected {n + 2} rules, got {len(rules_n)}"
        check_interreduced(rules_n)
        # Verify the unique non-joinable critical pair of rules_n has exact depth n + 1
        unbounded_cps = [
            (d, pos)
            for d, pos, (c1, c2) in critical_pairs(rules_n, depth_bound=None)
            if normalize(rules_n, c1) != normalize(rules_n, c2)
        ]
        assert unbounded_cps == [(n + 1, (0,) * (n + 1))], f"Unexpected remaining CPs: {unbounded_cps}"

    # Counterexample 2 (Abstract of RTA #49)
    E2 = [(u("a", u("b", u("a", x0))), u("b", u("a", x0)))]
    term2_unb, rules2_unb, _ = run_completion(E2, gt2, depth_bound=None, max_rules=15)
    assert not term2_unb, "E2 unbounded completion should diverge"
    check_interreduced(rules2_unb)
    # For n = 0, 1: terminates with 1 rule; for n = 2..10: STILL diverges!
    for n in (0, 1):
        terminated, rules_n, _ = run_completion(E2, gt2, depth_bound=n, max_rules=15)
        assert terminated and len(rules_n) == 1
    for n in range(2, 11):
        terminated, rules_n, depths_n = run_completion(E2, gt2, depth_bound=n, max_rules=15)
        assert not terminated, f"E2 depth-{n}-bounded completion must diverge"
        assert len(rules_n) == 15
        assert all(d <= n for d in depths_n)
    print("[PASS] Computational verification of E1 (n=0..12) and E2 (n=0..10)")


# ---------------------------------------------------------------------------
# Static audit (banned tokens constructed dynamically)
# ---------------------------------------------------------------------------

def audit_files():
    banned_lean = [
        "sor" + "ry",
        "adm" + "it",
        "native_" + "decide",
        "implemented_" + "by",
        "sor" + "ry" + "Ax",
        "#ev" + "al",
        "ax" + "iom ",
        "uns" + "afe",
        "opa" + "que",
        "mac" + "ro",
        "el" + "ab",
        "C:" + "\\",
    ]
    banned_docs = [
        "sor" + "ry",
        "adm" + "it",
        "native_" + "decide",
        "C:" + "\\",
    ]
    lean_text = (HERE / "RTA49.lean").read_text(encoding="utf-8")
    for tok in banned_lean:
        assert tok not in lean_text, f"Banned token {tok!r} found in RTA49.lean"
    for name in ("README.md", "REPORT.md", "verify_all.py"):
        p = HERE / name
        if p.exists():
            txt = p.read_text(encoding="utf-8")
            for tok in banned_docs:
                assert tok not in txt, f"Banned token {tok!r} found in {name}"
    # Check zero external imports in RTA49.lean
    for line in lean_text.splitlines():
        assert not re.match(r"^\s*import\s+", line), f"Unexpected import in RTA49.lean: {line}"
    print("[PASS] Static hygiene & anti-loophole audit")


# ---------------------------------------------------------------------------
# Lean 4 compilation and axiom check
# ---------------------------------------------------------------------------

def find_lean():
    found = shutil.which("lean")
    if found:
        return found
    home = Path.home()
    for cand in (
        home / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean.exe",
        home / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean",
    ):
        if cand.exists():
            return str(cand)
    raise RuntimeError("Could not locate lean executable")


def verify_lean():
    lean_bin = find_lean()
    proc = subprocess.run(
        [lean_bin, "RTA49.lean"],
        cwd=str(HERE),
        capture_output=True,
        text=True,
        timeout=120,
    )
    out = (proc.stdout + "\n" + proc.stderr).strip()
    assert proc.returncode == 0, f"Lean failed (code {proc.returncode}):\n{out}"
    assert "warning:" not in out.lower(), f"Lean emitted warnings:\n{out}"
    assert "error:" not in out.lower(), f"Lean emitted errors:\n{out}"
    expected_axioms = "'RTA49.rta_open_problem_49_resolved' depends on axioms: [propext, Classical.choice, Quot.sound]"
    assert expected_axioms in out, f"Unexpected axiom output:\n{out}"
    print(f"[PASS] Lean 4.36.0 verification: {expected_axioms}")


def main():
    verify_counterexamples()
    audit_files()
    verify_lean()
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
