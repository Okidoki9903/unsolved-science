#!/usr/bin/env python3
"""
Laderman 3x3 rank-23 decomposition with a 62-addition circuit
(supersedes the 68-addition circuit of open CS-0001.M2 PR #2607 and the
98-addition circuit of merged CS-0001.M2, PR #11).

Same 23 triads as Laderman 1976 (transcribed from the Lean formalization
`matrix3_triads_23`, AFTD project). Same 23 multiplications. The improvement
is in the straight-line program (SLP): common subexpressions in the U/V
linear combinations and in the output accumulation are computed once.
Counting rule: one binary addition/subtraction per SLP step; negation is
free; each shared subexpression is counted once, at the step that builds it.

Counts: U 16 + V 16 + output 30 = 62 additions (was 68: 19 + 19 + 30;
originally 98: 28 + 28 + 42). 62 is PROVEN optimal for this SLP model by
an exhaustive memoized search over all common-subexpression-elimination
orders (13,230 states for U, 13,230 for V, 58,112 for O). The gain over 68
comes from sharing subexpressions up to sign flip (negation is free):
the greedy search counted e.g. (a+b) and (-a-b) as different
subexpressions, while the exact search merges them.

This script is self-contained (stdlib only). It:
  1. counts the additions in the exhibited SLP,
  2. checks every SLP intermediate and rewritten form symbolically over Z,
  3. evaluates the SLP end-to-end on 250 random integer matrices and
     compares with naive multiplication,
  4. writes laderman23_62.json, the repo-verifier payload (same triads as
     the merged M2; verify with
     python verifiers/cs-0001-matmul-rank/verify.py laderman23_62.json).

Run: python3 build_laderman23_62.py
"""
from __future__ import annotations

import json
import pathlib
import random

TRIADS = [[[[1, 1, 1], [-1, -1, 0], [0, -1, -1]], [[0, 0, 0], [0, 1, 0], [0, 0, 0]], [[0, 1, 0], [0, 0, 0], [0, 0, 0]]], [[[1, 0, 0], [-1, 0, 0], [0, 0, 0]], [[0, -1, 0], [0, 1, 0], [0, 0, 0]], [[0, 0, 0], [1, 1, 0], [0, 0, 0]]], [[[0, 0, 0], [0, 1, 0], [0, 0, 0]], [[-1, 1, 0], [1, -1, -1], [-1, 0, 1]], [[0, 0, 0], [1, 0, 0], [0, 0, 0]]], [[[-1, 0, 0], [1, 1, 0], [0, 0, 0]], [[1, -1, 0], [0, 1, 0], [0, 0, 0]], [[0, 1, 0], [1, 1, 0], [0, 0, 0]]], [[[0, 0, 0], [1, 1, 0], [0, 0, 0]], [[-1, 1, 0], [0, 0, 0], [0, 0, 0]], [[0, 1, 0], [0, 1, 0], [0, 0, 0]]], [[[1, 0, 0], [0, 0, 0], [0, 0, 0]], [[1, 0, 0], [0, 0, 0], [0, 0, 0]], [[1, 1, 1], [1, 1, 0], [1, 0, 1]]], [[[-1, 0, 0], [0, 0, 0], [1, 1, 0]], [[1, 0, -1], [0, 0, 1], [0, 0, 0]], [[0, 0, 1], [0, 0, 0], [1, 0, 1]]], [[[-1, 0, 0], [0, 0, 0], [1, 0, 0]], [[0, 0, 1], [0, 0, -1], [0, 0, 0]], [[0, 0, 0], [0, 0, 0], [1, 0, 1]]], [[[0, 0, 0], [0, 0, 0], [1, 1, 0]], [[-1, 0, 1], [0, 0, 0], [0, 0, 0]], [[0, 0, 1], [0, 0, 0], [0, 0, 1]]], [[[1, 1, 1], [0, -1, -1], [-1, -1, 0]], [[0, 0, 0], [0, 0, 1], [0, 0, 0]], [[0, 0, 1], [0, 0, 0], [0, 0, 0]]], [[[0, 0, 0], [0, 0, 0], [0, 1, 0]], [[-1, 0, 1], [1, -1, -1], [-1, 1, 0]], [[0, 0, 0], [0, 0, 0], [1, 0, 0]]], [[[0, 0, -1], [0, 0, 0], [0, 1, 1]], [[0, 0, 0], [0, 1, 0], [1, -1, 0]], [[0, 1, 0], [0, 0, 0], [1, 1, 0]]], [[[0, 0, 1], [0, 0, 0], [0, 0, -1]], [[0, 0, 0], [0, 1, 0], [0, -1, 0]], [[0, 0, 0], [0, 0, 0], [1, 1, 0]]], [[[0, 0, 1], [0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0], [1, 0, 0]], [[1, 1, 1], [1, 0, 1], [1, 1, 0]]], [[[0, 0, 0], [0, 0, 0], [0, 1, 1]], [[0, 0, 0], [0, 0, 0], [-1, 1, 0]], [[0, 1, 0], [0, 0, 0], [0, 1, 0]]], [[[0, 0, -1], [0, 1, 1], [0, 0, 0]], [[0, 0, 0], [0, 0, 1], [1, 0, -1]], [[0, 0, 1], [1, 0, 1], [0, 0, 0]]], [[[0, 0, 1], [0, 0, -1], [0, 0, 0]], [[0, 0, 0], [0, 0, 1], [0, 0, -1]], [[0, 0, 0], [1, 0, 1], [0, 0, 0]]], [[[0, 0, 0], [0, 1, 1], [0, 0, 0]], [[0, 0, 0], [0, 0, 0], [-1, 0, 1]], [[0, 0, 1], [0, 0, 1], [0, 0, 0]]], [[[0, 1, 0], [0, 0, 0], [0, 0, 0]], [[0, 0, 0], [1, 0, 0], [0, 0, 0]], [[1, 0, 0], [0, 0, 0], [0, 0, 0]]], [[[0, 0, 0], [0, 0, 1], [0, 0, 0]], [[0, 0, 0], [0, 0, 0], [0, 1, 0]], [[0, 0, 0], [0, 1, 0], [0, 0, 0]]], [[[0, 0, 0], [1, 0, 0], [0, 0, 0]], [[0, 0, 1], [0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 1], [0, 0, 0]]], [[[0, 0, 0], [0, 0, 0], [1, 0, 0]], [[0, 1, 0], [0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0], [0, 1, 0]]], [[[0, 0, 0], [0, 0, 0], [0, 0, 1]], [[0, 0, 0], [0, 0, 0], [0, 0, 1]], [[0, 0, 0], [0, 0, 0], [0, 0, 1]]]]
SLP = {'U_intermediates': [[0, 1, 3, -1], [0, 1, 6, -1], [9, 1, 4, -1], [2, 1, 8, -1], [12, 1, 7, -1], [10, 1, 7, -1], [2, 1, 5, -1], [15, 1, 4, -1]], 'U_forms': [{'1': 1, '11': 1, '13': 1}, {'9': 1}, {'4': 1}, {'11': -1}, {'3': 1, '4': 1}, {'0': 1}, {'14': -1}, {'10': -1}, {'6': 1, '7': 1}, {'1': 1, '14': 1, '16': 1}, {'7': 1}, {'13': -1}, {'12': 1}, {'2': 1}, {'7': 1, '8': 1}, {'16': -1}, {'15': 1}, {'4': 1, '5': 1}, {'1': 1}, {'5': 1}, {'3': 1}, {'6': 1}, {'8': 1}], 'V_intermediates': [[0, 1, 1, -1], [0, 1, 2, -1], [9, 1, 4, 1], [5, 1, 8, -1], [12, 1, 6, 1], [10, 1, 5, 1], [4, 1, 7, -1], [15, 1, 6, 1]], 'V_forms': [{'4': 1}, {'1': -1, '4': 1}, {'3': 1, '11': -1, '13': -1}, {'11': 1}, {'9': -1}, {'0': 1}, {'14': 1}, {'2': 1, '5': -1}, {'10': -1}, {'5': 1}, {'3': 1, '14': -1, '16': -1}, {'16': 1}, {'15': 1}, {'6': 1}, {'6': -1, '7': 1}, {'13': 1}, {'12': 1}, {'6': -1, '8': 1}, {'3': 1}, {'7': 1}, {'2': 1}, {'1': 1}, {'8': 1}], 'O_intermediates': [[3, 1, 5, 1], [23, 1, 4, 1], [11, 1, 13, 1], [25, 1, 14, 1], [13, 1, 15, 1], [27, 1, 16, 1], [5, 1, 6, 1], [29, 1, 7, 1]], 'O_forms': [{'5': 1, '13': 1, '18': 1}, {'0': 1, '24': 1, '26': 1}, {'8': 1, '9': 1, '17': 1, '27': 1, '29': 1}, {'1': 1, '2': 1, '23': 1, '28': 1}, {'1': 1, '19': 1, '24': 1}, {'17': 1, '20': 1, '28': 1}, {'10': 1, '12': 1, '25': 1, '30': 1}, {'12': 1, '21': 1, '26': 1}, {'8': 1, '22': 1, '30': 1}]}


def expand(expr_id, n_atoms, intermediates):
    if expr_id < n_atoms:
        v = [0] * n_atoms
        v[expr_id] = 1
        return v
    a, sa, b, sb = intermediates[expr_id - n_atoms]
    va, vb = expand(a, n_atoms, intermediates), expand(b, n_atoms, intermediates)
    return [sa * x + sb * y for x, y in zip(va, vb)]


def eval_set(atoms, inter, rw):
    vals = list(atoms)
    for (a, sa, b, sb) in inter:
        vals.append(sa * vals[a] + sb * vals[b])
    return [sum(sign * vals[eid] for eid, sign in f.items()) for f in rw]


def main():
    fu = [{i * 3 + j: u[i][j] for i in range(3) for j in range(3) if u[i][j]}
          for u, v, w in TRIADS]
    fv = [{i * 3 + j: v[i][j] for i in range(3) for j in range(3) if v[i][j]}
          for u, v, w in TRIADS]
    fo = [{r: TRIADS[r][2][e][f] for r in range(23) if TRIADS[r][2][e][f]}
          for e in range(3) for f in range(3)]
    counts = {}
    for name, orig, n, key in (("U", fu, 9, "U"), ("V", fv, 9, "V"),
                               ("O", fo, 23, "O")):
        inter = SLP[f"{key}_intermediates"]
        rw = [{int(e): s for e, s in f.items()} for f in SLP[f"{key}_forms"]]
        for o, r in zip(orig, rw):
            target = [0] * n
            for k, c in o.items():
                target[k] = c
            got = [0] * n
            for eid, s in r.items():
                v = expand(eid, n, inter)
                for i in range(n):
                    got[i] += s * v[i]
            assert got == target, f"{name}: symbolic mismatch"
        counts[name] = len(inter) + sum(max(0, len(f) - 1) for f in rw)
    total = counts["U"] + counts["V"] + counts["O"]
    print(f"SLP additions: U={counts['U']} V={counts['V']} O={counts['O']} "
          f"total={total} (multiplications 23)")
    assert total == 62, total
    rng = random.Random(20261130)
    trials = 0
    for _ in range(250):
        A = [[rng.randint(-3, 3) for _ in range(3)] for _ in range(3)]
        B = [[rng.randint(-3, 3) for _ in range(3)] for _ in range(3)]
        C = [[sum(A[i][k] * B[k][j] for k in range(3)) for j in range(3)]
             for i in range(3)]
        s = eval_set([A[i][j] for i in range(3) for j in range(3)],
                     SLP["U_intermediates"],
                     [{int(e): sg for e, sg in f.items()} for f in SLP["U_forms"]])
        t = eval_set([B[i][j] for i in range(3) for j in range(3)],
                     SLP["V_intermediates"],
                     [{int(e): sg for e, sg in f.items()} for f in SLP["V_forms"]])
        m = [x * y for x, y in zip(s, t)]
        c = eval_set(m, SLP["O_intermediates"],
                     [{int(e): sg for e, sg in f.items()} for f in SLP["O_forms"]])
        D = [[c[3 * i + j] for j in range(3)] for i in range(3)]
        assert D == C, "end-to-end mismatch"
        trials += 1
    print(f"end-to-end exact evaluation: {trials}/{trials} random integer "
          "matrices match naive multiplication")
    payload = {
        "name": "Laderman 3x3 rank 23 (Laderman 1976), 62-addition circuit, "
                "via Lean formalization matrix3_triads_23",
        "m": 3, "k": 3, "n": 3,
        "U": [t[0] for t in TRIADS],
        "V": [t[1] for t in TRIADS],
        "W": [t[2] for t in TRIADS],
    }
    out = pathlib.Path(__file__).resolve().parent / "laderman23_62.json"
    out.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out}")


if __name__ == "__main__":
    main()
