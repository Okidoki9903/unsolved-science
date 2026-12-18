#!/usr/bin/env python3
"""
Round-7 BEST-CODE certification — self-contained proof script for the
[[80,12,8]] bivariate-bicycle code (submission artifact).

Candidate: [[80,12,8]] bivariate-bicycle code,
l=4, m=10, A = 1 + y + y^5 + x*y, B = 1 + y + x^2*y^6 + x^3,
rate 12/80 = 0.15.
Found by exhaustive search of the general 4-term BB family at (l,m) 4..12
with l*m <= 72 and rate in (1/9, 0.15] (round 7,
bb_better_round7_prereg.md). This is the best code found by the screen
yet — the highest rate among distance-8 BB codes in this search,
beating [[56,8,8]] (0.1429, PR #4026) and [[64,8,8]] (0.125, PR
#4098). It is a distinct code from the known self-dual [[80,12,8]] in
the literature (checked: B does not equal A^T under any monomial shift).

Claims certified here (pre-registered bars B1–B4, round-7 prereg):
  B1. Repo verifier verifiers/phys-0001-qldpc/verify.py passes on the
      generated artifact: verified=true, commutation_violations=0, k=12,
      rate 0.15, max_generator_weight=8, max_qubit_degree=4,
      claimed_distance (8) <= distance_upper_bound.
  B2. Exhaustive meet-in-the-middle (written from scratch below, stdlib
      only): NO logical operator of weight <= 7 in either sector
      (d_X >= 8 and d_Z >= 8).
  B3. Explicit weight-8 logical operators exhibited in BOTH sectors
      (so d_X = d_Z = 8 exactly, together with B2).
  B4. Sanity check: the same certifier on the Steane example certifies
      d >= 3 (no logical of weight <= 2) and finds a weight-3 logical.

INDEPENDENCE: the code is built here from the (l,m,A,B) polynomials only.
The exact-distance certificate is an exhaustive meet-in-the-middle
enumeration written from scratch for this script. No file from any other
submission is read, copied, or imported (the repo verifier is invoked as
a subprocess, as the milestone requires, and the Steane example file is
read only for the B4 sanity check). The C MITM engine and the repo
verifier's sampling agree with this certificate (see the round-7 screen
records).

Honest scope: rate 0.15 meets the PHYS-0001.M1 rate bar exactly, but
check weight 8 exceeds M1's weight-6 bar, so this is a reduction, not
M1. The improvement is over the previous best found codes, not over the
M1 bar itself.

Usage (from the repository root):
  python certify_round7_80best.py
Writes darylmartis-bb80-12-8.json and certify_round7_80best_results.json
next to this script. Exit code 0 iff all bars pass. Stdlib only.
"""
from __future__ import annotations

import itertools
import json
import pathlib
import subprocess
import sys
import time

HERE = pathlib.Path(__file__).resolve().parent
REPO = HERE.parents[4]  # submissions/solutions/PHYS-0001/artifacts/<dir>/ -> repo root
ARTIFACT = HERE / "darylmartis-bb80-12-8.json"
RESULTS = HERE / "certify_round7_80best_results.json"
VERIFY = REPO / "verifiers" / "phys-0001-qldpc" / "verify.py"
STEANE = REPO / "verifiers" / "phys-0001-qldpc" / "example_steane_7_1_3.json"

# --- candidate ---
L, M = 4, 10
A_TERMS = [(0, 0), (0, 1), (0, 5), (1, 1)]  # 1 + y + y^5 + x*y
B_TERMS = [(0, 0), (0, 1), (2, 6), (3, 0)]  # 1 + y + x^2*y^6 + x^3
CODE_NAME = ("Bivariate bicycle [[80,12,8]] found by exhaustive search: "
             "l=4, m=10, A=1+y+y^5+x*y, B=1+y+x^2*y^6+x^3")

N = L * M  # 40 sites per block; n = 2N = 80 physical qubits


def site(i, j):
    return (i % L) * M + (j % M)


def poly_rows(terms):
    """Row bitmasks of the N x N shift matrix for a polynomial.

    Row r = site (i, j) has ones at site(i+a, j+b) for each monomial (a, b).
    """
    rows = []
    for r in range(N):
        i, j = r // M, r % M
        row = 0
        for a, b in terms:
            row |= 1 << site(i + a, j + b)
        rows.append(row)
    return rows


def build_code():
    """H_X = [A B], H_Z = [B^T A^T] as lists of bit rows (ints)."""
    a_rows = poly_rows(A_TERMS)
    b_rows = poly_rows(B_TERMS)
    # B^T rows: column c of B becomes row c of B^T.
    bt_rows = []
    for c in range(N):
        row = 0
        for r in range(N):
            if (b_rows[r] >> c) & 1:
                row |= 1 << r
        bt_rows.append(row)
    at_rows = []
    for c in range(N):
        row = 0
        for r in range(N):
            if (a_rows[r] >> c) & 1:
                row |= 1 << r
        at_rows.append(row)
    hx = [(a_rows[r] | (b_rows[r] << N)) for r in range(N)]
    hz = [(bt_rows[r] | (at_rows[r] << N)) for r in range(N)]
    return hx, hz


def echelon(vectors):
    basis = {}
    for v in vectors:
        while v:
            lead = v.bit_length() - 1
            if lead in basis:
                v ^= basis[lead]
            else:
                basis[lead] = v
                break
    return basis


def reduce_vec(v, basis):
    while v:
        lead = v.bit_length() - 1
        if lead not in basis:
            return v
        v ^= basis[lead]
    return 0


def col_syndromes(check_rows, n):
    """col[c] = bitmask of check rows having a 1 in column c."""
    col = []
    for c in range(n):
        s = 0
        for r, row in enumerate(check_rows):
            if (row >> c) & 1:
                s |= 1 << r
        col.append(s)
    return col


def find_logical(check_rows, stab_rows, n, limit):
    """Lightest logical of weight <= limit, or None.

    Exact meet-in-the-middle over column syndromes: a vector x is a
    logical iff its syndrome is 0 and it is not in the stabilizer span.
    Every subset of coordinates of size <= limit splits into two halves
    of sizes <= ceil(limit/2) and <= floor(limit/2); the table holds all
    first halves keyed by syndrome, so every weight-<=limit vector is
    found. Weights are checked ascending, so the first hit is lightest.
    """
    col = col_syndromes(check_rows, n)
    stab = echelon(stab_rows)
    a_max, b_max = (limit + 1) // 2, limit // 2
    for w in range(1, limit + 1):
        # halves: sizes (a, b) with a + b = w, a <= a_max, b <= b_max
        for a in range(max(0, w - b_max), min(a_max, w) + 1):
            b = w - a
            table = {}
            for support in itertools.combinations(range(n), a):
                syn = 0
                x = 0
                for c in support:
                    syn ^= col[c]
                    x |= 1 << c
                table.setdefault(syn, []).append(x)
            for support in itertools.combinations(range(n), b):
                syn = 0
                y = 0
                for c in support:
                    syn ^= col[c]
                    y |= 1 << c
                for x in table.get(syn, ()):
                    z = x ^ y
                    if z and z.bit_count() == w and reduce_vec(z, stab):
                        return (w, z)
    return None


def rows_to_lists(rows, n):
    return [[(r >> c) & 1 for c in range(n)] for r in rows]


def main():
    t_all = time.time()
    bars = {}
    timings = {}

    hx, hz = build_code()
    n = 2 * N
    artifact = {
        "name": CODE_NAME,
        "H_X": rows_to_lists(hx, n),
        "H_Z": rows_to_lists(hz, n),
        "max_weight_limit": 8,
        "claimed_distance": 8,
    }
    ARTIFACT.write_text(json.dumps(artifact, indent=1), encoding="utf-8")

    # B1: repo verifier
    t0 = time.time()
    out = subprocess.run([sys.executable, str(VERIFY), str(ARTIFACT)],
                         capture_output=True, text=True, timeout=600)
    report = json.loads(out.stdout)
    timings["B1"] = round(time.time() - t0, 2)
    bars["B1_verifier_pass"] = bool(
        report.get("verified")
        and report.get("commutation_violations") == 0
        and report.get("k_logical_qubits") == 12
        and report.get("n_physical_qubits") == 80
        and abs(report.get("rate_k_over_n", 0) - 12 / 80) < 1e-3  # verifier rounds rate to 4 dp
        and report.get("max_generator_weight", 99) <= 8
        and report.get("max_qubit_degree", 99) <= 4
        and report.get("distance_upper_bound") is not None
        and 8 <= report["distance_upper_bound"])
    print("B1 verifier:", json.dumps(report, indent=1), flush=True)

    # B2: no logical of weight <= 7 in either sector (exhaustive MITM)
    t0 = time.time()
    lx7 = find_logical(hz, hx, n, 7)
    lz7 = find_logical(hx, hz, n, 7)
    timings["B2"] = round(time.time() - t0, 2)
    bars["B2_no_logical_le7"] = lx7 is None and lz7 is None
    print(f"B2 no logical <=7: X={lx7} Z={lz7}", flush=True)

    # B3: explicit weight-8 logicals in both sectors
    t0 = time.time()
    lx8 = find_logical(hz, hx, n, 8)
    lz8 = find_logical(hx, hz, n, 8)
    timings["B3"] = round(time.time() - t0, 2)
    bars["B3_weight8_logicals_both_sectors"] = bool(
        lx8 and lx8[0] == 8 and lz8 and lz8[0] == 8)
    print(f"B3 weight-8 logicals: X={lx8[0] if lx8 else None} "
          f"Z={lz8[0] if lz8 else None}", flush=True)
    if lx8:
        print(f"  X vector: {lx8[1]:080b}", flush=True)
    if lz8:
        print(f"  Z vector: {lz8[1]:080b}", flush=True)

    # B4: Steane sanity (same certifier)
    t0 = time.time()
    steane = json.loads(STEANE.read_text(encoding="utf-8"))
    shx = [sum(1 << i for i, v in enumerate(row) if v)
           for row in steane["H_X"]]
    shz = [sum(1 << i for i, v in enumerate(row) if v)
           for row in steane["H_Z"]]
    s2 = find_logical(shz, shx, 7, 2)
    s3 = find_logical(shz, shx, 7, 3)
    timings["B4"] = round(time.time() - t0, 2)
    bars["B4_steane_sanity"] = s2 is None and s3 is not None and s3[0] == 3
    print(f"B4 Steane: no logical <=2: {s2 is None}, "
          f"weight-3 found: {s3[0] if s3 else None}", flush=True)

    results = {
        "candidate": {"l": L, "m": M, "A": A_TERMS, "B": B_TERMS,
                      "n": n, "k": 12, "rate": round(12 / n, 4),
                      "claimed_distance": 8},
        "bars": bars,
        "timings_s": timings,
        "verifier_report": report,
        "weight8_vectors": {
            "X": format(lx8[1], "080b") if lx8 else None,
            "Z": format(lz8[1], "080b") if lz8 else None,
        },
        "total_s": round(time.time() - t_all, 1),
    }
    RESULTS.write_text(json.dumps(results, indent=1), encoding="utf-8")
    ok = all(bars.values())
    print(f"ALL BARS PASS: {ok} in {results['total_s']}s", flush=True)
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
