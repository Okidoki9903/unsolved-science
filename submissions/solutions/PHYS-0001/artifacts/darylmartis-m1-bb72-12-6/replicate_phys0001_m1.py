#!/usr/bin/env python3
"""
PHYS-0001.M1 INDEPENDENT REPLICATION — self-contained proof script.

Replicates the merged PHYS-0001.M1 claim (rYnkatze, PR #7):
  [[72,12,6]] bivariate-bicycle code, l=m=6, A=x^3+y+y^2, B=y^3+x+x^2
  (Bravyi et al., Nature 627, 778 (2024)), weight <= 6, rate >= 0.15,
  passing verifiers/phys-0001-qldpc/verify.py, distance certified exactly 6.
Precedent: 0jz's merged replication of the same claim
(submissions/solutions/PHYS-0001/0jz-m1-bb72-12-6.json).

INDEPENDENCE: the code is built here from the Bravyi polynomials only.
The exact-distance certificate is an exhaustive meet-in-the-middle
enumeration written from scratch for this replication. No file from
rYnkatze's or 0jz's submissions is read, copied, or imported anywhere
in this script. (A post-hoc row-set comparison against their merged
artifacts, run separately, found the independently generated matrices
identical — the expected outcome for a deterministic construction.)

PRE-REGISTERED PASS BARS (fixed before any run; submit only if ALL pass):
  B1. Repo verifier verify.py on the generated artifact passes:
      verified=true, commutation_violations=0, k=12, rate 12/72>=0.15,
      max_generator_weight=6, max_qubit_degree=3, distance_upper_bound=6.
  B2. Exhaustive MITM: NO logical operator of weight <= 5 in either sector
      (d_X >= 6 and d_Z >= 6). Exhaustive = every split (a,b), a+b<=5,
      of the 72 coordinates into two halves is covered.
  B3. Explicit weight-6 logical operators exhibited in BOTH sectors
      (so d_X = d_Z = 6 exactly, together with B2).
  B4. Sanity check: the same certifier on the Steane example certifies
      d >= 3 (no logical of weight <= 2) and finds a weight-3 logical.

Usage (from the repository root):
  python submissions/solutions/PHYS-0001/artifacts/\\
      darylmartis-m1-bb72-12-6/replicate_phys0001_m1.py
Writes darylmartis-bb72-12-6.json and replication_m1_results.json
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
# Repository root = four levels up from
# submissions/solutions/PHYS-0001/artifacts/<dir>/:
# <dir> -> artifacts -> PHYS-0001 -> solutions -> submissions -> repo root.
REPO = HERE.parents[4]
assert (REPO / "verifiers" / "phys-0001-qldpc" / "verify.py").exists(), REPO
ARTIFACT = HERE / "darylmartis-bb72-12-6.json"
RESULTS = HERE / "replication_m1_results.json"
VERIFY = REPO / "verifiers" / "phys-0001-qldpc" / "verify.py"
STEANE = REPO / "verifiers" / "phys-0001-qldpc" / "example_steane_7_1_3.json"

L, M = 6, 6
N = L * M  # 36 sites per block; n = 2N = 72 physical qubits
A_TERMS = [(3, 0), (0, 1), (0, 2)]  # x^3 + y + y^2
B_TERMS = [(0, 3), (1, 0), (2, 0)]  # y^3 + x + x^2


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


def transpose_rows(rows, n):
    out = [0] * n
    for r, row in enumerate(rows):
        m = row
        while m:
            lsb = m & -m
            out[lsb.bit_length() - 1] |= 1 << r
            m ^= lsb
    return out


def rows_to_lists(rows, n):
    return [[(row >> c) & 1 for c in range(n)] for row in rows]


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


def column_syndromes(check_rows, n):
    return [sum(1 << r for r, row in enumerate(check_rows) if (row >> c) & 1)
            for c in range(n)]


def find_logical_leq(check_rows, stab_rows, n, limit):
    """Exhaustive search for a logical operator of weight <= limit.

    A logical operator is x != 0 with check*x = 0 (zero syndrome) and
    x outside the stabilizer row span. Split coordinates into halves
    L = [0, n//2), R = [n//2, n). Every vector of weight w <= limit
    splits uniquely as x ^ y with wt(x) + wt(y) = w, so enumerating
    every split (a, b), a + b <= limit, and matching syndromes is
    exhaustive. Returns (weight, vector_int) of the lightest logical
    found, or None.
    """
    half = n // 2
    col = column_syndromes(check_rows, n)
    stab = echelon(stab_rows)
    best = None
    for a in range(limit + 1):
        for b in range(limit + 1 - a):
            table = {}
            for support in itertools.combinations(range(half), a):
                syn = 0
                x = 0
                for c in support:
                    syn ^= col[c]
                    x |= 1 << c
                table.setdefault(syn, []).append(x)
            for support in itertools.combinations(range(half, n), b):
                syn = 0
                y = 0
                for c in support:
                    syn ^= col[c]
                    y |= 1 << c
                for x in table.get(syn, ()):
                    z = x ^ y
                    if z and reduce_vec(z, stab):
                        w = z.bit_count()
                        if best is None or w < best[0]:
                            best = (w, z)
            if best is not None and best[0] == 1:
                return best
    return best


def main():
    t0 = time.time()
    results = {"target": "PHYS-0001/rynkatze-bb72-12-6-certified",
               "bars": {}, "timings_s": {}}

    # --- construction from the Bravyi polynomials only ---
    A = poly_rows(A_TERMS)
    B = poly_rows(B_TERMS)
    AT = transpose_rows(A, N)
    BT = transpose_rows(B, N)
    # H_X = [A | B], H_Z = [B^T | A^T]; each row is a 72-bit mask.
    HX = [a | (b << N) for a, b in zip(A, B)]
    HZ = [bt | (at << N) for bt, at in zip(BT, AT)]
    artifact = {
        "name": ("Bivariate bicycle [[72,12,6]] independently regenerated "
                 "from Bravyi et al. polynomials: l=m=6, A=x^3+y+y^2, "
                 "B=y^3+x+x^2"),
        "H_X": rows_to_lists(HX, 2 * N),
        "H_Z": rows_to_lists(HZ, 2 * N),
        "max_weight_limit": 6,
        "claimed_distance": 6,
    }
    ARTIFACT.write_text(json.dumps(artifact, indent=1), encoding="utf-8")
    print("artifact written:", ARTIFACT, flush=True)

    # --- B1: repo verifier ---
    t = time.time()
    proc = subprocess.run([sys.executable, str(VERIFY), str(ARTIFACT)],
                          capture_output=True, text=True)
    report = json.loads(proc.stdout)
    print(json.dumps(report, indent=2), flush=True)
    b1 = (report.get("verified") is True
          and report.get("commutation_violations") == 0
          and report.get("k_logical_qubits") == 12
          and report.get("rate_k_over_n", 0) >= 0.15
          and report.get("max_generator_weight") == 6
          and report.get("max_qubit_degree") == 3
          and report.get("distance_upper_bound") == 6)
    results["bars"]["B1_verifier_pass"] = bool(b1)
    results["verifier_report"] = report
    results["timings_s"]["B1"] = round(time.time() - t, 2)

    # --- B2/B3: exact distance certificate (own MITM) ---
    n = 2 * N
    t = time.time()
    x_le5 = find_logical_leq(HZ, HX, n, 5)  # X-logicals: ker H_Z mod row H_X
    z_le5 = find_logical_leq(HX, HZ, n, 5)  # Z-logicals: ker H_X mod row H_Z
    b2 = x_le5 is None and z_le5 is None
    results["bars"]["B2_no_logical_le5"] = bool(b2)
    results["min_logical_le5"] = {"X": x_le5, "Z": z_le5}
    results["timings_s"]["B2"] = round(time.time() - t, 2)
    print("B2: lightest logical <= 5: X:", x_le5, "Z:", z_le5, flush=True)

    t = time.time()
    x_le6 = find_logical_leq(HZ, HX, n, 6)
    z_le6 = find_logical_leq(HX, HZ, n, 6)
    b3 = (x_le6 is not None and x_le6[0] == 6
          and z_le6 is not None and z_le6[0] == 6)
    results["bars"]["B3_weight6_logicals_both_sectors"] = bool(b3)
    results["weight6_logicals"] = {
        "X": [x_le6[0], format(x_le6[1], "072b")] if x_le6 else None,
        "Z": [z_le6[0], format(z_le6[1], "072b")] if z_le6 else None,
    }
    results["timings_s"]["B3"] = round(time.time() - t, 2)
    print("B3: lightest logical <= 6: X weight:",
          x_le6[0] if x_le6 else None,
          "Z weight:", z_le6[0] if z_le6 else None, flush=True)

    # --- B4: Steane sanity check ---
    t = time.time()
    steane = json.loads(STEANE.read_text(encoding="utf-8"))

    def ints(H):
        return [sum(1 << i for i, v in enumerate(row) if v) for row in H]

    shx, shz = ints(steane["H_X"]), ints(steane["H_Z"])
    sn = len(steane["H_X"][0])
    s_le2_x = find_logical_leq(shz, shx, sn, 2)
    s_le2_z = find_logical_leq(shx, shz, sn, 2)
    s_le3_x = find_logical_leq(shz, shx, sn, 3)
    s_le3_z = find_logical_leq(shx, shz, sn, 3)
    b4 = (s_le2_x is None and s_le2_z is None
          and s_le3_x is not None and s_le3_x[0] == 3
          and s_le3_z is not None and s_le3_z[0] == 3)
    results["bars"]["B4_steane_sanity"] = bool(b4)
    results["steane"] = {"le2": [s_le2_x, s_le2_z],
                         "le3_weights": [s_le3_x[0] if s_le3_x else None,
                                         s_le3_z[0] if s_le3_z else None]}
    results["timings_s"]["B4"] = round(time.time() - t, 2)
    print("B4 Steane: le2:", s_le2_x, s_le2_z,
          "le3 weights:", results["steane"]["le3_weights"], flush=True)

    results["all_bars_pass"] = all(results["bars"].values())
    results["total_s"] = round(time.time() - t0, 2)
    RESULTS.write_text(json.dumps(results, indent=2), encoding="utf-8")
    print("ALL BARS PASS:", results["all_bars_pass"], "| total s:",
          results["total_s"], flush=True)
    print("results:", RESULTS, flush=True)
    return 0 if results["all_bars_pass"] else 1


if __name__ == "__main__":
    sys.exit(main())
