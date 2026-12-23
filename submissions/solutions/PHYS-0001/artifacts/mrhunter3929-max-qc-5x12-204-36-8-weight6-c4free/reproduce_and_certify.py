#!/usr/bin/env python3
"""
Standalone reproduction and exact distance certificate for the weight-6, 4-cycle-free
quasi-cyclic 5x12 lifted CSS qLDPC code [[204, 36, 8]] over Z_17.

Python 3.10+ standard library only (zero external dependencies).

Properties certified exactly:
  - n = 204 physical qubits (12 circulant blocks of length L = 17)
  - k = 36 logical qubits (rank H_X = 84, rank H_Z = 84, rate = 36/204 = 3/17 ≈ 0.1765 >= 0.15)
  - H_X * H_Z^T == 0 (mod 2) (zero commutation violations)
  - Every X and Z stabilizer check has weight exactly 6 (<= 6)
  - Qubit degree per sector <= 3 (2 or 3); total X+Z degree is constant 5 on every qubit
  - Completely 4-cycle-free in both H_X and H_Z (c4_X = 0, c4_Z = 0)
  - Exact distance d_X = 8, d_Z = 8, d = 8 certified by TWO independent complete methods:
      (1) Zero-hash-table complete branch-on-unsatisfied-check DPLL search (Z_17-equivariant)
      (2) Z_17-equivariant meet-in-the-middle search (weights <= 6 and weight == 7)
      plus explicit verified weight-8 X-logical and Z-logical witnesses.

Parity theorem (why X-logicals have even weight):
  Rows 0 and 4 of the base matrix P_Z are disjoint, so 1_12 ∈ rowspace(P_Z).
  Hence every X-logical has even overlap with the all-ones vector, i.e., even weight.
  (Both exact provers still check X and Z sectors explicitly without assuming this theorem.)

Usage:
  python reproduce_and_certify.py
  python reproduce_and_certify.py solution.json   # also verifies bit-for-bit match
"""
from __future__ import annotations

import itertools
import json
import pathlib
import sys
import time

L = 17
C = 12
N = C * L  # 204

# Shift tables A_X, A_Z (5 x 12) over Z_17 (-1 = zero block, s >= 0 = circulant P^s)
# Block (r, j) places a 1 at column j*L + ((i + s) mod L) in row r*L + i.
AX: list[list[int]] = [
    [13,  5,  5, 14, 15,  8, -1, -1, -1, -1, -1, -1],
    [ 5,  5, 10, -1, -1, -1, 12,  5,  1, -1, -1, -1],
    [-1, -1,  4,  8, 13,  9,  8, -1, -1, 16, -1, -1],
    [-1, -1, -1, 16,  2, -1,  6, -1, -1,  2, 15,  0],
    [-1, -1, -1, -1, -1, 12, -1,  8,  9,  8,  6,  5],
]
AZ: list[list[int]] = [
    [ 2,  6, 11, 15, -1, -1, -1,  2, -1, -1, -1, 16],
    [ 8,  0, -1, -1, -1, -1, -1,  0,  4, -1, 15,  0],
    [ 4, -1,  9,  1,  6, -1, -1, -1, -1,  4,  2, -1],
    [-1, 16, -1, -1, -1,  2,  1, 11, 12, -1, -1, 12],
    [-1, -1, -1, -1,  0, 10, 12, -1,  1,  0,  4, -1],
]


def build_matrix(shifts: list[list[int]]) -> tuple[list[list[int]], list[int]]:
    rows: list[list[int]] = []
    masks: list[int] = []
    for r_shifts in shifts:
        cols = [(j, s) for j, s in enumerate(r_shifts) if s >= 0]
        for i in range(L):
            row = [0] * N
            mask = 0
            for j, s in cols:
                idx = j * L + ((i + s) % L)
                row[idx] = 1
                mask |= 1 << idx
            rows.append(row)
            masks.append(mask)
    return rows, masks


def echelon(vectors: list[int]) -> dict[int, int]:
    basis: dict[int, int] = {}
    for v in vectors:
        while v:
            lead = v.bit_length() - 1
            if lead in basis:
                v ^= basis[lead]
            else:
                basis[lead] = v
                break
    return basis


def reduce_vec(v: int, basis: dict[int, int]) -> int:
    while v:
        lead = v.bit_length() - 1
        if lead not in basis:
            return v
        v ^= basis[lead]
    return 0


def count_4_cycles(masks: list[int]) -> int:
    total = 0
    m = len(masks)
    for i in range(m):
        ri = masks[i]
        for j in range(i + 1, m):
            ov = (ri & masks[j]).bit_count()
            if ov >= 2:
                total += ov * (ov - 1) // 2
    return total


def branch_no_logical_le_w_equiv(
    check_rows: list[int], stab_rows: list[int], max_w: int
) -> tuple[bool, int | None, int]:
    """
    Complete zero-hash-table branch-on-unsatisfied-check DPLL search (Z_L-equivariant).

    Completeness proof:
      1. Both check_rows and stab_rows are invariant under simultaneous cyclic shifts mod L
         within every block j in {0, ..., C-1}.
      2. Any nonzero logical x of weight <= max_w has some smallest occupied qubit index
         q0 = j1 * L + s1. Shifting cyclically by -s1 produces an equivalent logical x' of
         the same weight whose smallest occupied qubit index is anchor = j1 * L (offset 0),
         with all remaining qubits strictly in {anchor + 1, ..., N - 1}.
      3. During search, if syn != 0 and rem > 0, pick any unsatisfied check r. Every valid
         completion S in {anchor+1..N-1} satisfies <row_r, S> = 1 (mod 2), so S contains at
         least one allowed qubit in cand = {q in row_r : q not forbidden}. Branching on the
         FIRST qubit q_i in cand belonging to S (forbidding q_0..q_i in subsequent branches)
         partitions all valid completions uniquely without missing any.
      4. When syn == 0, test membership in span(stab_rows). Note: a minimum-weight logical
         cannot strictly contain a nonzero stabilizer s (else x ^ s is a strictly lighter
         logical, found in its own branch), so returning None on stabilizers is exact for
         proving absence of logicals of weight <= max_w (by checking minimality).
    """
    stab = echelon(stab_rows)
    row_qs: list[list[int]] = []
    for row in check_rows:
        qs: list[int] = []
        x = row
        while x:
            lsb = x & -x
            qs.append(lsb.bit_length() - 1)
            x ^= lsb
        row_qs.append(qs)
    col_syn = [0] * N
    for r, row in enumerate(check_rows):
        bit = 1 << r
        x = row
        while x:
            lsb = x & -x
            col_syn[lsb.bit_length() - 1] |= bit
            x ^= lsb

    nodes = 0

    def dfs(cur_x: int, syn: int, rem: int, forbidden: int) -> int | None:
        nonlocal nodes
        nodes += 1
        if syn == 0:
            if reduce_vec(cur_x, stab):
                return cur_x
            return None
        if rem == 0:
            return None
        best_cands: list[int] | None = None
        best_len = 10**9
        s = syn
        while s:
            lsb = s & -s
            r = lsb.bit_length() - 1
            s ^= lsb
            cands = [q for q in row_qs[r] if not ((forbidden >> q) & 1)]
            lc = len(cands)
            if lc == 0:
                return None
            if lc < best_len:
                best_len = lc
                best_cands = cands
                if lc == 1:
                    break
        assert best_cands is not None
        forb = forbidden
        for q in best_cands:
            bit_q = 1 << q
            forb_next = forb | bit_q
            hit = dfs(cur_x ^ bit_q, syn ^ col_syn[q], rem - 1, forb_next)
            if hit is not None:
                return hit
            forb = forb_next
        return None

    for j1 in range(C):
        anchor = j1 * L
        forbidden = (1 << (anchor + 1)) - 1
        hit = dfs(1 << anchor, col_syn[anchor], max_w - 1, forbidden)
        if hit is not None:
            return False, hit, nodes
    return True, None, nodes


def mitm_no_logical_le_6_equiv(check_rows: list[int], stab_rows: list[int]) -> tuple[bool, int | None]:
    """Exact Z_L-equivariant MITM ruling out all nonzero logicals of weight <= 6."""
    anchors = [j * L for j in range(C)]
    anchor_set = set(anchors)
    non_anchors = [i for i in range(N) if i not in anchor_set]
    col_syn = [0] * N
    for r, row in enumerate(check_rows):
        bit = 1 << r
        x = row
        while x:
            lsb = x & -x
            col_syn[lsb.bit_length() - 1] |= bit
            x ^= lsb
    stab = echelon(stab_rows)

    table: dict[int, list[int]] = {}
    for s in range(1, 4):
        for k_anc in range(1, min(s, len(anchors)) + 1):
            k_rest = s - k_anc
            for a_comb in itertools.combinations(anchors, k_anc):
                bs = 0
                bx = 0
                for idx in a_comb:
                    bs ^= col_syn[idx]
                    bx |= 1 << idx
                if k_rest == 0:
                    if bs == 0 and reduce_vec(bx, stab):
                        return False, bx
                    table.setdefault(bs, []).append(bx)
                else:
                    for r_comb in itertools.combinations(non_anchors, k_rest):
                        syn, x = bs, bx
                        for idx in r_comb:
                            syn ^= col_syn[idx]
                            x |= 1 << idx
                        if syn == 0 and reduce_vec(x, stab):
                            return False, x
                        table.setdefault(syn, []).append(x)

    for s in range(1, 4):
        for comb in itertools.combinations(range(N), s):
            syn = y = 0
            for idx in comb:
                syn ^= col_syn[idx]
                y |= 1 << idx
            bucket = table.get(syn)
            if bucket:
                for x in bucket:
                    z = x ^ y
                    if z and z.bit_count() <= 6 and reduce_vec(z, stab):
                        return False, z
    return True, None


def mitm_no_logical_w7_equiv(check_rows: list[int], stab_rows: list[int]) -> tuple[bool, int | None]:
    """Assuming no logical of weight <= 6, exact Z_L-equivariant MITM for weight 7."""
    col_syn = [0] * N
    for r, row in enumerate(check_rows):
        bit = 1 << r
        x = row
        while x:
            lsb = x & -x
            col_syn[lsb.bit_length() - 1] |= bit
            x ^= lsb
    stab = echelon(stab_rows)

    table: dict[int, list[int]] = {}
    prev_start = N
    for j1 in range(C - 1, -1, -1):
        anchor = j1 * L
        anc_syn = col_syn[anchor]
        anc_bit = 1 << anchor
        start = anchor + 1
        for i in range(start, prev_start):
            si, bi = col_syn[i], 1 << i
            for j in range(i + 1, N):
                sij, bij = si ^ col_syn[j], bi | (1 << j)
                for k in range(j + 1, N):
                    table.setdefault(sij ^ col_syn[k], []).append(bij | (1 << k))
        prev_start = start
        for i in range(start, N):
            si, bi = col_syn[i] ^ anc_syn, (1 << i) | anc_bit
            for j in range(i + 1, N):
                sij, bij = si ^ col_syn[j], bi | (1 << j)
                for k in range(j + 1, N):
                    bucket = table.get(sij ^ col_syn[k])
                    if bucket:
                        yb = bij | (1 << k)
                        yb_rest = yb & ~anc_bit
                        for x in bucket:
                            if not (x & yb_rest):
                                z = x ^ yb
                                if reduce_vec(z, stab):
                                    return False, z
    return True, None


def verify_witness(name: str, w: int, check_rows: list[int], stab_rows: list[int], expected_wt: int) -> None:
    assert w.bit_count() == expected_wt, f"{name} witness weight {w.bit_count()} != {expected_wt}"
    assert all((w & r).bit_count() % 2 == 0 for r in check_rows), f"{name} witness fails parity checks"
    assert reduce_vec(w, echelon(stab_rows)) != 0, f"{name} witness is in stabilizer span"
    qubits = [i for i in range(N) if (w >> i) & 1]
    blocks = [(i // L, i % L) for i in qubits]
    print(f"  Verified {name} logical witness (weight {expected_wt}): indices={qubits}")
    print(f"    (block, offset) = {blocks}")


def main() -> int:
    HX, hx = build_matrix(AX)
    HZ, hz = build_matrix(AZ)

    # Optional bit-for-bit verification against a payload JSON
    if len(sys.argv) >= 2:
        p = pathlib.Path(sys.argv[1])
        payload = json.loads(p.read_text(encoding="utf-8"))
        assert payload["H_X"] == HX, f"H_X mismatch vs {p}"
        assert payload["H_Z"] == HZ, f"H_Z mismatch vs {p}"
        assert payload.get("max_weight_limit", 6) <= 6
        print(f"Bit-for-bit match verified against {p.name}")

    # Algebraic checks
    comm_viol = sum(1 for a in hx for b in hz if (a & b).bit_count() % 2)
    rx, rz = len(echelon(hx)), len(echelon(hz))
    k = N - rx - rz
    rw_x = {sum(r) for r in HX}
    rw_z = {sum(r) for r in HZ}
    cw_x = [sum(HX[r][c] for r in range(len(HX))) for c in range(N)]
    cw_z = [sum(HZ[r][c] for r in range(len(HZ))) for c in range(N)]
    cw_tot = [cw_x[c] + cw_z[c] for c in range(N)]
    c4_x = count_4_cycles(hx)
    c4_z = count_4_cycles(hz)

    print(f"Code: [[{N}, {k}, 8]] QC-lifted 5x12 CSS qLDPC code over Z_{L}")
    print(f"  rate = {k}/{N} = {k/N:.6f} (>= 0.15)")
    print(f"  rank(H_X) = {rx}, rank(H_Z) = {rz}, commutation_violations = {comm_viol}")
    print(f"  check weights: X={sorted(rw_x)}, Z={sorted(rw_z)}")
    print(f"  qubit degrees: X={min(cw_x)}..{max(cw_x)}, Z={min(cw_z)}..{max(cw_z)}, total={min(cw_tot)}..{max(cw_tot)}")
    print(f"  4-cycles: c4_X = {c4_x}, c4_Z = {c4_z}")

    assert comm_viol == 0 and k == 36 and rx == 84 and rz == 84
    assert rw_x == {6} and rw_z == {6}
    assert max(cw_x) == 3 and max(cw_z) == 3 and set(cw_tot) == {5}
    assert c4_x == 0 and c4_z == 0

    # Check parity theorem 1_12 in rowspace(P_Z)
    pz = [[1 if s >= 0 else 0 for s in row] for row in AZ]
    assert all((pz[0][j] & pz[4][j]) == 0 for j in range(C)), "P_Z[0] and P_Z[4] not disjoint"
    assert all((pz[0][j] ^ pz[4][j]) == 1 for j in range(C)), "P_Z[0] ^ P_Z[4] != 1_12"
    print("  Parity theorem verified: P_Z[0] ^ P_Z[4] = 1_12 (all X-logicals have even weight)")

    # Method 1: Zero-hash-table complete branch-on-unsatisfied-check DPLL
    t0 = time.time()
    ok_x_b, _, nodes_x = branch_no_logical_le_w_equiv(hz, hx, 7)
    ok_z_b, _, nodes_z = branch_no_logical_le_w_equiv(hx, hz, 7)
    dt_b = time.time() - t0
    print(f"[Method 1: Branch-on-check DPLL, w<=7] X={ok_x_b} ({nodes_x} nodes), Z={ok_z_b} ({nodes_z} nodes) [{dt_b:.2f}s]")
    assert ok_x_b and ok_z_b

    # Method 2: Z_17-equivariant MITM (w<=6 and w==7)
    t1 = time.time()
    ok_x6, _ = mitm_no_logical_le_6_equiv(hz, hx)
    ok_z6, _ = mitm_no_logical_le_6_equiv(hx, hz)
    ok_x7, _ = mitm_no_logical_w7_equiv(hz, hx)
    ok_z7, _ = mitm_no_logical_w7_equiv(hx, hz)
    dt_m = time.time() - t1
    print(f"[Method 2: Z_17-equivariant MITM, w<=7] X6={ok_x6}, Z6={ok_z6}, X7={ok_x7}, Z7={ok_z7} [{dt_m:.2f}s]")
    assert ok_x6 and ok_z6 and ok_x7 and ok_z7

    # Explicit weight-8 logical witnesses (proving d_X <= 8 and d_Z <= 8)
    ok_x8, wx8, _ = branch_no_logical_le_w_equiv(hz, hx, 8)
    ok_z8, wz8, _ = branch_no_logical_le_w_equiv(hx, hz, 8)
    assert (not ok_x8) and wx8 is not None
    assert (not ok_z8) and wz8 is not None
    verify_witness("X", wx8, hz, hx, 8)
    verify_witness("Z", wz8, hx, hz, 8)

    print("CERTIFIED EXACT: [[204, 36, 8]] with d_X = 8, d_Z = 8, d = 8, weight = 6, rate = 0.1765, c4 = 0.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
