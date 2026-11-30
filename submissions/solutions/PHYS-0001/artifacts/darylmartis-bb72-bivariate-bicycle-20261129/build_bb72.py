#!/usr/bin/env python3
"""
Build the [[72,12,6]] bivariate-bicycle (BB) code for PHYS-0001.M1.

Source: Bravyi et al., Nature 2024, "High-threshold and low-overhead
fault-tolerant quantum memory" (arXiv:2308.07915), Table I, as restated
in later BB-code papers: with (l,m) = (6,6),
    A(x,y) = x^3 + y + y^2
    B(x,y) = y^3 + x + x^2
    H_X = [A | B],  H_Z = [B^T | A^T]
over F2[x,y] / (x^l - 1, y^m - 1).  Each check has weight 3+3 = 6,
n = 2*l*m = 72, and the published parameters are [[72,12,6]],
so k/n = 12/72 = 0.1667 >= 0.15, the PHYS-0001.M1 threshold.

This script constructs A and B from scratch (no copied matrices):
a site is (i,j) in Z_6 x Z_6, index p = i*6 + j.
(A v)[i,j] = v[i-3,j] + v[i,j-1] + v[i,j-2]
(B v)[i,j] = v[i,j-3] + v[i-1,j] + v[i-2,j]
i.e. A is the polynomial x^3 + y + y^2, B is y^3 + x + x^2.
A and B commute (polynomials in the commuting shifts x,y), so
H_X H_Z^T = A*B + B*A = 0 mod 2, as the verifier checks exactly.

No distance is claimed in the payload: n=72 > 20, so the repo
verifier only reports a deterministic upper bound on distance.
The literature distance d=6 is reported in the submission summary
as a literature value, not as a verifier-certified claim.

Run: python3 build_bb72.py
Writes bb72.json (the verifier payload) and prints a sanity check.
"""
from __future__ import annotations

import json
import pathlib

L = 6
M = 6
N0 = L * M  # 36 sites per lattice


def idx(i: int, j: int) -> int:
    return (i % L) * M + (j % M)


def poly_matrix(monomials: list[tuple[int, int]]) -> list[list[int]]:
    """Matrix of sum of shifts: (P v)[i,j] = sum_{(a,b)} v[i-a, j-b]."""
    mat = [[0] * N0 for _ in range(N0)]
    for i in range(L):
        for j in range(M):
            row = idx(i, j)
            for a, b in monomials:
                col = idx(i - a, j - b)
                mat[row][col] ^= 1
    return mat


def transpose(mat: list[list[int]]) -> list[list[int]]:
    return [[mat[c][r] for c in range(N0)] for r in range(N0)]


def gf2_rank(mat: list[list[int]]) -> int:
    rows = [sum(v << c for c, v in enumerate(row) if v) for row in mat]
    basis: dict[int, int] = {}
    for v in rows:
        while v:
            lead = v.bit_length() - 1
            if lead in basis:
                v ^= basis[lead]
            else:
                basis[lead] = v
                break
    return len(basis)


def main() -> None:
    A = poly_matrix([(3, 0), (0, 1), (0, 2)])  # x^3 + y + y^2
    B = poly_matrix([(0, 3), (1, 0), (2, 0)])  # y^3 + x + x^2
    AT = transpose(A)
    BT = transpose(B)
    H_X = [A[r] + B[r] for r in range(N0)]
    H_Z = [BT[r] + AT[r] for r in range(N0)]

    # Sanity checks, independent of the repo verifier.
    assert all(sum(r) == 6 for r in H_X), "H_X row weight"
    assert all(sum(r) == 6 for r in H_Z), "H_Z row weight"
    rx, rz = gf2_rank(H_X), gf2_rank(H_Z)
    k = 2 * N0 - rx - rz
    # Commutation: H_X * H_Z^T == 0 mod 2.
    viol = 0
    for a in H_X:
        for b in H_Z:
            if sum(x & y for x, y in zip(a, b)) % 2:
                viol += 1
    print(f"n={2*N0} rank_HX={rx} rank_HZ={rz} k={k} rate={k/(2*N0):.4f} "
          f"max_weight=6 commutation_violations={viol}")
    assert viol == 0 and k >= 1

    payload = {
        "name": "Bivariate bicycle [[72,12,6]] (Bravyi et al. 2024), (l,m)=(6,6), A=x^3+y+y^2, B=y^3+x+x^2",
        "max_weight_limit": 6,
        "H_X": H_X,
        "H_Z": H_Z,
    }
    out = pathlib.Path(__file__).resolve().parent / "bb72.json"
    out.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out} (k={k}, rate={k/(2*N0):.4f})")


if __name__ == "__main__":
    main()
