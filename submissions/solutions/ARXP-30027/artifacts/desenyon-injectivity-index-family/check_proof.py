#!/usr/bin/env python3
"""Machine check of every lemma used in PROOF.md for the family (D >= 4), plus the resulting dimension formula.
Pure Python, exact integers.
  L1  A1^D = 0.
  L2  u_a = A1^a e_{D-1} (a = 0..D-1) are linearly independent; w_b = (A1^T)^b e_1 (b = 0..D-1) likewise.
  L3  c(m) := e_1^T A1^m e_{D-1} equals 1 for m in {D-2, D-1} and 0 for 0 <= m <= D-1 otherwise.
  L4  Frobenius number of <D-1, D> is D^2-3D+1 and the longest run of consecutive semigroup elements below it is D-2.
  DIM dim S_n = #{(a,b) in [0,D-1]^2 : n-1-a-b in <D-1,D>} for D <= n <= D^2 (compared with exact word spans).
Usage: python3 check_proof.py 4 5 6 7 8 9 10"""
import pathlib
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import verify_family as V


def mv(A, x):
    return [sum(A[i][k] * x[k] for k in range(len(x))) for i in range(len(A))]


def T(A):
    return [list(r) for r in zip(*A)]


def semigroup(D, upto):
    S = set()
    for k in range(upto // (D - 1) + 2):
        for j in range(k + 1):
            v = k * (D - 1) + j
            if v <= upto:
                S.add(v)
    return S


def check(D):
    A1, A2 = V.family(D)
    e = lambda i: [int(t == i) for t in range(D)]  # noqa: E731
    out = {}
    # L1
    x_all = [e(i) for i in range(D)]
    for _ in range(D):
        x_all = [mv(A1, x) for x in x_all]
    out["L1 A1^D = 0"] = all(not any(x) for x in x_all)
    # L2
    U, Wv = [], []
    u, w = e(D - 1), e(1)
    for _ in range(D):
        U.append(u[:]); Wv.append(w[:])
        u, w = mv(A1, u), mv(T(A1), w)
    out["L2 {u_a} basis"] = len(V.rref([r[:] for r in U])) == D
    out["L2 {w_b} basis"] = len(V.rref([r[:] for r in Wv])) == D
    # L3
    c = [U[m][1] for m in range(D)]
    out["L3 c(m) = [m in {D-2, D-1}]"] = all(c[m] == (1 if m in (D - 2, D - 1) else 0) for m in range(D))
    # L4
    S = semigroup(D, D * D + 5)
    F = max(x for x in range(D * D) if x not in S)
    runs, cur = [], 0
    for x in range(F):
        cur = cur + 1 if x in S else 0
        runs.append(cur)
    out["L4 Frobenius = D^2-3D+1"] = F == D * D - 3 * D + 1
    out["L4 longest run below F = D-2"] = max(runs) == D - 2
    # DIM: exact word spans vs formula
    i, dims = V.index([A1, A2], D, D * D + 2)
    ok = True
    for n in range(D, min(len(dims), D * D) + 1):
        pred = sum(1 for a in range(D) for b in range(D) if (n - 1 - a - b) in S)
        ok &= (dims[n - 1] == pred)
    out["DIM formula matches exact spans"] = ok
    out["i(A) = D^2-D+1"] = (i == D * D - D + 1)
    return out


if __name__ == "__main__":
    allok = True
    for D in map(int, sys.argv[1:] or ["4", "5", "6", "7", "8"]):
        r = check(D)
        allok &= all(r.values())
        print(f"D={D}: " + ", ".join(f"{k}: {'ok' if v else 'FAIL'}" for k, v in r.items()))
    print("ALL LEMMAS VERIFIED" if allok else "SOME CHECK FAILED")
    sys.exit(0 if allok else 1)
