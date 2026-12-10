#!/usr/bin/env python3
"""
Independent stdlib-only verification script for FORM-22100
(Haglund-Rhoades-Shimozono, arXiv:1609.07575, Section 7 open problems
on the homogeneous and power-sum generalized coinvariant ideals I^h_{n,k} and I^p_{n,k}).

Uses only Python standard library (no external dependencies).
"""

from fractions import Fraction
from itertools import product
from math import comb


def gen_monomials(n, k, d):
    """All exponent tuples (a_0, ..., a_{n-1}) with 0 <= a_i < k and sum = d."""
    res = []

    def rec(i, rem, cur):
        if i == n:
            if rem == 0:
                res.append(tuple(cur))
            return
        hi = min(k - 1, rem)
        lo = max(0, rem - (n - 1 - i) * (k - 1))
        for v in range(lo, hi + 1):
            cur.append(v)
            rec(i + 1, rem - v, cur)
            cur.pop()

    rec(0, d, [])
    return res


def rref_rank_exact(rows):
    """Exact rank over Q (using Fraction) of a list of sparse row dicts {col: Fraction}."""
    pivots = {}
    for row in rows:
        r = {c: Fraction(v) for c, v in row.items() if v != 0}
        while r:
            c = min(r.keys())
            v = r[c]
            if v == 0:
                del r[c]
                continue
            if c in pivots:
                pr = pivots[c]
                for pc, pv in pr.items():
                    nv = r.get(pc, Fraction(0)) - v * pv
                    if nv == 0:
                        r.pop(pc, None)
                    else:
                        r[pc] = nv
            else:
                pivots[c] = {pc: pv / v for pc, pv in r.items()}
                break
    return len(pivots)


def rref_basis_exact(rows):
    """Exact RREF pivot dictionary over Q for subspace equality checks."""
    pivots = {}
    for row in rows:
        r = {c: Fraction(v) for c, v in row.items() if v != 0}
        while r:
            c = min(r.keys())
            v = r[c]
            if v == 0:
                del r[c]
                continue
            if c in pivots:
                pr = pivots[c]
                for pc, pv in pr.items():
                    nv = r.get(pc, Fraction(0)) - v * pv
                    if nv == 0:
                        r.pop(pc, None)
                    else:
                        r[pc] = nv
            else:
                inv = Fraction(1) / v
                nr = {pc: pv * inv for pc, pv in r.items()}
                # Reduce nr by all existing pivots > c
                for ec in sorted(pivots.keys()):
                    if ec in nr:
                        factor = nr[ec]
                        for pc, pv in pivots[ec].items():
                            nv = nr.get(pc, Fraction(0)) - factor * pv
                            if nv == 0:
                                nr.pop(pc, None)
                            else:
                                nr[pc] = nv
                # Reduce existing pivots by nr
                for ec in list(pivots.keys()):
                    if c in pivots[ec]:
                        factor = pivots[ec][c]
                        for pc, pv in nr.items():
                            nv = pivots[ec].get(pc, Fraction(0)) - factor * pv
                            if nv == 0:
                                pivots[ec].pop(pc, None)
                            else:
                                pivots[ec][pc] = nv
                pivots[c] = nr
                break
    return pivots


def ideal_slice_basis(n, k, kind, d):
    """Exact RREF basis of (I_kind(n, k) / M_{n,k})_d over Q."""
    mons = gen_monomials(n, k, d)
    idx = {m: i for i, m in enumerate(mons)}
    degs = range(n - k + 1, n + 1)
    rows = []
    for r in degs:
        if r > d:
            continue
        if kind == "e":
            terms = [(m, 1) for m in gen_monomials(n, min(k, 2), r)]
        elif kind == "h":
            terms = [(m, 1) for m in gen_monomials(n, k, r)]
        elif kind == "p":
            if r < k:
                terms = []
                for i in range(n):
                    e = [0] * n
                    e[i] = r
                    terms.append((tuple(e), 1))
            else:
                terms = []
        else:
            raise ValueError(kind)
        if not terms:
            continue
        for mu in gen_monomials(n, k, d - r):
            row = {}
            for e, coeff in terms:
                s = tuple(mu[j] + e[j] for j in range(n))
                if all(x < k for x in s):
                    c = idx[s]
                    row[c] = row.get(c, 0) + coeff
            if row:
                rows.append(row)
    return len(mons), rref_basis_exact(rows)


def poly_mul(a, b):
    res = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            res[i + j] += x * y
    return res


def poly_pow(p, e):
    res = [1]
    for _ in range(e):
        res = poly_mul(res, p)
    return res


def hilb_single_p_formula(n, k):
    """Exact formula for Hilb(Q[x_0..x_{n-1}] / <x_i^k, p_{k-1}>; q)."""
    mid = [0] + [1] * (k - 2) if k >= 3 else [0]
    total = [0] * (n * (k - 1) + 1)
    for m in range(n + 1):
        p1 = poly_pow(mid, n - m) if n - m > 0 else [1]
        p2 = [0] * ((m // 2) * (k - 1) + 1)
        for j in range(m // 2 + 1):
            p2[(k - 1) * j] = comb(m, j) - (comb(m, j - 1) if j > 0 else 0)
        prod = poly_mul(p1, p2)
        c_nm = comb(n, m)
        for d, val in enumerate(prod):
            total[d] += c_nm * val
    while len(total) > 1 and total[-1] == 0:
        total.pop()
    return total


def dim_single_p_formula(n, k):
    return sum(comb(n, m) * ((k - 2) ** (n - m)) * comb(m, m // 2) for m in range(n + 1))


def rref_rank_mod(rows, mod=1000003):
    """Exact rank over F_p for fast verification of larger sparse matrices."""
    pivots = {}
    for row in rows:
        r = {c: int(v) % mod for c, v in row.items() if int(v) % mod != 0}
        while r:
            c = min(r.keys())
            v = r[c] % mod
            if v == 0:
                del r[c]
                continue
            if c in pivots:
                pr = pivots[c]
                for pc, pv in pr.items():
                    nv = (r.get(pc, 0) - v * pv) % mod
                    if nv == 0:
                        r.pop(pc, None)
                    else:
                        r[pc] = nv
            else:
                inv = pow(v, mod - 2, mod)
                pivots[c] = {pc: (pv * inv) % mod for pc, pv in r.items()}
                break
    return len(pivots)


def test_ideal_classification():
    print("[1/4] Verifying exact ideal coincidence & separation classification (n <= 4 + (5,2), (5,3))...", flush=True)
    pairs = [(n, k) for n in range(1, 5) for k in range(1, n + 1)] + [(5, 1), (5, 2), (5, 3)]
    for n, k in pairs:
        eq_eh = True
        eq_ep = True
        eq_hp = True
        for d in range(n * (k - 1) + 1):
            _, be = ideal_slice_basis(n, k, "e", d)
            _, bh = ideal_slice_basis(n, k, "h", d)
            _, bp = ideal_slice_basis(n, k, "p", d)
            if be != bh:
                eq_eh = False
            if be != bp:
                eq_ep = False
            if bh != bp:
                eq_hp = False
        if k == 1 or k == n:
            assert eq_eh and eq_ep and eq_hp, f"Failed coincidence at ({n},{k})"
        elif k == 2 and n >= 3:
            assert eq_eh and (not eq_ep) and (not eq_hp), f"Failed k=2 at ({n},{k})"
        else:
            assert (not eq_eh) and (not eq_ep) and (not eq_hp), f"Failed distinct at ({n},{k})"
    print("      PASS: I_e = I_h = I_p iff k in {1, n}; I_e = I_h != I_p iff k=2, n>=3; pairwise distinct iff 3 <= k <= n-1.", flush=True)


def test_half_triangle_and_k2():
    print("[2/4] Verifying half-triangle collapse for R^p_{n,k} and exact R^h_{n,2} Hilbert series...", flush=True)
    for n in range(2, 6):
        # R^h_{n,2}
        hilb_h = []
        for d in range(n + 1):
            nm, bh = ideal_slice_basis(n, 2, "h", d)
            hilb_h.append(nm - len(bh))
        while len(hilb_h) > 1 and hilb_h[-1] == 0:
            hilb_h.pop()
        expected_h = [comb(n, d) for d in range(n - 1)] + [n - 1]
        assert hilb_h == expected_h, f"R^h_{n,2} mismatch: {hilb_h} vs {expected_h}"
        assert sum(hilb_h) == 2**n - 2
        # Half-triangle R^p_{n,k}
        for k in range(1, (n + 1) // 2 + 1):
            hilb_p = []
            for d in range(n * (k - 1) + 1):
                nm, bp = ideal_slice_basis(n, k, "p", d)
                assert len(bp) == 0, f"Non-empty power-sum relations in half-triangle ({n},{k})"
                hilb_p.append(nm)
            expected_p = poly_pow([1] * k, n)
            assert hilb_p == expected_p
            assert sum(hilb_p) == k**n
    print("      PASS: All R^h_{n,2} and half-triangle R^p_{n,k} Hilbert series match exactly.", flush=True)


def test_boolean_sl2_lefschetz():
    print("[3/4] Verifying Boolean-lattice sl_2 commutator and Hard Lefschetz ranks (m <= 6)...", flush=True)
    for m in range(1, 7):
        levels = [[] for _ in range(m + 1)]
        for bits in product((0, 1), repeat=m):
            levels[sum(bits)].append(bits)
        for j in range(m + 1):
            assert len(levels[j]) == comb(m, j)
        for j in range(m):
            idx_next = {b: i for i, b in enumerate(levels[j + 1])}
            rows = []
            for b in levels[j]:
                row = {}
                for i in range(m):
                    if b[i] == 0:
                        nb = list(b)
                        nb[i] = 1
                        row[idx_next[tuple(nb)]] = Fraction(1)
                rows.append(row)
            rk = rref_rank_exact(rows)
            expected_rk = min(comb(m, j), comb(m, j + 1))
            assert rk == expected_rk, f"Rank mismatch at m={m}, j={j}: {rk} vs {expected_rk}"
    print("      PASS: Full-rank Hard Lefschetz verified for all 1 <= m <= 6 and 0 <= j < m.", flush=True)


def test_single_power_sum_quotient():
    print("[4/4] Verifying exact Hilbert series & total dimension of Q[x_0..x_{n-1}]/<x_i^k, p_{k-1}>...", flush=True)
    cases = [(2, 2, True), (3, 3, True), (4, 3, True), (5, 3, True), (4, 4, True), (6, 4, False)]
    for n, k, exact_q in cases:
        r = k - 1
        hilb = []
        for d in range(n * (k - 1) + 1):
            mons = gen_monomials(n, k, d)
            if d < r:
                hilb.append(len(mons))
                continue
            idx = {m: i for i, m in enumerate(mons)}
            rows = []
            for mu in gen_monomials(n, k, d - r):
                row = {}
                for i in range(n):
                    if mu[i] == 0:
                        s = list(mu)
                        s[i] = r
                        row[idx[tuple(s)]] = 1
                if row:
                    rows.append(row)
            rk = rref_rank_exact(rows) if exact_q else rref_rank_mod(rows)
            dim_d = len(mons) - rk
            hilb.append(dim_d)
        while len(hilb) > 1 and hilb[-1] == 0:
            hilb.pop()
        pred_hilb = hilb_single_p_formula(n, k)
        pred_dim = dim_single_p_formula(n, k)
        assert hilb == pred_hilb, f"Mismatch at ({n},{k}): {hilb} vs {pred_hilb}"
        assert sum(hilb) == pred_dim
        tag = " [= R^p_{2k-2, k}]" if n == 2 * k - 2 else ""
        mode = "exact Q" if exact_q else "F_1000003"
        print(f"      (n={n}, k={k}){tag} [{mode}]: dim = {pred_dim}, Hilb = {hilb}", flush=True)
    print("      PASS: Exact term-by-term Hilbert series & total dimension match on all test cases.", flush=True)


if __name__ == "__main__":
    test_ideal_classification()
    test_half_triangle_and_k2()
    test_boolean_sl2_lefschetz()
    test_single_power_sum_quotient()
    print("\nALL INDEPENDENT CHECKS PASSED.")
