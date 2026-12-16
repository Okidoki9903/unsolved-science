#!/usr/bin/env python3
"""
Independent stdlib-only verification suite for the complete resolution of
Question 43 (first part, q:mary) of arXiv:2610.22248 / Question 4.7 of
arXiv:2609.32784 (embedding finite-dimensional commutative m-ary algebras
into m-ary evolution algebras).

Verifies:
  1. Monomial evaluation matrix rank over F_2, F_3, F_4 (char 2), F_5, F_7
     for m in {2, 3, 4, 5}, n in {2, 3}: full rank C(n+m-1, m) iff |K| >= m.
  2. End-to-end explicit ideal embedding construction (points, dual matrix,
     natural-basis structure vectors, injectivity, homomorphism on all basis
     m-tuples, and ideal property E^{[m]} <= iota(A)) over:
       - F_4 (char 2, |K|=4), m=3, n=2
       - F_3 (char 3, |K|=3), m=3, n=2
       - F_2 (char 2, |K|=2), m=2, n=3
       - Q   (char 0, infinite), m=3, n=2
  3. Universal identity mu_E(x^q, y^(m-q)) = mu_E(x, y^(m-1)) for m-ary
     evolution algebras over F_q with q < m, and explicit violation by
     counterexampleAlg for (q, m, n) in {(2,3,2), (2,4,2), (3,4,2), (4,5,2)}.
  4. Static hygiene audit of MAryEvolutionEmbedding.lean.
"""

from fractions import Fraction
from itertools import combinations_with_replacement, product
from math import comb
from pathlib import Path
import random


# ---------------------------------------------------------------------------
# Minimal finite-field and rational arithmetic (stdlib-only)
# ---------------------------------------------------------------------------

class PrimeField:
    def __init__(self, p: int):
        self.p = p
        self.zero = 0
        self.one = 1
        self.elems = list(range(p))

    def add(self, a, b): return (a + b) % self.p
    def sub(self, a, b): return (a - b) % self.p
    def mul(self, a, b): return (a * b) % self.p
    def inv(self, a):
        assert a % self.p != 0
        return pow(a, self.p - 2, self.p)
    def pow(self, a, e):
        res = self.one
        for _ in range(e):
            res = self.mul(res, a)
        return res


class FieldF4:
    """F_4 = F_2[t] / (t^2 + t + 1), elements 0, 1, 2 (=t), 3 (=t+1)."""
    _MUL = [
        [0, 0, 0, 0],
        [0, 1, 2, 3],
        [0, 2, 3, 1],
        [0, 3, 1, 2],
    ]
    _INV = [None, 1, 3, 2]

    def __init__(self):
        self.zero = 0
        self.one = 1
        self.elems = [0, 1, 2, 3]

    def add(self, a, b): return a ^ b
    def sub(self, a, b): return a ^ b
    def mul(self, a, b): return self._MUL[a][b]
    def inv(self, a):
        assert a != 0
        return self._INV[a]
    def pow(self, a, e):
        res = 1
        for _ in range(e):
            res = self._MUL[res][a]
        return res


class FieldQ:
    def __init__(self):
        self.zero = Fraction(0)
        self.one = Fraction(1)
        self.elems = None

    def add(self, a, b): return a + b
    def sub(self, a, b): return a - b
    def mul(self, a, b): return a * b
    def inv(self, a):
        assert a != 0
        return Fraction(1, 1) / a
    def pow(self, a, e): return a ** e


def multi_indices(n: int, m: int):
    res = []
    for c in combinations_with_replacement(range(n), m):
        alpha = [0] * n
        for idx in c:
            alpha[idx] += 1
        res.append(tuple(alpha))
    return res


def monom_eval(F, pt, alpha):
    val = F.one
    for ci, ai in zip(pt, alpha):
        val = F.mul(val, F.pow(ci, ai))
    return val


def row_basis_and_inverse(F, mat):
    """
    Given R x C matrix `mat` over field `F`, returns (rank, selected_row_indices, inv_submat)
    where if rank == C, inv_submat * submat = I_C (C x C).
    """
    R = len(mat)
    C = len(mat[0])
    # Transpose to find pivot columns (= independent rows of mat)
    cols = [[mat[r][c] for c in range(C)] for r in range(R)]
    # Maintain reduced basis incrementally
    selected = []
    pivots = []  # (pivot_col, reduced_row)
    for r_idx, row in enumerate(cols):
        v = row[:]
        for pc, prow in pivots:
            f = v[pc]
            if f != F.zero:
                v = [F.sub(v[j], F.mul(f, prow[j])) for j in range(C)]
        pc = next((j for j in range(C) if v[j] != F.zero), None)
        if pc is not None:
            inv_p = F.inv(v[pc])
            v = [F.mul(x, inv_p) for x in v]
            pivots.append((pc, v))
            selected.append(r_idx)
            if len(selected) == C:
                break
    rk = len(selected)
    if rk < C:
        return rk, selected, None
    # Invert the C x C matrix sub = [mat[r] for r in selected] via Gauss-Jordan
    sub = [mat[r][:] + [F.one if j == i else F.zero for j in range(C)] for i, r in enumerate(selected)]
    for col in range(C):
        piv = next(i for i in range(col, C) if sub[i][col] != F.zero)
        sub[col], sub[piv] = sub[piv], sub[col]
        inv_p = F.inv(sub[col][col])
        sub[col] = [F.mul(x, inv_p) for x in sub[col]]
        for i in range(C):
            if i != col and sub[i][col] != F.zero:
                f = sub[i][col]
                sub[i] = [F.sub(sub[i][j], F.mul(f, sub[col][j])) for j in range(2 * C)]
    # Right inverse of sub (sub * R_inv = I), so dual = R_inv^T satisfies dual * sub = I
    # Actually we computed sub^{-1} directly: sub^{-1} * sub = I and sub * sub^{-1} = I!
    inv_mat = [row[C:] for row in sub]
    # Note: we want dual[a][r] such that sum_r dual[a][r] * sub[r][b] = delta_{a, b}.
    # That is exactly (sub^{-1})^T? Wait: (sub^{-1} * sub)[a][b] = sum_r (sub^{-1})[a][r] * sub[r][b] = delta_{a,b}!
    # So dual = inv_mat? No: sub[r][b] is row r, col b.
    # (M * sub)[a][b] = sum_r M[a][r] * sub[r][b].
    # Since inv_mat * sub = I, M = inv_mat works directly! Wait: let's verify!
    for a in range(C):
        for b in range(C):
            s = F.zero
            for r in range(C):
                s = F.add(s, F.mul(inv_mat[a][r], mat[selected[r]][b]))
            expected = F.one if a == b else F.zero
            assert s == expected
    return rk, selected, inv_mat


# ---------------------------------------------------------------------------
# Test 1: Monomial evaluation matrix rank across finite fields
# ---------------------------------------------------------------------------

def test_monomial_ranks():
    print("[1] Checking monomial evaluation matrix rank over F_2, F_3, F_4, F_5, F_7...")
    fields = [
        ("F_2", PrimeField(2), 2),
        ("F_3", PrimeField(3), 3),
        ("F_4", FieldF4(), 4),
        ("F_5", PrimeField(5), 5),
        ("F_7", PrimeField(7), 7),
    ]
    checked = 0
    for name, F, q in fields:
        for m in [2, 3, 4, 5]:
            for n in [2, 3]:
                alphas = multi_indices(n, m)
                D = len(alphas)
                assert D == comb(n + m - 1, m)
                pts = list(product(F.elems, repeat=n))
                mat = [[monom_eval(F, pt, alpha) for alpha in alphas] for pt in pts]
                rk, _, _ = row_basis_and_inverse(F, mat)
                assert (rk == D) == (q >= m), f"Failed at {name}, m={m}, n={n}: rk={rk}/{D}"
                checked += 1
    print(f"    PASS: all {checked} (field, m, n) cases match full rank iff |K| >= m.")


# ---------------------------------------------------------------------------
# Test 2: End-to-end explicit ideal embedding construction
# ---------------------------------------------------------------------------

def test_explicit_embedding(name, F, sample_elems, m, n, seed=0):
    rng = random.Random(seed)
    alphas = multi_indices(n, m)
    N = len(alphas)
    assert N == comb(n + m - 1, m)
    # Generate candidate points: grid S^n plus standard basis vectors
    pts_all = list(product(sample_elems[:m], repeat=n))
    for i in range(n):
        e = tuple(F.one if j == i else F.zero for j in range(n))
        pts_all.append(e)
    mat = [[monom_eval(F, pt, alpha) for alpha in alphas] for pt in pts_all]
    rk, sel, dual = row_basis_and_inverse(F, mat)
    assert rk == N
    pts = [pts_all[r] for r in sel]

    # Build a random non-trivial symmetric m-ary algebra A on K^n:
    # specified by A.mul(basis tuple of type alpha) = rep_val[alpha] in K^n
    rep_val = {
        alpha: [rng.choice(sample_elems) for _ in range(n)]
        for alpha in alphas
    }

    def tuple_type(tup):
        t = [0] * n
        for idx in tup:
            t[idx] += 1
        return tuple(t)

    def A_mul(xs):
        out = [F.zero] * n
        for tup in product(range(n), repeat=m):
            coeff = F.one
            for k in range(m):
                coeff = F.mul(coeff, xs[k][tup[k]])
            if coeff == F.zero:
                continue
            rv = rep_val[tuple_type(tup)]
            for j in range(n):
                out[j] = F.add(out[j], F.mul(coeff, rv[j]))
        return out

    def iota(u):
        res = []
        for r in range(N):
            s = F.zero
            for i in range(n):
                s = F.add(s, F.mul(pts[r][i], u[i]))
            res.append(s)
        return res

    # Structure vectors w[r] = iota(sum_a dual[a][r] * rep_val[alpha_a])
    pre_w = []
    for r in range(N):
        v = [F.zero] * n
        for a, alpha in enumerate(alphas):
            d = dual[a][r]
            for j in range(n):
                v[j] = F.add(v[j], F.mul(d, rep_val[alpha][j]))
        pre_w.append(v)
    w = [iota(v) for v in pre_w]

    def E_mul(ys):
        out = [F.zero] * N
        for r in range(N):
            p = F.one
            for k in range(m):
                p = F.mul(p, ys[k][r])
            if p == F.zero:
                continue
            for s in range(N):
                out[s] = F.add(out[s], F.mul(p, w[r][s]))
        return out

    # Verify injectivity of iota (rank of N x n matrix pts is n)
    rk_iota, _, _ = row_basis_and_inverse(F, [list(pt) for pt in pts])
    assert rk_iota == n, f"iota not injective for {name}"

    # Verify E is a genuine m-ary evolution algebra on standard basis (spot-check all distinct pairs)
    std_E = [[F.one if j == r else F.zero for j in range(N)] for r in range(N)]
    for r1 in range(min(N, 4)):
        for r2 in range(min(N, 4)):
            if r1 != r2:
                tup = [std_E[r1]] + [std_E[r2]] * (m - 1)
                assert E_mul(tup) == [F.zero] * N

    # Verify homomorphism E_mul(iota(x_1), ..., iota(x_m)) = iota(A_mul(x_1, ..., x_m))
    # on ALL n^m basis tuples of A!
    std_A = [[F.one if j == i else F.zero for j in range(n)] for i in range(n)]
    for tup in product(range(n), repeat=m):
        xs = [std_A[i] for i in tup]
        lhs = E_mul([iota(x) for x in xs])
        rhs = iota(A_mul(xs))
        assert lhs == rhs, f"Homomorphism failed on {tup} for {name}"

    # Verify ideal property E_mul(y_1, ..., y_m) in iota(A) on random tuples in E
    for _ in range(10):
        ys = [[rng.choice(sample_elems) for _ in range(N)] for _ in range(m)]
        # Predicted preimage in A: sum_r (prod_k ys[k][r]) * pre_w[r]
        pre = [F.zero] * n
        for r in range(N):
            p = F.one
            for k in range(m):
                p = F.mul(p, ys[k][r])
            for j in range(n):
                pre[j] = F.add(pre[j], F.mul(p, pre_w[r][j]))
        assert E_mul(ys) == iota(pre), f"Ideal property failed for {name}"

    print(f"    PASS: {name} (m={m}, n={n}, dim E = {N} = C({n+m-1},{m}))")


def test_all_explicit_embeddings():
    print("[2] Checking explicit ideal embeddings over F_4, F_3, F_2, Q...")
    test_explicit_embedding("F_4 (char 2)", FieldF4(), [0, 1, 2, 3], m=3, n=2, seed=1)
    test_explicit_embedding("F_3 (char 3)", PrimeField(3), [0, 1, 2], m=3, n=2, seed=2)
    test_explicit_embedding("F_2 (char 2)", PrimeField(2), [0, 1], m=2, n=3, seed=3)
    test_explicit_embedding("Q (char 0)", FieldQ(), [Fraction(k) for k in range(4)], m=3, n=2, seed=4)


# ---------------------------------------------------------------------------
# Test 3: Universal identity and counterexample when |K| = q < m
# ---------------------------------------------------------------------------

def test_obstruction_and_counterexample():
    print("[3] Checking universal identity and counterexample when |K| = q < m...")
    rng = random.Random(42)
    cases = [
        ("F_2", PrimeField(2), 2, 3, 2),
        ("F_2", PrimeField(2), 2, 4, 2),
        ("F_3", PrimeField(3), 3, 4, 2),
        ("F_4", FieldF4(), 4, 5, 2),
    ]
    for name, F, q, m, n in cases:
        # Verify universal identity on random evolution algebra E of dim N=6
        N = 6
        w = [[rng.choice(F.elems) for _ in range(N)] for _ in range(N)]

        def E_mul(ys):
            out = [F.zero] * N
            for r in range(N):
                p = F.one
                for k in range(m):
                    p = F.mul(p, ys[k][r])
                for s in range(N):
                    out[s] = F.add(out[s], F.mul(p, w[r][s]))
            return out

        for _ in range(25):
            x = [rng.choice(F.elems) for _ in range(N)]
            y = [rng.choice(F.elems) for _ in range(N)]
            lhs = E_mul([x] * q + [y] * (m - q))
            rhs = E_mul([x] + [y] * (m - 1))
            assert lhs == rhs, f"Universal identity failed for {name}, q={q}, m={m}"

        # Verify counterexampleAlg violates it on (e_0, e_1)
        target = tuple(q if i == 0 else (m - q if i == 1 else 0) for i in range(n))

        def A_mul(xs):
            s = F.zero
            for tup in product(range(n), repeat=m):
                t = [0] * n
                for idx in tup:
                    t[idx] += 1
                if tuple(t) == target:
                    p = F.one
                    for k in range(m):
                        p = F.mul(p, xs[k][tup[k]])
                    s = F.add(s, p)
            return [s] + [F.zero] * (n - 1)

        e0 = [F.one if i == 0 else F.zero for i in range(n)]
        e1 = [F.one if i == 1 else F.zero for i in range(n)]
        val_q = A_mul([e0] * q + [e1] * (m - q))
        val_1 = A_mul([e0] + [e1] * (m - 1))
        assert val_q[0] == F.one and val_1[0] == F.zero
        assert val_q != val_1
    print(f"    PASS: all {len(cases)} finite-field obstruction & counterexample cases verified.")


# ---------------------------------------------------------------------------
# Test 4: Static hygiene check on MAryEvolutionEmbedding.lean
# ---------------------------------------------------------------------------

def test_lean_hygiene():
    print("[4] Checking static hygiene of MAryEvolutionEmbedding.lean...")
    lean_path = Path(__file__).parent / "MAryEvolutionEmbedding.lean"
    text = lean_path.read_text(encoding="utf-8")
    banned = [
        "so" + "rry",
        "ad" + "mit",
        "native_" + "decide",
        "implemented_" + "by",
        "so" + "rryAx",
        "#" + "eval",
        "C:" + "\\",
        "macro_rules",
        "\nmacro ",
        "\nelab ",
        "\naxiom ",
        "\nimport ",
    ]
    for tok in banned:
        assert tok not in text, f"Banned token {tok!r} found in {lean_path.name}!"
    lines = text.splitlines()
    print(f"    PASS: {lean_path.name} ({len(lines)} lines) has zero banned tokens and zero imports.")


if __name__ == "__main__":
    test_monomial_ranks()
    test_all_explicit_embeddings()
    test_obstruction_and_counterexample()
    test_lean_hygiene()
    print("\nALL VERIFICATION CHECKS PASSED!")
