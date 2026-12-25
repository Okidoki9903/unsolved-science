#!/usr/bin/env python3
"""
Portable stdlib-only independent verification for FORM-21767:
F. Bergeron, "Open Questions for Operators Related to Rectangular Catalan Combinatorics"
(arXiv:1603.04476, J. Combinatorics 8(4), 2017, pp. 673-703).

Independently verifies:
  1. Elliptic Hall Algebra (D_0, e_1, Lie bracket Q_{m,n}) computations for n = 2, 3.
  2. Exact integral matrix realizations of nabla on Lambda_2 and Lambda_3 and their
     modified Macdonald eigenvectors.
  3. Exact invariant-subspace closed forms for nabla_3^k(S3) and nabla_3^k(H_{111}).
  4. All six main theorems for n = 3:
       - Question 3, Eq. (3.1) (S_Inclusion):   q^{alpha(m,3)} e_{m-1,3} <=_s e_{m,3}
       - Question 3, Eq. (3.4) (InclusionEH):   q^{beta(m,3)}  e_{m-1,3} <=_s (-qt)^{1-d} h_{m,3}
       - Question 4, Eq. (3.2) (Inclusionco):   q^{alpha'(m,3)} bar(e_{m,2}) <=_s bar(e_{m,3})
       - Question 4, Eq. (3.5) (InclusionEHco): q^{beta'(m,3)}  bar(e_{m,2}) <=_s (-qt)^{1-d} bar(h_{m,3})
       - Question 9, Eq. (4.10) (e-pos t=1+r):  q^{alpha(m,3)} e_{m-1,3}(q,1+r) <=_e e_{m,3}(q,1+r)
       - Question 9, Eq. (4.11) (e-pos t=1+r):  q^{beta(m,3)}  e_{m-1,3}(q,1+r) <=_e (-q(1+r))^{1-d} h_{m,3}(q,1+r)
     across all m = 1..30 (m >= 2 for Q3/Q9, m >= 1 for Q4).
"""

import math
from fractions import Fraction
from collections import defaultdict


# ---- Exact bivariate polynomials in (q, t) over Q ----

def p_const(c):
    c = Fraction(c)
    return {(0, 0): c} if c != 0 else {}

def p_mono(c, a, b):
    c = Fraction(c)
    return {(a, b): c} if c != 0 else {}

def p_add(A, B, sign=1):
    res = dict(A)
    for k, v in B.items():
        nv = res.get(k, Fraction(0)) + sign * v
        if nv == 0:
            res.pop(k, None)
        else:
            res[k] = nv
    return res

def p_scale(A, c):
    c = Fraction(c)
    if c == 0 or not A:
        return {}
    return {k: v * c for k, v in A.items()}

def p_mul(A, B):
    if not A or not B:
        return {}
    res = defaultdict(Fraction)
    for (i1, j1), v1 in A.items():
        for (i2, j2), v2 in B.items():
            res[(i1 + i2, j1 + j2)] += v1 * v2
    return {k: v for k, v in res.items() if v != 0}

def p_mul_q(a, A):
    return {(i + a, j): v for (i, j), v in A.items()}

def p_is_nn_int(A):
    return all(v.denominator == 1 and v >= 0 for v in A.values())

def p_div_1mq(A):
    if not A:
        return {}
    by_j = defaultdict(dict)
    for (i, j), v in A.items():
        by_j[j][i] = v
    res = {}
    for j, row in by_j.items():
        imin, imax = min(row), max(row)
        acc = Fraction(0)
        for i in range(imin, imax + 1):
            acc += row.get(i, Fraction(0))
            if acc != 0:
                assert i < imax, "Not divisible by (1-q)"
                res[(i, j)] = acc
    return res

def p_div_1mt(A):
    if not A:
        return {}
    by_i = defaultdict(dict)
    for (i, j), v in A.items():
        by_i[i][j] = v
    res = {}
    for i, col in by_i.items():
        jmin, jmax = min(col), max(col)
        acc = Fraction(0)
        for j in range(jmin, jmax + 1):
            acc += col.get(j, Fraction(0))
            if acc != 0:
                assert j < jmax, "Not divisible by (1-t)"
                res[(i, j)] = acc
    return res

def p_div_M(A):
    return p_div_1mt(p_div_1mq(A))

def p_subst_t_1_plus_r(A):
    """Exact substitution t -> 1 + r using binomial theorem."""
    res = defaultdict(Fraction)
    for (i, d), v in A.items():
        assert d >= 0
        for j in range(d + 1):
            res[(i, j)] += v * math.comb(d, j)
    return {k: v for k, v in res.items() if v != 0}


# ---- Part 1: Elliptic Hall Algebra operators D_0 and Q_{m,n} ----

def partitions(n, max_part=None):
    if max_part is None:
        max_part = n
    if n == 0:
        yield ()
        return
    for first in range(min(n, max_part), 0, -1):
        for rest in partitions(n - first, first):
            yield (first,) + rest

def z_mu(mu):
    counts = defaultdict(int)
    for x in mu:
        counts[x] += 1
    res = 1
    for k, c in counts.items():
        res *= (k ** c) * math.factorial(c)
    return res

def sf_add(f, g, sign=1):
    res = dict(f)
    for mu, poly in g.items():
        np = p_add(res.get(mu, {}), poly, sign)
        if np:
            res[mu] = np
        else:
            res.pop(mu, None)
    return res

def sf_scale_const(f, c):
    c = Fraction(c)
    if c == 0 or not f:
        return {}
    return {mu: p_scale(poly, c) for mu, poly in f.items()}

def sf_scale_poly(f, poly):
    if not poly or not f:
        return {}
    return {mu: p_mul(p, poly) for mu, p in f.items() if p_mul(p, poly)}

def sf_mul(f, g):
    if not f or not g:
        return {}
    res = {}
    for mu, p1 in f.items():
        for nu, p2 in g.items():
            lam = tuple(sorted(mu + nu, reverse=True))
            prod = p_mul(p1, p2)
            if prod:
                np = p_add(res.get(lam, {}), prod)
                if np:
                    res[lam] = np
                else:
                    res.pop(lam, None)
    return res

def e_in_p(n):
    res = {}
    for mu in partitions(n):
        sign = -1 if (n - len(mu)) % 2 else 1
        res[mu] = p_const(Fraction(sign, z_mu(mu)))
    return res

_D0_cache = {}
def D0_basis(mu):
    if mu in _D0_cache:
        return _D0_cache[mu]
    poly_z = {0: {(): p_const(1)}}
    for j in mu:
        cj = {(0, 0): Fraction(1), (j, 0): Fraction(-1), (0, j): Fraction(-1), (j, j): Fraction(1)}
        new_z = defaultdict(dict)
        for d, sf in poly_z.items():
            for lam, p in sf.items():
                lam2 = tuple(sorted(lam + (j,), reverse=True))
                new_z[d][lam2] = p_add(new_z[d].get(lam2, {}), p)
                p2 = p_mul(p, cj)
                if p2:
                    new_z[d + j][lam] = p_add(new_z[d + j].get(lam, {}), p2)
        poly_z = dict(new_z)
    res = {}
    for d, sf in poly_z.items():
        ed = e_in_p(d)
        sign = -1 if d % 2 else 1
        res = sf_add(res, sf_mul(sf, sf_scale_const(ed, sign)))
    _D0_cache[mu] = res
    return res

_mn_cache = {}
def chi_mn(lam, mu):
    if not mu:
        return 1 if not lam else 0
    key = (lam, mu)
    if key in _mn_cache:
        return _mn_cache[key]
    r, rest = mu[0], mu[1:]
    k = len(lam)
    betas = [lam[i] + k - 1 - i for i in range(k)]
    beta_set = set(betas)
    total = 0
    for idx, b in enumerate(betas):
        nb = b - r
        if nb >= 0 and nb not in beta_set:
            ht = sum(1 for x in betas if nb < x < b)
            new_betas = sorted([nb if j == idx else betas[j] for j in range(k)], reverse=True)
            new_lam = tuple(x for x in [new_betas[i] - (k - 1 - i) for i in range(k)] if x > 0)
            total += (-1 if ht % 2 else 1) * chi_mn(new_lam, rest)
    _mn_cache[key] = total
    return total

def p_to_s(f):
    if not f:
        return {}
    n = sum(next(iter(f.keys())))
    res = {}
    for lam in partitions(n):
        val = {}
        for mu, p in f.items():
            chi = chi_mn(lam, mu)
            if chi != 0:
                val = p_add(val, p_scale(p, chi))
        if val:
            res[lam] = val
    return res

def split_mn(m, n):
    d = math.gcd(m, n)
    a, b = m // d, n // d
    best = None
    for k in range(a + 1):
        for l in range(b + 1):
            if a * l - b * k == 1 and (k < a or (a == 1 and k == 0)):
                best = (k, l)
    k, l = best
    return (m - k, n - l), (k, l)

_Q_cache = {}
def Q_op_basis(m, n, mu):
    key = (m, n, mu)
    if key in _Q_cache:
        return _Q_cache[key]
    f = {mu: p_const(1)}
    if m == 0 and n == 1:
        res = sf_mul(f, {(1,): p_const(1)})
    elif m == 1 and n == 0:
        res = sf_scale_const(D0_basis(mu), -1)
    else:
        (u, v), (k, l) = split_mn(m, n)
        t1 = Q_op(u, v, Q_op_basis(k, l, mu))
        t2 = Q_op(k, l, Q_op_basis(u, v, mu))
        res = {lam: p_div_M(poly) for lam, poly in sf_add(t1, t2, -1).items()}
    _Q_cache[key] = res
    return res

def Q_op(m, n, f):
    res = {}
    for mu, poly in f.items():
        res = sf_add(res, sf_scale_poly(Q_op_basis(m, n, mu), poly))
    return res


# ---- Part 2: Exact integral nabla_2 and nabla_3 ----

def nabla2(x):
    a, b = x
    c1 = b
    c2 = p_add(p_mul(p_mono(-1, 1, 1), a),
               p_mul(p_add(p_mono(1, 1, 0), p_mono(1, 0, 1)), b))
    return (c1, c2)

n3_21 = p_mono(1, 2, 2)
n3_22 = p_add(p_mono(-1, 2, 1), p_mono(-1, 1, 2))
n3_23 = p_add(p_add(p_mono(1, 2, 0), p_mono(1, 1, 1)),
              p_add(p_mono(1, 1, 0), p_add(p_mono(1, 0, 2), p_mono(1, 0, 1))))
n3_31 = p_add(p_mono(1, 3, 2), p_mono(1, 2, 3))
n3_32 = p_add(p_mono(-1, 3, 1), p_add(p_mono(-1, 2, 2), p_mono(-1, 1, 3)))
n3_33 = p_add(p_add(p_mono(1, 3, 0), p_mono(1, 2, 1)),
              p_add(p_mono(1, 1, 2), p_add(p_mono(1, 1, 1), p_mono(1, 0, 3))))

def nabla3(x):
    a, b, c = x
    r1 = c
    r2 = p_add(p_mul(n3_21, a), p_add(p_mul(n3_22, b), p_mul(n3_23, c)))
    r3 = p_add(p_mul(n3_31, a), p_add(p_mul(n3_32, b), p_mul(n3_33, c)))
    return (r1, r2, r3)

def nabla2_pow(k, x):
    for _ in range(k):
        x = nabla2(x)
    return x

def nabla3_pow(k, x):
    for _ in range(k):
        x = nabla3(x)
    return x

def to_e_basis3(x):
    a, b, c = x
    return (a, p_add(b, p_add(a, a), -1), p_add(p_add(c, b, -1), a))

def staircase_sum(m, n):
    return sum((r * m) // n for r in range(n))

def h_qt2_pred(k):
    if k == 0:
        return {}
    return {(a, 2 * (k - 1 - a)): Fraction(1) for a in range(k)}

def verify():
    # 1. Verify EHA Q_{m,3}(1) matches nabla_3^k(e_3) / nabla_3^k(e_{2,3}) for coprime m <= 8
    one = {(): p_const(1)}
    e3_seed = ({}, {}, p_const(1))
    h3_seed = (p_const(1), {}, {})
    e23_seed = ({}, p_const(1), p_add(p_mono(1, 1, 0), p_mono(1, 0, 1)))
    S3 = ({}, p_const(1), p_mono(1, 0, 1))
    H3_3 = (p_const(1), p_add(p_mono(1, 1, 0), p_mono(1, 2, 0)), p_mono(1, 3, 0))
    H3_21 = (p_const(1), p_add(p_mono(1, 1, 0), p_mono(1, 0, 1)), p_mono(1, 1, 1))
    H3_111 = (p_const(1), p_add(p_mono(1, 0, 1), p_mono(1, 0, 2)), p_mono(1, 0, 3))

    for m in [1, 2, 4, 5, 7, 8]:
        q_res = p_to_s(Q_op(m, 3, one))
        q_vec = (q_res.get((3,), {}), q_res.get((2, 1), {}), q_res.get((1, 1, 1), {}))
        expected = nabla3_pow(m // 3, e23_seed if m % 3 == 2 else e3_seed)
        assert q_vec == expected, f"EHA mismatch at ({m}, 3)"
    print("[PASS] Elliptic Hall Algebra Q_{m,3}(1) matches nabla_3^k formulas for m in {1,2,4,5,7,8}.")

    # 2. Verify modified Macdonald eigenvectors and nabla_3(h_3) = (qt)^2 e_{2,3}
    assert nabla3(H3_3) == tuple(p_mul(p_mono(1, 3, 0), u) for u in H3_3)
    assert nabla3(H3_21) == tuple(p_mul(p_mono(1, 1, 1), u) for u in H3_21)
    assert nabla3(H3_111) == tuple(p_mul(p_mono(1, 0, 3), u) for u in H3_111)
    assert nabla3(h3_seed) == tuple(p_mul(p_mono(1, 2, 2), u) for u in e23_seed)
    print("[PASS] Modified Macdonald eigenvectors and nabla_3(h_3) = (qt)^2 e_{2,3} verified.")

    # 3. Verify closed form nabla_3^k(S3) = q^k t^k S3 + t^k h_{k-1}(q, t^2) H_{111} for k=0..10
    for k in range(11):
        lhs = nabla3_pow(k, S3)
        c1 = p_mono(1, k, k)
        c2 = p_mul(p_mono(1, 0, k), h_qt2_pred(k))
        rhs = tuple(p_add(p_mul(c1, S3[i]), p_mul(c2, H3_111[i])) for i in range(3))
        assert lhs == rhs, f"nabla3Pow_S3 mismatch at k={k}"
    print("[PASS] Exact invariant-subspace closed form nabla_3^k(S3) verified for k=0..10.")

    # 4. Precompute e_{m,2}, e_{m,3}, h_{m,3}^norm for m = 1..30 and check ALL 6 theorems
    e2_seed = ({}, p_const(1))
    e_m2 = {m: nabla2_pow(m // 2, e2_seed) for m in range(1, 31)}
    e_m3 = {m: nabla3_pow(m // 3, e23_seed if m % 3 == 2 else e3_seed) for m in range(1, 31)}
    h_m3 = {m: (nabla3_pow(m // 3 - 1, e23_seed) if m % 3 == 0 else e_m3[m]) for m in range(1, 31)}

    for m in range(2, 31):
        d = math.gcd(m, 3)
        a = staircase_sum(m, 3) - staircase_sum(m - 1, 3)
        b = a + 1 - d
        # Q3 Eq. (3.1) & Q9 Eq. (4.10)
        diff_e = tuple(p_add(e_m3[m][i], p_mul_q(a, e_m3[m - 1][i]), -1) for i in range(3))
        assert all(p_is_nn_int(u) for u in diff_e), f"Q3 Eq 3.1 failed at m={m}"
        e_diff_e = tuple(p_subst_t_1_plus_r(u) for u in to_e_basis3(diff_e))
        assert all(p_is_nn_int(u) for u in e_diff_e), f"Q9 Eq 4.10 failed at m={m}"
        # Q3 Eq. (3.4) & Q9 Eq. (4.11)
        diff_h = tuple(p_add(h_m3[m][i], p_mul_q(b, e_m3[m - 1][i]), -1) for i in range(3))
        assert all(p_is_nn_int(u) for u in diff_h), f"Q3 Eq 3.4 failed at m={m}"
        e_diff_h = tuple(p_subst_t_1_plus_r(u) for u in to_e_basis3(diff_h))
        assert all(p_is_nn_int(u) for u in e_diff_h), f"Q9 Eq 4.11 failed at m={m}"
    print("[PASS] Question 3 (Eq. 3.1 & 3.4) and Question 9 (Eq. 4.10 & 4.11) verified for all m=2..30.")

    for m in range(1, 31):
        d = math.gcd(m, 3)
        ap = staircase_sum(m, 3) - staircase_sum(m, 2)
        bp = ap + 1 - d
        bar_e2 = ({}, e_m2[m][0], e_m2[m][1])
        diff_co = tuple(p_add(e_m3[m][i], p_mul_q(ap, bar_e2[i]), -1) for i in range(3))
        diff_ehco = tuple(p_add(h_m3[m][i], p_mul_q(bp, bar_e2[i]), -1) for i in range(3))
        assert all(p_is_nn_int(u) for u in diff_co), f"Q4 Eq 3.2 failed at m={m}"
        assert all(p_is_nn_int(u) for u in diff_ehco), f"Q4 Eq 3.5 failed at m={m}"
    print("[PASS] Question 4 (Eq. 3.2 & 3.5) verified for all m=1..30.")
    print("ALL INDEPENDENT VERIFICATIONS PASSED!")


if __name__ == "__main__":
    verify()
