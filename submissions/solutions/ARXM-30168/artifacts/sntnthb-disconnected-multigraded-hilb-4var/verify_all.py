#!/usr/bin/env python3
"""
Portable stdlib-only independent verification script for Problem XXXIV
(J. Jelisiejew, arXiv:2307.08777v2):
  A 4-variable N^2-graded polynomial ring S = R[x, y, z, w] with
  twisted-cubic grading deg(x)=(0,1), deg(y)=(1,1), deg(z)=(2,1), deg(w)=(3,1)
  and eventually constant Hilbert function h (h(a,b)=0 for b>=4, sum h = 12)
  whose multigraded Hilbert scheme Hilb_S^h is isomorphic to Spec(Z) |_| Spec(Z).
"""

from collections import defaultdict
from fractions import Fraction
import itertools

WEIGHTS = [(0, 1), (1, 1), (2, 1), (3, 1)]
VAR_NAMES = ["x", "y", "z", "w"]

# The 12 basis monomials outside I1 and I2
O1 = {
    (0, 0, 0, 0),
    (1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1),
    (2, 0, 0, 0), (0, 2, 0, 0), (0, 1, 1, 0), (0, 0, 2, 0),
    (0, 3, 0, 0), (0, 2, 1, 0), (0, 0, 3, 0),
}

O2 = {
    (0, 0, 0, 0),
    (1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1),
    (2, 0, 0, 0), (1, 0, 1, 0), (1, 0, 0, 1), (0, 0, 2, 0),
    (2, 0, 0, 1), (1, 0, 2, 0), (0, 0, 3, 0),
}

I1_GENS = [
    (0, 0, 0, 2), (0, 0, 1, 1), (0, 1, 0, 1), (1, 0, 0, 1),
    (1, 0, 1, 0), (1, 1, 0, 0), (0, 1, 2, 0), (3, 0, 0, 0),
    (0, 0, 4, 0), (0, 3, 1, 0), (0, 4, 0, 0),
]

I2_GENS = [
    (0, 0, 0, 2), (0, 0, 1, 1), (0, 1, 0, 1), (0, 1, 1, 0),
    (0, 2, 0, 0), (1, 1, 0, 0), (2, 0, 1, 0), (3, 0, 0, 0),
    (0, 0, 4, 0), (1, 0, 3, 0),
]


def mdeg(m):
    return (m[1] + 2 * m[2] + 3 * m[3], sum(m))


def divides(a, b):
    return all(x <= y for x, y in zip(a, b))


def lcm_mon(a, b):
    return tuple(max(x, y) for x, y in zip(a, b))


def div_mon(a, b):
    return tuple(x - y for x, y in zip(a, b))


def mult_mon(a, b):
    return tuple(x + y for x, y in zip(a, b))


def all_monomials(max_d):
    res = []
    for d in range(max_d + 1):
        for ex in range(d + 1):
            for ey in range(d + 1 - ex):
                for ez in range(d + 1 - ex - ey):
                    ew = d - ex - ey - ez
                    res.append((ex, ey, ez, ew))
    return res


def check_order_ideal(oi, name):
    for m in oi:
        for i in range(4):
            if m[i] > 0:
                pred = list(m)
                pred[i] -= 1
                assert tuple(pred) in oi, f"{name} not order ideal: {pred} missing for {m}"
    print(f"[PASS] {name} is a valid order ideal of size {len(oi)}")


def check_generators_match_order_ideal(gens, oi, name):
    mons = all_monomials(6)
    outside = {m for m in mons if not any(divides(g, m) for g in gens)}
    assert outside == oi, f"{name} outside mismatch"
    # Check m^4 subset ideal
    deg4 = [m for m in mons if sum(m) == 4]
    assert all(any(divides(g, m) for g in gens) for m in deg4), f"m^4 not in {name}"
    # Check gens are minimal (antichain)
    for i, g1 in enumerate(gens):
        for j, g2 in enumerate(gens):
            if i != j:
                assert not divides(g1, g2), f"{name} generators not minimal: {g1} | {g2}"
    print(f"[PASS] {name} minimal generators ({len(gens)}) match {name} complement and contain m^4")


def check_hilbert_functions():
    hf1 = defaultdict(int)
    for m in O1:
        hf1[mdeg(m)] += 1
    hf2 = defaultdict(int)
    for m in O2:
        hf2[mdeg(m)] += 1
    assert dict(hf1) == dict(hf2), "Hilbert functions differ!"
    assert all(v == 1 for v in hf1.values()), "Expected all nonzero h(a,b) = 1"
    assert len(hf1) == 12, "Expected total length 12"
    assert all(b <= 3 for (_, b) in hf1.keys()), "Expected h(a,b) = 0 for b >= 4"
    assert O1 != O2, "O1 and O2 must be distinct"
    print(f"[PASS] I1 and I2 are distinct with identical eventually-constant HF (12 nonzero entries, 0 for b>=4)")
    return dict(hf1)


def exact_tangent_dim_Q(gens, oi):
    """Exact rank over Q of the syzygy system for Hom_S(I, S/I)_(0,0)."""
    outside_by_deg = defaultdict(list)
    for m in oi:
        outside_by_deg[mdeg(m)].append(m)

    var_list = []
    var_idx = {}
    for i, g in enumerate(gens):
        for u in outside_by_deg.get(mdeg(g), []):
            var_idx[(i, u)] = len(var_list)
            var_list.append((i, u))

    if not var_list:
        return 0

    rows = []
    for i in range(len(gens)):
        for j in range(i + 1, len(gens)):
            L = lcm_mon(gens[i], gens[j])
            p = div_mon(L, gens[i])
            q = div_mon(L, gens[j])
            by_w = defaultdict(lambda: defaultdict(Fraction))
            for u in outside_by_deg.get(mdeg(gens[i]), []):
                pu = mult_mon(p, u)
                if pu in oi:
                    by_w[pu][var_idx[(i, u)]] += 1
            for u in outside_by_deg.get(mdeg(gens[j]), []):
                qu = mult_mon(q, u)
                if qu in oi:
                    by_w[qu][var_idx[(j, u)]] -= 1
            for row in by_w.values():
                if row:
                    rows.append(dict(row))

    # Exact Gaussian elimination over Q
    basis = {}
    for row in rows:
        r = {k: v for k, v in row.items() if v != 0}
        while r:
            piv = min(r.keys())
            if piv in basis:
                b = basis[piv]
                fac = r[piv]
                for k, v in b.items():
                    nv = r.get(k, Fraction(0)) - fac * v
                    if nv == 0:
                        r.pop(k, None)
                    else:
                        r[k] = nv
            else:
                inv = Fraction(1) / r[piv]
                basis[piv] = {k: v * inv for k, v in r.items()}
                break
    return len(var_list) - len(basis)


def exhaustive_fp_check(p):
    """
    Exhaustively enumerate ALL homogeneous ideals I subset F_p[x,y,z,w]
    with Hilbert function h, by iterating over all projective choices
    in degrees (2,2), (3,2), (4,2) (each a P^1(F_p) of size p+1) and
    checking the induced rank in degrees (3,3), (4,3), (6,3).
    """
    pts_p1 = [(1, b) for b in range(p)] + [(0, 1)]
    valid = []
    for (a, b) in pts_p1:       # I_{2,2} = <a*xz + b*y^2>
        for (c, d) in pts_p1:   # I_{3,2} = <c*xw + d*yz>
            for (e, f) in pts_p1:  # I_{4,2} = <e*yw + f*z^2>
                # Degree (6,3) mod (yzw, xw^2): z*(e*yw + f*z^2) = f*z^3 must be 0
                if f % p != 0:
                    continue
                # Degree (3,3) mod (xyz): x*(c*xw + d*yz) = c*x^2w, y*(a*xz + b*y^2) = b*y^3
                # Both lie in I_{3,3}/(xyz) of dim 1 => cannot both be nonzero!
                if (c % p != 0) and (b % p != 0):
                    continue
                # Degree (4,3) mod (xyw): z*(a*xz + b*y^2) = a*xz^2 + b*y^2z,
                # y*(c*xw + d*yz) = d*y^2z, x*(e*yw + f*z^2) = f*xz^2
                # Span of {(a,b), (0,d), (f,0)} must have dim <= 1!
                if (a * d) % p != 0 or (b * f) % p != 0 or (d * f) % p != 0:
                    continue
                valid.append(((a, b), (c, d), (e, f)))
    expected = [((1, 0), (1, 0), (1, 0)), ((0, 1), (0, 1), (1, 0))]
    assert sorted(valid) == sorted(expected), f"F_{p} mismatch: {valid}"
    print(f"[PASS] Exhaustive search over (P^1(F_{p}))^3 ({(p+1)**3} tuples): exactly 2 points (I1 and I2)")


def main():
    check_order_ideal(O1, "O1")
    check_order_ideal(O2, "O2")
    check_generators_match_order_ideal(I1_GENS, O1, "I1")
    check_generators_match_order_ideal(I2_GENS, O2, "I2")
    check_hilbert_functions()

    td1 = exact_tangent_dim_Q(I1_GENS, O1)
    td2 = exact_tangent_dim_Q(I2_GENS, O2)
    assert td1 == 0, f"Expected td(I1) = 0, got {td1}"
    assert td2 == 0, f"Expected td(I2) = 0, got {td2}"
    print(f"[PASS] Exact Zariski tangent spaces over Q: dim Hom_S(I1, S/I1)_(0,0) = {td1}, dim Hom_S(I2, S/I2)_(0,0) = {td2}")

    for p in [2, 3, 5, 7]:
        exhaustive_fp_check(p)

    print("\nALL CHECKS PASSED!")


if __name__ == "__main__":
    main()
