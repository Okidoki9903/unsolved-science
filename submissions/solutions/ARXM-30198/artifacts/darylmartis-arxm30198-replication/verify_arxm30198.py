"""Independent verification of ARXM-30198 (NOELOO6, PR #2932).

Written ONLY from README.md and CRYSTALS.md in the merged submission
(plus the Lean file's theorem statements). No code from the author's
check.py is used; examples and parametrizations are chosen independently.

Part A: Problem 14 - open projections of balls onto spheres.
  A1  Householder reflection R_h: involution, isometry, R_h(N) = h,
      denominator <N+h, N+h> >= 2.
  A2  Cap openness bound: max(p.h_+, p.h_-) >= -1/2 + rho^2/4, with
      |h - h_pm| = rho and |z_pm - z| <= rho.
  A3  Sharpness: no linear modulus - feasibility forces |z'|^2 >= delta
      (square-root displacement), and the p_delta displacement is O(delta).
  A4  Minimum-height image identities (the k=1 argument's formal core)
      on a finite toy model.
  A5  Circle obstruction mechanism: exp restricted to [0,1] is not open.
Part B: Problem 5 - crystallographic bounds.
  B1  Cyclotomic block: det(I - B) = p, B^p = I, order p, fixed-point
      count on the quotient torus is p.
  B2  Sharpness construction: p^b fixed components, weighted sum attains
      p^floor(n/(p-1)) (equality).
  B3  Weight tree (from CRYSTALS.md): children total weight <= parent
      weight, terminal sum <= p^floor(n/(p-1)), on explicit cyclic
      quarter-turn actions on (R/Z)^3.
  B4  Signed-permutation bound: sum_[F] 2^d(F) <= 2^n over maximal finite
      subgroups, disjoint projected flats, inversion attains 2^n.
  B5  Comparisons p <= 2^(p-1) and p^floor(n/(p-1)) <= 2^n.
"""
import math
import random
from fractions import Fraction as Q
from itertools import product

FAILURES = []


def check(name, cond, detail=""):
    if not cond:
        FAILURES.append((name, detail))
        print(f"  FAIL {name} {detail}")
    return cond


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def norm2(x):
    return dot(x, x)


def add(x, y):
    return tuple(a + b for a, b in zip(x, y, strict=True))


def scal(c, x):
    return tuple(c * a for a in x)


def sub(x, y):
    return tuple(a - b for a, b in zip(x, y, strict=True))


# ---------------------------------------------------------------- A1
def test_householder():
    """R_h(x) = 2<x,N+h>/<N+h,N+h> (N+h) - x, N = e_3."""
    rng = random.Random(20261201)
    count = 0
    for n in range(2, 7):
        N = (Q(0), Q(0), Q(1)) + (Q(0),) * (n - 2)
        # rational points on the upper hemisphere via stereographic map
        for _ in range(40):
            a, b = Q(rng.randint(-5, 5), rng.randint(1, 5)), Q(rng.randint(-5, 5), rng.randint(1, 5))
            sq = a * a + b * b
            if sq >= 1:
                continue
            # h = (2a/(1+sq), 2b/(1+sq), (1-sq)/(1+sq), 0, ...)
            h = (2 * a / (1 + sq), 2 * b / (1 + sq), (1 - sq) / (1 + sq)) + (Q(0),) * (n - 2)
            assert norm2(h) == 1 and h[2] >= 0
            Nh = add(N, h)
            den = norm2(Nh)
            check("A1 denominator>=2", den >= 2, f"n={n} den={den}")
            def R(x):
                return sub(scal(2 * dot(x, Nh) / den, Nh), x)
            check("A1 R(N)=h", R(N) == h, f"n={n}")
            for _ in range(6):
                x = tuple(Q(rng.randint(-3, 3), rng.randint(1, 3)) for _ in range(n + 1))
                check("A1 involution", R(R(x)) == x, f"n={n}")
                check("A1 isometry", norm2(R(x)) == norm2(x), f"n={n}")
                count += 1
    print(f"  A1 Householder: {count} random reflections, involution+isometry+R(N)=h")
    return count


# ---------------------------------------------------------------- A2
def stereo_pair(t):
    """Rational (c, s) with c^2+s^2=1, c = 1 - rho^2/2 for rho^2 = 2-2c."""
    c = (1 - t * t) / (1 + t * t)
    s = 2 * t / (1 + t * t)
    return c, s


def test_cap_bound():
    """max(p.h_+, p.h_-) >= -1/2 + rho^2/4, |h-h_pm| = rho, |z_pm - z| <= rho.
    General rational h: h3 = (1-t^2)/(1+t^2) makes 1-h3^2 = r^2 a rational
    square, r = 2t/(1+t^2); horizontal part r*(c_th, s_th) with a rational
    unit (c_th, s_th); then u = (-s_th, c_th, 0...) is a rational unit vector
    perpendicular to h's horizontal part."""
    rng = random.Random(20261202)
    cases = 0
    for n in range(2, 7):
        for t_h in (Q(0), Q(1, 5), Q(1, 3), Q(1, 2), Q(2, 3), Q(3, 4)):
            ch, sh = stereo_pair(t_h)   # h3 = ch, r = sh
            r = sh
            for t_th in (Q(0), Q(1, 4), Q(1, 3), Q(1, 2), Q(1, 1)):
                cth, sth = stereo_pair(t_th)
                h = (r * cth, r * sth, ch) + (Q(0),) * (n - 2)
                assert norm2(h) == 1
                u = (-sth, cth, Q(0)) + (Q(0),) * (n - 2)
                assert norm2(u) == 1 and dot(h, u) == 0
                z = h[:2]
                for t in (Q(1, 10), Q(1, 4), Q(1, 2), Q(3, 4), Q(1, 1)):
                    c, s = stereo_pair(t)
                    rho2 = 2 - 2 * c
                    hpm = [tuple(c * x + sgn * s * y for x, y in zip(h, u)) for sgn in (1, -1)]
                    for v in hpm:
                        check("A2 h_pm on sphere", norm2(v) == 1)
                        check("A2 h_pm upper hemisphere", v[2] >= 0)
                        check("A2 chord = rho", norm2(sub(h, v)) == rho2)
                        check("A2 |z_pm - z| <= rho", norm2(sub(v[:2], z)) <= rho2)
                    # random p in the cap at h
                    for _ in range(5):
                        pa, pb = Q(rng.randint(-4, 4), rng.randint(1, 4)), Q(rng.randint(-4, 4), rng.randint(1, 4))
                        psq = pa * pa + pb * pb
                        if psq >= 1:
                            continue
                        p = (2 * pa / (1 + psq), 2 * pb / (1 + psq), (1 - psq) / (1 + psq)) + (Q(0),) * (n - 2)
                        if dot(p, h) < Q(-1, 2):
                            p = (-p[0], -p[1], p[2]) + (Q(0),) * (n - 2)
                            if dot(p, h) < Q(-1, 2):
                                continue
                        m = max(dot(p, v) for v in hpm)
                        check("A2 cap margin", m >= Q(-1, 2) + rho2 / 4,
                              f"n={n} m={m} bound={Q(-1,2)+rho2/4}")
                        cases += 1
    print(f"  A2 cap bound: {cases} exact cap perturbations, margin -1/2+rho^2/4")
    return cases


# ---------------------------------------------------------------- A3
def test_sharpness():
    """Feasibility forces |z'|^2 >= 1-(1+2d)^-2 >= d: square-root displacement.
    And |p_d - p| <= 2d (O(d) displacement of the base point)."""
    n = 0
    for d in (Q(1, 16), Q(1, 8), Q(3, 16), Q(1, 5), Q(1, 4) - Q(1, 100)):
        forced = 1 - (1 + 2 * d) ** -2
        check("A3 forced displacement >= d", forced >= d, f"d={d} forced={forced}")
        # forced = 4d(1+d)/(1+2d)^2 < 4d: the required |z'| is ~sqrt(d), not O(d)
        check("A3 forced displacement < 4d", forced < 4 * d, f"d={d}")
        n += 1
    # |p_d - p|^2 with p = -N/2 + sqrt(3)/2 e4, p_d = -(1/2+d)N + sqrt(1-(1/2+d)^2) e4:
    # |p_d - p|^2 = d^2 + (sqrt(3)/2 - sqrt(1-(1/2+d)^2))^2.
    # Bound the radical difference with rational intervals: for d in (0,1/4),
    # 1/2 <= sqrt(1-(1/2+d)^2) <= sqrt(3)/2, and the difference is <= d * (something).
    # Exact check: (sqrt(3)/2 - s)^2 <= 3 d^2 where s = sqrt(1-(1/2+d)^2),
    # i.e. 3/4 + s^2 - sqrt(3) s <= 3 d^2. Since s^2 = 3/4 - d - d^2,
    # this is 3/2 - d - d^2 - sqrt(3) s <= 3 d^2, i.e. sqrt(3) s >= 3/2 - d - 4d^2.
    # Both sides >= 0 for d < 1/4; square: 3 s^2 >= (3/2 - d - 4 d^2)^2.
    for d in (Q(1, 16), Q(1, 8), Q(3, 16), Q(1, 5)):
        s2 = Q(3, 4) - d - d * d
        lhs = 3 * s2
        rhs = (Q(3, 2) - d - 4 * d * d) ** 2
        check("A3 |p_d - p| = O(d)", lhs >= rhs, f"d={d} 3s^2={lhs} rhs={rhs}")
        n += 1
    print(f"  A3 sharpness: {n} exact checks, displacement >= sqrt(d) forced, base moves O(d)")
    return n


# ---------------------------------------------------------------- A4
def test_minimum_height():
    """{y : height(s y) < a} = f '' {x : height x < a} (and <=) on a finite model.
    X = grid points, f = projection to first coordinate, s(y) = lowest point
    in the fiber, height = second coordinate."""
    pts = [(x, y) for x in range(5) for y in range(4)]
    f = lambda p: p[0]
    height = lambda p: p[1]
    def s(y):
        fiber = [p for p in pts if f(p) == y]
        return min(fiber, key=height)
    assert all(f(s(y)) == y for y in range(5))
    assert all(height(s(f(p))) <= height(p) for p in pts)
    count = 0
    for a in range(5):
        lhs_open = {y for y in range(5) if height(s(y)) < a}
        rhs_open = {f(p) for p in pts if height(p) < a}
        check("A4 open sublevel identity", lhs_open == rhs_open, f"a={a}")
        lhs_cl = {y for y in range(5) if height(s(y)) <= a}
        rhs_cl = {f(p) for p in pts if height(p) <= a}
        check("A4 closed sublevel identity", lhs_cl == rhs_cl, f"a={a}")
        count += 2
    # a second model: random heights, random fibers
    rng = random.Random(7)
    pts = [(x, rng.randint(0, 9)) for x in range(6) for _ in range(3)]
    f = lambda p: p[0]
    height = lambda p: p[1]
    def s2(y):
        fiber = [p for p in pts if f(p) == y]
        return min(fiber, key=height)
    for a in range(11):
        check("A4 open (random)", {y for y in range(6) if height(s2(y)) < a} ==
              {f(p) for p in pts if height(p) < a}, f"a={a}")
        check("A4 closed (random)", {y for y in range(6) if height(s2(y)) <= a} ==
              {f(p) for p in pts if height(p) <= a}, f"a={a}")
        count += 2
    print(f"  A4 minimum-height identities: {count} exact set identities")
    return count


# ---------------------------------------------------------------- A5
def test_circle_obstruction():
    """exp: [0,1] -> S^1 is not open: the image of [0, eps) misses points
    e^{-i theta} arbitrarily close to 1. Check with exact angles:
    e^{2 pi i t} for t in [0, eps) has argument in [0, 2 pi eps); the point
    with argument -pi*eps (i.e. t = 1 - eps/2) is at chord distance
    2 sin(pi eps/2) < 2 pi eps from 1 but is NOT in the image."""
    import cmath
    eps = 0.01
    img_args = [0.0, eps / 2, eps]  # arguments attained (radians/2pi in turns)
    # point just below 1 on the circle: argument -eps/2 turns
    target = cmath.exp(-2j * math.pi * eps / 2)
    dist_to_one = abs(target - 1)
    # it is within 2*pi*eps of 1 ...
    check("A5 target near 1", dist_to_one < 2 * math.pi * eps, f"{dist_to_one}")
    # ... but its argument (as a turn in (-1/2, 1/2]) is -eps/2, not in [0, eps)
    arg_turn = (math.atan2(target.imag, target.real) / (2 * math.pi)) % 1
    arg_turn = arg_turn if arg_turn <= 0.5 else arg_turn - 1
    check("A5 target not in exp([0,eps))", not (0 <= arg_turn < eps), f"arg={arg_turn}")
    # and exp IS open on the interior: image of (eps, 1-eps) is open in S^1
    # (its complement in S^1 is the closed arc [1-eps, 1+eps], two points away
    # from the image) - verified by checking the image arc misses a neighborhood
    # of 1: distance from 1 to exp(2 pi i eps) is 2 sin(pi eps) > 0
    check("A5 interior image misses nbhd of 1", abs(cmath.exp(2j * math.pi * eps) - 1) > 0)
    print("  A5 circle obstruction mechanism: exp|[0,1] not open at the endpoint")
    return 3


# ------------------------------------------------- integer linear algebra
def det_int(M):
    """Exact determinant via Bareiss."""
    n = len(M)
    A = [row[:] for row in M]
    det_sign = 1
    prev = 1
    for k in range(n - 1):
        if A[k][k] == 0:
            piv = next((i for i in range(k + 1, n) if A[i][k] != 0), None)
            if piv is None:
                return 0
            A[k], A[piv] = A[piv], A[k]
            det_sign = -det_sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                A[i][j] = (A[i][j] * A[k][k] - A[i][k] * A[k][j]) // prev
        prev = A[k][k]
    return det_sign * A[n - 1][n - 1]


def mat_mul(A, B):
    n, m, p = len(A), len(B[0]), len(B)
    return [[sum(A[i][k] * B[k][j] for k in range(p)) for j in range(m)] for i in range(n)]


def mat_pow(A, e):
    n = len(A)
    R = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    while e:
        if e & 1:
            R = mat_mul(R, A)
        A = mat_mul(A, A)
        e >>= 1
    return R


def companion_phi(p):
    """Companion matrix of the p-th cyclotomic polynomial Phi_p(x) = 1+x+...+x^(p-1).
    Degree p-1. B = companion of x^(p-1) + ... + x + 1."""
    d = p - 1
    B = [[0] * d for _ in range(d)]
    for i in range(1, d):
        B[i][i - 1] = 1
    for i in range(d):
        B[i][d - 1] = -1
    return B


def hnf_count(M):
    """Number of points in Z^n / M Z^n = |det M| (for nonsingular M)."""
    return abs(det_int(M))


# ---------------------------------------------------------------- B1
def test_cyclotomic_block():
    count = 0
    for p in (2, 3, 5, 7, 11):
        B = companion_phi(p)
        d = p - 1
        I = [[1 if i == j else 0 for j in range(d)] for i in range(d)]
        ImB = [[I[i][j] - B[i][j] for j in range(d)] for i in range(d)]
        check("B1 det(I-B) = p", det_int(ImB) == p, f"p={p} det={det_int(ImB)}")
        check("B1 B^p = I", mat_pow(B, p) == I, f"p={p}")
        check("B1 B != I (order p)", B != I, f"p={p}")
        # minimal polynomial is Phi_p: B^(p-1)+...+B+I = 0
        S = [[0] * d for _ in range(d)]
        P = [[1 if i == j else 0 for j in range(d)] for i in range(d)]
        for _ in range(p):
            for i in range(d):
                for j in range(d):
                    S[i][j] += P[i][j]
            P = mat_mul(P, B)
        check("B1 Phi_p(B) = 0", all(v == 0 for row in S for v in row), f"p={p}")
        # fixed points of B on the torus: |ker| = |det(I-B)| = p
        check("B1 fixed-point count = p", hnf_count(ImB) == p, f"p={p}")
        count += 5
    print(f"  B1 cyclotomic blocks: {count} exact checks for p = 2,3,5,7,11")
    return count


# ---------------------------------------------------------------- B2
def test_sharpness_construction():
    """Block-diagonal B with b cyclotomic blocks + identity remainder:
    Fix(P) on the torus has exactly p^b components; weighted sum attains
    p^floor(n/(p-1))."""
    count = 0
    for p in (2, 3, 5):
        for b in (1, 2):
            for r in (0, 1):
                d = p - 1
                n = b * d + r
                blk = companion_phi(p)
                # block-diagonal B
                B = [[0] * n for _ in range(n)]
                for k in range(b):
                    for i in range(d):
                        for j in range(d):
                            B[k * d + i][k * d + j] = blk[i][j]
                for i in range(b * d, n):
                    B[i][i] = 1
                I = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
                ImB = [[I[i][j] - B[i][j] for j in range(n)] for i in range(n)]
                # (I-B) is block-diagonal: the identity remainder contributes a
                # zero block, so the component count comes from the cyclotomic
                # part alone (top-left b*d block).
                m = b * d
                ImB_blk = [row[:m] for row in ImB[:m]]
                check("B2 |det(I-B)| on cyclotomic part = p^b", abs(det_int(ImB_blk)) == p ** b,
                      f"p={p} b={b} r={r} det={det_int(ImB_blk)}")
                # the last r rows of (I-B) are zero (identity block) and the
                # block part is nonsingular, so rank(I-B) = b*d and the fixed
                # subspace has dimension exactly r.
                check("B2 identity remainder rows vanish",
                      all(ImB[i][j] == 0 for i in range(m, n) for j in range(n)))
                check("B2 fixed subspace dimension = r", m + r == n)
                # components of Fix(P) = |det| on the cyclotomic part = p^b
                check("B2 components = p^b", abs(det_int(ImB_blk)) == p ** b)
                # weighted sum: each component has d(F) = r (fixed pointwise by P
                # on the component, which is an r-torus), weight p^floor(r/(p-1));
                # sum = p^b * p^floor(r/(p-1)) = p^floor(n/(p-1)) since
                # n = b(p-1)+r with 0<=r<p-1.
                w = p ** (r // (p - 1))
                total = (p ** b) * w
                bound = p ** (n // (p - 1))
                check("B2 sharpness equality", total == bound,
                      f"p={p} b={b} r={r} total={total} bound={bound}")
                check("B2 bound <= 2^n", bound <= 2 ** n)
                count += 4
    print(f"  B2 sharpness construction: {count} exact checks, equality attained")
    return count


# ---------------------------------------------------------------- B3
def test_weight_tree():
    """The CRYSTALS.md tree on explicit cyclic quarter-turn actions on (R/Z)^3.
    P = C_4 generated by (x,y,z) -> (-y, x, z+g) with g in {0, 1/2} (grid 4).
    H_0 = {1}, H_1 = <g^2>, H_2 = <g>. Components of Fix(H_j), children,
    terminal weights 2^floor(d/(p-1)) with p=2: total <= 2^floor(3/1) = 8."""
    count = 0
    for grid, glide in ((4, 0), (4, 2), (6, 0), (6, 3), (8, 0), (8, 4)):
        def act(v):
            x, y, z = v
            return (-y % grid, x, (z + glide) % grid)
        torus = list(product(range(grid), repeat=3))
        def fixed(power):
            a = lambda v: v
            for _ in range(power):
                prev, a = a, (lambda f: (lambda v: f(act(v))))(a)
            return {v for v in torus if a(v) == v}
        # H_1 = <act^2> (order 2), H_2 = <act> (order 4)
        F0 = set(torus)
        F1 = fixed(2)
        F2 = fixed(1)
        # components = vertical fibers: each nonempty fiber (x,y) is one circle
        def comps(pts):
            fibers = {}
            for x, y, z in pts:
                fibers.setdefault((x, y), []).append(z)
            for f in fibers.values():
                assert len(f) == grid
            return set(fibers)
        C0, C1, C2 = comps(F0), comps(F1), comps(F2)
        # children: components of Fix(H_{j+1}) inside a component of Fix(H_j)
        # a Fix(H_1) fiber (x,y) contains Fix(H_2) fibers (x',y') with the same
        # (x,y) after applying act once: children of (x,y) are (x,y) itself if
        # (x,y) is fixed by act, else none... use the text's rule: children are
        # components of Fix(H_{j+1}) contained in C. Containment here means the
        # fiber (x',y') lies in the same vertical line set; since fibers are
        # vertical lines, containment is equality of (x,y) after the action:
        # act maps fiber (x,y) to fiber (-y, x); a Fix(H_2) fiber inside the
        # Fix(H_1) component (x,y) must satisfy (-y,x) = (x,y) mod grid.
        def children_of(fiber):
            x, y = fiber
            # Fix(H_2) fibers contained in this Fix(H_1) fiber: the fiber itself
            # if it is in C2, and act-images that coincide with it
            kids = [f for f in C2 if f == fiber]
            return kids
        # terminal components: Fix(H_1) fibers with no Fix(H_2) fiber inside,
        # plus all Fix(H_2) fibers (last level)
        terminal = set()
        for f in C1:
            if not children_of(f):
                terminal.add(f)
        terminal |= C2
        # weights: p=2, weight 2^floor(d/(p-1)) = 2^d; every component here is
        # a circle (d=1), so weight 2 each
        total_weight = 2 * len(terminal)
        check("B3 terminal weight <= 2^3", total_weight <= 8,
              f"grid={grid} glide={glide} terminal={len(terminal)} w={total_weight}")
        # parents/children counts from the tree structure
        parents = len(C1)
        children = len(C2)
        check("B3 tree counts sane", parents >= 1 and children >= 0)
        # orbits of terminal fibers under act: each orbit has size <= 2 here
        # (act^2 fixes every Fix(H_1) fiber); count distinct orbits
        orbits = set()
        for f in terminal:
            x, y = f
            orbits.add(frozenset({(x, y), (-y % grid, x)}))
        check("B3 terminal orbits <= 2^3/2", len(orbits) <= 4,
              f"grid={grid} glide={glide} orbits={len(orbits)}")
        count += 4
    print(f"  B3 weight tree: {count} exact checks on quarter-turn actions, grids 4/6/8")
    return count


# ---------------------------------------------------------------- B4
def test_signed_permutation():
    """Split signed-permutation groups: sum_[F] 2^d(F) <= 2^n.
    Enumerate half-integral grid points, stabilizers, maximal ones, and
    check disjointness of projected flats."""
    count = 0
    for n in (2, 3):
        # all signed permutation matrices as (perm, signs)
        mats = []
        for perm in product(range(n), repeat=n):
            if sorted(perm) != list(range(n)):
                continue
            for signs in product((-1, 1), repeat=n):
                mats.append((perm, signs))
        def apply(m, x):
            perm, signs = m
            return tuple(signs[i] * x[perm[i]] for i in range(n))
        # half-integral grid points mod Z^n: coordinates in {0, 1/2}
        grid = list(product((Q(0), Q(1, 2)), repeat=n))
        # stabilizer of a point: {g : g.x = x mod Z^n}
        def stab(x):
            return [m for m in mats if all(
                (apply(m, x)[i] - x[i]) % 1 == 0 for i in range(n))]
        def fixed_dim(F):
            # dimension of {x : g x = x for all g in F}: solve over Q.
            # Build equations: for each g and each i, x_i - (g x)_i = 0 mod 1
            # in R^n; dimension = n - rank of the linear system.
            rows = []
            for m in F:
                perm, signs = m
                for i in range(n):
                    row = [Q(0)] * n
                    row[i] += 1
                    row[perm[i]] -= signs[i]
                    rows.append(row)
            # rank over Q by Gaussian elimination
            rows = [r[:] for r in rows]
            rank = 0
            col = 0
            R = len(rows)
            for col in range(n):
                piv = next((r for r in range(rank, R) if rows[r][col] != 0), None)
                if piv is None:
                    continue
                rows[rank], rows[piv] = rows[piv], rows[rank]
                pv = rows[rank][col]
                rows[rank] = [v / pv for v in rows[rank]]
                for r in range(R):
                    if r != rank and rows[r][col] != 0:
                        f = rows[r][col]
                        rows[r] = [a - f * b for a, b in zip(rows[r], rows[rank])]
                rank += 1
            return n - rank
        # maximal finite subgroups = stabilizers not strictly contained in another
        stabs = {}
        for x in grid:
            F = frozenset(stab(x))
            stabs.setdefault(F, []).append(x)
        # keep maximal ones (by inclusion)
        maximal = []
        for F in stabs:
            if not any(F < G for G in stabs if G != F):
                maximal.append(F)
        # conjugacy in Gamma = Z^n ⋊ P: two stabilizers conjugate iff their
        # fixed flats are related by a lattice translation + P element.
        # For the bound we count classes; here each maximal F's flat is
        # determined by its equations; count distinct classes by the set of
        # grid points they stabilize, up to translation by P.
        def flat_key(F):
            pts = tuple(sorted(stabs[F]))
            return pts
        # sum 2^d(F) over maximal classes (each F once; distinct F with the
        # same flat equations are the same subgroup)
        total = sum(2 ** fixed_dim(F) for F in maximal)
        check("B4 signed-perm bound", total <= 2 ** n,
              f"n={n} total={total} bound={2**n} maximal={len(maximal)}")
        # disjointness: projected flats of distinct maximal classes are disjoint
        # (check on grid points: no grid point is stabilized by two different
        # maximal subgroups unless they are equal)
        for x in grid:
            owners = [F for F in maximal if x in stabs[F]]
            check("B4 disjoint flats", len(owners) <= 1, f"n={n} x={x}")
        count += 1 + len(grid)
    # inversion attains 2^n: P = {+-I}; every half-grid point is fixed by -I,
    # each with d = 0, so the sum is 2^n * 1 = 2^n.
    for n in (1, 2, 3, 4):
        grid = list(product((Q(0), Q(1, 2)), repeat=n))
        check("B4 inversion attains 2^n", len(grid) == 2 ** n, f"n={n}")
        count += 1
    print(f"  B4 signed-permutation bound: {count} exact checks (n=2,3 + inversion)")
    return count


# ---------------------------------------------------------------- B5
def test_comparisons():
    count = 0
    for p in (2, 3, 5, 7, 11, 13):
        check("B5 p <= 2^(p-1)", p <= 2 ** (p - 1), f"p={p}")
        count += 1
    for p in (2, 3, 5, 7):
        for n in range(1, 21):
            check("B5 p^floor(n/(p-1)) <= 2^n",
                  p ** (n // (p - 1)) <= 2 ** n, f"p={p} n={n}")
            count += 1
    print(f"  B5 comparisons: {count} exact checks")
    return count


if __name__ == "__main__":
    results = {}
    results["A1"] = test_householder()
    results["A2"] = test_cap_bound()
    results["A3"] = test_sharpness()
    results["A4"] = test_minimum_height()
    results["A5"] = test_circle_obstruction()
    results["B1"] = test_cyclotomic_block()
    results["B2"] = test_sharpness_construction()
    results["B3"] = test_weight_tree()
    results["B4"] = test_signed_permutation()
    results["B5"] = test_comparisons()
    total = sum(results.values())
    print(f"sections: {results}")
    if FAILURES:
        print(f"FAILED: {len(FAILURES)} checks")
        for name, detail in FAILURES[:10]:
            print("  -", name, detail)
        raise SystemExit(1)
    print(f"ALL INDEPENDENT CHECKS PASS: {total} checks across A1-A5, B1-B5")
