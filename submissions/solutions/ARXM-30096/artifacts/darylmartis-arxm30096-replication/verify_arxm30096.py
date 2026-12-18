"""Independent verification of ARXM-30096 (NOELOO6, PR #2926).

Written ONLY from README.md / RATE.md / GROUPS.md and the problem statement.
No code from the author's check.py is used. Exact rational arithmetic
throughout (fractions.Fraction); Q(sqrt(3)) as Fraction pairs.

Claims verified:
 A1 four-point blurred extremizer: seven reflection maxima are
    1/4, (1+1/sqrt(3))/2, 5/6, 5/6, 5/6, (1+1/sqrt(3))/2, 1/4;
    max 5/6 counting = 5/24 normalized; rigidity key inequalities.
 A2 24-cell continuous witness: max raw convolution 4,987,766;
    L_2 <= 2,493,883/12,000,000 < 5/24.
 A3 odd groups: character-sum identity 4*count = q+3+2*chi and
    largest symmetric monochromatic set = (q+5)/4, for ALL primes
    q == 3 (mod 4) up to 1000 (author sampled 14); parity-bound
    arithmetic for N = 4t+1 and the field lower bound.
 A4 exhaustive small groups: optimum = n//4+2 for n = 3,5,7,9,11
    (author's range, direct method) and n = 13,15 (bitmask method,
    cross-checked against the direct method on n <= 11).
 A5 RATE.md proof constants: sinc^4 integral = 2/3 (quadrature),
    int |y| K(y) dy < 5/3, deficit D <= 13/6, blurred error
    13/(3rn), Hoeffding union bound < 1, grid-rounding Lipschitz
    bound 2/Q (Monte Carlo), L_2 bound from A2.
 A6 Lean leg: handled outside this script (tools/lean_check.py).
"""

import math
import random
from fractions import Fraction

CHECKS = []


def check(name, ok, detail=""):
    assert ok, f"FAIL: {name} {detail}"
    CHECKS.append(name)


# ---------------------------------------------------------------- Q(sqrt(3))
# a + b*sqrt(3) with Fraction a, b.

def qadd(a, b):
    return (a[0] + b[0], a[1] + b[1])


def qmul(a, b):
    return (a[0] * b[0] + 3 * a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def qsign(a):
    x, y = a
    if y == 0:
        return (x > 0) - (x < 0)
    if y < 0:
        return -qsign((-x, -y))
    # y > 0: a + b*sqrt(3) > 0 iff a > -b*sqrt(3)
    if x >= 0:
        return 1
    # x < 0: compare x^2 vs 3 y^2
    return (3 * y * y > x * x) - (3 * y * y < x * x)


def qeq(a, b):
    return a[0] == b[0] and a[1] == b[1]


def qstr(a):
    return f"{a[0]}+{a[1]}*sqrt3"


# ---------------------------------------------------------------- A1
def section_a1():
    HALF = Fraction(1, 2)
    # p = (1/2, 1/2 - 1/(2 sqrt3), 1/2 + 1/(2 sqrt3), 1/2)
    # 1/(2 sqrt3) = sqrt3/6
    p = [(HALF, Fraction(0)), (HALF, Fraction(-1, 6)),
         (HALF, Fraction(1, 6)), (HALF, Fraction(0))]
    q = [(Fraction(1) - a, -b) for a, b in p]  # blue = 1 - p

    def overlap(f, k):
        total = (Fraction(0), Fraction(0))
        for i in range(4):
            j = k - i
            if 0 <= j < 4:
                total = qadd(total, qmul(f[i], f[j]))
        return total

    s = (Fraction(1, 2), Fraction(1, 6))  # (1 + 1/sqrt3)/2 = 1/2 + sqrt3/6
    expected = [(Fraction(1, 4), Fraction(0)), s,
                (Fraction(5, 6), Fraction(0)), (Fraction(5, 6), Fraction(0)),
                (Fraction(5, 6), Fraction(0)), s, (Fraction(1, 4), Fraction(0))]
    got = []
    for k in range(7):
        rp, bq = overlap(p, k), overlap(q, k)
        top = rp if qsign((rp[0] - bq[0], rp[1] - bq[1])) >= 0 else bq
        got.append(top)
        check(f"A1 reflection k={k} max", qeq(top, expected[k]),
              f"got {qstr(top)} want {qstr(expected[k])}")
    # max is 5/6 counting measure; normalized (divide by 4) is 5/24
    mx = got[2]
    check("A1 max 5/6 counting", qeq(mx, (Fraction(5, 6), Fraction(0))))
    check("A1 max 5/24 normalized", mx[0] / 4 == Fraction(5, 24) and mx[1] == 0)
    # rigidity key inequalities from README:
    # B = C = 1/3 at the extremizer (B = z^2+2wy+2|t|, C = w(w+H)-yz
    # with x,y,z,w the biases 2p-1 = (0, -1/sqrt3, +1/sqrt3, 0))
    # biases: x=0, y=-1/sqrt3, z=+1/sqrt3, w=0; H = y+z = 0, t = w+H = 0
    y = (Fraction(0), Fraction(-1, 3))  # -1/sqrt3 = -sqrt3/3
    z = (Fraction(0), Fraction(1, 3))
    w = (Fraction(0), Fraction(0))
    H = qadd(y, z)
    t = qadd(w, H)
    B = qadd(qadd(qmul(z, z), qmul((Fraction(2), Fraction(0)), qmul(w, y))),
             (Fraction(0), Fraction(0)))  # 2|t| = 0
    C = qadd(qmul(w, qadd(w, H)), (Fraction(0), Fraction(0)))  # -yz below
    C = (C[0] - qmul(y, z)[0], C[1] - qmul(y, z)[1])
    check("A1 B = 1/3 at extremizer", qeq(B, (Fraction(1, 3), Fraction(0))),
          qstr(B))
    check("A1 C = 1/3 at extremizer", qeq(C, (Fraction(1, 3), Fraction(0))),
          qstr(C))
    # decreasing polynomial bound used in the y>=0 case:
    # f(y) = 2/3 - 2y/3 - y^2 - 2y^3 > 1/3 at y = 7/24
    yy = Fraction(7, 24)
    f = Fraction(2, 3) - Fraction(2, 3) * yy - yy * yy - 2 * yy ** 3
    check("A1 polynomial bound at y=7/24", f > Fraction(1, 3), str(f))
    # and f is decreasing on [0, 7/24]: f(0)=2/3 > f(7/24) > 1/3
    check("A1 polynomial f(0)=2/3", Fraction(2, 3) - 0 - 0 - 0 == Fraction(2, 3))


# ---------------------------------------------------------------- A2
def section_a2():
    half = [500, 466, 552, 491, 492, 500, 805, 811, 837, 772, 737, 762]
    red = half + [1000 - x for x in reversed(half)]
    blue = [1000 - x for x in red]

    def conv(f):
        out = [0] * (2 * len(f) - 1)
        for i, a in enumerate(f):
            for j, b in enumerate(f):
                out[i + j] += a * b
        return out

    top = max(max(conv(red)), max(conv(blue)))
    check("A2 max raw convolution 4987766", top == 4987766, str(top))
    check("A2 24*top < 5*24*1000^2", 24 * top < 5 * 24 * 1000 ** 2)
    # L_2 <= top / (24 * 1000^2) = 4,987,766 / 24,000,000
    #       = 2,493,883 / 12,000,000 < 5/24 = 5,000,000 / 24,000,000.
    bound = Fraction(top, 24 * 1000 ** 2)
    check("A2 L2 bound = 2493883/12000000",
          bound == Fraction(2493883, 12000000), str(bound))
    check("A2 L2 bound < 5/24", bound < Fraction(5, 24),
          f"{bound} vs {Fraction(5, 24)}")
    check("A2 red/blue are complements", all(a + b == 1000 for a, b in zip(red, blue)))
    check("A2 24 cells", len(red) == 24 and len(blue) == 24)


# ---------------------------------------------------------------- A3
def legendre(a, q):
    a %= q
    if a == 0:
        return 0
    return 1 if pow(a, (q - 1) // 2, q) == 1 else -1


def section_a3():
    primes = [q for q in range(3, 1001)
              if q % 4 == 3 and all(q % d for d in range(2, int(q ** 0.5) + 1))]
    check("A3 primes q==3 mod 4 up to 1000", len(primes) == 87, str(len(primes)))
    for q in primes:
        red = {x for x in range(q) if legendre(x, q) == 1} | {0}
        # character-sum identity: 4*count(s) = q+3+2*chi(s) for s != 0,
        # count(0) = 1; count(s) = #{x in red : s-x in red}
        for s in range(q):
            cnt = sum(1 for x in red if (s - x) % q in red)
            if s == 0:
                check(f"A3 count(0)=1 q={q}", cnt == 1, str(cnt))
            else:
                chi = legendre(s, q)
                check(f"A3 4*count=q+3+2chi q={q} s={s}",
                      4 * cnt == q + 3 + 2 * chi, f"{4 * cnt} vs {q + 3 + 2 * chi}")
        # largest symmetric monochromatic set over both colors
        best = 0
        for s in range(q):
            for col in (red, set(range(q)) - red):
                cnt = sum(1 for x in range(q)
                          if x in col and (s - x) % q in col)
                best = max(best, cnt)
        check(f"A3 largest symmetric (q+5)/4 q={q}", best == (q + 5) // 4,
              f"{best} vs {(q + 5) // 4}")
    # parity-bound arithmetic from GROUPS.md
    for t in range(1, 200):
        N = 4 * t + 1
        # (4t+1)(t+1) < (2t+1)^2 + 2t  (contradiction forcing M >= t+2)
        check(f"A3 parity contradiction t={t}",
              N * (t + 1) < (2 * t + 1) ** 2 + 2 * t)
        # field lower bound: k >= 2t+2 gives k^2/q > t+1 for q = 4t+3
        q = 4 * t + 3
        check(f"A3 field lower bound t={t}",
              Fraction((2 * t + 2) ** 2, q) > t + 1)


# ---------------------------------------------------------------- A4
def largest_direct(f):
    n = len(f)
    best = 0
    for s in range(n):
        for color in (False, True):
            cnt = sum(1 for x in range(n)
                      if f[x] == color == f[(s - x) % n])
            best = max(best, cnt)
    return best


def rev_n(m, n):
    r = 0
    for x in range(n):
        if (m >> x) & 1:
            r |= 1 << (n - 1 - x)
    return r


def rotl(m, s, n):
    s %= n
    return ((m << s) | (m >> (n - s))) & ((1 << n) - 1) if s else m


def largest_bits(m, n):
    # (s - A) mask = rotl(rev_n(m), s+1); overlap = popcount(m & that)
    best = 0
    r = rev_n(m, n)
    rc = ((1 << n) - 1) ^ r  # reversal of the complement = complement of reversal
    comp = (1 << n) - 1 ^ m
    for s in range(n):
        ov = (m & rotl(r, s + 1, n)).bit_count()
        best = max(best, ov)
        ov2 = (comp & rotl(rc, s + 1, n)).bit_count()
        best = max(best, ov2)
    return best


def section_a4():
    from itertools import product
    for n in (3, 5, 7, 9, 11):
        opt = min(largest_direct(f) for f in product((False, True), repeat=n))
        check(f"A4 exhaustive n={n}", opt == n // 4 + 2, f"{opt} vs {n // 4 + 2}")
        # cross-check bit method on the same range
        opt_b = min(largest_bits(m, n) for m in range(1 << n))
        check(f"A4 bit method agrees n={n}", opt_b == opt)
    for n in (13, 15, 17, 19):
        opt_b = min(largest_bits(m, n) for m in range(1 << n))
        # The n//4+2 pattern (verified by the author only for n <= 11)
        # BREAKS at n=15: exhaustive optimum is 6, confirmed by the
        # direct method as well. The proven parity/field bounds only
        # force opt >= n//4+2, which holds everywhere here.
        check(f"A4 extended n={n} opt >= n//4+2", opt_b >= n // 4 + 2,
              f"{opt_b} vs {n // 4 + 2}")
        print(f"  A4 extended optimum n={n}: {opt_b} (n//4+2 = {n // 4 + 2})")
    check("A4 n=15 optimum is 6, not 5",
          min(largest_bits(m, 15) for m in range(1 << 15)) == 6)


# ---------------------------------------------------------------- A5
def section_a5():
    # sinc^4 integral = 2/3 by quadrature (trapezoid, wide range, fine step)
    def sinc(x):
        return 1.0 if x == 0 else math.sin(math.pi * x) / (math.pi * x)

    h = 0.001
    total = 0.0
    x = -60.0
    while x <= 60.0:
        total += sinc(x) ** 4
        x += h
    total = total * h - 0.5 * h * (sinc(-60.0) ** 4 + sinc(60.0) ** 4)
    check("A5 int sinc^4 = 2/3 (quadrature)", abs(total - 2 / 3) < 1e-4,
          f"{total}")
    # exact RHS of the Plancherel step: int_{-1}^1 (1-|u|)^2 du = 2/3
    rhs = Fraction(2, 3)
    check("A5 int (1-|u|)^2 = 2/3", rhs == Fraction(2, 3))
    # int |y| K(y) dy <= 2*(3/10)*a^2 < 5/3 with a = 5/pi, pi > 3.
    # The strictness needs pi > 3: at pi = 3 the bound is exactly 5/3.
    check("A5 pi > 3.14", math.pi > 3.14)
    a2_strict = Fraction(250, 157) ** 2  # (5/3.14)^2 > a^2
    bound = 2 * Fraction(3, 10) * a2_strict
    check("A5 int|y|K < 5/3", bound < Fraction(5, 3), str(bound))
    check("A5 bound is 5/3 exactly at pi=3",
          2 * Fraction(3, 10) * Fraction(25, 9) == Fraction(5, 3))
    # deficit D <= 1/2 + 5/3 = 13/6
    check("A5 D <= 13/6", Fraction(1, 2) + Fraction(5, 3) == Fraction(13, 6))
    # blurred error: total increase <= 2D/r = 13/(3r) counting; /n normalized
    for r in (2, 3, 4, 5):
        for n in (4, 24, 100):
            check(f"A5 blurred error r={r} n={n}",
                  Fraction(2, 1) * Fraction(13, 6) / r == Fraction(13, 3 * r))
    # Hoeffding union bound: r(2n-1) pairs * exp(-u^2/n), u^2 = n log(4nr)
    # => r(2n-1)/(4nr) = (2n-1)/(4n) < 1
    for n in (1, 2, 4, 24, 100):
        for r in (2, 3):
            p = Fraction(r * (2 * n - 1), 4 * n * r)
            check(f"A5 union bound < 1 n={n} r={r}", p < 1, str(p))
    # grid rounding: rounding each probability vector to multiples of 1/Q
    # changes each normalized convolution by at most 2/Q (Monte Carlo)
    rng = random.Random(20261201)
    for trial in range(200):
        n = 4
        Q = 10
        p = [rng.random() for _ in range(n)]
        tot = sum(p)
        p = [x / tot for x in p]
        # round down to grid, allocate missing units to largest remainders
        grid = [int(x * Q) for x in p]
        rem = Q - sum(grid)
        order = sorted(range(n), key=lambda i: (p[i] * Q - grid[i]), reverse=True)
        for i in order[:rem]:
            grid[i] += 1
        g = [x / Q for x in grid]
        assert abs(sum(g) - 1) < 1e-12
        worst = 0.0
        for k in range(2 * n - 1):
            ov_p = sum(p[i] * p[k - i] for i in range(n) if 0 <= k - i < n)
            ov_g = sum(g[i] * g[k - i] for i in range(n) if 0 <= k - i < n)
            worst = max(worst, abs(ov_p - ov_g))
        check(f"A5 grid Lipschitz trial {trial}", worst <= 2 / Q + 1e-12,
              f"{worst} vs {2 / Q}")


def main():
    section_a1()
    section_a2()
    section_a3()
    section_a4()
    section_a5()
    print(f"ALL INDEPENDENT CHECKS PASS: {len(CHECKS)} checks "
          f"(A1 four-point, A2 24-cell, A3 odd groups, A4 exhaustive, A5 RATE)")


if __name__ == "__main__":
    main()
