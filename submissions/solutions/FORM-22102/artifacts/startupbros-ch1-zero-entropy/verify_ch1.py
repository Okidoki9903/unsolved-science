"""Exact checks for the argument that (Ch1) + h_top = 0 forces a support of upper density 0.
Standard library only; every deciding step uses fractions.Fraction or integers.

Checks
 C1 calibration (Example 5.6 of arXiv:1410.1673): X_n = Y_n 1[Y_{n+1}=1]; all
    multilinear moments over distinct positions vanish (lengths 1..7), and
    E(X_1^2 X_2) = 1/4.
 C2 key inequality on Example 5.6, all 3^l words w, l <= 6:
    P(w) <= P(window agrees with w on supp w) <= 2^{-|supp w|}.
 C3 expansion identity on all words of length 5:
    E prod_{j in supp w}(1 + w_j x_j) = sum_{A subset supp w} w_A E x_A = 1
    and it is >= 2^{|supp w|} * P(cylinder of w on supp w).
 C4 the same inequality on 60 random exact 'splitting-tree' laws, which are other
    probability laws solving the vanishing-moment system (moments verified exactly).
 C5 counting step on those laws: with d = E|supp|/l and t = d*l/2, the mass of
    words with |supp| >= t is >= d/2, and each such word has mass <= 2^{-t}, so
    the number of words is >= (d/2) 2^t.  Checked in exact arithmetic.
"""
import itertools
import random
from fractions import Fraction as F


def example56_law(l):
    """Law of (X_1..X_l), X_n = Y_n 1[Y_{n+1}=1], Y_1..Y_{l+1} iid uniform +-1."""
    law = {}
    for ys in itertools.product((-1, 1), repeat=l + 1):
        w = tuple(ys[i] if ys[i + 1] == 1 else 0 for i in range(l))
        law[w] = law.get(w, F(0)) + F(1, 2 ** (l + 1))
    return law


def expect(law, f):
    return sum(p * f(w) for w, p in law.items())


def prod_over(w, A):
    r = 1
    for j in A:
        r *= w[j]
    return r


def first_nonzero_moment(law, l):
    for r in range(1, l + 1):
        for A in itertools.combinations(range(l), r):
            if expect(law, lambda w: prod_over(w, A)) != 0:
                return A
    return None


def supp(w):
    return [j for j, v in enumerate(w) if v != 0]


def cylinder_mass(law, w):
    S = supp(w)
    return sum(p for v, p in law.items() if all(v[j] == w[j] for j in S))


n_checks = 0

# C1 calibration
for l in range(1, 8):
    law = example56_law(l)
    assert sum(law.values()) == 1
    assert first_nonzero_moment(law, l) is None, l
    n_checks += 2 ** l - 1
val = expect(example56_law(2), lambda w: w[0] ** 2 * w[1])
assert val == F(1, 4), val
n_checks += 1
print("C1 ok: Example 5.6 multilinear moments vanish for l<=7; E(X1^2 X2) =", val)

# C2, C3
for l in range(1, 7):
    law = example56_law(l)
    for w in itertools.product((-1, 0, 1), repeat=l):
        S = supp(w)
        s = len(S)
        pw = law.get(w, F(0))
        cyl = cylinder_mass(law, w)
        assert pw <= cyl <= F(1, 2 ** s), (w, pw, cyl)
        n_checks += 1
        if l == 5:
            def prod_factor(v):
                r = 1
                for j in S:
                    r *= 1 + w[j] * v[j]
                return r
            lhs = expect(law, prod_factor)
            rhs = sum(prod_over(w, A) * expect(law, lambda v, A=A: prod_over(v, A))
                      for r in range(0, s + 1) for A in itertools.combinations(S, r))
            assert lhs == rhs == 1, (w, lhs, rhs)
            assert lhs >= 2 ** s * cyl
            n_checks += 1
print("C2/C3 ok: P(w) <= P(cylinder on supp w) <= 2^-|supp w| for every word, l<=6")


# C4/C5: random splitting-tree laws
def random_tree_law(l, rng):
    law = {tuple([0] * l): F(1)}
    for _ in range(rng.randint(1, 3 * l)):
        w = rng.choice(sorted(law))
        zs = [j for j in range(l) if w[j] == 0]
        if not zs:
            continue
        j = rng.choice(zs)
        frac = F(rng.randint(1, 4), 4)
        m = law[w]
        law[w] = m * (1 - frac)
        if law[w] == 0:
            del law[w]
        for sgn in (-1, 1):
            v = w[:j] + (sgn,) + w[j + 1:]
            law[v] = law.get(v, F(0)) + m * frac / 2
    return law


rng = random.Random(20261130)
nontrivial = 0
for trial in range(60):
    l = rng.randint(2, 7)
    law = random_tree_law(l, rng)
    assert sum(law.values()) == 1
    assert first_nonzero_moment(law, l) is None
    for w, p in law.items():
        assert p <= cylinder_mass(law, w) <= F(1, 2 ** len(supp(w)))
        n_checks += 1
    d = expect(law, lambda w: len(supp(w))) / l
    if d > 0:
        t = d * l / 2
        big = [w for w in law if len(supp(w)) >= t]
        mass = sum(law[w] for w in big)
        assert mass >= d / 2
        # counting: mass <= #big * 2^{-ceil(t)} because each such word has p <= 2^{-|supp|} <= 2^{-t}
        assert all(law[w] ** 2 * 4 ** len(supp(w)) <= 1 for w in big)
        assert all(F(len(supp(w))) >= t for w in big)
        assert F(len(big)) * F(1, 1) >= mass * min(F(2) ** len(supp(w)) for w in big)
        nontrivial += 1
        n_checks += 1
print("C4/C5 ok: 60 random exact tree laws; %d with nonzero support density" % nontrivial)
print("TOTAL exact checks:", n_checks)
