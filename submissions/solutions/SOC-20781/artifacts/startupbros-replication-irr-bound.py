"""Independent re-check of SOC-20781 (IRR partition lower bound). Standard library only.

Written from the proof's statements (2), (3), (4) and the reversal step, not from the merged script.
The merged script tests four fixed fixtures and a symbolic identity. This one is a randomized
exact-rational test of the proof's load-bearing lemma:

  Lemma (4): if a real cashflow a_0..a_n has a_0<0<a_n, positive gross roots beta_1..beta_r
  (with multiplicity), m=n-r, and a gross rate D at which every discounted prefix
  sum_{j<=t} a_j/D^j is <= 0, then D >= n/(m+1) * mean(beta).
  Applied to the reversed negated cashflow b_j=-a_{n-j} at D=1/L it gives the bound on 1/L.

Cashflows are built from chosen roots: p(t) = -sum a_j t^j = Q(t) * prod(1 - beta_i t) with Q a product
of (1+c t), c>0, and (1+c t+d t^2), c^2<4d, so Q has no positive root and r is odd. Every grid rate D
(a few hundred per case, exact Fractions) is tested: if all prefixes are <= 0 then D must be at least the
bound. Also checks identity (3) and inequality (2) on random positive rational inputs.
Results are written next to this file.
"""
import json
import pathlib
import random
from fractions import Fraction as F


def pmul(p, q):
    out = [F(0)] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            out[i + j] += x * y
    return out


def make_case(rng):
    r = rng.choice((1, 3, 5, 7, 9))
    pool = [F(rng.randint(1, 12), rng.randint(1, 6)) for _ in range(3)]
    roots = [rng.choice(pool) if rng.random() < 0.5 else F(rng.randint(1, 15), rng.randint(1, 8)) for _ in range(r)]
    Q = [F(1)]
    m = 0
    for _ in range(rng.randint(0, 5)):
        if rng.random() < 0.5:
            Q = pmul(Q, [F(1), F(rng.randint(1, 9), rng.randint(1, 4))])
            m += 1
        else:
            d = F(rng.randint(1, 9), rng.randint(1, 4))
            c = F(rng.randint(-5, 5), 3)
            if c * c >= 4 * d:
                c = F(0)
            Q = pmul(Q, [F(1), c, d])
            m += 2
    scale = F(rng.randint(1, 5))
    Q = [x * scale for x in Q]
    p = Q
    for b in roots:
        p = pmul(p, [F(1), -b])
    a = [-x for x in p]
    assert a[0] < 0 < a[-1], "cashflow end signs"
    n = len(a) - 1
    assert n == r + m
    return a, roots, n, r, m


def prefixes_nonpositive(a, D):
    s = F(0)
    pw = F(1)
    for x in a:
        s += x * pw
        if s > 0:
            return False
        pw /= D
    return True


def grid():
    out = []
    x = 0.02
    while x < 400:
        out.append(F(round(x * 10 ** 6), 10 ** 6))
        x *= 1.025
    return out


def h_list(xs, k):
    h = [F(1)] + [F(0)] * k
    for x in xs:
        for i in range(1, k + 1):
            h[i] += x * h[i - 1]
    return h


def identity_checks(rng, trials):
    ok = 0
    for _ in range(trials):
        r = rng.randint(1, 4)
        xs = [F(rng.randint(1, 9), rng.randint(1, 5)) for _ in range(r)]
        for k in range(1, 6):
            hk, hk1 = h_list(xs, k)[k], h_list(xs, k - 1)[k - 1]
            lhs = r * k * hk - (r + k - 1) * sum(xs) * hk1
            assert lhs >= 0
            if k >= 2:
                rhs = F(0)
                for i in range(r):
                    for j in range(i + 1, r):
                        rhs += (xs[i] - xs[j]) ** 2 * h_list(xs + [xs[i], xs[j]], k - 2)[k - 2]
                assert lhs == rhs, "identity (3)"
            ok += 1
    return ok


if __name__ == "__main__":
    rng = random.Random(20781)
    G = grid()
    cases = feasible_pts = violations = 0
    tight = None
    for _ in range(300):
        a, roots, n, r, m = make_case(rng)
        mean_beta = sum(roots) / r
        bound_fwd = F(n, m + 1) * mean_beta
        b = [-x for x in reversed(a)]
        bound_rev = F(n, m + 1) * sum(1 / x for x in roots) / r   # bound on 1/L
        for D in G:
            if prefixes_nonpositive(a, D):
                feasible_pts += 1
                if D < bound_fwd:
                    violations += 1
                    print("VIOLATION forward", a, D, bound_fwd)
                else:
                    t = D / bound_fwd
                    tight = t if tight is None else min(tight, t)
            if prefixes_nonpositive(b, D):
                feasible_pts += 1
                if D < bound_rev:
                    violations += 1
                    print("VIOLATION reverse", b, D, bound_rev)
                else:
                    t = D / bound_rev
                    tight = t if tight is None else min(tight, t)
        cases += 1
    ids = identity_checks(rng, 400)
    # the proof's equality case: all five roots equal to 1, cashflow (-1,5,-10,10,-5,1), n=5, m=0 => D >= 5
    a5 = [F(x) for x in (-1, 5, -10, 10, -5, 1)]
    eq_case = prefixes_nonpositive(a5, F(5)) and not prefixes_nonpositive(a5, F(49, 10))
    print("random cashflows:", cases, " feasible (case, grid rate) pairs:", feasible_pts, " violations:", violations)
    print("smallest feasible-rate / bound ratio seen:", float(tight))
    print("identity (2),(3) instances checked:", ids)
    print("equality case (-1,5,-10,10,-5,1): feasible at D=5, infeasible at D=4.9:", eq_case)
    agree = violations == 0 and eq_case
    print("AGREE" if agree else "DISAGREE")
    out = pathlib.Path(__file__).parent / "startupbros-replication-irr-bound.out.json"
    out.write_text(json.dumps({"cases": cases, "feasible_pairs": feasible_pts, "violations": violations,
                               "min_ratio": float(tight), "identity_instances": ids, "equality_case": eq_case,
                               "agree": agree}, indent=1))
