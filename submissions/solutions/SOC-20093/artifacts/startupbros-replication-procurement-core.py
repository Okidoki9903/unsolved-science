"""Independent re-check of SOC-20093 (core vs Nash equilibria in bundle procurement). Standard library only.

Written from the statement and the proof's model, not from the merged script. The merged script
evaluates the residual-worth formula and cross-checks it at breakpoints. This one never uses the
residual formula: a pure Nash test is a literal search over unilateral price deviations. For
seller i the candidate deviation prices are the floor v_i, the ceiling U_i, every coalition's
break-even price clipped into [v_i, U_i], and midpoints between consecutive candidates; at each the
buyer's choice is recomputed from scratch with exact Fractions.

Model (single linear technology): seller i holds b_i in Z^2, v(S) = min of the two resource sums.
Seller price interval [v_i, U_i] with U_i = v(N) - sum_{j!=i} v_j. The buyer picks the highest-ranked
coalition with p(S) <= v(S) (the empty coalition always qualifies) under a fixed price-independent
strict order that puts every proper superset above its subsets: key (w . b(S), |S|, mask).
Seller i is paid p_i when bought, else 0.

Checks:
  A. the four-seller witness is a pure Nash equilibrium, efficient (payoffs sum to v(N)), and not in the core
     (coalition {1,2} gets 1/2 against worth 1), under several positive resource weightings;
  B. the three-seller partial-sale family (alpha, 1-alpha, 1) is a Nash equilibrium, efficient, with payoffs
     (alpha, 1-alpha, 0) and core deficit 1-alpha for coalition {1,3}, under several weightings;
  C. random search: no efficient Nash equilibrium outside the core with two sellers, none with a full-budget
     sale and three sellers; and count equilibria checked; plus a random four-seller search for a full-budget
     equilibrium outside the core (existence is not required by the claim; the count is reported).
Results are written next to this file.
"""
import itertools
import json
import pathlib
import random
from fractions import Fraction as F


class Game:
    def __init__(self, endow, weights=(1, 1)):
        self.b = [tuple(map(F, e)) for e in endow]
        self.n = len(endow)
        self.w = weights
        self.masks = list(range(1, 1 << self.n))
        self.vS = {m: self.worth(m) for m in range(1 << self.n)}
        self.vN = self.vS[(1 << self.n) - 1]
        self.floor = [self.vS[1 << i] for i in range(self.n)]
        self.ceil = [self.vN - sum(self.floor[j] for j in range(self.n) if j != i) for i in range(self.n)]
        self.rank = {m: (sum(self.w[k] * sum(self.b[i][k] for i in self.members(m)) for k in range(2)),
                         len(self.members(m)), m) for m in self.masks}

    def members(self, m):
        return [i for i in range(self.n) if m >> i & 1]

    def worth(self, m):
        if m == 0:
            return F(0)
        mem = self.members(m)
        return min(sum(self.b[i][k] for i in mem) for k in range(2))

    def choice(self, prices):
        best, bestkey = 0, None
        for m in self.masks:
            if sum(prices[i] for i in self.members(m)) <= self.vS[m]:
                if bestkey is None or self.rank[m] > bestkey:
                    best, bestkey = m, self.rank[m]
        return best

    def payoffs(self, prices):
        m = self.choice(prices)
        return [prices[i] if m >> i & 1 else F(0) for i in range(self.n)]

    def is_nash(self, prices):
        base = self.payoffs(prices)
        for i in range(self.n):
            cands = {self.floor[i], self.ceil[i]}
            for m in self.masks:
                if m >> i & 1:
                    rest = sum(prices[j] for j in self.members(m) if j != i)
                    t = self.vS[m] - rest
                    if self.floor[i] <= t <= self.ceil[i]:
                        cands.add(t)
            cl = sorted(cands)
            cands |= {(x + y) / 2 for x, y in zip(cl, cl[1:])}
            for t in cands:
                q = list(prices)
                q[i] = t
                if self.payoffs(q)[i] > base[i]:
                    return False
        return True

    def in_core(self, x):
        if sum(x) != self.vN:
            return False
        return all(sum(x[i] for i in self.members(m)) >= self.vS[m] for m in self.masks)


WEIGHTS = [(1, 1), (1, 2), (2, 1), (3, 1), (1, 5), (7, 3)]


def check_A():
    out = []
    for w in WEIGHTS:
        g = Game([(1, 0), (0, 1), (2, 1), (1, 2)], w)
        p = [F(1, 4), F(1, 4), F(7, 4), F(7, 4)]
        assert all(g.floor[i] <= p[i] <= g.ceil[i] for i in range(4))
        pay = g.payoffs(p)
        out.append({"w": w, "bought": g.choice(p), "nash": g.is_nash(p), "efficient": sum(pay) == g.vN,
                    "core": g.in_core(pay), "x12": str(pay[0] + pay[1]), "v12": str(g.vS[3])})
    return out


def check_B():
    out = []
    for w in WEIGHTS:
        g = Game([(1, 0), (0, 2), (0, 1)], w)
        for alpha in (F(0), F(1, 4), F(1, 2), F(3, 4), F(1)):
            p = [alpha, 1 - alpha, F(1)]
            pay = g.payoffs(p)
            deficit = g.vS[0b101] - (pay[0] + pay[2])
            out.append({"w": w, "alpha": str(alpha), "nash": g.is_nash(p), "efficient": sum(pay) == g.vN,
                        "payoff": [str(x) for x in pay], "deficit_13": str(deficit), "expected_deficit": str(1 - alpha),
                        "core": g.in_core(pay)})
    return out


def grid_values(lo, hi, den):
    k = int(lo * den)
    out = []
    while F(k, den) <= hi:
        if F(k, den) >= lo:
            out.append(F(k, den))
        k += 1
    return out


def random_endow(rng, n, top):
    return [(rng.randint(0, top), rng.randint(0, top)) for _ in range(n)]


def search_two(rng, games):
    eq = bad = 0
    for _ in range(games):
        g = Game(random_endow(rng, 2, 3), rng.choice(WEIGHTS))
        if g.vN == 0:
            continue
        den = rng.choice((1, 2, 3))
        for p in itertools.product(*[grid_values(g.floor[i], g.ceil[i], den) for i in range(2)]):
            pay = g.payoffs(list(p))
            if sum(pay) == g.vN and g.is_nash(list(p)):
                eq += 1
                if not g.in_core(pay):
                    bad += 1
    return eq, bad


def search_full_budget(rng, n, games, top):
    eq = outside = 0
    witness = None
    for _ in range(games):
        g = Game(random_endow(rng, n, top), rng.choice(WEIGHTS))
        if g.vN == 0:
            continue
        den = rng.choice((1, 2, 3, 4))
        grids = [grid_values(g.floor[i], g.ceil[i], den) for i in range(n - 1)]
        for p in itertools.product(*grids):
            last = g.vN - sum(p)
            if not (g.floor[n - 1] <= last <= g.ceil[n - 1]):
                continue
            prices = list(p) + [last]
            if g.choice(prices) != (1 << n) - 1:
                continue
            if g.is_nash(prices):
                eq += 1
                if not g.in_core(prices):
                    outside += 1
                    if witness is None:
                        witness = {"endow": [list(map(str, e)) for e in g.b], "w": g.w, "prices": [str(x) for x in prices]}
    return eq, outside, witness


if __name__ == "__main__":
    A, B = check_A(), check_B()
    okA = all(r["nash"] and r["efficient"] and not r["core"] and F(r["x12"]) < F(r["v12"]) for r in A)
    okB = all(r["nash"] and r["efficient"] and not r["core"] if F(r["alpha"]) < 1 else r["nash"]
              for r in B) and all(r["payoff"] == [r["alpha"], str(1 - F(r["alpha"])), "0"] and r["deficit_13"] == r["expected_deficit"] for r in B)
    print("A four-seller witness (6 weightings): Nash, efficient, outside the core:", okA)
    print("B three-seller family (6 weightings x 5 alphas): Nash, payoffs (alpha,1-alpha,0), deficit 1-alpha:", okB,
          " alpha=0 deficit:", [r["deficit_13"] for r in B if r["alpha"] == "0"][0])
    rng = random.Random(20093)
    eq2, bad2 = search_two(rng, 400)
    eq3, out3, _ = search_full_budget(rng, 3, 250, 3)
    eq4, out4, wit4 = search_full_budget(rng, 4, 150, 3)
    print("two sellers: efficient equilibria checked", eq2, "outside the core:", bad2)
    print("three sellers, full-budget sale: equilibria checked", eq3, "outside the core:", out3)
    print("four sellers, full-budget sale: equilibria checked", eq4, "outside the core:", out4, "witness:", wit4)
    agree = okA and okB and bad2 == 0 and out3 == 0
    print("AGREE" if agree else "DISAGREE")
    out = pathlib.Path(__file__).parent / "startupbros-replication-procurement-core.out.json"
    out.write_text(json.dumps({"A": A, "B": B, "two_sellers": [eq2, bad2], "three_sellers_full_budget": [eq3, out3],
                               "four_sellers_full_budget": [eq4, out4, wit4], "agree": agree}, indent=1))
