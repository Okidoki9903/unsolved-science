"""Exact finite certificate for the eight-point upper bound. Python 3.10+."""
from fractions import Fraction
from math import comb, lcm


# Each tuple ends with its positive right hand side.
FIVE = [
    (0, 0, 0, 0, 1, 1),
    (0, 0, 0, 1, 4, 5),
    (0, 0, 1, 2, 8, 12),
    (0, 0, 1, 3, 13, 17),
    (0, 0, 2, 3, 12, 20),
    (0, 1, 1, 3, 12, 18),
    (0, 1, 2, 7, 30, 40),
    (0, 3, 2, 3, 12, 30),
    (0, 4, 4, 7, 28, 52),
    (1, 1, 1, 3, 12, 19),
    (1, 1, 2, 3, 12, 22),
    (1, 1, 2, 5, 20, 30),
    (1, 1, 2, 6, 25, 35),
    (2, 1, 1, 3, 12, 21),
    (2, 1, 2, 3, 12, 24),
    (2, 1, 2, 6, 24, 36),
    (2, 2, 2, 3, 12, 26),
    (2, 2, 3, 9, 36, 53),
    (3, 1, 1, 3, 12, 24),
    (3, 3, 2, 3, 12, 33),
    (4, 2, 2, 3, 12, 30),
    (6, 2, 2, 3, 12, 36),
    (6, 3, 2, 3, 12, 39),
    (9, 3, 2, 3, 12, 48),
    (12, 3, 2, 3, 12, 60),
]
FINAL = [
    (5, 0, (0, 1, 1, 3, 12, 18)),
    (6, 0, (1, 1, 1, 2, 4, 16, 35)),
    (6, 0, (3, 2, 4, 4, 8, 35, 86)),
    (6, 0, (6, 4, 9, 14, 28, 114, 252)),
    (6, 1, (12, 12, 12, 13, 16, 126, 288)),
    (6, 2, (1, 1, 1, 1, 1, 11, 24)),
]


def rank_profiles(n):
    # Numeric order puts every proper submask before its supersets.
    ranks = [mask.bit_count() - 1 for mask in range(1 << n)]
    blockers = [[] for _ in ranks]
    for s in range(1, 1 << n):
        for i in range(n):
            if s & (1 << i):
                blockers[s].append(sum(1 << t for t in range(1, s)
                                       if t & s == t and t & (1 << i)))
    rows = set()
    counts = [0] * n
    def visit(s, selected):
        if s == 1 << n:
            rows.add(tuple(counts))
            return 1
        total = visit(s + 1, selected)
        if any(not (selected & mask) for mask in blockers[s]):
            counts[ranks[s]] += 1
            total += visit(s + 1, selected | (1 << s))
            counts[ranks[s]] -= 1
        return total
    return visit(1, 0), rows


def satisfies(row, inequality):
    *weights, limit = inequality
    return sum(x * y for x, y in zip(row, weights)) <= limit


def lift(n, b, inequality):
    # Average over disjoint b-point bases and m-point free sets.
    *weights, limit = inequality
    m = len(weights)
    assert 0 <= b <= n - m
    coefficients = [Fraction(0)] * n
    for i, w in enumerate(weights, 1):
        coefficients[b + i - 1] = Fraction(w * comb(m, i), comb(n, b + i))
    denom = lcm(*(v.denominator for v in coefficients))
    return tuple(int(v * denom) for v in coefficients) + (limit * denom,)


def enumerate_rows(n, inequalities, total=None):
    # Positive coefficients allow partial rows to consume each inequality's budget.
    # If a total is specified, bound the cheapest possible completion before branching.
    caps = [comb(n, i) for i in range(1, n + 1)]
    order = sorted(range(n), key=caps.__getitem__)
    row = [0] * n
    coeff = [[q[i] for q in inequalities] for i in order]
    limits = [q[-1] for q in inequalities]
    assert all(w >= 0 for column in coeff for w in column)
    suffix_caps = [sum(caps[i] for i in order[j:]) for j in range(n + 1)]
    cheapest = []
    for j in range(n):
        cheapest.append([sorted((q[i], caps[i]) for i in order[j:]) for q in inequalities])

    def visit(j, remaining, need):
        if j == n:
            if need is None or need == 0:
                yield tuple(row)
            return
        if need is not None:
            if not 0 <= need <= suffix_caps[j]:
                return
            for budget, slots in zip(remaining, cheapest[j]):
                unfilled = need
                for weight, cap in slots:
                    used = min(unfilled, cap)
                    budget -= used * weight
                    unfilled -= used
                    if not unfilled or budget < 0:
                        break
                if budget < 0:
                    return
        i = order[j]
        column = coeff[j]
        upper = min([caps[i]] + [b // w for b, w in zip(remaining, column) if w])
        lower = 0 if need is None else max(0, need - suffix_caps[j + 1])
        if need is not None:
            upper = min(upper, need)
        for value in range(lower, upper + 1):
            row[i] = value
            budgets = [b - value * w for b, w in zip(remaining, column)]
            yield from visit(j + 1, budgets, None if need is None else need - value)
    yield from visit(0, limits, total)


def run():
    maxima = {}
    for n in range(1, 6):
        family_count, rows = rank_profiles(n)
        maxima[n] = max(map(sum, rows))
    assert family_count == 1385552 and len(rows) == 766
    print("Five points:", family_count, "families,", len(rows), "rank profiles", flush=True)
    for q in FIVE:
        assert all(satisfies(row, q) for row in rows)
    six_tests = [lift(6, b, q) for q in FIVE for b in range(2)]
    for m, maximum in maxima.items():
        for b in range(7 - m):
            six_tests.append(lift(6, b, (1,) * m + (maximum,)))
    count = 0
    for row in enumerate_rows(6, six_tests):
        # The full set's private point belongs to no other member.
        if row[-1] and sum(row) - 1 > maxima[5]:
            continue
        # A set of size >=2 entirely inside the selected singletons is their union.
        if any(row[i-1] > comb(6, i) - comb(row[0], i) for i in range(2, 7)):
            continue
        assert sum(row) <= 24
        assert all(satisfies(row, q) for m, _, q in FINAL if m == 6)
        count += 1
    print("Six points:", count, "admissible integer profiles in the relaxation", flush=True)
    eight_tests = [lift(8, b, q) for m, b, q in FINAL]
    assert not any(enumerate_rows(8, eight_tests, total=84))
    print("Eight points: no rank profile of total 84 passes the six necessary tests.")


if __name__ == "__main__":
    run()
