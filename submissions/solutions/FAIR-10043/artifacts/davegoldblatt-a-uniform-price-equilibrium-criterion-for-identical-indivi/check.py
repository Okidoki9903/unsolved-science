from fractions import Fraction as F
from itertools import combinations, product


def uniform_price(budgets, m):
    quotients = sorted((F(b) / k for b in budgets for k in range(1, m + 1)),
                       reverse=True)
    upper = quotients[m - 1]
    lower = quotients[m] if len(quotients) > m else F(0)
    return (upper + lower) / 2 if upper > lower else None


def is_ce(budgets, owners, prices):
    m = len(prices)
    assert len(owners) == m and all(p >= 0 for p in prices)
    for i, budget in enumerate(budgets):
        owned = [g for g in range(m) if owners[g] == i]
        if sum(prices[g] for g in owned) > budget:
            return False
        best = max(sum(bundle) for bundle in product((0, 1), repeat=m)
                   if sum(p for p, include in zip(prices, bundle) if include) <= budget)
        if len(owned) != best:
            return False
    return True


def verify_uniform(budgets, m):
    q = uniform_price(budgets, m)
    assert q is not None
    counts = [min(m, b // q) for b in budgets]
    owners = [i for i, count in enumerate(counts) for _ in range(count)]
    assert len(owners) == m and is_ce(budgets, owners, [q] * m)
    return q, counts


assert verify_uniform((10, 7, 3), 5) == (F(19, 6), [3, 2, 0])
assert verify_uniform((10, 1, F(2, 3)), 2) == (F(3), [2, 0, 0])

budgets = (2, 1, F(1, 2))
assert uniform_price(budgets, 2) is None
assert is_ce(budgets, [0, 1], [F(3, 2), F(3, 4)])

budgets = (1, 1, 1)
assert uniform_price(budgets, 2) is None
for owners in product(range(3), repeat=2):
    empty = next(i for i in range(3) if i not in owners)
    # Affordability and nonnegative prices bound the first good's price by the holder's budget.
    assert budgets[owners[0]] <= budgets[empty]

grid = [F(37, 10), F(29, 7), F(53, 11), F(31, 13), F(47, 17), F(61, 19)]
tested = 0
for budgets in combinations(grid, 3):
    for m in range(1, 7):
        quotients = [b / k for b in budgets for k in range(1, m + 1)]
        assert len(set(quotients)) == len(quotients)
        verify_uniform(budgets, m)
        tested += 1
assert tested == 120
print('Generic cases checked', tested)
