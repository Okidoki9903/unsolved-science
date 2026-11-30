from fractions import Fraction as F
from itertools import combinations, product


def feasible(values, owners, split, envy_free):
    def utility(i, j):
        row = values[i]
        constant = sum(row[g] for g, owner in enumerate(owners) if owner == j)
        if split is None:
            return (0, 0, constant)
        v = row[split]
        return ((v, 0, constant), (0, v, constant), (-v, -v, constant + v))[j]

    constraints = []
    for i, row in enumerate(values):
        own = utility(i, i)
        if envy_free:
            benchmarks = [utility(i, j) for j in range(3) if i != j]
        else:
            benchmarks = [(0, 0, F(sum(row), 3))]
        constraints.extend(tuple(a - b for a, b in zip(own, rival)) for rival in benchmarks)

    if split is None:
        return all(c >= 0 for _, _, c in constraints)
    constraints.extend([(1, 0, 0), (0, 1, 0), (-1, -1, 1)])
    # A nonempty intersection with the closed simplex has a vertex.
    for (a, b, c), (d, e, f) in combinations(constraints, 2):
        det = a * e - b * d
        if det == 0:
            continue
        x = F(b * f - c * e) / det
        y = F(c * d - a * f) / det
        if all(p * x + q * y + r >= 0 for p, q, r in constraints):
            return True
    return False


def count_feasible(values, split_options, envy_free):
    m = len(values[0])
    count = 0
    for split in split_options:
        whole = [g for g in range(m) if g != split]
        for assignment in product(range(3), repeat=len(whole)):
            owners = [None] * m
            for g, owner in zip(whole, assignment):
                owners[g] = owner
            count += feasible(values, owners, split, envy_free)
    return count


def utilities(values, bundles):
    return tuple(tuple(sum(v * x for v, x in zip(row, bundle)) for bundle in bundles)
                 for row in values)


values = [(10, 10, 1), (10, 10, 1), (12, 9, 11)]
prop0 = count_feasible(values, [None], False)
ef0 = count_feasible(values, [None], True)
ef1 = count_feasible(values, range(3), True)
assert (prop0, ef0, ef1) == (2, 0, 0)
assert feasible(values, [0, 1, 2], None, False)

bundles = [(F(9, 10), 0, 0), (0, F(9, 10), 0), (F(1, 10), F(1, 10), 1)]
shares = list(zip(*bundles))
assert all(sum(column) == 1 and min(column) >= 0 for column in shares)
assert sum(sum(x > 0 for x in column) >= 2 for column in shares) == 2
matrix = utilities(values, bundles)
assert matrix == ((9, 9, 3), (9, 9, 3), (F(54, 5), F(81, 10), F(131, 10)))
assert all(row[i] == max(row) for i, row in enumerate(matrix))

positive = [(6, 3, 3), (5, 4, 3), (5, 3, 4)]
control = [(F(2, 3), 0, 0), (F(1, 6), 1, 0), (F(1, 6), 0, 1)]
assert all(row[i] == max(row) for i, row in enumerate(utilities(positive, control)))
assert count_feasible(positive, range(3), True) > 0
assert count_feasible([(1, 1)] * 3, range(2), True) == 0
print('Feasible configurations', prop0, ef0, ef1)
print('Envy-free utility matrix', matrix)
