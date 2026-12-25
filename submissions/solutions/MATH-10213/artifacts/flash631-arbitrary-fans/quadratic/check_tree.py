"""Check finite integer allocations by reconstructing every group and vertex total."""
from itertools import product
from random import Random


def check(test):
    if not test:
        raise ValueError("allocation check failed")


def solve(weights, p, M):
    k = len(weights)
    sides = [list(range(p)), list(range(p, k))]
    C = 2 * M
    if sum(weights) % C != M or max(weights) < M:
        return None
    singleton = max(range(k), key=weights.__getitem__)
    remainders = list(weights)
    remainders[singleton] -= M
    degrees = [1] * k
    for side in sides:
        need = k - len(side) - 1
        for i in side:
            used = min(need, remainders[i] // C)
            degrees[i] += used
            need -= used
        if need:
            return None
    edges = []
    while sum(x > 0 for x in degrees) > 2:
        i = next(i for i in range(k) if degrees[i] == 1)
        opposite = sides[1 if i < p else 0]
        j = next(j for j in opposite if degrees[j] >= 2)
        edges.append((i, j))
        degrees[i] = 0
        degrees[j] -= 1
    roots = [i for i in range(k) if degrees[i]]
    check(len(roots) == 2 and roots[0] < p <= roots[1])
    groups = []

    def use(i, j, demand, count):
        for _ in range(count):
            take = min(C, demand)
            groups.append((i, take, j, C - take))
            demand -= take
        check(demand == 0)

    for i, j in edges:
        demand = remainders[i]
        check(demand >= 0)
        count = (demand + C - 1) // C
        use(i, j, demand, count)
        remainders[j] -= count * C - demand
        remainders[i] = 0
    i, j = roots
    check(remainders[i] >= 0 and remainders[j] >= 0)
    check(sum(remainders) % C == 0)
    use(i, j, remainders[i], sum(remainders) // C)
    return singleton, groups


def replay(weights, p, M, witness):
    singleton, groups = witness
    totals = [0] * len(weights)
    totals[singleton] += M
    for i, x, j, y in groups:
        check((i < p) != (j < p))
        check(min(x, y) >= 0 and x + y == 2 * M)
        totals[i] += x
        totals[j] += y
    check(totals == list(weights))
    check(1 + 2 * len(groups) == sum(weights) // M)


if __name__ == "__main__":
    count = 0
    for k in range(2, 6):
        for weights in product(range(6), repeat=k):
            for p in range(1, k):
                for M in (1, 2):
                    witness = solve(weights, p, M)
                    if witness is not None:
                        replay(weights, p, M, witness)
                        count += 1
    rng = Random(20261202)
    balanced = 0
    for k in range(2, 15):
        for p in range(1, k):
            for M in (1, 7, 53):
                weights = [rng.randrange(0, 15 * M + 1) for _ in range(k)]
                for side in (range(p), range(p, k)):
                    deficit = max(0, 2 * k * M - sum(weights[i] for i in side))
                    weights[rng.choice(side)] += deficit
                weights[0] += (M - sum(weights)) % (2 * M)
                witness = solve(weights, p, M)
                check(witness is not None)
                replay(weights, p, M, witness)
                balanced += 1
    print(f"{count} exact allocations from the bounded inventory; "
          f"{balanced} cases satisfying the mass hypothesis")
