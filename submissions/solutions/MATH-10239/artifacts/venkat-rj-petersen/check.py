"""Integer certificate for 8- or 16-cycles in abelian Petersen lifts. No dependencies."""
from itertools import combinations, product

edges = sorted({tuple(sorted(pair)) for i in range(5) for pair in
                ((i, (i+1) % 5), (i, 5+i), (5+i, 5+(i+2) % 5))})
tree = {(i, i+1) for i in range(4)} | {(i, 5+i) for i in range(5)}
chords = sorted(set(edges) - tree)
neighbors = [[] for _ in range(10)]
for a, b in edges:
    neighbors[a].append(b)
    neighbors[b].append(a)


def paths(start, max_edges):
    def visit(path):
        yield path
        if len(path) <= max_edges:
            for u in neighbors[path[-1]]:
                if u not in path:
                    yield from visit(path + (u,))
    return visit((start,))


def voltage(path):
    row = [0] * len(chords)
    for a, b in zip(path, path[1:]):
        edge = tuple(sorted((a, b)))
        if edge in chords:
            row[chords.index(edge)] += 1 if a < b else -1
    return tuple(row)


def rows():
    cycles, thetas = set(), set()
    for s in range(10):
        for p in paths(s, 7):
            if len(p) == 8 and s == min(p) and p[1] < p[-1] and s in neighbors[p[-1]]:
                cycles.add(voltage(p + (s,)))
        for t in range(s+1, 10):
            options = [p for p in paths(s, 6) if p[-1] == t]
            for triple in combinations(options, 3):
                if sum(len(p)-1 for p in triple) != 8:
                    continue
                internal = [v for p in triple for v in p[1:-1]]
                if len(internal) != len(set(internal)):
                    continue
                choices = []
                for a, b in combinations(map(voltage, triple), 2):
                    diff = tuple(x-y for x, y in zip(a,b))
                    choices.append(min(diff, tuple(-x for x in diff)))
                thetas.add(tuple(sorted(choices)))
    return sorted(cycles), sorted(thetas)


def signed_sums(relations):
    sums = {(0,)*len(chords)}
    for row in relations:
        sums = {tuple(v + k*w for v, w in zip(total, row))
                for total, k in product(sums, (-1, 0, 1))}
    return sums


def check():
    cycles, thetas = rows()
    def visit(relations):
        known = signed_sums(relations)
        if any(row in known for row in cycles):
            return 1, 1, len(relations)
        for triple in thetas:
            if known.isdisjoint(triple):
                # Branch over every way to avoid this theta's simple 16-cycle.
                if len(relations) > 5:
                    raise ValueError("Expected certificate did not close")
                branches = [visit(relations + (row,)) for row in triple]
                return (1 + sum(b[0] for b in branches), sum(b[1] for b in branches),
                        max(b[2] for b in branches))
        raise ValueError("Unresolved branch")
    result = visit(())
    if (len(cycles), len(thetas), result) != (15, 30, (43, 29, 4)):
        raise ValueError("Unexpected certificate counts")
    print("15 cycle rows, 30 theta clauses. 43 nodes, 29 leaves, maximum depth 4.")


if __name__ == "__main__":
    check()
