"""Check the ball identity from the written proof on all forward-labelled posets up to size 5."""
from itertools import combinations


def all_posets(n):
    pairs = list(combinations(range(n), 2))
    for mask in range(1 << len(pairs)):
        rel = {pair for i, pair in enumerate(pairs) if mask & (1 << i)}
        if all((x, z) in rel for x, y in rel for w, z in rel if y == w):
            yield rel


def check_poset(n, rel):
    points = frozenset(range(n))
    ideals = [frozenset(x for x in points if mask & (1 << x))
              for mask in range(1 << n)]
    ideals = [s for s in ideals if all(y not in s or x in s for x, y in rel)]
    # Build covers from the absence of intermediate ideals, independently
    # of single-point toggles and of the distance formula in the paper.
    neighbors = {s: set() for s in ideals}
    for s in ideals:
        for t in ideals:
            if s < t and not any(s < u < t for u in ideals):
                neighbors[s].add(t)
                neighbors[t].add(s)
    for r in ideals:
        ball = {r}
        for radius in range(1, n + 2):
            ball |= {t for s in ball for t in neighbors[s]}
            outside = {x for x in points - r if sum((y, x) in rel for y in points - r) < radius}
            inside = {x for x in r if sum((x, y) in rel for y in r) < radius}
            assert set().union(*(s - r for s in ball)) == outside
            assert set().union(*(r - s for s in ball)) == inside
            assert ball == {s for s in ideals if len(s ^ r) <= radius}
    return len(ideals)


if __name__ == '__main__':
    posets = reference_ideals = balls = 0
    for size in range(6):
        for relation in all_posets(size):
            count = check_poset(size, relation)
            posets += 1
            reference_ideals += count
            balls += (size + 1) * count
    print(f'{posets} posets, {reference_ideals} reference ideals, {balls} ball checks passed')
