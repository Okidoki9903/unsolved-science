"""Finite checks of the suffix argument and exact counting bounds for rank doubling."""
from collections import defaultdict
from math import comb


def ranks(colors, top):
    layers = [[()]]
    for j in range(1, top + 1):
        layer = [(letter,) + word for word in layers[j - 1] for letter in range(1, colors + 1)]
        if j >= 2:
            layer.extend((0,) + word for word in layers[j - 2])
        layers.append(layer)
    return layers


def down(word, colors):
    for i, letter in enumerate(word):
        if letter:
            yield word[:i] + word[i + 1:]
            return
        for replacement in range(1, colors + 1):
            yield word[:i] + (replacement,) + word[i + 1:]


def counts(colors, top):
    values = [1, colors]
    for j in range(2, top + 1):
        values.append(colors * values[j - 1] + values[j - 2])
    return values[:top + 1]


def check_balls(colors, target_rank, radius):
    layers = ranks(colors, target_rank + radius)
    assert list(map(len, layers)) == counts(colors, target_rank + radius)
    edges = defaultdict(set)
    for layer in layers[1:]:
        for word in layer:
            for parent in down(word, colors):
                edges[parent].add(word)
                edges[word].add(parent)
    owners = {}
    for suffix in layers[target_rank - radius - 1]:
        start = (1,) * (radius + 1) + suffix
        visited = {start}
        frontier = {start}
        for _ in range(radius):
            frontier = {w for u in frontier for w in edges[u]} - visited
            visited.update(frontier)
        for w in visited:
            assert w[len(w) - len(suffix):] == suffix
            assert w not in owners
            owners[w] = suffix
    print(f"{colors} colors, target rank {target_rank}, radius {radius}: "
          f"{len(owners)} distinct vertices across disjoint balls")


def check_finite_bound(colors, n):
    values = counts(colors, 2 * n)
    cumulative = []
    total = 0
    for count in values:
        total += count
        cumulative.append(total)
    radii = [r for r in range(n) if values[2*n-r-1] > cumulative[n+r//2]]
    radius = max(radii)
    print(f"{colors} colors, target rank {2*n}: some distance >= {radius + 1}")
    r = n // 100
    bound = cumulative[n + r//2] * (r+1)**2 * comb(3*n, r)**2 * (colors+1)**r
    assert bound < values[2*n]
    print(f"At radius {r}, covered fraction < 1/{(values[2*n]-1)//bound}.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    for parameters in [(1, 10, 3), (2, 8, 2), (3, 6, 2)]:
        check_balls(*parameters)
    for colors in (1, 2, 3):
        check_finite_bound(colors, 100)
