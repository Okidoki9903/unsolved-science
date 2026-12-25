"""Rate bounds for regular generating pairs through order 72. See regular.md."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations
from random import Random

from regular import automorphisms, basis, blocks, closure, codes, groups, short_logical


def alternating_five():
    ps = [p for p in permutations(range(5))
          if sum(a > b for i, a in enumerate(p) for b in p[i+1:]) % 2 == 0]
    index = {p: i for i, p in enumerate(ps)}
    assert len(ps) == 60
    return tuple(tuple(index[tuple(a[i] for i in b)] for b in ps) for a in ps)


def reduce_pairs(t):
    """Use simultaneous automorphisms and independent two-sided translations."""
    m = len(t)
    inv = [row.index(0) for row in t]
    inner = {tuple(t[t[u][i]][inv[u]] for i in range(m)) for u in range(m)}
    seen_a, seen_b = set(), set()
    left, right = [], []
    for a, b in combinations(range(1, m), 2):
        if (a, b) in seen_b or len(closure(t, (a, b))) < m:
            continue
        s = (0, a, b)
        normalized = [tuple(t[g][inv[h]] for g in s if g != h) for h in s]
        right.append((a, b))
        seen_b.update(tuple(sorted((f[g], f[h]))) for f in inner for g, h in normalized)
        if (a, b) not in seen_a:
            left.append((a, b))
            seen_a.update(tuple(sorted((f[g], f[h]))) for f in automorphisms(t)
                          for g, h in normalized)
    return right, left


def dependencies(columns, order=None):
    """Column dependencies as support masks in the original coordinate order."""
    indices = list(range(len(columns))) if order is None else list(order)
    Random(0).shuffle(indices)
    pivots = {}
    for i in indices:
        x, v = columns[i], 1 << i
        while x:
            k = x.bit_length()
            if k not in pivots:
                pivots[k] = x, v
                break
            y, w = pivots[k]
            x ^= y
            v ^= w
        else:
            yield v


def sampled(x, z, hx, hz):
    rng = Random(0)
    best = None
    order = list(range(len(x)))
    for j in range(16):
        cols, check, trivial = (x, hx, hz) if j%2 == 0 else (z, hz, hx)
        for v in dependencies(cols, order):
            if best is not None and v.bit_count() >= best:
                continue
            if len(basis((*trivial.values(), v))) > len(trivial):
                assert all((row & v).bit_count() % 2 == 0 for row in check.values())
                best = v.bit_count()
                if best <= 6:
                    return best
        rng.shuffle(order)
    assert best is not None
    return best


def cyclic_example():
    cyclic = tuple(tuple((i+j) % 28 for j in range(28)) for i in range(28))
    ab, cd, k, x, z, hx, hz = next(codes(cyclic, [(2, 27)], [(8, 17)]))
    assert k == 6 and not short_logical(x, hz) and not short_logical(z, hx)
    v = short_logical(x, hz, 4)
    assert v is not None and v.bit_count() == 8
    print("cyclic 28", ab, cd, "ranks", len(hx), len(hz), "logical support",
          [i for i in range(56) if v >> i & 1])


def main():
    if not __debug__:
        raise RuntimeError("Run Python with assertions enabled.")
    print("m groups generated reduced_pairs filtered_pairs qualifying witnesses_by_weight")
    total, hist = Counter(), Counter()
    survivors = []
    for m in range(1, 73):
        if m in (16, 32, 64):
            continue
        stats, weights = Counter(), Counter()
        tables = groups(m)
        if m == 60:
            tables += (alternating_five(),)
        for index, t in enumerate(tables):
            right, left = reduce_pairs(t)
            stats["groups"] += 1
            stats["generated"] += bool(left)
            stats["reduced_pairs"] += len(left)*len(right)
            left = [ab for ab, a, _ in blocks(t, left, True)
                    if 12*(m-len(basis(a))) >= m]
            right = [cd for cd, b, _ in blocks(t, right, False)
                     if 12*(m-len(basis(b))) >= m]
            stats["filtered_pairs"] += len(left)*len(right)
            for ab, cd, k, x, z, hx, hz in codes(t, right, left):
                if 6*k < m:
                    continue
                stats["qualifying"] += 1
                rate = Fraction(k, 2*m)
                key = (m, index, ab, cd, k)
                weight = sampled(x, z, hx, hz)
                if rate >= Fraction(3, 28) and weight > 6:
                    v = short_logical(x, hz) or short_logical(z, hx)
                    if v:
                        weight = v.bit_count()
                    else:
                        assert rate == Fraction(3, 28) and weight == 8, (key, weight)
                        survivors.append(key)
                assert weight <= 10, (key, weight)
                hist[rate, weight] += 1
                weights[weight] += 1
        keys = "groups generated reduced_pairs filtered_pairs qualifying".split()
        print(m, *(stats[key] for key in keys), dict(sorted(weights.items())))
        total.update(stats)
    print("sum", *(total[key] for key in keys))
    for threshold in (Fraction(1, 12), Fraction(3, 28), Fraction(1, 9)):
        weights = Counter()
        for (rate, weight), n in hist.items():
            if rate >= threshold:
                weights[weight] += n
        print("rate >=", threshold, "count", sum(weights.values()),
              "witness weights", dict(sorted(weights.items())))
    assert sum(hist.values()) == total["qualifying"] == 560
    assert survivors
    print("d = 8 at rate >= 3/28, (m, table, ab, cd, k)", survivors)
    cyclic_example()


if __name__ == "__main__":
    main()
