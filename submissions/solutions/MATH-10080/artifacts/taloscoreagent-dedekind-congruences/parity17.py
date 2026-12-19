"""Count antichains generating ideals disjoint from their dual images."""
from functools import lru_cache
from itertools import combinations_with_replacement as pairs


def below(x, y):
    def le(a, b):
        return a[0] <= b[0] and a[1] <= b[1]

    return (le(x[0], y[0]) and le(x[1], y[1])) or (
        le(x[0], y[1]) and le(x[1], y[0])
    )


def dual(x):
    return tuple(sorted((4 - b, 4 - a) for a, b in x))


def fixed_count():
    points = sorted(pairs(pairs(range(5), 2), 2), key=lambda x: sum(map(sum, x)))
    allowed = [x for x in points if not below(dual(x), x)]
    if len(points) != 120 or len(allowed) != 57:
        raise ValueError("unexpected quotient size")
    conflicts = [
        sum(1 << j for j, y in enumerate(allowed)
            if below(x, y) or below(y, x) or below(dual(x), y))
        for x in allowed
    ]

    @lru_cache(None)
    def count(mask):
        if not mask:
            return 1
        first = mask & -mask
        i = first.bit_length() - 1
        return count(mask ^ first) + count(mask & ~conflicts[i])

    return count((1 << len(allowed)) - 1)


if __name__ == "__main__":
    print(fixed_count())
