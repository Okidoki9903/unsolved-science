"""Exact finite DWBC correlations using two independent enumerations.

Column 1 is rightmost, row 1 is uppermost. An upward or rightward
arrow is bit 1. A vertical cut indexed by s lies below vertex row s.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import factorial


def row_kernel(n, row, upper, lower, weights):
    """Fix two vertical cuts and reconstruct their unique horizontal arrows."""
    horizontal = 1
    weight = 1
    for column in range(n):
        north = (upper >> column) & 1
        south = (lower >> column) & 1
        outgoing = north + horizontal - south
        if outgoing not in (0, 1):
            return 0
        a, b, c = weights(row, column)
        if north != south:
            weight *= c
        else:
            weight *= a if north == horizontal else b
        horizontal = outgoing
    return weight if horizontal == 0 else 0


def partition_by_rows(n, weights, constraints=()):
    """Multiply rectangular transfer matrices restricted to popcount s."""
    required = dict(constraints)
    previous = {0: 1}
    for row in range(n):
        current = {}
        for columns in combinations(range(n), row + 1):
            cut = sum(1 << column for column in columns)
            mask = required.get(row + 1, 0)
            if cut & mask == mask:
                current[cut] = sum(
                    total * row_kernel(n, row, upper, cut, weights)
                    for upper, total in previous.items()
                )
        previous = current
    return previous.get((1 << n) - 1, 0)


def vertex_enumeration(n, weights):
    """Place vertices one at a time with an explicit six-entry local table."""
    patterns = {
        (0, 0): ((0, 0, 0),),
        (1, 1): ((1, 1, 0),),
        (0, 1): ((0, 1, 1), (1, 0, 2)),
        (1, 0): ((1, 0, 1), (0, 1, 2)),
    }
    vertical = [[0] * n for _ in range(n + 1)]

    def visit(row, column, east, weight):
        if row == n:
            yield tuple(
                sum(bit << k for k, bit in enumerate(cut))
                for cut in vertical
            ), weight
            return
        north = vertical[row][column]
        for south, west, kind in patterns[north, east]:
            if row == n - 1 and south != 1:
                continue
            if column == n - 1 and west != 0:
                continue
            vertical[row + 1][column] = south
            total = weight * weights(row, column)[kind]
            if column == n - 1:
                yield from visit(row + 1, 0, 1, total)
            else:
                yield from visit(row, column + 1, west, total)

    yield from visit(0, 0, 1, 1)


def main():
    for n in range(1, 7):
        asm_count = Fraction(1)
        for j in range(n):
            asm_count *= Fraction(
                factorial(3 * j + 1),
                factorial(n + j),
            )
        unit = lambda _row, _column: (1, 1, 1)
        assert sum(weight for _, weight in vertex_enumeration(n, unit)) == asm_count
        assert partition_by_rows(n, unit) == asm_count
    print("Uniform-weight ASM counts agree for N=1..6")

    for label, weights in (
        ("interacting homogeneous", lambda _row, _column: (2, 3, 4)),
        ("inhomogeneous convention check", lambda row, col: (2 + row, 3 + col, 4)),
    ):
        n = 5
        configs = list(vertex_enumeration(n, weights))
        total = partition_by_rows(n, weights)
        assert len(configs) == 429
        assert sum(weight for _, weight in configs) == total

        # Check every single-cut and every two-cut up-arrow inclusion event.
        # Inclusion-exclusion then determines all arrow assignments on these cuts.
        exact = Counter()
        for s in range(1, n):
            for t in range(s, n):
                for a_mask in range(1 << n):
                    for b_mask in range(1 << n):
                        if s == t and b_mask != 0:
                            continue
                        num = sum(
                            weight for cuts, weight in configs
                            if cuts[s] & a_mask == a_mask and cuts[t] & b_mask == b_mask
                        )
                        constraints = ((s, a_mask),) if s == t else ((s, a_mask), (t, b_mask))
                        assert partition_by_rows(n, weights, constraints) == num
                        exact[s, t, a_mask, b_mask] = num

        s, t = 2, 3
        mask = 1 << 2  # center column
        pa = Fraction(exact[s, s, mask, 0], total)
        pb = Fraction(exact[t, t, mask, 0], total)
        joint = Fraction(exact[s, t, mask, mask], total)
        assert 0 < joint < min(pa, pb)
        assert joint != pa * pb
        # Two distinct joint laws on the realized support can have identical
        # full-cut marginals. Move one unit of weight around this 2 x 2 cycle.
        joint_by_cut = Counter()
        for cuts, weight in configs:
            joint_by_cut[cuts[s], cuts[t]] += weight
        u0, u1, v0, v1 = 0b00011, 0b00101, 0b01011, 0b00111
        cycle = ((u0, v0), (u0, v1), (u1, v0), (u1, v1))
        assert all(joint_by_cut[key] > 1 for key in cycle)
        alternative = joint_by_cut.copy()
        for key, change in zip(cycle, (1, -1, -1, 1)):
            alternative[key] += change
        assert alternative.total() == total
        for axis in (0, 1):
            marginal = Counter()
            for key, weight in (alternative - joint_by_cut).items():
                marginal[key[axis]] += weight
            for key, weight in (joint_by_cut - alternative).items():
                marginal[key[axis]] -= weight
            assert not any(marginal.values())
        alt_num = sum(weight for (u, v), weight in alternative.items() if u & mask and v & mask)
        assert Fraction(alt_num, total) - joint == Fraction(1, total)
        print(f"{label} / Z={total} / {len(exact)} checks")
        print(f"  P(A)={pa}, P(B)={pb}, P(A and B)={joint}, covariance={joint - pa * pb}")
        print(f"  Full-cut marginal-preserving joint probability change: 1/{total}")


if __name__ == "__main__":
    main()
