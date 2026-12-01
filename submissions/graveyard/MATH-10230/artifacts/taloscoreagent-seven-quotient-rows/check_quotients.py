"""Exact partial equitable-quotient search, using only Python's standard library."""
from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement, permutations, product
from math import isqrt


@lru_cache(None)
def tails(length, total, squares):
    """All ordered nonnegative integer tuples with the specified first two moments."""
    if length == 0:
        return [()] if total == squares == 0 else []
    if total < 0 or squares < 0 or total * total > length * squares or squares > total * total:
        return []
    return [
        (x,) + tail
        for x in range(min(total, isqrt(squares)) + 1)
        for tail in tails(length - 1, total - x, squares - x * x)
    ]


def compatible(rows, cell_size, degree, lam, mu):
    """Direct check of the rectangular system, independently of the search."""
    for i, row in enumerate(rows):
        if any(x < 0 or x > cell_size for x in row) or sum(row) != degree or row[i] % 2:
            return False
        for j, other in enumerate(rows):
            if row[j] != other[i]:
                return False
            expected = mu * cell_size + (lam - mu) * row[j] + (degree - mu) * (i == j)
            if sum(x * y for x, y in zip(row, other)) != expected:
                return False
    return True


def complete_diagonal(diagonal, cell_size, degree, lam, mu):
    """The entries marked None are the untested columns. They have no rows."""
    order = len(diagonal)
    rows = []
    complete = []
    depths = Counter()

    def visit():
        i = len(rows)
        depths[i] += 1
        if i == order or diagonal[i] is None:
            result = tuple(rows)
            assert compatible(result, cell_size, degree, lam, mu)
            complete.append(result)
            return
        prefix = tuple(row[i] for row in rows) + (diagonal[i],)
        square_target = degree - mu + cell_size * mu + (lam - mu) * diagonal[i]
        options = tails(order - i - 1, degree - sum(prefix), square_target - sum(x*x for x in prefix))

        # Indices in one group can be interchanged without changing the prefix.
        # The None marker keeps free columns distinct from every active group.
        previous = {}
        ordered = []
        for j in range(i + 1, order):
            key = (diagonal[j],) + tuple(row[j] for row in rows)
            if key in previous:
                ordered.append((previous[key] - i - 1, j - i - 1))
            previous[key] = j

        for tail in options:
            if any(x > cell_size for x in tail) or any(tail[a] > tail[b] for a, b in ordered):
                continue
            candidate = prefix + tail
            if all(sum(x*y for x, y in zip(candidate, row)) ==
                   mu * cell_size + (lam - mu) * candidate[j] for j, row in enumerate(rows)):
                rows.append(candidate)
                visit()
                rows.pop()

    visit()
    return complete, depths


def search(order, active, cell_size, degree, lam, mu):
    # For an odd-size cell the internal regular graph has even degree. Its simple
    # graph diagonal is at most cell_size-1 and cannot exceed its squared row norm.
    diagonals = [
        d for d in range(0, min(degree, cell_size - 1) + 1, 2)
        if d*d <= degree - mu + cell_size * mu + (lam - mu) * d
    ]
    assert cell_size % 2
    all_rows, all_depths = [], Counter()
    for values in combinations_with_replacement(diagonals, active):
        diagonal = values[::-1] + (None,) * (order - active)
        rows, depths = complete_diagonal(diagonal, cell_size, degree, lam, mu)
        all_rows.extend(rows)
        all_depths.update(depths)
    return all_rows, all_depths


def calibration():
    # Compare every orbit of partial solutions for the 3x3 rook-graph parameters
    # against a direct rectangular search without ordering or pruning.
    for active in range(1, 4):
        row_options = [r for r in product(range(4), repeat=3) if sum(r) == 4]
        direct = {r for r in product(row_options, repeat=active) if compatible(r, 3, 4, 1, 2)}
        found, _ = search(3, active, 3, 4, 1, 2)
        expanded = {
            tuple(tuple(rows[i][j] for j in active_perm + free_perm) for i in active_perm)
            for rows in found
            for active_perm in permutations(range(active))
            for free_perm in permutations(range(active, 3))
        }
        assert expanded == direct
        if active == 3:
            assert ((2, 1, 1), (1, 2, 1), (1, 1, 2)) in direct
            assert ((0, 2, 2), (2, 0, 2), (2, 2, 0)) in direct
        print(f"Rook control with {active} active rows: {len(direct)} labeled systems")


def main():
    calibration()
    for active in (7, 8):
        rows, depths = search(9, active, 11, 14, 1, 2)
        print(f"99-graph, {active} active rows: {len(rows)} retained systems")
        print("  Prefix counts, from zero rows:", [depths[d] for d in range(active + 1)])
        if active == 7:
            witness = tuple(tuple(4 if i == j else 1 if j < 7 else 2 for j in range(9))
                            for i in range(7))
            assert witness in rows
        else:
            assert rows == []


if __name__ == "__main__":
    main()
