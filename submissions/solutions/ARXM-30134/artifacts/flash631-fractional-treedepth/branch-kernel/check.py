"""Exact finite checks for the fractional packing branch reduction."""

from collections import Counter, deque
from fractions import Fraction
from itertools import combinations, permutations, product


def endpoint_tables(row_sum, k=3):
    """All k-by-k integer tables with every row and column summing to row_sum."""
    rows = [row for row in product(range(row_sum + 1), repeat=k)
            if sum(row) == row_sum]

    def fill(table, capacity):
        if len(table) == k - 1:
            yield (*table, capacity)
            return
        for row in rows:
            residual = tuple(a - b for a, b in zip(capacity, row))
            if min(residual) >= 0:
                yield from fill((*table, row), residual)

    return fill((), (row_sum,) * k)


def has_middle_matching(atoms, middle, row_sum):
    """Expand integer mass into atoms and match each to a middle colour slot."""
    slots = [c for c in middle for _ in range(row_sum)]
    owners = [None] * len(slots)

    def augment(atom, seen):
        for j, c in enumerate(slots):
            if j in seen or c in atoms[atom]:
                continue
            seen.add(j)
            if owners[j] is None or augment(owners[j], seen):
                owners[j] = atom
                return True
        return False

    return all(augment(atom, set()) for atom in range(len(atoms)))


def check_middle():
    total = rejected = dominated = 0
    left = (0, 1, 2)
    for overlap in range(4):
        right = (*range(overlap), *range(3, 6 - overlap))
        palette = sorted(set(left + right) | {6, 7, 8})
        for row_sum in (1, 2, 3):
            for table in endpoint_tables(row_sum):
                atoms = [(x, y) for i, x in enumerate(left)
                         for j, y in enumerate(right) for _ in range(table[i][j])]
                mass = Counter(atoms)
                hardest = has_middle_matching(atoms, left, row_sum)
                for middle in combinations(palette, 3):
                    actual = has_middle_matching(atoms, middle, row_sum)
                    shared = set(middle) & set(left) & set(right)
                    predicted = all(mass[a, b] + mass[b, a] <= row_sum
                                    for a, b in combinations(shared, 2))
                    assert actual == predicted
                    assert not hardest or actual
                    total += 1
                    rejected += not actual
                    dominated += hardest
    return total, rejected, dominated


def has_colour_flow(table, left, right):
    """Use integer capacities. Each endpoint slot maps to a blocked middle slot."""
    k = len(table)
    row_sum = sum(table[0])
    source, sink = 0, 1
    middle = tuple(range(2, k + 2))
    residual = [{} for _ in range(2 + k + k * k)]

    def add_edge(start, end, capacity):
        residual[start][end] = capacity
        residual[end][start] = 0

    for choice in middle:
        add_edge(choice, sink, row_sum)
    for x, y in product(range(k), repeat=2):
        mass = table[x][y]
        if not mass:
            continue
        atom = 2 + k + k * x + y
        add_edge(source, atom, mass)
        for i, choice in enumerate(middle):
            if i != left[x] and i != right[y]:
                add_edge(atom, choice, mass)

    flow = 0
    while flow < k * row_sum:
        previous = {source: None}
        queue = deque([source])
        while queue and sink not in previous:
            start = queue.popleft()
            for end, capacity in residual[start].items():
                if capacity and end not in previous:
                    previous[end] = start
                    queue.append(end)
        if sink not in previous:
            return False
        path = []
        end = sink
        while end != source:
            start = previous[end]
            path.append((start, end))
            end = start
        amount = min(residual[start][end] for start, end in path)
        for start, end in path:
            residual[start][end] -= amount
            residual[end][start] += amount
        flow += amount
    return True


def partial_matchings(k):
    for matching in product((None, *range(k)), repeat=k):
        occupied = [slot for slot in matching if slot is not None]
        if len(occupied) == len(set(occupied)):
            yield matching


def correspondence_flows(table, patterns):
    """Patterns map middle slots to right slots. The flow takes the inverse."""
    identity = tuple(range(len(table)))
    return {pattern: has_colour_flow(table, identity, tuple(map(pattern.index, identity)))
            for pattern in patterns}


def check_correspondence():
    patterns = tuple(permutations(range(3)))
    total = rejected = partial_total = partial_accepts_completion = 0
    partials = tuple(partial_matchings(3))
    completions = {matching: tuple(p for p in patterns
                                  if all(slot is None or slot == p[i]
                                         for i, slot in enumerate(matching)))
                   for matching in partials}
    assert len(partials) == 34
    assert all(completions.values())
    for row_sum in (1, 2, 3):
        for table in endpoint_tables(row_sum):
            flows = correspondence_flows(table, patterns)
            for p, actual in flows.items():
                predicted = all(table[a][p[b]] + table[b][p[a]] <= row_sum
                                for a, b in combinations(range(3), 2))
                assert actual == predicted
                total += 1
                rejected += not actual
            if row_sum > 2:
                continue
            # Direct flow on partial edges must accept every law accepted by a
            # completion. Renormalize a completed left edge by its permutation.
            for left, right in product(partials, repeat=2):
                actual = has_colour_flow(table, left, right)
                predicted = all(
                    sum(table[x][y] for x, y in product(range(3), repeat=2)
                        if {left[x], right[y]} == {a, b}) <= row_sum
                    for a, b in combinations(range(3), 2)
                )
                assert actual == predicted
                extendible_in_completion = any(
                    flows[tuple(right_full.index(c) for c in left_full)]
                    for left_full, right_full in product(completions[left], completions[right])
                )
                assert not extendible_in_completion or actual
                partial_total += 1
                partial_accepts_completion += extendible_in_completion
    return total, rejected, partial_total, partial_accepts_completion


def check_sharpness():
    table = ((13, 0, 12), (0, 13, 12), (12, 12, 1))
    transposition = (1, 0, 2)
    patterns = tuple(permutations(range(3)))
    assert all(sum(row) == 25 for row in table)
    assert all(sum(col) == 25 for col in zip(*table))
    assert tuple(max(table[a][p[b]] + table[b][p[a]]
                     for a, b in combinations(range(3), 2))
                 for p in patterns) == (24, 14, 26, 25, 25, 14)
    witnesses = set()
    for relabel in patterns:
        permuted = tuple(tuple(row[relabel.index(j)] for j in range(3)) for row in table)
        failed = {p for p, feasible in correspondence_flows(permuted, patterns).items()
                  if not feasible}
        expected = tuple(relabel[j] for j in transposition)
        assert failed == {expected}
        witnesses.update(failed)
    assert witnesses == set(patterns)
    return len(witnesses)


def check_convex_obstruction():
    """Each of four middle constraints is essential with D[0][0] >= 5/8."""
    base = ((5, 1, 2), (1, 4, 3), (2, 3, 3))
    patterns = {}
    for i, j in product((1, 2), repeat=2):
        patterns[i, j] = next(p for p in permutations(range(3))
                              if p[0] == j and p[i] == 0)
    assert len(set(patterns.values())) == 4
    checks = 0
    for i, j in product((1, 2), repeat=2):
        rows = (0, i, 3 - i)
        cols = (0, j, 3 - j)
        table = tuple(tuple(base[rows.index(a)][cols.index(b)] for b in range(3))
                      for a in range(3))
        assert all(sum(row) == 8 for row in table)
        assert all(sum(col) == 8 for col in zip(*table))
        assert table[0][0] == 5
        flows = correspondence_flows(table, patterns.values())
        assert {p for p, feasible in flows.items() if not feasible} == {patterns[i, j]}
        checks += 1
    return checks


def check_four_slots():
    patterns = tuple(permutations(range(4)))
    total = 0
    for row_sum in (1, 2):
        for table in endpoint_tables(row_sum, 4):
            flows = correspondence_flows(table, patterns)
            assert all(flows.values())
            total += len(flows)
    return total


def check_gluing():
    # Two boundary laws on the two sides of a cutvertex. Glue conditionally.
    tables = list(endpoint_tables(2))
    checks = 0
    for left, right in product(tables, repeat=2):
        joint = {(a, b, c): Fraction(left[a][b] * right[b][c], 12)
                 for a, b, c in product(range(3), repeat=3)}
        for a, b in product(range(3), repeat=2):
            assert sum(joint[a, b, c] for c in range(3)) == Fraction(left[a][b], 6)
            assert sum(joint[c, a, b] for c in range(3)) == Fraction(right[a][b], 6)
        checks += 1
    return checks


def check_threads():
    # The full identity cover suffices after relabelling along the path.
    # Check each endpoint atom has a bijection between its two residual lists.
    extensions = 0
    for x, y in product(range(3), repeat=2):
        a = tuple(i for i in range(3) if i != x)
        b = tuple(i for i in range(3) if i != y)
        assert any(all(i != j for i, j in zip(a, perm)) for perm in permutations(b))
        extensions += 1
    return extensions


def covers_have_complementary_pair(n, k, edges):
    """At k=1 or k=2, test the one colouring or a pair of complementary ones."""
    proper = {slots for slots in product(range(k), repeat=n)
              if all(slots[y] != matching[slots[x]] for x, y, matching in edges)}
    return any(tuple(k - 1 - i for i in slots) in proper for slots in proper)


def check_small_sizes():
    assert covers_have_complementary_pair(1, 1, ())
    assert not covers_have_complementary_pair(2, 1, ((0, 1, (0,)),))
    matchings = tuple(partial_matchings(2))
    for left in matchings:
        assert covers_have_complementary_pair(2, 2, ((0, 1, left),))
        for right in matchings:
            assert covers_have_complementary_pair(3, 2, ((0, 1, left), (1, 2, right)))
    for n in range(3, 9):
        lists = [(1, 2)] * n if n % 2 else [(1, 2)] * (n - 2) + [(1, 3), (2, 3)]
        edges = []
        for x, a in enumerate(lists):
            y = (x + 1) % n
            b = lists[y]
            edges.append((x, y, tuple(b.index(c) if c in b else None for c in a)))
        assert not covers_have_complementary_pair(n, 2, edges)
    return 2, len(matchings) + len(matchings) ** 2, 6


def check_tiny_cycle_extensions():
    """Test all full covers of triangles and squares up to path relabelling."""
    slots = (0, 1, 2)
    subsets = tuple(combinations(slots, 2))
    checked = 0
    for n in (3, 4):
        for closing in permutations(slots):
            law = Counter()
            # All edges along the path 0,...,n-1 have identity matchings.
            # The closing edge maps the root's slot x to closing[x].
            for x in slots:
                first = tuple(i for i in slots if i != x)
                last = tuple(i for i in slots if i != closing[x])
                for internal in product(subsets, repeat=n - 3):
                    residual = [first, *internal, last]
                    for idx in range(1, n - 1):
                        residual[idx] = next(ordered for ordered in permutations(residual[idx])
                                             if all(a != b for a, b in zip(residual[idx - 1], ordered)))
                    for path in zip(*residual):
                        law[(x, *path)] += Fraction(1, 6 * len(subsets) ** (n - 3))
            assert sum(law.values()) == 1
            for colour in law:
                assert all(a != b for a, b in zip(colour, colour[1:]))
                assert colour[-1] != closing[colour[0]]
            for idx, slot in product(range(n), slots):
                assert sum(mass for colour, mass in law.items() if colour[idx] == slot) == Fraction(1, 3)
            checked += 1
    return checked


if __name__ == "__main__":
    total, rejected, dominated = check_middle()
    print(f"list matching and inequality comparisons: {total}")
    print(f"infeasible list cases: {rejected}")
    print(f"list extensions when the representative packs: {dominated}")
    total, rejected, partial_total, partial_accepts_completion = check_correspondence()
    print(f"three-slot correspondence flow and inequality comparisons: {total}")
    print(f"infeasible three-slot correspondence cases: {rejected}")
    print(f"partial correspondence flow and inequality comparisons: {partial_total}")
    print(f"partial covers verified when a completion extends: {partial_accepts_completion}")
    print(f"permutation patterns with a unique failing law: {check_sharpness()}")
    print(f"convex obstruction witnesses with one constraint omitted: {check_convex_obstruction()}")
    print(f"four-slot correspondence flows: {check_four_slots()}")
    print(f"exact cutvertex gluings: {check_gluing()}")
    print(f"length-three endpoint atoms: {check_threads()}")
    one, forests, cycles = check_small_sizes()
    print(f"one-slot cases: {one}")
    print(f"two-slot path covers with complementary colourings: {forests}")
    print(f"two-list cycle witnesses without complementary colourings: {cycles}")
    print(f"three-slot triangle and square extensions: {check_tiny_cycle_extensions()}")
