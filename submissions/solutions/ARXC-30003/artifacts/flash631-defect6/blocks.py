"""Configurations for clique-partition automata with total defect six."""

from itertools import accumulate, combinations, groupby, product


def _mask(vertices):
    return sum(1 << vertex for vertex in vertices)


def _marked_choices(size):
    for count in range(1, size):
        # Put the marked vertices first among the nonroots. The choice is then
        # the root, the first marked vertex, or the first unmarked nonroot.
        yield count, 0
        yield count, 1
        if count + 1 < size:
            yield count, count + 1


def _unmarked_switches(blocks):
    choices = []
    for size, group in groupby(blocks, key=len):
        group = tuple(group)
        counts = range(len(group) + 1) if size > 1 else range(1)
        choices.append(
            tuple(
                _mask(block[int(index < count)] for index, block in enumerate(group))
                for count in counts
            )
        )
    for parts in product(*choices):
        yield sum(parts)


def configs(sizes):
    """Yield one (blocks, A, B, switch) per orbit for sorted clique sizes.

    Each block has consecutive vertices and its first vertex is its root.
    A, B, and switch are vertex masks. A zero B denotes the singleton A
    condition. A nonzero B denotes the condition of meeting both masks or
    neither. In both cases the switch is a transversal distinct from the roots.
    """
    cuts = (0, *accumulate(sizes))
    blocks = tuple(tuple(range(start, stop)) for start, stop in zip(cuts, cuts[1:]))
    roots = _mask(block[0] for block in blocks)
    groups = tuple(tuple(group) for size, group in groupby(blocks, key=len) if size > 1)

    for i, group in enumerate(groups):
        left = group[0]
        singleton = 1 << left[1]
        if len(left) > 2:
            switch = roots ^ _mask((left[0], left[2]))
            yield blocks, singleton, 0, switch
        for j, other_group in enumerate(groups):
            offset = int(i == j)
            if offset < len(other_group):
                other = other_group[offset]
                switch = roots ^ _mask((other[0], other[1]))
                yield blocks, singleton, 0, switch

        for j in range(i, len(groups)):
            other_group = groups[j]
            same_size = i == j
            if same_size and len(other_group) < 2:
                continue
            right = other_group[int(same_size)]
            unmarked = tuple(
                _unmarked_switches(
                    block for block in blocks if block not in (left, right)
                )
            )
            for a_choice, b_choice in product(
                _marked_choices(len(left)), _marked_choices(len(right))
            ):
                # The block sizes order A and B unless their sizes agree.
                if same_size and a_choice > b_choice:
                    continue
                a_count, a_pick = a_choice
                b_count, b_pick = b_choice
                if (a_pick == 1) != (b_pick == 1):
                    continue
                a = _mask(left[1 : a_count + 1])
                b = _mask(right[1 : b_count + 1])
                marked_switch = _mask((left[a_pick], right[b_pick]))
                for part in unmarked:
                    switch = marked_switch | part
                    if switch != roots:
                        yield blocks, a, b, switch


def _orbit_key(blocks, a, b, switch):
    # Each nonroot permutation preserves the numbers in A and B and the
    # membership of the selected vertex. Sorting forgets equal-size block names.
    letters = ((a, b), (b, a)) if b else ((a, b),)
    return min(
        tuple(
            sorted(
                (
                    len(block),
                    (left & _mask(block)).bit_count(),
                    (right & _mask(block)).bit_count(),
                    bool(switch & (1 << block[0])),
                    bool(switch & left & _mask(block)),
                    bool(switch & right & _mask(block)),
                )
                for block in blocks
            )
        )
        for left, right in letters
    )


def check_configs(sizes):
    blocks = tuple(
        tuple(range(sum(sizes[:i]), sum(sizes[: i + 1]))) for i in range(len(sizes))
    )
    roots = _mask(block[0] for block in blocks)
    transversal_masks = {_mask(vertices) for vertices in product(*blocks)} - {roots}
    literal = set()
    for switch in transversal_masks:
        if (switch & roots).bit_count() == len(blocks) - 1:
            for block in blocks:
                for a_vertex in block[1:]:
                    a = 1 << a_vertex
                    if not a & switch:
                        literal.add((a, 0, switch))
    subsets = [
        tuple(
            _mask(subset)
            for k in range(1, len(block))
            for subset in combinations(block[1:], k)
        )
        for block in blocks
    ]
    for left, right in combinations(subsets, 2):
        for a, b, switch in product(left, right, transversal_masks):
            if bool(a & switch) == bool(b & switch):
                literal.add((a, b, switch))
                literal.add((b, a, switch))

    expected = {_orbit_key(blocks, *entry) for entry in literal}
    actual = set()
    for actual_blocks, a, b, switch in configs(sizes):
        if actual_blocks != blocks:
            raise RuntimeError(sizes)
        if (a, b, switch) not in literal:
            raise RuntimeError((sizes, a, b, switch))
        key = _orbit_key(blocks, a, b, switch)
        if key in actual:
            raise RuntimeError((sizes, key))
        actual.add(key)
    if actual != expected:
        raise RuntimeError((sizes, expected - actual, actual - expected))
    return len(actual)
