"""Compute the forcing winners independently of the C++ permutation census."""

from itertools import product


def cayley_table(elements, multiply):
    index = {element: position for position, element in enumerate(elements)}
    return tuple(tuple(index[multiply(x, y)] for y in elements) for x in elements)


def abelian(*factors):
    elements = tuple(product(*(range(modulus) for modulus in factors)))

    def add(x, y):
        return tuple((u + v) % modulus for u, v, modulus in zip(x, y, factors))

    return cayley_table(elements, add)


def dihedral(n):
    elements = tuple(product(range(2), range(n)))

    def multiply(x, y):
        reflection, rotation = x
        other_reflection, other_rotation = y
        return reflection ^ other_reflection, (rotation + (-1)**reflection * other_rotation) % n

    return cayley_table(elements, multiply)


def quaternion():
    # Coordinates (i, j, s) denote (-1)^s I^i J^j.
    elements = tuple(product(range(2), repeat=3))

    def multiply(x, y):
        i, j, s = x
        a, b, t = y
        sign = (s + t + j * a + i * a + j * b) % 2
        return i ^ a, j ^ b, sign

    return cayley_table(elements, multiply)


def round_points(table, play):
    scores = [0, 0, 0]
    owner = {element: turn % 3 for turn, element in enumerate(play)}
    for start in range(0, len(play), 3):
        value = 0
        for element in play[start:start + 3]:
            value = table[value][element]
        scores[owner[value]] += 1
    return scores, owner[0]


def leaf_winners(table, policy, play):
    scores, identity_owner = round_points(table, play)
    maximum = max(scores)
    leaders = [i for i, points in enumerate(scores) if points == maximum]
    if len(leaders) == 1:
        return 1 << leaders[0]
    if policy == "inclusive":
        return (1 << identity_owner) | sum(1 << i for i in leaders)
    if policy == "any-identity" or identity_owner in leaders:
        return 1 << identity_owner
    return 0


def can_force(table, target, policy, play, free):
    if not free:
        return bool(leaf_winners(table, policy, play) & (1 << target))
    children = (can_force(table, target, policy, play + (element,),
                          free[:i] + free[i + 1:])
                for i, element in enumerate(free))
    return (any if len(play) % 3 == target else all)(children)


def root_mask(table, policy):
    free = tuple(range(len(table)))
    return sum(1 << target for target in range(3)
               if can_force(table, target, policy, (), free))


def check_source_examples():
    table = abelian(10)
    assert round_points(table, (0, 4, 5, 9, 2, 3, 1, 7, 6, 8)) == ([2, 2, 0], 0)
    table = abelian(9)
    assert round_points(table, (0, 1, 3, 4, 7, 8, 2, 5, 6)) == ([2, 1, 0], 0)
    for a, b, c in ((3, 5, 6), (4, 3, 5), (5, 3, 4),
                    (6, 3, 4), (7, 3, 4), (8, 4, 7)):
        play = (0, 1, 2, a, b, c)
        remaining = [x for x in range(9) if x not in play]
        for first in remaining:
            last_two = tuple(x for x in remaining if x != first)
            assert not leaf_winners(table, "inclusive", play + (first,) + last_two) & 1


def main():
    groups = (
        ("C1", abelian(1)), ("C2", abelian(2)), ("C3", abelian(3)),
        ("C4", abelian(4)), ("C2xC2", abelian(2, 2)), ("C5", abelian(5)),
        ("C6", abelian(6)), ("S3", dihedral(3)), ("C7", abelian(7)),
        ("C8", abelian(8)), ("C2xC4", abelian(2, 4)), ("C2xC2xC2", abelian(2, 2, 2)),
        ("D4", dihedral(4)), ("Q8", quaternion()), ("C9", abelian(9)),
        ("C3xC3", abelian(3, 3)), ("C10", abelian(10)), ("D5", dihedral(5)),
    )
    expected = {
        "C1": (1, 1, 1), "C2": (1, 1, 1), "C3": (1, 1, 1), "C4": (1, 1, 1),
        "C2xC2": (1, 1, 1), "C5": (1, 1, 1), "C6": (1, 1, 3), "S3": (1, 1, 3),
        "C7": (1, 1, 1), "C8": (0, 0, 0), "C2xC4": (0, 0, 0),
        "C2xC2xC2": (1, 1, 1), "D4": (0, 0, 1), "Q8": (0, 0, 1), "C9": (0, 0, 0),
        "C3xC3": (0, 0, 0), "C10": (1, 1, 1), "D5": (1, 1, 1),
    }
    check_source_examples()
    for name, table in groups:
        result = tuple(root_mask(table, policy)
                       for policy in ("leader-identity", "any-identity", "inclusive"))
        assert result == expected[name], (name, result)
        print(name, *result)


if __name__ == "__main__":
    main()
