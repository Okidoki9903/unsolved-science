"""Check the block-local sunflower characterization and both sharp examples."""

import json
from itertools import combinations, product
from pathlib import Path


def full_products(edges):
    return [
        ((u, a), (v, b))
        for u, v in edges
        for a, b in product(range(3), repeat=2)
    ]


def physical_set(descriptor):
    return sum(
        1 << (3 * block + point)
        for block, omitted in descriptor
        for point in range(3)
        if point != omitted
    )


def is_sunflower(sets):
    first, second, third = sets
    return first & second == first & third == second & third


def block_condition(triple):
    types = [frozenset(block for block, _ in descriptor) for descriptor in triple]
    if len(set(types)) != 3:
        return False, False
    if all(not a & b for a, b in combinations(types, 2)):
        return True, False
    common = types[0] & types[1] & types[2]
    if not common:
        return False, False
    center = next(iter(common))
    omissions = [dict(descriptor)[center] for descriptor in triple]
    return False, len(set(omissions)) == 1


def block_products_for_example(edges):
    descriptors = full_products(edges)
    masks = [physical_set(descriptor) for descriptor in descriptors]
    assert len(set(masks)) == len(descriptors)
    assert all(mask.bit_count() == 4 for mask in masks)
    assert not any(is_sunflower(triple) for triple in combinations(masks, 3))
    return {
        "block_graph": [list(edge) for edge in edges],
        "size": len(masks),
        "triples_checked": len(list(combinations(masks, 3))),
    }


def result():
    candidates = full_products(combinations(range(6), 2))
    masks = [physical_set(candidate) for candidate in candidates]
    counts = {"triples": 0, "empty_kernel_matchings": 0, "pair_sharing_stars": 0}
    for indices in combinations(range(len(candidates)), 3):
        triple = tuple(candidates[i] for i in indices)
        disjoint, star = block_condition(triple)
        direct = is_sunflower(tuple(masks[i] for i in indices))
        assert direct == (disjoint or star)
        counts["triples"] += 1
        counts["empty_kernel_matchings"] += int(disjoint)
        counts["pair_sharing_stars"] += int(star)
    disjoint_triangles = list(combinations(range(3), 2)) + list(combinations(range(3, 6), 2))
    cycle = [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)]
    return {
        "local_check": counts,
        "two_triangles": block_products_for_example(disjoint_triangles),
        "five_cycle": block_products_for_example(cycle),
    }


if __name__ == "__main__":
    expected = Path(__file__).with_name("results.json")
    assert result() == json.loads(expected.read_text(encoding="utf-8"))
    print("PASS: local sunflower rules and 54-set and 45-set examples")
