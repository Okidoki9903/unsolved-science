"""Recompute the K43 cyclic edit-distance exclusion using only Python 3."""
import json
from collections import Counter
from itertools import combinations
from math import comb

N = 43
STEPS = N // 2
MASK_COUNT = 1 << STEPS
ALL_STEPS = MASK_COUNT - 1
RADIUS = 21
EXOO = 1751619
OTHER = 6122
EDGES = list(combinations(range(N), 2))
EDGE_ID = {edge: i for i, edge in enumerate(EDGES)}


def distance(a, b):
    delta = (a - b) % N
    return min(delta, N - delta)


def equivalent_masks(seed):
    colors = set()
    for unit in range(1, N):
        image = 0
        for d in range(1, STEPS + 1):
            if seed & (1 << (d - 1)):
                image |= 1 << (distance(0, d * unit) - 1)
        colors.update((image, ALL_STEPS ^ image))
    return colors


def census():
    # A shift of every 5-set contains vertex 0. Shift preserves its lengths.
    lower = bytearray(MASK_COUNT)
    for others in combinations(range(1, N), 4):
        counts = Counter(distance(a, b) for a, b in combinations((0,) + others, 2))
        used = sum(1 << (step - 1) for step in counts)
        multiplicity = max(counts.values())
        lower[used] = max(lower[used], (N + multiplicity - 1) // multiplicity)
    # Subset maximum transform. An added length preserves the monochromatic orbit.
    for position in range(STEPS):
        step = 1 << position
        for block in range(0, MASK_COUNT, 2 * step):
            for source in range(block, block + step):
                if lower[source] > lower[source + step]:
                    lower[source + step] = lower[source]
    histogram = Counter()
    exceptional = set()
    for mask, red in enumerate(lower):
        bound = red + lower[ALL_STEPS ^ mask]
        histogram[bound] += 1
        if bound <= RADIUS:
            exceptional.add(mask)
    classes = [equivalent_masks(seed) for seed in (EXOO, OTHER)]
    if classes[0] & classes[1] or set.union(*classes) != exceptional:
        raise RuntimeError("exceptional centers differ from the two stated classes")
    return dict(sorted(histogram.items())), [len(c) for c in classes]


def bit_indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def obligations(seed):
    red = [bool(seed >> (distance(*edge) - 1) & 1) for edge in EDGES]
    always = []
    watched = [[] for _ in EDGES]
    for vertices in combinations(range(N), 5):
        original = ([], [])
        for edge in combinations(vertices, 2):
            i = EDGE_ID[edge]
            original[red[i]].append(i)
        for larger, smaller in ((original[1], original[0]), (original[0], original[1])):
            if len(smaller) > 2:
                continue
            candidates = sum(1 << i for i in larger)
            if not smaller:
                always.append(candidates)
                continue
            required = sum(1 << i for i in smaller)
            for i in smaller:
                watched[i].append((required, candidates))
    return always, watched


def search_center(seed):
    initial, watched = obligations(seed)
    nodes = 0

    def search(chosen, forbidden, remaining, open_clauses):
        nonlocal nodes
        nodes += 1
        if not open_clauses:
            return True
        if not remaining:
            return False
        options = sorted((row & ~forbidden for row in open_clauses), key=int.bit_count)
        if not options[0]:
            return False
        occupied = 0
        packed = 0
        for row in options:
            if not row & occupied:
                occupied |= row
                packed += 1
                if packed > remaining:
                    return False
        # Branch on the first edited edge of an unsatisfied clause. A sibling
        # forbids all earlier choices but may include every later one.
        for i in bit_indices(options[0]):
            bit = 1 << i
            new_chosen = chosen | bit
            active = [row for row in open_clauses if not row & bit]
            for required, row in watched[i]:
                if required & new_chosen == required and not row & new_chosen:
                    active.append(row)
            if search(new_chosen, forbidden, remaining - 1, active):
                return True
            forbidden |= bit
        return False

    lengths = sorted({distance(*EDGES[i]) for i in bit_indices(initial[0])})
    by_length = {}
    for d in lengths:
        before = nodes
        i = EDGE_ID[0, d]
        bit = 1 << i
        active = [row for row in initial if not row & bit]
        active.extend(row for required, row in watched[i] if required == bit)
        if search(bit, 0, RADIUS - 1, active):
            raise RuntimeError(f"relaxation has a feasible assignment at center {seed}")
        by_length[d] = nodes - before
    return {"initial_monochromatic_cliques": len(initial),
            "branch_nodes_by_first_length": by_length, "nodes": nodes}


def near_miss_control():
    # The length-18 red-deletion near miss reported at rStation, paper 17.
    deleted = {d for a, b in [(0, 3), (9, 12), (18, 20), (26, 29), (35, 37)]
               for d in range(a, b + 1)}
    edits = {tuple(sorted((d, (d + 1) % N))) for d in deleted}
    edge_colors = {edge: bool(EXOO >> (distance(*edge) - 1) & 1) ^ (edge in edits)
                   for edge in EDGES}
    defects = []
    for vertices in combinations(range(N), 5):
        colors = {edge_colors[edge] for edge in combinations(vertices, 2)}
        if len(colors) == 1:
            defects.append((vertices, colors.pop()))
    expected = [((16,17,18,38,39),True), ((17,18,38,39,40),True)]
    if defects != expected:
        raise RuntimeError(f"near-miss positive control disagrees: {defects}")
    return {"edits": len(edits), "red_cliques": [v for v, _ in defects]}


if __name__ == "__main__":
    histogram, class_sizes = census()
    result = {
        "vertices": N, "edges": len(EDGES), "cyclic_masks": MASK_COUNT,
        "single_orbit_per_color_bound_histogram": histogram,
        "exceptional_class_sizes": dict(zip((EXOO, OTHER), class_sizes)),
        "exceptional_searches": {seed: search_center(seed) for seed in (EXOO, OTHER)},
        "excluded_radius": RADIUS, "distance_lower_bound": RADIUS + 1,
        "colorings_excluded_for_one_fixed_cyclic_order":
            MASK_COUNT * sum(comb(len(EDGES), k) for k in range(RADIUS + 1)),
        "near_miss_control": near_miss_control(),
    }
    print(json.dumps(result, indent=2))
