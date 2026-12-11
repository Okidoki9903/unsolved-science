"""Independently replay the two-row certificate using literal edge labels.

The local table enumerates the nine labels of a claw, including its six
strand ends. A product row is the set of attainable outgoing triples.
The only pruning rule uses a pair of distinct starting states whose rows
share all but at most one outgoing state. Every reverse suffix preserves
at least two states, so its preimage of the paired seam endpoints meets
that common neighborhood. Products are otherwise deduplicated by exact
equality at a fixed boundary total. An empty frontier after four claws
therefore covers all words with a nonzero first boundary and length >= 4.
"""

from functools import lru_cache
from itertools import combinations, permutations, product
import json
from random import Random


TRIPLES = tuple(product(range(1, 4), repeat=3))
LETTERS = tuple(product(range(4), repeat=4))


def replay(group):
    def add(x, y):
        return x ^ y if group == "V4" else (x + y) % 4

    def subtract(x, y):
        return x ^ y if group == "V4" else (x - y) % 4

    def group_sum(values):
        total = 0
        for value in values:
            total = add(total, value)
        return total

    strata = tuple(tuple(t for t in TRIPLES if group_sum(t) == s) for s in range(4))
    totals = {boundary: group_sum(boundary) for boundary in LETTERS}
    local = {(s, boundary): {x: set() for x in layer}
             for s, layer in enumerate(strata) for boundary in LETTERS}
    for incoming, outgoing, spokes in product(TRIPLES, repeat=3):
        # Spokes point from the leaves to the center. Boundaries are
        # outgoing minus incoming, so center = -sum(spokes).
        leaves = tuple(subtract(add(y, z), x) for x, y, z in zip(incoming, outgoing, spokes))
        boundary = (subtract(0, group_sum(spokes)),) + leaves
        local[group_sum(incoming), boundary][incoming].add(outgoing)

    pairs_checked = 0
    for (start, boundary), rows in local.items():
        end = add(start, totals[boundary])
        reverse = tuple(subtract(0, value) for value in boundary)
        if any(y not in strata[end] or x not in local[end, reverse][y]
               for x, outputs in rows.items() for y in outputs):
            raise ValueError(f"Inconsistent sum or reversal in {group}")
        for a, b in combinations(rows.values(), 2):
            if len(a | b) < 2:
                raise ValueError(f"A two-state image shrinks in {group}")
            pairs_checked += 1

    @lru_cache(maxsize=120_000)
    def image(start, boundary, middle):
        rows = local[start, boundary]
        return frozenset().union(*(rows[x] for x in middle))

    @lru_cache(maxsize=100_000)
    def covers_suffix(size, rows):
        return any(len(a & b) >= size - 1 for a, b in combinations(rows, 2))

    identity = tuple(tuple(frozenset((x,)) for x in layer) for layer in strata)
    frontier = {(0, identity)}
    counts = []
    for depth in range(4):
        following = set()
        choices = LETTERS[1:] if depth == 0 else LETTERS
        for accumulated, blocks in frontier:
            for boundary in choices:
                target = add(accumulated, totals[boundary])
                extended = []
                for s, rows in enumerate(blocks):
                    new_rows = tuple(image(add(s, accumulated), boundary, row) for row in rows)
                    if covers_suffix(len(strata[add(s, target)]), new_rows):
                        break
                    extended.append(new_rows)
                else:
                    following.add((target, tuple(extended)))
        frontier = following
        counts.append(len(frontier))

    def ring_product(boundaries):
        blocks = identity
        accumulated = 0
        for boundary in boundaries:
            blocks = tuple(tuple(image(add(s, accumulated), boundary, row) for row in rows)
                           for s, rows in enumerate(blocks))
            accumulated = add(accumulated, totals[boundary])
        if accumulated:
            raise ValueError("Ring boundary total must be zero")
        return blocks

    def closes(blocks, seam):
        # A seam edge from final strand i enters first strand seam[i].
        return any(tuple(x[i] for i in seam) in row
                   for layer, rows in zip(strata, blocks) for x, row in zip(layer, rows))

    rng = Random(30137)
    seam_checks = 0
    for length in (4, 5, 7):
        for _ in range(16):
            boundaries = [(0, 0, 0, 0), rng.choice(LETTERS[1:])]
            boundaries.extend(rng.choices(LETTERS, k=length - 3))
            total = group_sum(totals[boundary] for boundary in boundaries)
            boundaries.append((subtract(0, total), 0, 0, 0))
            original = ring_product(boundaries)
            for seam in permutations(range(3)):
                cut = rng.choice([i for i, boundary in enumerate(boundaries) if any(boundary)])
                shifted = boundaries[cut:] + [
                    (boundary[0],) + tuple(boundary[i + 1] for i in seam)
                    for boundary in boundaries[:cut]
                ]
                if not closes(original, seam) or not closes(ring_product(shifted), seam):
                    raise ValueError(f"Failed seam control in {group}")
                seam_checks += 1

    return {
        "group": group,
        "literal_claw_labelings": len(TRIPLES) ** 3,
        "local_relations_checked": len(local),
        "local_row_pairs_checked": pairs_checked,
        "unresolved_products_after_each_claw": counts,
        "seam_controls_passed": seam_checks,
        "certificate_passed": not frontier,
    }


if __name__ == "__main__":
    results = [replay(group) for group in ("V4", "Z4")]
    print(json.dumps(results, indent=2))
    raise SystemExit(0 if all(result["certificate_passed"] for result in results) else 1)
