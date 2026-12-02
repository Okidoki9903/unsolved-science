"""Verify the complete four- and five-off-hub triangle certificate tables."""

from collections import Counter
from itertools import combinations, combinations_with_replacement
import json
from pathlib import Path


HERE = Path(__file__).resolve().parent


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read_json(path):
    def as_object(pairs):
        obj = dict(pairs)
        require(len(obj) == len(pairs), "repeated JSON field")
        return obj

    return json.loads(path.read_bytes(), object_pairs_hook=as_object)


def weighted_multisets(items, weight, start=0):
    if weight == 0:
        yield ()
        return
    for i in range(start, len(items)):
        subtree, cost = items[i]
        if cost <= weight:
            for tail in weighted_multisets(items, weight - cost, i):
                yield (subtree,) + tail


def rooted_types(off_hub):
    """Construct the canonical incidence types from weighted multisets."""
    vertices = [[()]]
    blocks = []
    for size in range(1, off_hub + 2):
        for left in range((size - 1) // 2 + 1):
            right = size - 1 - left
            if left == right:
                pairs = combinations_with_replacement(vertices[left], 2)
            else:
                pairs = ((a, b) for a in vertices[left] for b in vertices[right])
            blocks.extend((tuple(sorted(pair)), size) for pair in pairs)
        if size <= off_hub:
            vertices.append([tuple(sorted(row)) for row in weighted_multisets(blocks, size)])
    decorations = [(block, size - 1) for block, size in blocks if size > 1]
    return {tuple(sorted(row)) for row in weighted_multisets(decorations, off_hub)}


def decode_core(parents, off_hub):
    """Decode a list in which block i joins its parent to vertices 2i+1 and 2i+2."""
    incidence = [[] for _ in range(2 * len(parents) + 1)]
    for i, parent in enumerate(parents):
        require(type(parent) is int and 0 <= parent <= 2 * i, "invalid attachment vertex")
        incidence[parent].append((2 * i + 1, 2 * i + 2))

    def rooted(vertex):
        children = (tuple(sorted((rooted(a), rooted(b)))) for a, b in incidence[vertex])
        return tuple(sorted(children))

    core = rooted(0)
    require(((), ()) not in core and len(parents) - len(core) == off_hub,
            "wrong number of off-hub blocks or unremoved plain vane")
    return core


def edges(parents, n):
    require(n >= len(parents), "order below core size")
    for i, parent in enumerate(parents + [0] * (n - len(parents))):
        yield from combinations((parent, 2 * i + 1, 2 * i + 2), 2)


def check_seed(parents, encodings):
    r = (len(encodings) - 1) // 2
    require(r % 4 in (0, 1) and len(encodings) == 2 * r + 1 and encodings[0] == 0,
            "invalid affine seed order or hub label")
    require(all(type(x) is int and -2 * r <= x <= r for x in encodings)
            and len(set(encodings)) == len(encodings), "invalid affine vertex labels")
    lengths = Counter()
    for u, v in edges(parents, r):
        a, b = sorted((encodings[u], encodings[v]))
        # The pair records the coefficient of the final order N and the constant term.
        lengths[(1, -a - b) if a < 0 <= b else (0, b - a)] += 1
    expected = Counter((0, j) for j in range(1, r + 1))
    expected.update((1, j) for j in range(1, 2 * r + 1))
    require(lengths == expected, "wrong affine difference multiset")
    return r


def check_literal(parents, n, labels):
    hooked = n % 4 in (2, 3)
    require(len(labels) == 2 * n + 1 and len(set(labels)) == len(labels)
            and all(type(x) is int and 0 <= x <= 3 * n + hooked for x in labels),
            "invalid literal vertex labels")
    lengths = sorted(abs(labels[u] - labels[v]) for u, v in edges(parents, n))
    require(lengths == [*range(1, 3 * n), 3 * n + hooked], "wrong literal differences")


def check_suffix(r, n, pairs):
    m, defect = n - r, r + 1
    hooked = n % 4 in (2, 3)
    perfect_residues = {0, 1} if defect % 2 else {0, 3}
    require((m % 4 in perfect_residues) != hooked and m >= 2 * defect - 1,
            "control order violates the sufficient Langford conditions")
    slots = [*range(1, 2 * m), 2 * m + hooked]
    require(sorted(x for pair in pairs for x in pair) == slots, "invalid suffix slots")
    require([b - a for a, b in pairs] == list(range(r + 1, n + 1)),
            "wrong suffix differences")


def evaluate(encodings, n):
    return [x if x >= 0 else n - x for x in encodings]


def check_table(rows, off_hub, suffixes):
    seen = set()
    seed_orders = Counter()
    checked = Counter()
    suffix_keys = set()
    finite = extensions = 0
    for row in rows:
        parents, seed = row["core"], row["seed"]
        core = decode_core(parents, off_hub)
        require(core not in seen, "repeated rooted core")
        seen.add(core)
        checked[len(core)] += 1

        r = check_seed(parents, seed)
        check_literal(parents, r, evaluate(seed, r))
        seed_orders[r] += 1

        expected = {str(n) for n in range(len(parents), 3 * r + 1) if n != r}
        exceptional = row["exceptional"]
        require(set(exceptional) == expected, "exceptional-order coverage mismatch")
        for order, labels in exceptional.items():
            check_literal(parents, int(order), labels)
            finite += 1

        for n in range(3 * r + 1, 3 * r + 5):
            key = f"{r}/{n}"
            pairs = suffixes[key]
            check_suffix(r, n, pairs)
            combined = evaluate(seed, n) + [n + 2 * r + x for pair in pairs for x in pair]
            check_literal(parents, n, combined)
            suffix_keys.add(key)
            extensions += 1

    require(seen == rooted_types(off_hub), "missing or extraneous rooted kind")
    return {
        "rootedTypes": len(seen),
        "byDecoratedVanes": dict(sorted(checked.items())),
        "bySeedOrder": dict(sorted(seed_orders.items())),
        "uniformExtensionThreshold": 3 * max(seed_orders) + 1,
        "exceptionalOrdersChecked": finite,
        "literalExtensionsChecked": extensions,
    }, suffix_keys


def replay():
    suffixes = read_json(HERE / "suffix-controls.json")
    four, first = check_table(read_json(HERE / "four.json"), 4, suffixes)
    five, second = check_table(read_json(HERE / "five.json"), 5, suffixes)
    require(first | second == set(suffixes), "unused or missing suffix controls")
    return {"four": four, "five": five, "distinctSuffixControls": len(suffixes)}


if __name__ == "__main__":
    print(json.dumps(replay(), indent=2))
