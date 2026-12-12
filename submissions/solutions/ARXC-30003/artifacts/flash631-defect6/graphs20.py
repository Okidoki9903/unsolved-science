"""Enumerate the defect-six core graphs on eight through eleven vertices."""

from collections import defaultdict
from collections.abc import Iterator
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations

import networkx as nx


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def rank_seven(rows, order):
    # By Hadamard's bound, every order-seven zero-one minor has absolute
    # value at most 7**(7/2). The prime 8191 preserves its nonzero status.
    pivots = {}
    for row in rows:
        vector = [(row >> vertex) & 1 for vertex in range(order)]
        for column, basis in pivots.items():
            if vector[column]:
                vector = [
                    (a * basis[column] - b * vector[column]) % 8191
                    for a, b in zip(vector, basis)
                ]
        for column, value in enumerate(vector):
            if value:
                pivots[column] = vector
                if len(pivots) == 7:
                    return True
                break
    return False


def labeled(adj, labels):
    graph = nx.Graph()
    graph.add_nodes_from((x, {"c": label}) for x, label in enumerate(labels))
    graph.add_edges_from((x, y) for x, mask in enumerate(adj) for y in bits(mask) if x < y)
    return graph


def new_graph(adj, counts, buckets):
    # The invariant selects a bucket. Only an exact isomorphism rejects a graph.
    colors = [(mask.bit_count(), count) for mask, count in zip(adj, counts)]
    labels = tuple(
        (color, tuple(sorted(colors[y] for y in bits(mask))))
        for color, mask in zip(colors, adj)
    )
    bucket = buckets[tuple(sorted(labels))]
    if bucket:
        graph = labeled(adj, labels)
        for previous, previous_labels in bucket:
            if nx.vf2pp_is_isomorphic(
                graph, labeled(previous, previous_labels), node_label="c"
            ):
                return False
    bucket.append((adj, labels))
    return True


def independent(adj, size):
    for vertices in combinations(range(len(adj)), size):
        mask = sum(1 << x for x in vertices)
        if not any(adj[x] & mask for x in vertices):
            yield mask


def extensions(parents, order, min_edges):
    # Add a vertex of minimum degree and forbid independent four-sets.
    new_bit = 1 << (order - 1)
    buckets = defaultdict(list)
    for adj in parents:
        degrees = [mask.bit_count() for mask in adj]
        start = max(int(order == 9), min_edges - sum(degrees) // 2)
        triples = list(independent(adj, 3))
        pairs = list(independent(adj, 2)) if order == 9 else []
        for degree in range(start, min(degrees) + 2):
            required = sum(1 << x for x, d in enumerate(degrees) if d < degree)
            for chosen in combinations(range(order - 1), degree):
                neighbors = sum(1 << x for x in chosen)
                if required & ~neighbors or not all(row & neighbors for row in triples):
                    continue
                extended = tuple(
                    mask | (new_bit if neighbors >> x & 1 else 0)
                    for x, mask in enumerate(adj)
                ) + (neighbors,)
                if order == 8:
                    if new_graph(extended, [0] * 8, buckets):
                        yield extended
                    continue

                rows = triples + [pair | new_bit for pair in pairs if not pair & neighbors]
                if len(rows) < 7:
                    continue
                counts = [sum(row >> x & 1 for row in rows) for x in range(order)]
                if all(counts) and new_graph(extended, counts, buckets):
                    if rank_seven(rows, order):
                        yield extended


def small():
    atlas = (
        tuple(sum(1 << y for y in graph[x]) for x in range(7))
        for graph in nx.graph_atlas_g()
        if len(graph) == 7
    )
    parents = (adj for adj in atlas if not any(independent(adj, 4)))
    eight = list(extensions(parents, 8, 11))
    for adj in eight:
        degrees = [mask.bit_count() for mask in adj]
        if sum(degrees) < 28 or min(degrees) == 0 or max(degrees) == 7:
            continue
        if not any(independent(adj, 3)) and rank_seven(independent(adj, 2), 8):
            yield adj
    yield from extensions(eight, 9, 14)


def cycle(start, length):
    end = start + length - 1
    return {(x, x + 1) for x in range(start, end)} | {(start, end)}


def matching(start, stop):
    return {(x, x + 1) for x in range(start, stop, 2)}


def seeds(order):
    if order == 11:
        for length in range(3, 12, 2):
            yield cycle(0, length) | matching(length, order)
        return

    yield cycle(0, 3) | cycle(3, 3) | matching(6, order)
    yield cycle(0, 3) | cycle(3, 5) | matching(8, order)
    for length in (3, 5):
        yield cycle(0, length) | cycle(length, order - length)

    # Distribute up to three pairs of internal vertices along the edges of K4.
    # Keep the first distribution in each orbit under relabeling the four vertices.
    edges = tuple(combinations(range(4), 2))
    edge_index = {edge: i for i, edge in enumerate(edges)}
    relabelings = [
        tuple(edge_index[tuple(sorted((p[x], p[y])))] for x, y in edges)
        for p in permutations(range(4))
    ]
    seen = set()
    for count in range(4):
        for positions in combinations_with_replacement(range(len(edges)), count):
            if positions in seen:
                continue
            for relabel in relabelings:
                seen.add(tuple(sorted(relabel[i] for i in positions)))
            next_vertex = 4
            seed = set()
            for i, (x, y) in enumerate(edges):
                stop = next_vertex + 2 * positions.count(i)
                path = [x, *range(next_vertex, stop), y]
                seed.update((min(a, b), max(a, b)) for a, b in zip(path, path[1:]))
                next_vertex = stop
            yield seed | matching(next_vertex, order)


def large(order):
    # Adding an edge removes the independent rows that contain both endpoints.
    pairs = list(combinations(range(order), 2))
    edge_bit = {pair: 1 << i for i, pair in enumerate(pairs)}
    rows = [sum(1 << x for x in row) for row in combinations(range(order), order - 6)]
    has = [
        sum(1 << i for i, row in enumerate(rows) if row >> x & 1)
        for x in range(order)
    ]
    keep = [~(has[x] & has[y]) for x, y in pairs]
    full = (1 << len(pairs)) - 1
    buckets = defaultdict(list)
    checked = set()

    @lru_cache(maxsize=64000)
    def viable(mask):
        return (
            mask.bit_count() >= 7
            and all(mask & h for h in has)
            and rank_seven((rows[i] for i in bits(mask)), order)
        )

    def visit(graph, mask):
        if graph in checked or not viable(mask):
            return
        # An exact labeled repeat has the same rows and needs no isomorphism test.
        checked.add(graph)
        adj = [0] * order
        for i in bits(graph):
            x, y = pairs[i]
            adj[x] |= 1 << y
            adj[y] |= 1 << x
        adj = tuple(adj)
        if not new_graph(adj, [(mask & h).bit_count() for h in has], buckets):
            return
        if graph.bit_count() >= 14:
            yield adj
        for i in bits(full ^ graph):
            yield from visit(graph | (1 << i), mask & keep[i])

    for seed in seeds(order):
        graph = sum(edge_bit[pair] for pair in seed)
        mask = (1 << len(rows)) - 1
        for i in bits(graph):
            mask &= keep[i]
        yield from visit(graph, mask)


def clique_partition(adj, blocks):
    """Test whether the vertices split into the given number of cliques."""

    def visit(remaining, count):
        if count == 0:
            return remaining == 0
        room = remaining.bit_count() - 2 * count
        if room < 0:
            return False
        first = next(bits(remaining))
        neighbors = remaining & adj[first]
        # The block of the first vertex needs at least one of its neighbors.
        part = neighbors
        while part:
            if part.bit_count() <= room + 1 and all(
                part & ~(adj[x] | (1 << x)) == 0 for x in bits(part)
            ):
                if visit(remaining ^ part ^ (1 << first), count - 1):
                    return True
            part = (part - 1) & neighbors
        return False

    return visit((1 << len(adj)) - 1, blocks)


def cores() -> Iterator[tuple[int, tuple[int, ...], bool]]:
    """Yield order, adjacency masks and clique partition status in search order."""
    for group in (small(), large(10), large(11)):
        for adj in group:
            order = len(adj)
            yield order, adj, clique_partition(adj, order - 6)


def main():
    # Each pair gives the expected counts with and without a clique partition.
    expected = {
        8: (178, 88),
        9: (9384, 7213),
        10: (47255, 31722),
        11: (42918, 16008),
    }
    counts = {order: [0, 0] for order in expected}
    for order, _, partitioned in cores():
        counts[order][0 if partitioned else 1] += 1
    for order, pair in expected.items():
        with_partition, without_partition = counts[order]
        if (with_partition, without_partition) != pair:
            raise RuntimeError(
                f"Order {order} produced {tuple(counts[order])} instead of {pair}"
            )
        print(
            f"{order} vertices {with_partition + without_partition} graphs "
            f"{with_partition} with a partition {without_partition} without a partition",
            flush=True,
        )


if __name__ == "__main__":
    main()
