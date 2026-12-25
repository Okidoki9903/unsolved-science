#!/usr/bin/env python3
"""Exhaustively compare two finite constructions and direct orientation."""
from itertools import combinations
import argparse


def labeled_graphs(order):
    pairs = list(combinations(range(order), 2))
    for mask in range(1 << len(pairs)):
        yield tuple(edge for bit, edge in enumerate(pairs) if mask >> bit & 1)


def neighbors_of(order, edges):
    neighbors = [set() for _ in range(order)]
    for u, v in edges:
        neighbors[u].add(v)
        neighbors[v].add(u)
    return neighbors


def components(neighbors, vertices):
    remaining = set(vertices)
    while remaining:
        queue = [remaining.pop()]
        for u in queue:
            reached = neighbors[u] & remaining
            remaining.difference_update(reached)
            queue.extend(reached)
        yield queue


def holes(order, neighbors):
    for length in range(4, order + 1):
        for subset in combinations(range(order), length):
            vertices = set(subset)
            if any(len(neighbors[u] & vertices) != 2 for u in vertices):
                continue
            cycle = [subset[0], min(neighbors[subset[0]] & vertices)]
            while True:
                next_vertex, = (neighbors[cycle[-1]] & vertices) - {cycle[-2]}
                if next_vertex == cycle[0]:
                    break
                cycle.append(next_vertex)
            if len(cycle) == length:
                yield cycle


def pair(a, b):
    return (a, b) if a < b else (b, a)


def hole_corners(cycles):
    return {
        pair((cycle[i], cycle[i - 1]), (cycle[i], cycle[(i + 1) % len(cycle)]))
        for cycle in cycles for i in range(len(cycle))
    }


def component_corners(order, neighbors):
    result = set()
    for v in range(order):
        external = set(range(order)) - neighbors[v] - {v}
        for component in components(neighbors, external):
            boundary = set().union(*(neighbors[u] for u in component)) & neighbors[v]
            for a, b in combinations(sorted(boundary), 2):
                if b not in neighbors[a]:
                    result.add(((v, a), (v, b)))
    return result


def bipartite(links):
    adjacent = {}
    for a, b in links:
        adjacent.setdefault(a, []).append(b)
        adjacent.setdefault(b, []).append(a)
    color = {}
    for a in adjacent:
        if a in color:
            continue
        color[a] = 0
        queue = [a]
        for u in queue:
            for v in adjacent[u]:
                if v in color:
                    if color[v] == color[u]:
                        return False
                else:
                    color[v] = 1 - color[u]
                    queue.append(v)
    return True


def directly_orientable(edges, cycles):
    if not cycles:
        return True
    index = {edge: i for i, edge in enumerate(edges)}
    requirements = []
    for cycle in cycles:
        requirements.append([
            (index[pair(a, b)], int(a > b))
            for a, b in zip(cycle, cycle[1:] + cycle[:1])
        ])
    for mask in range(1 << len(edges)):
        if all(len({((mask >> i) & 1) ^ reverse for i, reverse in hole}) == 1
               for hole in requirements):
            return True
    return False


def verify(max_order):
    example = None
    for order in range(1, max_order + 1):
        count = accepted = 0
        for edges in labeled_graphs(order):
            neighbors = neighbors_of(order, edges)
            cycles = list(holes(order, neighbors))
            corners = component_corners(order, neighbors)
            assert corners == hole_corners(cycles), (order, edges)
            matching = {((u, v), (v, u)) for u, v in edges}
            result = bipartite(corners | matching)
            if order <= 5:
                assert result == directly_orientable(edges, cycles), (order, edges)
            if not result and example is None and bipartite(corners):
                example = order, edges, [len(h) for h in cycles]
            count += 1
            accepted += result
        print(f"n={order}: {count} labeled graphs, {accepted} hole-cyclically orientable")
    if example:
        print(f"All local graphs bipartite, incidence graph nonbipartite: {example}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-order", type=int, choices=range(1, 7), default=6)
    verify(parser.parse_args().max_order)
