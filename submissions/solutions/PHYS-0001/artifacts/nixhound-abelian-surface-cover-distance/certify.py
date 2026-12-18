#!/usr/bin/env python3
"""Certify a finite-cover distance ceiling and an attaining cover from its base."""
from __future__ import annotations

import argparse
from collections import Counter, deque
from functools import reduce
from itertools import combinations
import hashlib
import json
from operator import xor
from pathlib import Path

HERE = Path(__file__).resolve().parent
BASE = HERE.parent / "aghilliotti-finite-voltage-cover" / "base.json"


def parity(edges):
    return reduce(xor, (1 << e for e in edges), 0)


def make_graph(rows):
    n = max(max(row) for row in rows) + 1
    endpoints = [[] for _ in range(n)]
    for v, row in enumerate(rows):
        assert len(row) == len(set(row)) == 5
        for e in row:
            endpoints[e].append(v)
    adjacency = [[] for _ in rows]
    for e, (u, v) in enumerate(endpoints):
        assert u != v
        adjacency[u].append((v, e))
        adjacency[v].append((u, e))
    assert all(len(set(w for w, _ in nb)) == len(nb) for nb in adjacency)
    return endpoints, adjacency


def bfs(adj, root, excluded=()):
    distances = {root: 0}
    tree_edges = []
    queue = deque([root])
    while queue:
        v = queue.popleft()
        for w, e in adj[v]:
            if w not in distances and e not in excluded:
                distances[w] = distances[v] + 1
                tree_edges.append(e)
                queue.append(w)
    return distances, tree_edges


def quotient_labels(n, relations):
    """Quotient F2^n by the relation rows, encoding free coordinates densely."""
    pivots = {}
    for value in relations:
        while value:
            pivot = value.bit_length() - 1
            if pivot not in pivots:
                pivots[pivot] = value
                break
            value ^= pivots[pivot]
    labels = []
    dim = 0
    for i in range(n):
        if i not in pivots:
            labels.append(1 << dim)
            dim += 1
        else:
            tail = pivots[i] ^ (1 << i)
            value = 0
            while tail:
                bit = tail & -tail
                value ^= labels[bit.bit_length() - 1]
                tail ^= bit
            labels.append(value)
    return labels, dim


def surface_data(vertex_rows, faces):
    ends, adj = make_graph(vertex_rows)
    face_ends, dual = make_graph(faces)
    assert len(ends) == len(face_ends) == 330
    reached, tree = bfs(adj, 0)
    assert len(reached) == len(adj) == len(bfs(dual, 0)[0]) == len(dual) == 132
    # Boundary of each face is a polygon. Its cumulative labels let us push
    # each dual edge to a primal walk through one chosen endpoint of that edge.
    labels, dim = quotient_labels(len(ends), [1 << e for e in tree] + [parity(f) for f in faces])
    assert dim == 68
    prefixes = []
    links = [[] for _ in adj]
    for face in faces:
        incident = {}
        for e in face:
            for v in ends[e]:
                incident.setdefault(v, []).append(e)
        assert len(incident) == 5 and all(len(edges) == 2 for edges in incident.values())
        for v, pair in incident.items():
            links[v].append(pair)
        start = min(incident)
        v, prev, signature = start, -1, 0
        prefix = {}
        for _ in face:
            assert v not in prefix
            prefix[v] = signature
            e = next(e for e in sorted(incident[v]) if e != prev)
            signature ^= labels[e]
            a, b = ends[e]
            v, prev = (b if a == v else a), e
        assert v == start and signature == 0
        prefixes.append(prefix)
    # A vertex has a circular link, so each complementary side of a simple
    # separating loop is a compact surface with one boundary component.
    for edges, pairs in zip(vertex_rows, links):
        graph = {e: set() for e in edges}
        for e, f in pairs:
            graph[e].add(f)
            graph[f].add(e)
        assert all(len(row) == 2 for row in graph.values())
        seen = {edges[0]}
        queue = list(seen)
        for e in queue:
            for f in graph[e] - seen:
                seen.add(f)
                queue.append(f)
        assert seen == set(edges)
    dual_labels = [prefixes[f][ends[e][0]] ^ prefixes[g][ends[e][0]]
                   for e, (f, g) in enumerate(face_ends)]
    assert all(reduce(xor, (dual_labels[e] for e in check), 0) == 0 for check in vertex_rows)
    return (ends, adj, labels), (face_ends, dual, dual_labels), dim


def short_cycles(adj, labels, cutoff):
    """All unoriented simple cycles, once each, with their F2 homology label."""
    for root in range(len(adj)):
        distances, _ = bfs(adj, root)
        path = []
        seen = {root}

        def visit(v, sig):
            for w, e in adj[v]:
                length = len(path) + 1
                if w == root:
                    if length >= 3 and path[0] < e:
                        yield tuple(path) + (e,), sig ^ labels[e]
                elif w > root and w not in seen and length + distances[w] <= cutoff:
                    seen.add(w)
                    path.append(e)
                    yield from visit(w, sig ^ labels[e])
                    path.pop()
                    seen.remove(w)
        yield from visit(root, 0)


def bounds_disk(cycle, ends, dual, faces):
    cut = set(cycle)
    start = next(f for f, row in enumerate(faces) if cycle[0] in row)
    side, _ = bfs(dual, start, cut)
    if len(side) == len(dual):
        return False
    for region in [set(side), set(range(len(dual))) - set(side)]:
        region_edges = set().union(*(faces[f] for f in region))
        vertices = {v for e in region_edges for v in ends[e]}
        if len(vertices) - len(region_edges) + len(region) == 1:
            return True
    return False


def census(graph, dual, faces):
    ends, adj, labels = graph
    counts, disks = Counter(), Counter()
    classes = set()
    six = []
    for cycle, sig in short_cycles(adj, labels, 11):
        length = len(cycle)
        counts[length] += 1
        if sig == 0:
            assert bounds_disk(cycle, ends, dual[1], faces), ("separating non-disk", cycle)
            disks[length] += 1
        else:
            classes.add(sig)
            if length == 6:
                six.append(cycle)
    assert min(counts) == 5 and counts[5] == disks[5]
    for a, b in combinations(six, 2):
        cut = set(a) | set(b)
        if len(cut) == 12 and len(bfs(dual[1], 0, cut)[0]) == len(dual[1]):
            return {"simple_cycles": dict(sorted(counts.items())),
                    "disk_boundaries": dict(sorted(disks.items())),
                    "nonzero_classes": len(classes), "six_cycle_pair": [a, b]}, classes
    raise AssertionError("no six-cycle pair")


def check_theta_pair(graph, dual, paths):
    """Check two disjoint theta edge sets and connectivity of the dual remainder."""
    ends = graph[0]
    used = set()
    for theta in paths:
        endpoint_pair = None
        interiors = set()
        assert len(theta) == 3 and sum(map(len, theta)) == 10
        for path in theta:
            assert len(path) >= 2 and not used.intersection(path)
            common = set(ends[path[0]]) & set(ends[path[1]])
            assert len(common) == 1
            start, = set(ends[path[0]]) - common
            vertices = [start]
            for e in path:
                a, b = ends[e]
                assert vertices[-1] in (a, b)
                vertices.append(b if vertices[-1] == a else a)
            assert len(vertices) == len(set(vertices))
            pair = frozenset((vertices[0], vertices[-1]))
            assert endpoint_pair is None or pair == endpoint_pair
            assert not interiors.intersection(vertices[1:-1])
            endpoint_pair = pair
            interiors.update(vertices[1:-1])
            used.update(path)
    assert len(bfs(dual[1], 0, used)[0]) == len(dual[1])
    return paths


def lookup(columns):
    tables = []
    for i in range(0, len(columns), 8):
        chunk = columns[i:i + 8]
        table = [0]
        for col in chunk:
            table += [v ^ col for v in table]
        tables.append(table)
    return tables


def project(signature, tables):
    image = 0
    for table in tables:
        image ^= table[signature & 255]
        signature >>= 8
    return image


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base", type=Path, default=BASE)
    args = parser.parse_args()
    base_bytes = args.base.read_bytes()
    checks = json.loads(base_bytes)["checks"]
    primal, dual, dim = surface_data(checks["X"], checks["Z"])
    primal_report, primal_classes = census(primal, dual, checks["Z"])
    dual_report, dual_classes = census(dual, primal, checks["X"])
    primal_report["theta_pair"] = check_theta_pair(primal, dual, [
        [[0, 113, 53], [58, 246, 261, 322], [276, 272, 323]],
        [[1, 114, 47], [59, 249, 253, 327], [279, 264, 328]],
    ])
    dual_report["theta_pair"] = check_theta_pair(dual, primal, [
        [[0, 6, 64, 133], [5, 57, 101], [121, 199, 159]],
        [[1, 7, 120], [119, 75, 41, 76], [122, 190, 184]],
    ])
    classes = sorted(primal_classes | dual_classes)
    # Row masks of the 11-bit homology map. Each output bit is the parity
    # of the intersection of its mask with the input homology signature.
    masks = [
        7014660300057292603, 271253022611467250922, 6030734638852085987,
        191550859366773617797, 96967971328848987835, 217354679847657462624,
        269658247108743622261, 208252320468465105680, 94366457923810120400,
        43478476672650733392, 265498457032559165440,
    ]
    columns = [sum(((mask >> i) & 1) << j for j, mask in enumerate(masks))
               for i in range(dim)]
    tables = lookup(columns)
    assert all(project(signature, tables) for signature in classes)
    _, deficiency = quotient_labels(len(masks), columns)
    assert deficiency == 0
    degree = 1 << len(masks)
    print(json.dumps({"base_sha256": hashlib.sha256(base_bytes).hexdigest(),
                      "primal": primal_report, "dual": dual_report,
                      "distinct_nonzero_classes_combined": len(classes),
                      "projection_bits": len(masks), "projection_rows": masks,
                      "primal_edge_voltages": [project(label, tables) for label in primal[2]],
                      "lift": {"sheets": degree, "n": 330 * degree, "k": 66 * degree + 2,
                               "d_X": 12, "d_Z": 12, "check_weight": 5}}, indent=2))


if __name__ == "__main__":
    main()
