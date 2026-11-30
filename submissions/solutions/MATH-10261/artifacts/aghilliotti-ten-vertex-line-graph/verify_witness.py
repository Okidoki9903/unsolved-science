"""Check the 10-vertex witness without a SAT solver or graph library."""
from itertools import combinations, permutations
import json
from pathlib import Path


def cycles4(graph):
    n = len(graph)
    for vertices in combinations(range(n), 4):
        a, *other = vertices
        if all(y in graph[x] for x, y in combinations(vertices, 2)):
            continue
        for b, c, d in permutations(other):
            if b < d and b in graph[a] and c in graph[b] and d in graph[c] and a in graph[d]:
                yield a, b, c, d


def check_root(graph, edges):
    index = {edge: i for i, edge in enumerate(edges)}
    restrictions = []
    for cycle in cycles4(graph):
        direction_mask = 0
        edge_mask = 0
        for a, b in zip(cycle, cycle[1:] + cycle[:1]):
            bit = 1 << index[min(a, b), max(a, b)]
            edge_mask |= bit
            if a > b:
                direction_mask |= bit
        restrictions.append((edge_mask, direction_mask))
    survivors = sum(
        all(((orient ^ pattern) & mask).bit_count() == 2
            for mask, pattern in restrictions)
        for orient in range(1 << len(edges))
    )
    if survivors:
        raise ValueError(f"{survivors} orientations satisfy all the four-cycle restrictions")
    return len(restrictions)


def check_line_order(edges, order):
    if sorted(order) != list(range(len(edges))):
        raise ValueError("The order is not a permutation of the edge indices")
    line = [{j for j, other in enumerate(edges) if j != i and set(edge) & set(other)}
            for i, edge in enumerate(edges)]
    pos = {v: j for j, v in enumerate(order)}
    out = [sorted(v for v in neighbours if pos[u] < pos[v])
           for u, neighbours in enumerate(line)]
    count = 0
    for root in order:
        stack = [(root,)]
        while stack:
            path = stack.pop()
            if path[-1] in line[root]:
                count += 1
                for u, v in combinations(path, 2):
                    if v not in line[u]:
                        raise ValueError(f"Shortcut along {path}, missing edge {(u, v)}")
            stack.extend((*path, v) for v in out[path[-1]])
    return count


def line_of_k4_with_pendant_edge():
    root_edges = list(combinations(range(4), 2)) + [(0, 4)]
    edges = [(i, j) for i, j in combinations(range(len(root_edges)), 2)
             if set(root_edges[i]) & set(root_edges[j])]
    graph = [set() for _ in root_edges]
    for i, j in edges:
        graph[i].add(j)
        graph[j].add(i)
    constraints = check_root(graph, edges)
    print(f"K4 plus pendant edge: {1 << len(edges)} line-graph orientations fail "
          f"{constraints} four-cycle restrictions.")


def main():
    row = json.loads(Path(__file__).with_name("witness.json").read_text())
    n = row["n"]
    edges = [tuple(edge) for edge in row["edges"]]
    if n != 10 or len(edges) != 18 or len(set(edges)) != len(edges):
        raise ValueError("Expected a simple graph on ten vertices with eighteen edges")
    graph = [set() for _ in range(n)]
    for i, j in edges:
        if not 0 <= i < j < n:
            raise ValueError(f"Invalid edge {(i, j)}")
        graph[i].add(j)
        graph[j].add(i)
    constraints = check_root(graph, edges)
    line_paths = check_line_order(edges, row["line_order"])
    print(f"Root: {1 << len(edges)} orientations fail {constraints} four-cycle restrictions.")
    print(f"Line graph: all {line_paths} directed paths with adjacent endpoints induce cliques.")
    line_of_k4_with_pendant_edge()


if __name__ == "__main__":
    main()
