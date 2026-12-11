"""Exact, exhaustive reference decision procedure for small simple graphs.

Decide whether every k-list assignment, or every k-correspondence assignment,
admits a distribution on proper colourings with each local slot used with
probability 1/k. Vertices are 0-based. The graph-only reduction and the
finite-palette argument are described in fractional-treedepth.md. A DFS
forest gives a valid elimination forest. For a sibling type adjacent to t
strict ancestors, the induced kernel keeps at most k**t - t*(k - 1) copies.
The same cutoff applies in both modes. The original forest height bounds a
sufficient ordinary-list palette by k*h. Global colour renaming removes
duplicate list assignments. For correspondence assignments it suffices to
extend each partial matching to a perfect matching, and local slot permutations
make every DFS tree-edge matching the identity. These reductions preserve the
decision.

This is a reference algorithm, not an efficient general-purpose solver: its
enumeration and exact linear programs can grow enormously even on small input.
The JSON obstruction is on the induced kernel, whose vertex names refer to the
original graph. Its rational dual separates the uniform marginal vector from
all proper slot colourings. No external libraries are needed.
"""

import argparse
import json
from itertools import combinations, permutations, product
from pathlib import Path
from runpy import run_path


_checks = run_path(str(Path(__file__).with_name("check_treedepth.py")))
retained_vertices = _checks["retained_vertices"]
proper_slots = _checks["proper_slots"]
fractional_lp = _checks["fractional_lp"]


def dfs_forest(n, edges):
    """Return DFS order, parent indices and height without recursion."""
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    for row in adj:
        row.sort()
    order, parents, depths = [], [], []
    index = {}
    for root in range(n):
        if root in index:
            continue
        index[root] = len(order)
        order.append(root)
        parents.append(-1)
        depths.append(1)
        stack = [(root, iter(adj[root]))]
        while stack:
            v, neighbours = stack[-1]
            child = next(neighbours, None)
            if child is None:
                stack.pop()
            elif child not in index:
                index[child] = len(order)
                order.append(child)
                parents.append(index[v])
                depths.append(depths[index[v]] + 1)
                stack.append((child, iter(adj[child])))
    forest_edges = sorted(tuple(sorted((index[u], index[v]))) for u, v in edges)
    return order, parents, forest_edges, max(depths)


def kernel(n, edges, k, correspondence):
    order, parents, forest_edges, height = dfs_forest(n, edges)
    retained = sorted(retained_vertices(parents, forest_edges, k, correspondence))
    renumber = {v: i for i, v in enumerate(retained)}
    vertices = [order[v] for v in retained]
    reduced_edges = [(renumber[u], renumber[v]) for u, v in forest_edges
                     if u in renumber and v in renumber]
    tree_edges = {(renumber[parents[v]], renumber[v]) for v in retained
                  if parents[v] >= 0}
    return vertices, reduced_edges, tree_edges, height


def list_assignments(n, k, q):
    """Generate every list tuple up to a global permutation of the palette."""
    def choices(used):
        for fresh in range(max(0, k-used), min(k, q-used)+1):
            for old in combinations(range(used), k-fresh):
                yield old + tuple(range(used, used+fresh)), used+fresh

    rows = []
    stack = [iter(choices(0))]
    while stack:
        choice = next(stack[-1], None)
        if choice is None:
            stack.pop()
            if rows:
                rows.pop()
            continue
        row, used = choice
        rows.append(row)
        if len(rows) == n:
            yield tuple(rows)
            rows.pop()
        else:
            stack.append(iter(choices(used)))


def correspondence_assignments(edges, tree_edges, k):
    """Generate matchings in edge order, normalizing all tree edges."""
    identity = tuple(range(k))
    choices = [tuple(permutations(range(k))) if e not in tree_edges else (identity,)
               for e in edges]
    yield from product(*choices)


def correspondence_states(n, k, edges, matchings):
    return {slots for slots in product(range(k), repeat=n)
            if all(slots[v] != matching[slots[u]]
                   for (u, v), matching in zip(edges, matchings))}


def solve(n, edges, k, mode):
    vertices, reduced_edges, tree_edges, height = kernel(
        n, edges, k, mode == "correspondence")
    count = 0
    assignments = (list_assignments(len(vertices), k, k*height)
                   if mode == "list" else
                   correspondence_assignments(reduced_edges, tree_edges, k))
    result = {
        "graph": {"vertices": n, "edges": [list(e) for e in edges]},
        "k": k,
        "mode": mode,
        "forest_height": height,
        "kernel": {"vertex_count": len(vertices), "edge_count": len(reduced_edges),
                   "vertices": vertices,
                   "edges": [[vertices[u], vertices[v]] for u, v in reduced_edges]},
        "palette_bound": k*height if mode == "list" else None,
    }
    for assignment in assignments:
        count += 1
        states = (proper_slots(assignment, reduced_edges) if mode == "list" else
                  correspondence_states(len(vertices), k, reduced_edges, assignment))
        feasible, witness = fractional_lp(len(vertices), k, states)
        if not feasible:
            result.update(status="NO", assignments_checked=count,
                          obstruction={
                              "lists": [list(row) for row in assignment]
                              if mode == "list" else None,
                              "matchings": [list(row) for row in assignment]
                              if mode == "correspondence" else None,
                              "proper_colourings": len(states),
                              "dual": [str(x) for x in witness],
                              "dual_row_order": "total probability, then each kernel vertex and slots 0..k-2",
                          })
            return result
    result.update(status="YES", assignments_checked=count)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--vertices", type=int, required=True, help="number of vertices, labelled 0 to N-1")
    parser.add_argument("--edge", type=int, nargs=2, action="append", default=[], metavar=("U", "V"))
    parser.add_argument("--k", type=int, required=True)
    parser.add_argument("--mode", choices=("list", "correspondence"), required=True)
    args = parser.parse_args()
    if args.vertices < 1 or args.k < 1:
        parser.error("--vertices and --k must be positive")
    edges = []
    for u, v in args.edge:
        if not (0 <= u < args.vertices and 0 <= v < args.vertices) or u == v:
            parser.error("edges must join distinct vertices in 0..N-1")
        edges.append(tuple(sorted((u, v))))
    if len(set(edges)) != len(edges):
        parser.error("duplicate edges are not allowed")
    print(json.dumps(solve(args.vertices, sorted(edges), args.k, args.mode), indent=2))


if __name__ == "__main__":
    main()
