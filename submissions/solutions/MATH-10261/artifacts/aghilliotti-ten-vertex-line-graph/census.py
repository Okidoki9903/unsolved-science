"""Recompute the graph census ruling out counterexamples of orders 5–9."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import argparse
import json
import subprocess

from pysat.solvers import Solver


def bits(mask):
    while mask:
        lsb = mask & -mask
        yield lsb.bit_length() - 1
        mask ^= lsb


def graph6(code):
    n = ord(code[0]) - 63
    stream = ((ord(c) - 63) >> i & 1 for c in code[1:] for i in range(5, -1, -1))
    adj = [0] * n
    for j in range(n):
        for i in range(j):
            if next(stream):
                adj[i] |= 1 << j
                adj[j] |= 1 << i
    return adj


def line_graph(adj):
    edges = [(i, j) for i, mask in enumerate(adj) for j in bits(mask) if j > i]
    line = [0] * len(edges)
    for i, (a, b) in enumerate(edges):
        for j in range(i + 1, len(edges)):
            c, d = edges[j]
            if a == c or a == d or b == c or b == d:
                line[i] |= 1 << j
                line[j] |= 1 << i
    return edges, line


def three_colour(adj):
    order = sorted(range(len(adj)), key=lambda i: -adj[i].bit_count())
    def dfs(depth, classes):
        if depth == len(order):
            return True
        v = order[depth]
        for i in range(3):
            if not (classes[i] & adj[v]):
                new = list(classes)
                new[i] |= 1 << v
                if dfs(depth+1, new):
                    return True
                if not classes[i]:
                    break
        return False
    return dfs(0, [0] * 3)


def directed_path(source, target, out, reach):
    path = [source]
    while source != target:
        choose = out[source] & reach[target]
        source = next(bits(choose))
        path.append(source)
    return path


def shortcuts(adj, order, limit=30):
    n = len(adj)
    out = [0] * n
    after = 0
    for i in order[::-1]:
        out[i] = adj[i] & after
        after |= 1 << i
    reach = [(1 << i) for i in range(n)]
    for i in order[::-1]:
        for j in bits(out[i]):
            reach[i] |= reach[j]
    anc = [0] * n
    for i in order:
        for j in bits(reach[i]):
            anc[j] |= 1 << i
    picked = set()
    for x in order:
        for y in bits(reach[x] & ~adj[x] & ~(1 << x)):
            middle = None
            for u in bits(anc[x]):
                for v in bits(reach[y] & out[u]):
                    if middle is None:
                        middle = directed_path(x, y, out, anc)
                    path = (directed_path(u, x, out, anc)[:-1] + middle
                            + directed_path(y, v, out, anc)[1:])
                    if tuple(path) not in picked:
                        picked.add(tuple(path))
                        yield path
                    if len(picked) >= limit:
                        return


def edge_orientation(adj):
    n = len(adj)
    index = [[0] * n for _ in range(n)]
    edges = [(i, j) for i in range(n) for j in bits(adj[i]) if i < j]
    for k, (i, j) in enumerate(edges, 1):
        index[i][j] = k
        index[j][i] = -k
    clauses = []
    for u in range(n):
        greater = ~((1 << (u+1)) - 1)
        for v in bits(adj[u] & greater):
            for w in bits(adj[v] & greater):
                if w > v and (adj[u] >> w) & 1:
                    cyc = [index[u][v], index[v][w], index[w][u]]
                    clauses += [cyc, [-x for x in cyc]]
                for x in bits(adj[u] & adj[w] & greater):
                    if x <= v:
                        continue
                    cyc = [index[u][v], index[v][w], index[w][x], index[x][u]]
                    clauses += [cyc, [-t for t in cyc]]
                    if ((adj[u] >> w) & 1) and ((adj[v] >> x) & 1):
                        continue
                    for k in range(4):
                        signs = [-t if j == k else t for j,t in enumerate(cyc)]
                        clauses += [signs, [-t for t in signs]]
    if edges:
        clauses.append([1])
    with Solver(name='cadical195', bootstrap_with=clauses) as solver:
        rounds = 0
        while solver.solve():
            model = solver.get_model()
            out = [0] * n
            indeg = [0] * n
            for z, (i, j) in enumerate(edges):
                if z < len(model) and model[z] < 0:
                    i, j = j, i
                out[i] |= 1 << j
                indeg[j] += 1
            queue = [i for i in range(n) if indeg[i] == 0]
            order = []
            while queue:
                u = queue.pop()
                order.append(u)
                for v in bits(out[u]):
                    indeg[v] -= 1
                    if not indeg[v]:
                        queue.append(v)
            if len(order) < n:
                remaining = sum(1 << i for i in range(n) if indeg[i])
                # Follow a predecessor until a vertex repeats in the cyclic subgraph.
                path = []
                u = next(bits(remaining))
                while u not in path:
                    path.append(u)
                    u = next(v for v in bits(remaining) if (out[v] >> u) & 1)
                cyc = list(reversed(path[path.index(u):]))
                solver.add_clause([-index[i][j] for i,j in zip(cyc,cyc[1:]+cyc[:1])])
                rounds += 1
            else:
                bad = list(shortcuts(adj, order))
                if not bad:
                    return order, rounds
                for path in bad:
                    solver.add_clause([-index[i][j] for i, j in zip(path, path[1:])]+[-index[path[0]][path[-1]]])
                rounds += 1
        return None, rounds

def total_order_orientation(adj):
    n = len(adj)
    index = [[0] * n for i in range(n)]
    for k, (i, j) in enumerate(combinations(range(n), 2), 1):
        index[i][j] = k
        index[j][i] = -k
    clauses = []
    for i, j, k in combinations(range(n), 3):
        a, b, c = index[i][j], index[j][k], index[i][k]
        clauses.extend([[-a, -b, c], [a, b, -c]])
    with Solver(name='cadical195', bootstrap_with=clauses) as solver:
        rounds = 0
        while solver.solve():
            model = solver.get_model()
            def degree(i):
                return sum((model[abs(index[i][j]) - 1] == -index[i][j]) for j in range(n) if i != j)
            order = sorted(range(n), key=degree)
            assert sorted(map(degree, order)) == list(range(n))
            bad = list(shortcuts(adj, order))
            if not bad:
                return order, rounds
            for path in bad:
                solver.add_clause([-index[i][j] for i, j in zip(path, path[1:])])
            rounds += 1
        return None, rounds


EXPECTED = {
    # connected locally forest, 3-colourable, remaining root WR, root non-WR
    5: (16, 16, 0, 0),
    6: (73, 73, 0, 0),
    7: (435, 429, 5, 1),
    8: (3973, 3854, 97, 22),
    9: (55479, 51612, 3036, 831),
}


def forest_neighbourhoods(graph):
    for neighborhood in graph:
        remaining = neighborhood
        while remaining:
            leaf = next((i for i in bits(remaining) if (graph[i] & remaining).bit_count() < 2),
                        None)
            if leaf is None:
                return False
            remaining ^= 1 << leaf
    return True


def verify_order(n, generator, orient):
    output = subprocess.run([generator, "-cq", str(n)], check=True, text=True,
                            capture_output=True).stdout
    counts = Counter()
    for code in output.splitlines():
        graph = graph6(code)
        # Checking independently also allows the use of an unpatched stock geng.
        if not forest_neighbourhoods(graph):
            continue
        counts["forest"] += 1
        if three_colour(graph):
            counts["3-colourable"] += 1
        elif orient(graph)[0] is not None:
            counts["remaining root WR"] += 1
        else:
            counts["root non-WR"] += 1
            edges, line = line_graph(graph)
            order, _ = orient(line)
            if order is not None:
                raise ValueError(f"Unexpected smaller witness {code}: {edges}, {order}")
    result = tuple(counts[key] for key in
                   ("forest", "3-colourable", "remaining root WR", "root non-WR"))
    if result != EXPECTED[n]:
        raise ValueError(f"Unexpected census for order {n}: {result}")
    print(n, *result, 0, sep=",", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("generator", type=Path, help="path to nauty geng or geng-forest")
    parser.add_argument("--encoding", choices=("edge", "order"), default="edge")
    args = parser.parse_args()
    orient = edge_orientation if args.encoding == "edge" else total_order_orientation
    print("vertices,connected_local_forest,three_colourable,other_root_wr,root_non_wr,counterexamples")
    for n in EXPECTED:
        verify_order(n, str(args.generator.resolve()), orient)


if __name__ == "__main__":
    main()
