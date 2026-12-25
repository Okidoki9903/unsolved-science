"""Check literal labels, attachment sites, and small permutation identities."""
from collections import Counter
from itertools import combinations
import json
from pathlib import Path
from runpy import run_path

P = run_path(str(Path(__file__).with_name("persist.py")))
SEEDS = [
    [(0, 1, 3)],
    [(0, 2, 7), (0, 3, 4)],
    [(0, 4, 7), (0, 8, 10), (0, 5, 6)],
    [(12, 0, 9), (12, 1, 8), (11, 1, 3), (11, 5, 10)],
    [(0, 24, 23), (0, 22, 5), (0, 21, 7), (0, 20, 2),
     (1, 20, 9), (4, 20, 8), (4, 19, 10), (4, 17, 14)],
]


def audit(seed, sites, graph):
    if graph[:len(seed)] != seed:
        raise ValueError("changed old labels")
    n = len(graph)
    near = n % 4 >= 2
    top = 3*n + int(near)
    labels = {v for row in graph for v in row}
    differences = sorted(abs(v-w) for row in graph for v, w in combinations(row, 2))
    if (len(labels) != 2*n+1 or min(labels) != 0 or max(labels) != top or
            near and top-1 in labels or differences != list(range(1, 3*n))+[top]):
        raise ValueError("invalid literal labeling")
    known = {v for row in seed for v in row}
    loads = Counter()
    for row in graph[len(seed):]:
        parent = set(row) & known
        if len(parent) != 1:
            raise ValueError("wrong attachment or collision")
        loads.update(parent)
        known.update(row)
    expected = Counter(sites)
    expected[0] = n-len(seed)-len(sites)
    if loads != expected:
        raise ValueError("wrong attachment multiplicities")


def hooked_padding(s):
    # Here s is even. Add one pair to the inverse-doubling extremal pairing.
    k = 2*s+1
    pairs = [(i+1, k+1+(i*pow(2, -1, k)) % k) for i in range(k)]
    p, w = pairs[s+2]
    pairs[s+2] = (w, 2*k+1)
    return pairs + [(p, 2*k+3)]


def run():
    checked = Counter()
    peak = 0
    for seed in SEEDS:
        vertices = sorted({v for row in seed for v in row} - {0})
        cases = [[v] for v in vertices] + [vertices, vertices[::2], [1, 1] if 1 in vertices
                                           else [vertices[0], vertices[0]]]
        if len(seed) <= 4:
            cases += list(combinations(vertices, 2))
        for sites in cases:
            graphs = P["extend"](seed, sites)
            audit(seed, sites, graphs)
            checked["base"] += 1
            peak = max(peak, len(graphs))
        sites = vertices[:1]
        base = P["extend"](seed, sites)
        s = 3*len(seed) + len(base)-len(seed)
        choices = [(False, P["extremal"](s))]
        if s % 2 == 0:
            choices.append((True, hooked_padding(s)))
        for h, padding in choices:
            graph = P["extend"](seed, sites, padding, h)
            audit(seed, sites, graph)
            checked[f'padding_input{int(len(seed)%4>=2)}_hook{int(h)}'] += 1
            peak = max(peak, len(graph))
    for q in range(1, 101):
        pairs = P["correction"](q)
        c = 2*q+1
        if (sorted(v for pair in pairs for v in pair) != list(range(1, 2*c))+[2*c+1] or
                sorted(b-a for a,b in pairs) != [q]+list(range(q+2, q+c+1))):
            raise ValueError("hook correction")
        checked["correction"] += 1
    for old_order in range(1, 13):
        q = 3*old_order
        old_hook = int(old_order % 4 >= 2)
        old = set(range(1, q)) | {q+old_hook}
        for k in range(1, 2*q+3):
            new_hook = int((old_order+k) % 4 >= 2)
            new = set(range(1, q+3*k)) | {q+3*k+new_hook}
            added = sorted(new-old)
            slack = 2*sum(added[-k:])-sum(added)
            if (2*slack != k*(k-2*q-1)+2*(old_hook+new_hook) or
                    k <= 2*q and slack >= 0):
                raise ValueError("extension lower bound")
            checked["growth_bound"] += 1
    for seed in SEEDS[:2]:
        vertices = sorted({v for row in seed for v in row}-{0})
        reference = None
        for k in range(len(vertices)+1):
            for sites in combinations(vertices, k):
                graph = P["extend"](seed, sites, boundaries=3)
                audit(seed, sites, graph)
                triples = [tuple(sorted(abs(v-w) for v, w in combinations(row, 2))) for row in graph]
                if reference is None:
                    reference = triples
                if reference != triples:
                    raise ValueError("changed shared triangle partition")
                checked["shared_partition"] += 1
    seed = SEEDS[-1]
    graph = P["extend"](seed, [2])
    incident = Counter(v for row in graph for v in row)
    cut_triangles = [row for row in graph if all(incident[v]>1 for v in row)]
    if cut_triangles != [(0, 20, 2)]:
        raise ValueError("wrong central branch triangle")
    for broken, claim in [(graph, [4]), (graph[:-1], [2]),
                          (graph[:8]+[(0,0,1)]+graph[9:], [2])]:
        try:
            audit(seed, claim, broken)
        except ValueError:
            checked["negative"] += 1
        else:
            raise ValueError("accepted corrupted output")
    return dict(checks=dict(sorted(checked.items())), largest_graph=peak,
                example=dict(seed=seed, site=2, order=len(graph),
                             cut_triangle=cut_triangles[0], root_load=incident[0]-4))


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
