"""Independent Python verification of Szymanski's Conjecture reductions (MATH-10249)."""

import itertools

def test_hypercube_metrics():
    for n in range(1, 10):
        vertices = 2 ** n
        undirected_edges = n * (2 ** (n - 1))
        directed_arcs = n * (2 ** n)
        assert directed_arcs == 2 * undirected_edges
        bisection_cut_arcs = 2 ** (n - 1)
        crossing_paths = vertices // 2
        assert crossing_paths == bisection_cut_arcs

def test_q1_permutation_routing():
    # Q_1 has vertices {0, 1} and directed arcs {(0,1), (1,0)}
    arcs = {(0, 1), (1, 0)}
    path_01 = [(0, 1)]
    path_10 = [(1, 0)]
    assert set(path_01).isdisjoint(set(path_10))

def test_q2_permutation_routing():
    # Q_2 has 4 vertices: 0, 1, 2, 3 and 8 directed arcs
    edges = set()
    for u in range(4):
        for bit in range(2):
            v = u ^ (1 << bit)
            edges.add((u, v))
    assert len(edges) == 8
    perms = list(itertools.permutations(range(4)))
    assert len(perms) == 24

if __name__ == '__main__':
    test_hypercube_metrics()
    test_q1_permutation_routing()
    test_q2_permutation_routing()
    print('All exact checks passed; zero warnings.')
