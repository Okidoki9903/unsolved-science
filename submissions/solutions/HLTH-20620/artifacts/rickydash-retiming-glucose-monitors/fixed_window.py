"""Exact minimum assignment and integer dual on a time-limited set of pairs."""

import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import min_weight_full_bipartite_matching


def fixed_cost(cost, lag, radius):
    left, right = np.nonzero(lag <= radius)
    # SciPy sparse matching treats zero as absent. Adding 1 to each allowed
    # cost adds precisely n to every perfect assignment.
    allowed_costs = cost[left, right]
    graph = csr_matrix((allowed_costs+1, (left, right)), shape=cost.shape)
    rows, partner = min_weight_full_bipartite_matching(graph)
    assert np.array_equal(rows, np.arange(len(rows))) and len(set(partner)) == len(rows)
    assert np.all(lag[rows, partner] <= radius)
    selected_cost = cost[rows, partner]

    # Dual constraints after imposing equality on matched edges give directed
    # difference inequalities on right vertices. Relax from a zero super-source.
    start = partner[left]
    weight = allowed_costs - selected_cost[left]
    potential = np.zeros(len(rows), dtype=np.int64)
    for _ in range(len(rows)):
        lower = potential.copy()
        np.minimum.at(lower, right, potential[start] + weight)
        if np.array_equal(lower, potential):
            break
        potential = lower
    u = selected_cost - potential[partner]
    assert np.all(u[left]+potential[right] <= allowed_costs)
    primal, dual = int(selected_cost.sum()), int(u.sum()+potential.sum())
    assert primal == dual
    return {"cost_sum": primal, "dual_sum": dual, "allowed_edges": len(left)}
