#!/usr/bin/env python3
r"""
# Private check splitting after hypergraph products with mixed column degrees

Let H1 and H2 be two sequences of full-row-rank binary parity-check matrices with positive kernel dimensions, uniformly bounded row and column weights, and lengths n_i tending to infinity. Assume the classical minimum distances satisfy d_i/log(n_i) → ∞ in each factor. Start with the canonical CSS generators of their hypergraph product. Repeatedly split checks in either order, using one private new data qubit per binary split. Write N for the final number of data qubits and K for the encoded dimension in qubits. If all final generators have weight at most six, including their new-qubit entries, then
$$
\limsup K/N \leq 49/397 \approx 0.123426 .
$$
The bound permits a positive fraction of columns of degree one or two in each seed and arbitrarily many descendants of an original check. There is a second formulation. When every original check has at most a fixed number T of final descendants, the output condition d_Q/log(N) → ∞ implies both classical distance assumptions. With that uniform tree-size bound, rate 0.15 and d_Q = Ω(√N) are incompatible. For unbounded tree sizes the rate theorem uses the two classical distance assumptions.

## Operation and projection

For a private X split, partition an X row's support into two disjoint sets, add a new qubit to both children, and add that qubit to each Z row having odd intersection with the first set. A private Z split exchanges the two sectors. The children sum to the parent on the old coordinates. The rank of the splitting sector increases by one, and the opposite sector undergoes an injective linear extension, so each split preserves the logical dimension. In the final code, the descendant rows of each original check form a tree. Every tree edge has its own data qubit. Its only same-sector incidences are its endpoints. Each original support occurrence belongs to one descendant vertex.

Write `m_i,n_i,e_i` for the number of rows, columns and ones in seed i, and `k_i=n_i-m_i`. The input product has n1 n2 variable-variable qubits, m1 m2 check-check qubits and K=k1 k2 logical qubits. Its X roots are labelled (a,j) by a row of the first factor and a column of the second. The Z roots (i,b) have the other pair of index types. Their overlap is empty unless both H1[a,i] and H2[b,j] are one. In that case it consists of the two qubits (i,j) and (a,b). These assertions also follow directly from the standard product matrices [H1⊗I | I⊗H2ᵀ] and [I⊗H2 | H1ᵀ⊗I]. The first blocks have full row rank in their respective sectors.

One may restrict each seed to selected rows and columns in an already split diagram. Keep the surviving product coordinates, surviving root trees and their own private edge qubits. Erase other coordinates and fragments. The restricted diagram still commutes. A removed original qubit has no X and Z incidence simultaneously among retained roots. An erased tree edge belongs in its own sector only to the erased root, so it also contributed no retained X-Z overlap. A kept root still has its original tree, with surviving terminal assignments and possibly more free slots. Thus the number of qubits in this relaxed diagram bounds the actual final N from below. This restriction will only be used with full-rank classical pivots that preserve each k_i.

## Removing the singleton error

Work along any subsequence with rate bounded below by a fixed positive constant. Since N≥n1 n2, each n_i is O(k_i). For a single classical factor, simultaneously remove all weight-one columns and their incident rows. While the classical distance is greater than two these pivot rows are distinct. The remaining matrix has full row rank and the same k. Any remaining kernel vector of weight w extends by at most Cw pivot bits, where C is the original maximum column weight. Indeed only pivot equations touching one of its nonzero entries can require an extension bit. Each round divides the distance by at most C+1. Every fixed number of rounds therefore retains distance growing faster than log n, and zero columns remain absent.

Fix a positive epsilon. At most O(1/epsilon) rounds can each remove more than epsilon k columns, because n=O(k) and pivots never change k. Stop with at most epsilon k singleton columns. Perform this independently in the two seeds and apply the preceding restriction to their diagrams. All sizes henceforth refer to the retained seeds.

Use a multigraph with one vertex per row and a dummy vertex. Represent every weight-two column by the edge between its rows and every singleton by an edge to the dummy. A cycle sums to a kernel vector of weight its length. A pair of parallel edges is a cycle of length two. If the low-degree columns outnumbered m+1 by a fixed positive multiple of k, the graph on m+1=O(k) vertices would have average degree at least 2 plus a fixed constant. Remove vertices of degree zero and one until the minimum degree is at least two. This preserves cycles and does not decrease the average degree while it exceeds two. The irregular Moore bound then gives a cycle of length O(log n), contradicting the retained distance. Consequently the number of columns of degree at most two is at most m+o(k). As singleton columns cost one additional incidence relative to degree two,
$$
 e\ge 3n-m-\epsilon k-o(k)=3k+2m-\epsilon k-o(k).
$$
Constants in these estimates may depend on the degree bounds and the original positive rate bound. First take the large-size limit for each fixed epsilon, then let epsilon tend to zero.

## How much support do the private edges consume?

An X root (a,j) has r first-block qubits, one per variable in row a of H1, and c second-block qubits, one per row incident to column j of H2. Each of its rc pairs consisting of one qubit of each type specifies a distinct opposite root. The product of that opposite root's final fragments cancels its own private edges. Commutation with every fragment of the X root forces odd boundary precisely at the vertices that carry the two original overlap qubits. On a tree the required X edges in this product form the unique path between them. Every edge on that path therefore consumes at least one support incidence of that opposite root's descendants. Multiple original opposite roots charge separately. The argument also holds with X and Z interchanged.

Let L denote the sum of these distances over all pairs in all roots of both sectors. If there are A new private qubits, the final diagram has m1 n2+n1 m2+A check fragments. They have total support at least
$$
  e_1(n_2+m_2)+e_2(n_1+m_1)+2A+L.
$$
The middle term counts both same-sector endpoints of every private edge. The other-sector appearances are disjoint from these endpoints. Comparing with the six-site budget per fragment gives
$$
 N\ge n_1n_2+m_1m_2+
 \tfrac14\left[e_1(n_2+m_2)+e_2(n_1+m_1)-6(m_1n_2+n_1m_2)+L\right]. \tag{1}
$$

Consider one second-block terminal at vertex v of a nontrivial tree, with vertex degree h. There are at most 5-h first-block terminals at v. At v and its h neighbors combined there are at most (5-h)+5h. The sum of the distances to all r first-block terminals is therefore at least each of
$$
 r-5+h,\qquad 2r-10-3h.
$$
Here h≥1. The first estimate implies a bound r-4. Three quarters of the first estimate and one quarter of the second imply the bound 5(r-5)/4. For a singleton tree all terminal distances vanish and r+c≤6. The second bound still holds. Only c=1,r=5 can violate the first bound, by one. If l_i is the number of singleton columns in factor i, summing gives
$$
\begin{aligned}
 L&\ge 2e_1e_2-4(m_1e_2+m_2e_1)-m_1l_2-m_2l_1,\\
 L&\ge \tfrac52e_1e_2-\tfrac{25}4(m_1e_2+m_2e_1).
\end{aligned} \tag{2}
$$

## Optimizing the whole-product cost

Put t_i=m_i/k_i, s=t1+t2 and p=t1 t2. These ratios stay bounded on the chosen subsequence. The raw length gives N/K≥1+s+2p. In (1), substitute either line of (2). Both resulting polynomials are increasing in each e_i throughout the relevant limiting range e_i/k_i≥3+2t_i. For the first polynomial the unscaled derivative in e1 divided by k2 is 1-2t2+2e2/k2. For the second it is 1-17t2/4+5e2/(2k2). At e2/k2=3+2t2 both are positive and bounded away from zero. The corresponding expressions with indices exchanged have the same property. Lowering e_i/k_i to 3+2t_i therefore changes the bound by at most O(epsilon)+o(1), including the singleton error. Equation (1) yields the simultaneous lower bounds
$$
 \frac{N}{K}\ge\max\left\{1+s+2p, 7+\tfrac32s-p, \tfrac{65}{8}+\tfrac9{16}s-\tfrac{11}{4}p\right\}-O(\epsilon)-o(1). \tag{3}
$$
For 0≤s≤6/7, use p≤s²/4 in the last expression. The resulting concave quadratic has values 65/8 and 397/49 at the interval endpoints, and 65/8>397/49. For 6/7≤s≤3 use the middle expression, bounded below by 7+3s/2-s²/4, which increases on that interval and equals 397/49 at its left endpoint. For s≥3 take one third of the first expression and two thirds of the middle expression to obtain 5+4s/3≥9. Sending epsilon to zero gives the stated cap. It is an upper bound, with no assertion of attainability.

## Distance under bounded local splits

Let at most T final rows descend from an original root. Lift any original Z logical by assigning zero to every Z-private edge. Within each X tree its original support has even total parity, so there is a unique assignment to the X-tree edges that gives even incidence at all vertices. This makes the vector commute with all final X rows. A tree disjoint from the support requires no nonzero assignment. If the lift were a Z stabilizer, the zero values on Z-private edges would force the coefficients of the Z fragments to be constant on each Z tree. Restricting to the old coordinates would make the original vector a Z stabilizer. Thus the lifted logical is nontrivial. If an original qubit touches at most D same-sector roots, its weight increases by a factor of at most 1+D(T-1). The X sector has the same bound by exchanging the labels.

Each full-row-rank factor with positive dimension supplies a logical of weight equal to its classical distance. Explicitly, pair a nonzero minimum-weight column kernel vector in one factor with a unit vector outside the other factor's row space. Put their tensor product on the variable-variable coordinates and zero on the check-check coordinates. Its pairing with a dual tensor logical is odd, choosing a unit vector on a nonzero coordinate and a kernel vector that pairs with the first unit vector. Exchanging the factors and X/Z gives the other distance bound. With bounded T and original degrees, the final distance is therefore at most a fixed multiple of either classical distance. If lengths failed to diverge in either factor, the same argument would bound final distance by a constant.

## Scope

The finite rate cap 32/337 in public PHYS-0001 PR 3701 applies when every seed column has degree at least three, with an asymptotic extension for a vanishing fraction of exceptions. The new bound permits extensive low-degree columns under a superlogarithmic distance condition. For example, appending a variable copy to every coordinate of a classical code via H'=[[H,0],[I,I]] gives a full-row-rank seed with half its columns of degree one, the same kernel dimension, and twice the original distance. Mixed degrees occur even in asymptotically good classical code families. The uniform size restriction on each descendant tree is needed only to infer the seed distance from the output distance in this proof. Bulk row-rank deficiency, shared private qubits between roots, global changes of generator basis and other weight-reduction procedures remain outside this result. The argument supplies no circuit-level threshold.

The singleton pivot and low-degree graph argument for ordinary products is documented in PHYS-0001 PR 203. PR 3701 develops the private-tree budget and path-parity argument for seeds of minimum column degree three. Here restriction after interleaved splitting lets the two arguments operate on the same peeled matrices. https://github.com/Okidoki9903/unsolved-science/pull/203 and https://github.com/Okidoki9903/unsolved-science/pull/3701

Alon, Hoory and Linial, *The Moore Bound for Irregular Graphs*. https://doi.org/10.1007/s003730200002

Tillich and Zémor give the hypergraph product. Sabo et al. also consider classical weight reduction in the factors before taking a product. The order here is the reverse. https://arxiv.org/abs/0903.0566 and https://arxiv.org/abs/2402.05228

Run with Python 3.10 or later for the finite replays. Use --proof to print this note.
"""

from collections import deque
from fractions import Fraction as F
from itertools import combinations, product
from random import Random


def algebra():
    def bounds(t1, t2):
        n1, n2 = 1 + t1, 1 + t2
        e1, e2 = 3 + 2 * t1, 3 + 2 * t2
        raw = n1 * n2 + t1 * t2
        support = e1 * (n2 + t2) + e2 * (n1 + t1) - 6 * (t1 * n2 + n1 * t2)
        cross = t1 * e2 + t2 * e1
        return (raw, raw + (support + 2 * e1 * e2 - 4 * cross) / 4,
                raw + (support + F(5, 2) * e1 * e2 - F(25, 4) * cross) / 4)

    # Both sides are of degree at most one separately in t1 and in t2.
    for t1, t2 in ((F(0), F(0)), (F(1), F(0)), (F(0), F(1)), (F(1), F(1))):
        s, p = t1 + t2, t1 * t2
        assert bounds(t1, t2) == (1 + s + 2 * p, 7 + F(3, 2) * s - p,
                                  F(65, 8) + F(9, 16) * s - F(11, 4) * p)
    threshold = F(397, 49)
    s = F(6, 7)
    assert F(65, 8) > threshold
    assert 7 + F(3, 2) * s - s * s / 4 == threshold
    assert F(65, 8) + F(9, 16) * s - F(11, 16) * s * s == threshold
    assert 5 + F(4, 3) * 3 == 9 > threshold
    assert 1 / threshold < F(3, 20)
    print(f"Exact length cap: N/K >= {threshold}, rate <= {1 / threshold}.")


def terminal_bounds():
    cases = 0
    for c in range(1, 7):
        for r in range(7 - c):
            assert 0 >= r - 4 - int(c == 1)
            assert 0 >= F(5, 4) * (r - 5)
            cases += 1
    for degree in range(1, 6):
        for local in range(6 - degree):
            for neighboring in range(5 * degree + 1):
                # Distance is >=2 for the remainder. Each extra distant site
                # increases this cost by two, faster than either lower bound.
                for distant in (0, 1):
                    r = local + neighboring + distant
                    cost = neighboring + 2 * distant
                    assert cost >= r - 4
                    assert cost >= F(5, 4) * (r - 5)
                    cases += 1
    print(f"Local support: {cases} terminal configurations and both affine tails.")


def tree_from_prufer(sequence, vertex_count):
    """Decode a Prüfer sequence, keeping both endpoints of every edge."""
    adjacency = [[] for _ in range(vertex_count)]
    remaining = [1] * vertex_count
    for neighbor in sequence:
        remaining[neighbor] += 1
    for neighbor in sequence:
        leaf = remaining.index(1)
        adjacency[leaf].append(neighbor)
        adjacency[neighbor].append(leaf)
        remaining[leaf] -= 1
        remaining[neighbor] -= 1
    if vertex_count > 1:
        first, second = (vertex for vertex, degree in enumerate(remaining) if degree == 1)
        adjacency[first].append(second)
        adjacency[second].append(first)
    return adjacency


def exhaustive_tree_replay():
    """Minimize the terminal cost directly by filling the nearest available slots."""
    trees = budgets = exceptions = 0
    for size in range(1, 7):
        for sequence in product(range(size), repeat=max(0, size - 2)):
            adjacency = tree_from_prufer(sequence, size)
            trees += 1
            for start in range(size):
                distances = {start: 0}
                queue = deque([start])
                while queue:
                    vertex = queue.popleft()
                    for neighbor in adjacency[vertex]:
                        if neighbor not in distances:
                            distances[neighbor] = distances[vertex] + 1
                            queue.append(neighbor)
                # Reserve one second-block terminal at start. Any other
                # second-block or opposite-sector entries only consume slots.
                slots = []
                for vertex, distance in distances.items():
                    available = 6 - len(adjacency[vertex]) - (vertex == start)
                    slots.extend([distance] * available)
                costs = [0]
                for distance in sorted(slots):
                    costs.append(costs[-1] + distance)
                for r, cost in enumerate(costs):
                    assert 4 * cost >= 5 * (r - 5)
                    if cost < r - 4:
                        assert size == 1 and r == 5 and cost == 0
                        exceptions += 1
                    budgets += 1
    assert trees == 1442 and exceptions == 1
    print(f"Labeled trees: {trees} through six vertices, {budgets} exact "
          f"root/terminal-count minima, {exceptions} singleton exception.")


def rank(vectors):
    pivots = {}
    for vector in vectors:
        while vector:
            pivot = vector.bit_length() - 1
            if pivot not in pivots:
                pivots[pivot] = vector
                break
            vector ^= pivots[pivot]
    return len(pivots)


def bits(vector):
    while vector:
        bit = vector & -vector
        yield bit.bit_length() - 1
        vector ^= bit


def mask(indices):
    return sum(1 << i for i in indices)


def codewords(columns):
    syndromes = [0]
    for col in columns:
        syndromes.extend(x ^ col for x in tuple(syndromes))
    return [word for word, syndrome in enumerate(syndromes) if word and not syndrome]


def shortest_low_cycle(columns, rows):
    edges = []
    for col in columns:
        check_ids = list(bits(col))
        if len(check_ids) == 1:
            edges.append((check_ids[0], rows))
        elif len(check_ids) == 2:
            edges.append(tuple(check_ids))
    adjacency = [[] for _ in range(rows + 1)]
    for edge, (u, v) in enumerate(edges):
        adjacency[u].append((v, edge))
        adjacency[v].append((u, edge))
    best = None
    for excluded, (start, end) in enumerate(edges):
        queue = deque([(start, 0)])
        seen = {start}
        while queue:
            vertex, distance = queue.popleft()
            if vertex == end:
                cycle = distance + 1
                best = cycle if best is None else min(best, cycle)
                break
            for neighbor, edge in adjacency[vertex]:
                if edge != excluded and neighbor not in seen:
                    seen.add(neighbor)
                    queue.append((neighbor, distance + 1))
    return best


def classical_replay():
    tested = peeled_cases = cyclic_cases = 0
    for m, n in ((3, 5), (3, 6), (3, 7), (4, 7)):
        for cols in combinations(range(1, 1 << m), n):
            if rank(cols) != m:
                continue
            tested += 1
            words = codewords(cols)
            distance = min(w.bit_count() for w in words)
            cycle = shortest_low_cycle(cols, m)
            if cycle is not None:
                cyclic_cases += 1
                assert cycle >= distance
            leaves = [col for col in cols if col.bit_count() == 1]
            if not leaves:
                continue
            peeled_cases += 1
            removed_rows = sum(leaves)
            residual = [col & ~removed_rows for col in cols if col.bit_count() != 1]
            residual_rank = rank(residual)
            assert residual_rank == m - len(leaves)
            assert len(residual) - residual_rank == n - m
            reduced_distance = min(w.bit_count() for w in codewords(residual))
            max_degree = max(col.bit_count() for col in cols)
            assert distance <= (1 + max_degree) * reduced_distance
    print(f"Classical seeds: {tested} full-rank cases, {peeled_cases} pivot replays, "
          f"{cyclic_cases} low-column graph cycles.")


def root_rows(h1, h2):
    n1, n2 = len(h1), len(h2)
    m1, m2 = max(h1).bit_length(), max(h2).bit_length()
    x_roots = {(a, j): {i * n2 + j for i in range(n1) if h1[i] >> a & 1}
                         | {n1 * n2 + a * m2 + b for b in bits(h2[j])}
               for a in range(m1) for j in range(n2)}
    z_roots = {(i, b): {i * n2 + j for j in range(n2) if h2[j] >> b & 1}
                         | {n1 * n2 + a * m2 + b for a in bits(h1[i])}
               for i in range(n1) for b in range(m2)}
    return x_roots, z_roots


def fragments(groups):
    return [row for rows in groups.values() for row in rows]


def make_split(groups, owners, side, edge, rng):
    candidates = [(root, number) for root, rows in groups[side].items()
                  for number, row in enumerate(rows) if len(row) > 2]
    rng.shuffle(candidates)
    opposite = fragments(groups[1 - side])
    for root, number in candidates:
        support = groups[side][root][number]
        sites = list(sorted(support))
        for _ in range(12):
            rng.shuffle(sites)
            part = set(sites[: len(sites) // 2])
            affected = [row for row in opposite if len(row & part) % 2]
            if any(len(row) >= 6 for row in affected):
                continue
            groups[side][root][number] = part | {edge}
            groups[side][root].append(support.difference(part) | {edge})
            for row in affected:
                row.add(edge)
            owners[side][edge] = root
            return True
    return False


def subtree_groups(rows, own_edges):
    tree = [[] for _ in rows]
    for edge in own_edges:
        endpoints = [i for i, row in enumerate(rows) if edge in row]
        assert len(endpoints) == 2
        a, b = endpoints
        tree[a].append((b, edge))
        tree[b].append((a, edge))
    parent = {0: (None, None)}
    order = [0]
    for node in order:
        for neighbor, edge in tree[node]:
            if neighbor not in parent:
                parent[neighbor] = node, edge
                order.append(neighbor)
    assert len(own_edges) + 1 == len(order) == len(rows)
    return list(reversed(order)), parent


def route_count(rows, edges, terminals, limit):
    order, parent = subtree_groups(rows, edges)
    horizontal = [sum(q < limit for q in row & terminals) for row in rows]
    vertical = [len(row & terminals) - h for row, h in zip(rows, horizontal)]
    all_h, all_v = sum(horizontal), sum(vertical)
    path_total = 0
    for node in order[:-1]:
        h, v = horizontal[node], vertical[node]
        path_total += h * (all_v - v) + v * (all_h - h)
        up, _ = parent[node]
        horizontal[up] += h
        vertical[up] += v
    return path_total


def audit_restriction(groups, owners, h1, h2, chosen):
    rows1, cols1, rows2, cols2 = chosen
    n1, n2 = len(h1), len(h2)
    m2 = max(h2).bit_length()
    vv = n1 * n2
    original = {i * n2 + j for i in cols1 for j in cols2}
    original.update(vv + a * m2 + b for a in rows1 for b in rows2)
    root_ids = ({(a, j) for a in rows1 for j in cols2},
                {(i, b) for i in cols1 for b in rows2})
    selected_edges = [{q for q, owner in color.items() if owner in roots}
                      for color, roots in zip(owners, root_ids)]
    kept = original | selected_edges[0] | selected_edges[1]
    new = [{key: [row & kept for row in groups[color][key]] for key in roots}
           for color, roots in enumerate(root_ids)]
    for x in fragments(new[0]):
        assert len(x) <= 6
        for z in fragments(new[1]):
            assert len(z) <= 6 and len(x & z) % 2 == 0

    total_paths = 0
    for color in (0, 1):
        paths, aggregate_edges = 0, 0
        for key, root in new[color].items():
            private = {q for q, owner in owners[color].items() if owner == key}
            paths += route_count(root, private, original, vv)
        for opposite_root in new[1 - color].values():
            combined = set()
            for row in opposite_root:
                combined.symmetric_difference_update(row)
            aggregate_edges += len(combined & selected_edges[color])
        assert paths == aggregate_edges
        total_paths += paths

    e1 = sum(sum(h1[i] >> a & 1 for a in rows1) for i in cols1)
    e2 = sum(sum(h2[j] >> b & 1 for b in rows2) for j in cols2)
    l1 = sum(sum(h1[i] >> a & 1 for a in rows1) == 1 for i in cols1)
    l2 = sum(sum(h2[j] >> b & 1 for b in rows2) == 1 for j in cols2)
    nn1, nn2, mm1, mm2 = len(cols1), len(cols2), len(rows1), len(rows2)
    cross = mm1 * e2 + mm2 * e1
    assert total_paths >= 2 * e1 * e2 - 4 * cross - mm1 * l2 - mm2 * l1
    assert total_paths >= F(5, 2) * e1 * e2 - F(25, 4) * cross
    old_weight = e1 * (nn2 + mm2) + e2 * (nn1 + mm1)
    checks = mm1 * nn2 + nn1 * mm2
    assert 4 * (len(kept) - len(original)) >= old_weight - 6 * checks + total_paths
    return new, total_paths


def lift(original_logical, side, groups, owners):
    opposite = 1 - side
    expanded = set(original_logical)
    for key, rows in groups[opposite].items():
        edges = {q for q, owner in owners[opposite].items() if owner == key}
        order, parent = subtree_groups(rows, edges)
        parity = [len(original_logical & row) % 2 for row in rows]
        for node in order[:-1]:
            up, edge = parent[node]
            if parity[node]:
                expanded.add(edge)
                parity[up] ^= 1
        assert not parity[0]
    assert all(len(expanded & row) % 2 == 0 for row in fragments(groups[opposite]))
    own = [mask(row) for row in fragments(groups[side])]
    assert rank(own + [mask(expanded)]) == rank(own) + 1
    return expanded


def quantum_replay():
    rng = Random(921073)
    h1 = (1, 3, 5, 9, 6, 10, 12)
    h2 = (8, 3, 5, 9, 6, 10, 12)
    roots = root_rows(h1, h2)
    groups = [{key: [value.copy()] for key, value in color.items()} for color in roots]
    owners = [{}, {}]
    n1, n2 = len(h1), len(h2)
    m1, m2 = max(h1).bit_length(), max(h2).bit_length()
    original_n = n1 * n2 + m1 * m2
    accepted = 0
    for step in range(40):
        success = make_split(groups, owners, step % 2, original_n + accepted, rng)
        accepted += int(success)
    assert all(len(edges) >= 10 for edges in owners)
    k = original_n + accepted - sum(rank(mask(row) for row in fragments(color))
                                    for color in groups)
    assert k == (n1 - m1) * (n2 - m2) == 9
    coords = tuple(set(range(d)) for d in (m1, n1, m2, n2))
    _, full_paths = audit_restriction(groups, owners, h1, h2, coords)
    assert full_paths > 0
    # Independently pivot the first factor's singleton at row 0 and the
    # second factor's singleton at row 3. Then try 40 arbitrary restrictions.
    pivot = (coords[0] - {0}, coords[1] - {0}, coords[2] - {3}, coords[3] - {0})
    restricted, _ = audit_restriction(groups, owners, h1, h2, pivot)
    kept_private = sum(len(rows) - 1 for color in restricted for rows in color.values())
    punctured_n = len(pivot[0]) * len(pivot[2]) + len(pivot[1]) * len(pivot[3]) + kept_private
    assert punctured_n - sum(rank(mask(row) for row in fragments(color))
                             for color in restricted) == k
    for _ in range(40):
        subset = tuple({i for i in indices if rng.random() < 0.65} for indices in coords)
        audit_restriction(groups, owners, h1, h2, subset)
    lifts = 0
    for color, first, other in ((1, h1, h2), (0, h2, h1)):
        other_words = codewords(other)
        max_children = max(len(rows) for rows in groups[1 - color].values())
        max_old_degree = max(sum(q in row for row in roots[1 - color].values())
                             for q in range(original_n))
        for word in codewords(first):
            for unit in range(len(other)):
                if not any(w >> unit & 1 for w in other_words):
                    continue
                support = ({i * n2 + unit for i in bits(word)} if color == 1
                           else {unit * n2 + j for j in bits(word)})
                expanded = lift(support, color, groups, owners)
                assert len(expanded) <= (1 + max_old_degree * (max_children - 1)) * len(support)
                lifts += 1
    print(f"Quantum diagram: {accepted} alternating X/Z splits, K={k}, "
          f"N={original_n}->{original_n + accepted}, {full_paths} routed edges "
          f"with multiplicity, 42 restrictions and {lifts} nontrivial logical lifts.")


def split_order_replay():
    first = (1, 3, 5, 6)
    second = (1, 3, 5, 6, 9, 10)
    scheduled = ((0,) * 12 + (1,) * 12, (1,) * 12 + (0,) * 12, (1, 0) * 12)
    programs = restrictions = accepted = 0
    for h1, h2 in ((first, second), (second, first)):
        for schedule in scheduled:
            rng = Random(7103 + programs)
            roots = root_rows(h1, h2)
            groups = [{key: [row.copy()] for key, row in side.items()} for side in roots]
            owners = [{}, {}]
            m1, m2 = max(h1).bit_length(), max(h2).bit_length()
            n1, n2 = len(h1), len(h2)
            size = n1 * n2 + m1 * m2
            for side in schedule:
                if make_split(groups, owners, side, size, rng):
                    size += 1
                    accepted += 1
            assert owners[0] and owners[1]
            assert size - sum(rank(map(mask, fragments(side))) for side in groups) == (n1 - m1) * (n2 - m2)
            coordinates = tuple(set(range(length)) for length in (m1, n1, m2, n2))
            _, paths = audit_restriction(groups, owners, h1, h2, coordinates)
            assert paths > 0
            restrictions += 1
            for _ in range(6):
                chosen = tuple({i for i in indices if rng.randrange(3)} for indices in coordinates)
                audit_restriction(groups, owners, h1, h2, chosen)
                restrictions += 1
            programs += 1
    print(f"Unequal seeds: {programs} X-first, Z-first or alternating schedules, "
          f"{accepted} splits and {restrictions} restriction checks.")


def negative_control():
    """Both seeds are the length-four single-parity-check code of distance two."""
    h = (1, 1, 1, 1)
    check_sets = root_rows(h, h)
    x, z = ([mask(row) for row in side.values()] for side in check_sets)
    size = len(h) ** 2 + 1
    dimension = size - rank(x) - rank(z)
    assert (size, dimension) == (17, 9)
    assert max(check.bit_count() for check in x + z) == 5
    assert all((a & b).bit_count() % 2 == 0 for a in x for b in z)
    for detect, stabilize in ((x, z), (z, x)):
        assert all(any(check & (1 << i) for check in detect) for i in range(size))
        assert any(
            all((operator & check).bit_count() % 2 == 0 for check in detect)
            and rank(stabilize + [operator]) > rank(stabilize)
            for operator in map(mask, combinations(range(size), 2))
        )
    assert F(dimension, size) > F(49, 397)
    print("Distance-premise control: [[17,9,2]] has check weight five and rate 9/17.")


if __name__ == "__main__":
    import sys

    if sys.argv[1:] == ["--proof"]:
        print(__doc__)
        raise SystemExit(0)
    if sys.argv[1:]:
        raise SystemExit("Use no arguments for the replay, or --proof for the theorem.")
    if not __debug__:
        raise SystemExit("Run without Python's -O option to enable the replay assertions.")
    algebra()
    terminal_bounds()
    exhaustive_tree_replay()
    classical_replay()
    quantum_replay()
    split_order_replay()
    negative_control()
