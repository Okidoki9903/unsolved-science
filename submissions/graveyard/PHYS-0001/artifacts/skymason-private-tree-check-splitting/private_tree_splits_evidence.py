#!/usr/bin/env python3
r"""
# PHYS-0001. Private check splitting after a hypergraph product

## Result

Let two binary parity-check matrices have full row rank and at least three ones in every column. Their sizes, row degrees and column degrees may differ. Form their ordinary hypergraph product. Split original check supports into smaller CSS checks using private tree ancillas, in any order. If every final check has weight at most six, the final encoding rate is at most

$$B=32/337=0.094955489614\ldots.$$

The estimate holds at every finite length, without a distance or noise assumption. An elementary independent certificate gives the weaker bound $72/583=0.123499\ldots$ and also handles private connected graphs with cycles under the dimension hypothesis below. The constant $32/337$ is the maximum of a lower bound on overhead expressed as a rate cap. Existence of a code attaining it is open here.

## Which operation is covered

A binary split cuts an X check's support into disjoint pieces, adds one private data qubit, and puts X on that qubit in both replacement checks. Every Z check with odd intersection with the first piece also acquires Z on the new qubit. The two children replace their parent. Z splits are defined by exchanging X and Z. The products of the children recover the parent on old qubits. Adding the edge coordinate lifts the rank of the split sector by one. Opposite checks are extended by a linear functional of their old rows, which preserves their rank. Thus each split increments the physical size and total check rank by one and leaves the logical dimension unchanged. Opposite lifts preserve all commutation relations.

After multiple splits of the same original row, the final fragments are the vertices of a tree. Each private same-sector ancilla occurs once at each endpoint of its edge and in no other same-sector block. Each original support occurrence is assigned to a single vertex. Opposite-sector private ancillas may appear anywhere consistent with commutation. This incidence description alone suffices for the proof, and allows interleaved splits. In particular the final check weights need not have been satisfied at any intermediate step.

## The path forced by a pair of checks

Let factor $i$ have $m_i$ rows and $n_i$ columns. Denote its row supports by $H_i(a)$ and its column supports by $H_i^{-1}(j)$. Standard product checks are
$$H_X=[H_1\otimes I_{n_2}\mid I_{m_1}\otimes H_2^T],\qquad
H_Z=[I_{n_1}\otimes H_2\mid H_1^T\otimes I_{m_2}].$$
A particular X generator $(a,j)$ has $r=|H_1(a)|$ old qubits of the first type and $c=|H_2^{-1}(j)|$ of the second type. For every ordered choice of one of each, exactly one original Z check intersects this X check at precisely these two qubits. This is a complete bipartite graph $K_{r,c}$ on the old qubits of this one X generator. The corresponding statement holds for each original Z generator.

Multiply all final fragments of a single original Z check. Every Z-private ancilla cancels because it appears at both ends of one edge. Commuting this product against every vertex of an original X-check tree forces the following parity condition. The odd-degree vertices of the X edges present in this product are exactly those with odd original overlap. For a pair of overlap sites attached to distinct vertices, the edge set in a tree is exactly the unique path between them. A pair on one vertex needs zero edges. Every edge with odd aggregate coefficient requires at least one actual Z fragment to use that qubit. Distinct original Z blocks contribute separately to the sum of check weights. Interchanging X and Z gives a second, simultaneous inequality. In a connected graph, an edge set with this boundary contains a path, so its length is at least the graph distance.

## Both check-weight budgets

Write $A,B'$ for the numbers of X-private and Z-private edges, respectively, and $p_X=m_1n_2,\ p_Z=n_1m_2$ for the original number of checks. Let $W_X,W_Z$ be their total original weights. Write $S_X$ for the sum of the distances of the $K_{r,c}$ pairs in all X blocks, and $S_Z$ for the symmetric quantity.

All X support occurrences together include $W_X$ old-site appearances, $2A$ same-sector edge appearances and at least $S_Z$ opposite-sector appearances. There are $p_X+A$ final X rows. Likewise there are $p_Z+B'$ final Z rows. Therefore
$$4A\ge W_X-6p_X+S_Z,\qquad 4B'\ge W_Z-6p_Z+S_X.$$
The physical length is $n_1n_2+m_1m_2+A+B'$. The full-row-rank product has $K=(n_1-m_1)(n_2-m_2)$. This follows from independence of the first block of $H_X$ and the first block of $H_Z$, within their respective sectors. The gadget preserves $K$.

Let $L(r)$ be the minimum total distance for the pairs of $K_{r,3}$ whose terminals are attached to a private tree. Every tree vertex can hold at most $6-\deg(v)$ terminals. This capacity counts only the original terminals and same-sector edges and hence also holds when other ancillas consume slots. For an X block with $r$ first-type sites and $c\ge3$ second-type sites, select any three of the latter. Its total routing cost is at least $L(r)$. Apply the symmetric inequality to each Z block.

Let $t_i=m_i/n_i$, let $\mu_i$ be the mean row degree of matrix $i$, and let $\lambda_i$ be the mean of $L(r)$ over its rows. The minimum column degree gives $t_i\mu_i\ge3$. Full row rank gives $t_i\le1$. In particular $\mu_i\ge3$. Summing both support budgets and dividing by $n_1n_2$ gives
$$\frac{N}{n_1n_2}\ge 1+t_1t_2+
\tfrac14\big[t_1(\mu_1-3+\lambda_1)+t_2(\mu_2-3+\lambda_2)\big].$$
For example, the X rows have total weight at least $p_X(\mu_1+3)$, and their routing cost is at least $p_X\lambda_1$.

Set $a_i=3/\mu_i\le t_i$. Replacing each $t_i$ by $a_i$ decreases the length lower bound and increases the upper-bound numerator $(1-t_1)(1-t_2)$. It is enough to prove the one-factor inequality, with $a=3/\mu$,
$$(1-a)^2\le B\big[1+a^2+\tfrac12 a(\mu-3+\lambda)\big].$$
Indeed the rectangular numerator is the average of the two square numerators minus $(a_1-a_2)^2/2$. The rectangular denominator is the average of the two square denominators minus exactly the same number. Since $B<1$, the two diagonal inequalities imply the rectangular one.

## An elementary certificate

In any private connected graph satisfying the vertex capacity, fix one of the three second-type terminals at vertex $v$. If there is more than one vertex, its degree $d$ is at least one and at most five. At most $5-d\le4$ first-type terminals can be at $v$. The number within distance at most one is at most $(5-d)+5d=5+4d$. The sum of these two ball counts is at most $10+3d\le25$. Adding the counts of terminals at distance at least one and at least two gives distances at least $2r-25$ per second-type terminal. A single-vertex graph has $r\le3$ and satisfies all these bounds. Thus a convex lower bound for every $r$ is
$$\ell(r)=\max(0,3r-12,6r-75).$$
Jensen gives $\lambda\ge\ell(\mu)$. For $\mu\ge3$ the diagonal rate is at most
$$\frac{2(\mu-3)^2}{2(\mu^2+9)+3\mu(\mu-3+\ell(\mu))}.$$
The expression is increasing on $[3,4]$ and on $[4,21]$ and decreasing on $[21,\infty)$. After removing positive factors its derivative has signs given respectively by $21\mu+9$, $39\mu-99$, and $-96\mu-666$. At $\mu=21$ the value is $72/583$. This proof uses no tree enumeration.

The elementary bound still holds for private connected graphs with cycles if the original-site partition, same-sector edge incidences, pairwise CSS commutation, and $K_{\rm final}\le K_{\rm input}$ hold. A connected graph has at most one more vertex than edges, so the same support budget applies. Additional internal checks are allowed under these hypotheses. Cycles may carry extra logical qubits unless those are fixed, which is why the dimension condition matters.

## Exact tree bound

Use the convex curve
$$g(r)=\tfrac{257}{48}r-\tfrac{313}{8}+\tfrac{915}{16r}\quad(r\ge3),\qquad
g(r)=-1-r\quad(0\le r\le3).$$
The two pieces share value $-4$ and slope $-1$ at $3$. For $r=0,1,2$, $L(r)\ge0>g(r)$. For $r\ge58$ the two-shell lower bound $6r-75$ exceeds $g(r)$ because their difference multiplied by $48r$ is $31r^2-1722r-2745$. At $58$ this polynomial is $1663$ and its derivative is positive thereafter. For integers $3\le r\le57$ the exact finite recurrence below gives $L(r)\ge g(r)$, with equality at $r=15$. Jensen now gives $\lambda\ge g(\mu)$. Substituting $g$ into the diagonal inequality gives exactly $B=32/337$. This proof includes arbitrary row degree distributions.

For clarity, at $r=15$ the radius minimizing local tree has a center carrying three second-type terminals and three branches each carrying five first-type terminals. All 45 pairs have length one. Its local optimum is $L(15)=45$. This witnesses the routing optimum at the maximum of the rate bound. It does not prove that all global support budgets can be simultaneously saturated.

### Exact recurrence and replay

For a branch with $h$ first-type terminals and $v$ second-type terminals, its parent edge separates $h(3-v)+v(r-h)$ pairs. Call this number $C(h,v)$. Let $F_k(h,v)$ be the minimum total contribution of a forest of $k$ nonempty branches including their parent edges. $F_0(0,0)=0$ and other impossible states are infinite. For $k\ge2$, minimize $F_1(h',v')+F_{k-1}(h-h',v-v')$ over all nonempty smaller branches. For a node with $s$ available slots let $P_s(h,v)$ minimize $F_k(h-x,v-y)$ over local terminal counts $x,y$ with $x+y+k\le s$. Suppress an empty unary node, which cannot shorten any terminal path. Then $F_1(h,v)=P_5(h,v)+C(h,v)$, while the unrestricted root gives $L(r)=P_6(r,3)$. Ordering by total terminal count makes the recurrence finite, even when a node has no terminals and several children. Trees with terminal-free pendant subtrees can be pruned.

Run the complete exact and independent replays with Python 3. The second command prints the proof.

```sh
python3 private_tree_splits_evidence.py
python3 private_tree_splits_evidence.py --proof
```

The independent replay enumerates small unlabelled tree shapes, places the three opposite terminals and optimally assigns the others by sorting their distances. It also builds a finite hypergraph product, interleaves binary splits in both sectors and directly checks commutation, dimensions and every pairwise routing identity.

## Scope and prior work

Private check splitting can turn an ordinary hypergraph product into a code outside the ordinary hypergraph-product class. The input column-incidence hypothesis excludes classical factors with positive fractions of degree-one or degree-two sites. Extensive row-rank deficiency, changing the logical dimension, reselecting a globally different generator basis, identifying auxiliary qubits between original blocks, and geometric thickenings or coning fall outside the tree theorem. The analysis gives no circuit threshold.

For bounded input row and column degrees, vanishing fractions of degree-below-three columns in each factor and sublinear row-rank deficits still give the same asymptotic cap. The exceptional columns affect a vanishing fraction of the product check blocks; each lost routing and weight term is uniformly bounded. The incidence relation becomes $t_i\mu_i\ge3-o(1)$, while $t_i\le1+o(1)$. With deficits $d_i=m_i-\mathrm{rank}(H_i)=o(n_i)$, the full product dimension is $(n_1-m_1+d_1)(n_2-m_2+d_2)+d_1d_2$, differing from the full-row-rank expression by $o(n_1n_2)$. Bounded degrees keep $t_i$ bounded away from zero. Continuity along subsequential limits completes the extension.

Sabo, Gunderman, Ide, Vasmer and Dauphinais reduce classical factor matrices before taking products and also study Hastings's quantum weight-reduction procedure. Hastings proves a general weight-five reduction with constant-factor changes. The private-tree cap here concerns a different specified operation on checks of an already-formed product. Sources: https://arxiv.org/abs/2402.05228 and https://arxiv.org/abs/2102.10030 .

Public PHYS-0001 PR 203 treats weight-six ordinary hypergraph products, PR 3452 concerns product distance, and PR 3454 gives a general conditional CSS incidence inequality involving redundant checks and low-degree sectors. Their statements do not give the private-routing cap proved here. These comparisons establish the difference in scope from the inspected records. Records: https://github.com/Okidoki9903/unsolved-science/pull/203 , https://github.com/Okidoki9903/unsolved-science/pull/3452 and https://github.com/Okidoki9903/unsolved-science/pull/3454 .
"""

import argparse
from collections import deque
from fractions import Fraction
from itertools import combinations_with_replacement
import random


def best_tree(horizontal, vertical=3, capacity=6):
    """Minimum sum of all horizontal-to-vertical distances in a private tree."""
    # A forest of k child branches includes the connection to each child and
    # therefore already includes the cut costs on those k edges.
    impossible = 10**30
    forests = [{(0, 0): 0}] + [{} for _ in range(capacity)]

    def rooted(h, v, slots):
        out = impossible
        for local_h in range(min(h, slots) + 1):
            for local_v in range(min(v, slots - local_h) + 1):
                local = local_h + local_v
                for branches in range(slots - local + 1):
                    if branches == 1 and local == 0:
                        # Suppressing an empty unary root is always cheaper.
                        continue
                    out = min(out, forests[branches].get((h-local_h, v-local_v), impossible))
        return out

    for mass in range(1, horizontal + vertical + 1):
        for v in range(max(0, mass-horizontal), min(mass, vertical)+1):
            h = mass-v
            for branches in range(2, min(mass, capacity)+1):
                optimum = impossible
                for child_h in range(h+1):
                    for child_v in range(v+1):
                        child_mass = child_h+child_v
                        if not 1 <= child_mass <= mass-(branches-1):
                            continue
                        first = forests[1].get((child_h, child_v), impossible)
                        rest = forests[branches-1].get((h-child_h, v-child_v), impossible)
                        optimum = min(optimum, first+rest)
                if optimum != impossible:
                    forests[branches][h, v] = optimum
            subtree = rooted(h, v, capacity-1)
            cut_pairs = h*(vertical-v) + v*(horizontal-h)
            forests[1][h, v] = subtree + cut_pairs
    return rooted(horizontal, vertical, capacity)


def rate_bound(row_degree, tree_cost):
    r = row_degree
    numerator = 2*(r-3)**2
    denominator = 2*(r*r+9) + 3*r*(r-3+tree_cost)
    return Fraction(numerator, denominator)


def threshold(r):
    return Fraction(257*r,48) - Fraction(313,8) + Fraction(915,16*r)


def rooted_word(tree, root, parent):
    branches = [rooted_word(tree, u, root) for u in tree[root] if u != parent]
    return '(' + ''.join(sorted(branches)) + ')'


def shapes(limit):
    trees = {((),)}
    for order in range(1, limit + 1):
        yield from trees
        if order == limit:
            break
        representatives = {}
        for tree in trees:
            for parent in range(order):
                if len(tree[parent]) >= 6:
                    continue
                child = list(tree)
                child[parent] += (order,)
                child.append((parent,))
                child = tuple(child)
                signature = min(rooted_word(child, root, -1) for root in range(order+1))
                representatives[signature] = child
        trees = set(representatives.values())


def vertex_distances(tree, source):
    distances = {source: 0}
    queue = deque([source])
    while queue:
        here = queue.popleft()
        for neighbor in tree[here]:
            if neighbor not in distances:
                distances[neighbor] = distances[here]+1
                queue.append(neighbor)
    return distances


def enumerate_routing(stored):
    # Every edge of a minimal tree separates nonempty terminal sets. Every
    # nontrivial cut of K_{r,3} has size at least 3 for r>=3.
    targets = {r: stored[r] for r in range(3,12)}
    best = {r: float('inf') for r in targets}
    largest = 1+max(targets.values())//3
    count = 0
    for tree in shapes(largest):
        count += 1
        order = len(tree)
        usable = [r for r in targets if r+3 <= 4*order+2 and 3*(order-1) <= targets[r]]
        if not usable:
            continue
        distances = [vertex_distances(tree, i) for i in range(order)]
        for anchors in combinations_with_replacement(range(order), 3):
            slots = [6-len(neighbors)-anchors.count(i) for i, neighbors in enumerate(tree)]
            if min(slots) < 0:
                continue
            costs = sorted(cost for i in range(order)
                           for cost in [sum(distances[a][i] for a in anchors)]*slots[i])
            for r in usable:
                if len(costs) >= r:
                    best[r] = min(best[r], sum(costs[:r]))
    assert best == targets, (best, targets)
    print(f'All {len(targets)} direct minima agree on {count} unlabelled tree shapes through order {largest}.')


def rank_binary(rows):
    pivots = {}
    for row in rows:
        word = sum(1 << i for i in row)
        while word:
            pivot = word.bit_length()-1
            if pivot not in pivots:
                pivots[pivot] = word
                break
            word ^= pivots[pivot]
    return len(pivots)


def product(m1=4, n1=7, m2=4, n2=6):
    h1 = [[int(a != i%m1) for i in range(n1)] for a in range(m1)]
    h2 = [[int(b != j%m2) for j in range(n2)] for b in range(m2)]
    def variable(i,j):
        return i*n2+j
    def check(a,b):
        return n1*n2+a*m2+b
    xs = []
    for a in range(m1):
        for j in range(n2):
            xs.append({variable(i,j) for i in range(n1) if h1[a][i]}
                      | {check(a,b) for b in range(m2) if h2[b][j]})
    zs = []
    for i in range(n1):
        for b in range(m2):
            zs.append({variable(i,j) for j in range(n2) if h2[b][j]}
                      | {check(a,b) for a in range(m1) if h1[a][i]})
    return {'X':xs,'Z':zs}, n1*n2+m1*m2


def all_rows(fragments):
    return [row for block in fragments for row in block]


def initialise(rows):
    return {color:[[set(row)] for row in source] for color, source in rows.items()}


def split_random(color, blocks, private, ancilla, rng):
    other = 'Z' if color == 'X' else 'X'
    candidates = [(root,vertex) for root,rows in enumerate(blocks[color])
                  for vertex,row in enumerate(rows) if len(row) >= 4]
    root,vertex = rng.choice(candidates)
    old = blocks[color][root][vertex]
    ordered = sorted(old)
    rng.shuffle(ordered)
    fragment = set(ordered[:len(ordered)//2])
    blocks[color][root][vertex] = fragment | {ancilla}
    blocks[color][root].append((old-fragment) | {ancilla})
    private[color][ancilla] = root
    for row in all_rows(blocks[other]):
        if len(fragment & row)%2:
            row.add(ancilla)


def tree_route(adjacency, left, right):
    if left == right:
        return set()
    seen = {left}
    queue = deque([(left,set())])
    while queue:
        here,used = queue.popleft()
        for other,edge in adjacency[here]:
            if other not in seen:
                path = used|{edge}
                if other == right:
                    return path
                seen.add(other)
                queue.append((other,path))
    raise ValueError('private gadget is disconnected')


def check_routing(color, blocks, private, input_rows):
    other = 'Z' if color == 'X' else 'X'
    sums = []
    for block in blocks[other]:
        aggregate = set()
        for row in block:
            aggregate ^= row
        assert not aggregate.intersection(private[other])
        sums.append(aggregate)
    forced = 0
    for root, block in enumerate(blocks[color]):
        original = input_rows[color][root]
        positions = {q:v for v,row in enumerate(block) for q in (row & original)}
        assert len(positions) == len(original)
        edges = {e for e,owner in private[color].items() if owner == root}
        adjacency = [[] for _ in block]
        for edge in edges:
            left,right = [v for v,row in enumerate(block) if edge in row]
            adjacency[left].append((right,edge))
            adjacency[right].append((left,edge))
        assert len(edges) + 1 == len(block)
        for z, before in zip(sums,input_rows[other]):
            shared = sorted(original & before)
            assert len(shared) in (0,2)
            path = set() if not shared else tree_route(adjacency,positions[shared[0]],positions[shared[1]])
            assert (z & edges) == path
            forced += len(path)
    actual = sum(len(row.intersection(private[color])) for row in all_rows(blocks[other]))
    assert actual >= forced
    return forced,actual


def interleave():
    old, original_n = product()
    original_k = original_n-sum(rank_binary(rows) for rows in old.values())
    assert (original_n,original_k) == (58,6)
    blocks = initialise(old)
    private = {'X':{},'Z':{}}
    rng = random.Random(195335)
    for step in range(48):
        split_random(('X','Z')[step%2], blocks, private, original_n+step, rng)
    current = {color:all_rows(value) for color,value in blocks.items()}
    assert all(not (len(x & z)%2) for x in current['X'] for z in current['Z'])
    final_n = original_n+48
    assert final_n-sum(rank_binary(rows) for rows in current.values()) == original_k
    outcomes = {color:check_routing(color,blocks,private,old) for color in ('X','Z')}
    for color,other in [('X','Z'),('Z','X')]:
        old_weight = sum(map(len,old[color]))
        final_weight = sum(map(len,current[color]))
        assert final_weight == old_weight+2*len(private[color])+outcomes[other][1]
    print(f'48 alternating splits preserved CSS commutation and K={original_k} on N={original_n}->{final_n}.')
    print('Forced path / actual opposite support:', outcomes)



def main():
    parser = argparse.ArgumentParser(description="Verify the finite and tail certificates for private tree splitting.")
    parser.add_argument("--proof", action="store_true", help="print the statement and proof")
    args = parser.parse_args()
    if args.proof:
        print(__doc__.strip())
        return
    costs = {}
    for degree in range(3,58):
        routing = best_tree(degree)
        assert routing >= threshold(degree)
        costs[degree] = routing
    largest,degree = max((rate_bound(d,cost),d) for d,cost in costs.items())
    assert (largest,degree,costs[15]) == (Fraction(32,337),15,45)
    assert Fraction(6*58-75) > threshold(58)
    assert 31*58**2-1722*58-2745 == 1663 and 62*58-1722 > 0
    print(f"Exact tree recurrence: 55 degrees, maximum upper bound {largest} at r={degree}.")
    print("For all degrees >= 58 the quadratic tail certificate is strictly positive.")
    enumerate_routing(costs)
    interleave()


if __name__ == "__main__":
    main()
