"""Compute the induced kernel and check the packing reductions."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from random import Random


def require(value):
    if not value:
        raise AssertionError("finite check failed")


def retained_vertices(parents, edges, k, correspondence=False):
    """Compute the unassigned induced kernel of the given elimination forest.

    Vertices are numbered parent before child. -1 denotes a forest root.
    Stored subtree representatives still have their original vertex numbers.
    The cutoff is shared by both modes. The correspondence argument is
    accepted for compatibility with callers that pass the packing mode.
    """
    n = len(parents)
    children = [[] for _ in range(n+1)]
    level = []
    for v, p in enumerate(parents):
        require(-1 <= p < v)
        children[p if p >= 0 else n].append(v)
        level.append(0 if p < 0 else 1+level[p])
    labels = [0]*n
    for x, y in edges:
        u, v = sorted((x,y))
        anc = parents[v]
        while anc >= 0 and anc != u:
            anc = parents[anc]
        require(anc == u)
        labels[v] |= 1 << level[u]
    ids, kept_children = {}, [[] for _ in range(n+1)]
    boundary = [0]*n
    type_of = [0]*n
    for v in [*reversed(range(n)), n]:
        grouped = {}
        for c in children[v]:
            grouped.setdefault(type_of[c], []).append(c)
        descriptor = []
        outside_neighbors = labels[v] if v < n else 0
        for typ, candidates in sorted(grouped.items()):
            # Identical subtrees have the same boundary mask. The affine
            # space of jointly distributed slots with uniform marginals has
            # dimension k**t - 1 - t*(k - 1), so Helly's cutoff adds one.
            child_boundary = boundary[candidates[0]]
            t = bin(child_boundary).count("1")
            cutoff = k**t - t*(k - 1)
            kept = candidates[:cutoff]
            kept_children[v].extend(kept)
            descriptor.append((typ, len(kept)))
            outside_neighbors |= child_boundary
        if v < n:
            key = (level[v], labels[v], tuple(descriptor))
            type_of[v] = ids.setdefault(key, len(ids))
            boundary[v] = outside_neighbors & ~(1 << level[v])
    retained = []
    stack = kept_children[n][:]
    while stack:
        v = stack.pop()
        retained.append(v)
        stack.extend(kept_children[v])
    return set(retained)


def check_unassigned_kernel():
    parents = [-1]
    edges = []
    # At k=1 every sibling type is capped at one copy. The two limb types
    # differ only in the leaf's adjacency to its grandparent.
    first_of_second_type = None
    for i in range(87):
        u = len(parents)
        if i == 85:
            first_of_second_type = u
        parents.append(0)
        edges.append((0,u))
        for _ in range(3+i%2):
            v = len(parents)
            parents.append(u)
            edges.append((u,v))
            if i >= 85:
                edges.append((0,v))
    retained = retained_vertices(parents, edges, 1)
    require(retained == {0, 1, 2, first_of_second_type, first_of_second_type+1})
    require(all(parents[v] < 0 or parents[v] in retained for v in retained))
    # A single ancestor gives a zero-dimensional space in both modes.
    parents = [-1]+[0]*12
    edges = [(0,v) for v in range(1,len(parents))]
    require(retained_vertices(parents, edges, 2) == {0, 1})
    require(retained_vertices(parents, edges, 2, True) == {0, 1})
    # The limb's boundary includes a neighbor touched only by its child.
    parents = [-1, 0]
    edges = [(0,1)]
    for _ in range(230):
        a = len(parents)
        parents.extend([1,a])
        edges.extend([(1,a),(a,a+1),(0,a+1)])
    require(retained_vertices(parents, edges, 3) == set(range(2+2*5)))
    # Two and three adjacent ancestors give cutoffs of 5 and 21 at k=3.
    for t, cutoff in ((2, 5), (3, 21)):
        parents = list(range(-1, t-1)) + [t-1]*30
        edges = list(product(range(t), range(t, t+30)))
        for correspondence in (False, True):
            require(retained_vertices(parents, edges, 3, correspondence)
                    == set(range(t+cutoff)))
    return 8


def proper_slots(lists, edges):
    """Enumerate the proper colourings, using each list's local slot numbers."""
    return {
        slots for slots in product(*(range(len(colours)) for colours in lists))
        if all(lists[u][slots[u]] != lists[v][slots[v]] for u, v in edges)
    }


def fractional_lp(n, k, states):
    """Solve the uniform-marginal LP by rational phase I with Bland's rule.

    Return a distribution or a separating vector. Both are checked against
    the untouched input matrix below.
    """
    states = sorted(states)
    # The last slot at each vertex is implied by unit total probability.
    matrix = [[1 for _ in states]]
    rhs = [Fraction(1)]
    for v, a in product(range(n), range(k-1)):
        matrix.append([int(row[v] == a) for row in states])
        rhs.append(Fraction(1,k))
    m, s = len(matrix), len(states)
    tab = [[Fraction(x) for x in row]+[Fraction(i == j) for j in range(m)]+[rhs[i]]
           for i, row in enumerate(matrix)]
    basis = list(range(s, s+m))
    while True:
        artificial = [i for i, var in enumerate(basis) if var >= s]
        if not any(tab[i][-1] for i in artificial):
            weights = [Fraction(0)]*s
            for i, col in enumerate(basis):
                if col < s:
                    weights[col] = tab[i][-1]
            require(all(w >= 0 for w in weights))
            require(sum(weights) == 1)
            for v, a in product(range(n), range(k)):
                require(sum(w for c, w in zip(states, weights) if c[v] == a) == Fraction(1,k))
            return True, weights
        entering = next((j for j in range(s+m) if j not in basis
                         and sum(tab[i][j] for i in artificial) > int(j >= s)), None)
        if entering is None:
            dual = [-sum(tab[i][s+j] for i in artificial) for j in range(m)]
            require(sum(y*b for y,b in zip(dual,rhs)) < 0)
            require(all(sum(dual[i]*matrix[i][j] for i in range(m)) >= 0
                        for j in range(s)))
            return False, dual
        eligible = [i for i in range(m) if tab[i][entering] > 0]
        require(bool(eligible))
        leaving = min(eligible, key=lambda i: (tab[i][-1]/tab[i][entering], basis[i]))
        pivot = tab[leaving][entering]
        tab[leaving] = [val/pivot for val in tab[leaving]]
        for i in range(m):
            if i != leaving and tab[i][entering]:
                coeff = tab[i][entering]
                tab[i] = [x-coeff*y for x,y in zip(tab[i],tab[leaving])]
        basis[leaving] = entering


def check_restriction_counterexample():
    # Sorted DFS order for K_{2,8} is 0, 2, 1, 3, ..., 9. The siblings
    # touch two of their three strict ancestors, so the cutoff is two.
    order = [0, 2, 1] + list(range(3, 10))
    index = {v: i for i, v in enumerate(order)}
    parents = [-1, 0, 1] + [2] * 7
    original_edges = [(u, v) for u in (0, 1) for v in range(2, 10)]
    edges = [(index[u], index[v]) for u, v in original_edges]
    kept = {order[i] for i in retained_vertices(parents, edges, 2)}
    require(kept == set(range(5)))
    lists = [(1, 2), (1, 3)] + [(1, 2)] * 7 + [(2, 3)]
    # These two complementary slot colourings are a balanced packing on the kernel.
    for bit in (0, 1):
        slots = (bit, bit) + (1 - bit,) * 3
        require(all(lists[u][slots[u]] != lists[v][slots[v]]
                    for u, v in original_edges if v in kept))
    # Four vertices already obstruct the full assignment, with a checked dual.
    vertices = (0, 1, 2, 9)
    four_lists = [lists[v] for v in vertices]
    four_edges = [(0, 2), (0, 3), (1, 2), (1, 3)]
    states = proper_slots(four_lists, four_edges)
    require(bool(states))
    feasible, _ = fractional_lp(4, 2, states)
    require(not feasible)
    return 1


def check_fractional_lp():
    palette = (0, 1, 2)
    cases = [
        ([palette]*3, list(combinations(range(3),2)), True),
        ([palette]*3+[(0,1,3)], list(combinations(range(4),2)), False),
        ([palette]*5, [(0,1),(1,2),(2,0),(0,3),(3,4),(4,0)], True),
    ]
    for lists, edges, want in cases:
        states = proper_slots(lists, edges)
        require(bool(states))
        accepted, witness = fractional_lp(len(lists), 3, states)
        require(accepted == want and bool(witness))
    # Universal two-list test on K2, including every assignment on the
    # proved palette q=2*2=4. At one slot, identical lists obstruct K2.
    for pair in product(combinations(range(4),2),repeat=2):
        states = proper_slots(pair, [(0,1)])
        require(fractional_lp(2, 2, states)[0])
    require(not fractional_lp(2, 1, proper_slots([(0,),(0,)], [(0,1)]))[0])
    # Independent exact 2-slot characterization agrees with rational LP,
    # including feasible and infeasible decorations of a four-cycle.
    edges = [(0,2),(1,2),(0,3),(1,3)]
    for lists in product(combinations(range(3),2), repeat=4):
        states = proper_slots(lists, edges)
        require(fractional_lp(4, 2, states)[0] == binary_balanced(states))
    return dict(three_slot=3, K2_assignments=37, binary_crosschecks=81)


def normalize(lists, parents):
    k = len(lists[0])
    path_maps = []
    levels = []
    for v, p in enumerate(parents):
        levels.append(1 if p < 0 else levels[p]+1)
    q = k*max(levels)
    out = []
    for v, p in enumerate(parents):
        current = dict(path_maps[p]) if p >= 0 else {}
        unused = iter(sorted(set(range(q)) - set(current.values())))
        for c in lists[v]:
            if c not in current:
                current[c] = next(unused)
        out.append(tuple(current[c] for c in lists[v]))
        path_maps.append(current)
    return out


def check_palette():
    parents = (-1, 0, 1, 0, 3, -1)
    edges = ((0, 1), (1, 2), (0, 2), (0, 3), (3, 4))
    rng = Random(731)
    checks = 0
    for k in (1, 2, 3):
        for _ in range(60):
            lists = [tuple(rng.sample(range(2*k+5), k)) for p in parents]
            packed = normalize(lists, parents)
            require(max(c for row in packed for c in row) < 3*k)
            for u, v in edges:
                for i, j in product(range(k), repeat=2):
                    require((lists[u][i]==lists[v][j]) ==
                            (packed[u][i]==packed[v][j]))
            require(proper_slots(lists, edges) == proper_slots(packed, edges))
            checks += 1
    return checks


def binary_balanced(colourings):
    """Each forbidden binary pair is a rectangle consisting of a single cell.

    Uniform single-site marginals imply opposite-cell probabilities are equal
    on every adjacent 2 x 2 marginal. Thus any positive-weight global state
    can be flipped at all vertices simultaneously without hitting a forbidden
    cell. Conversely a complementary pair is a balanced distribution.
    """
    return any(tuple(1-x for x in row) in colourings for row in colourings)


def core_check(types, proper):
    keep = list(dict.fromkeys(types))
    refs = [keep.index(typ) for typ in types]
    states = set()
    small = set()
    for c in product(range(2), repeat=2+len(types)):
        if proper(c, types):
            states.add(c)
    for c in product(range(2), repeat=2+len(keep)):
        if proper(c, keep):
            small.add(c)
            lifted = c[:2]+tuple(c[2+j] for j in refs)
            require(lifted in states)
    require(binary_balanced(states) == binary_balanced(small))
    naive = {c for c in product(range(2), repeat=2+len(keep))
             if proper(c, types[:len(keep)])}
    return binary_balanced(states), binary_balanced(naive) != binary_balanced(states)


def check_list_twins():
    palette_lists = list(combinations(range(3), 2))
    ans = Counter()
    for first, second in product(palette_lists, repeat=2):
        def proper(c, rows):
            return all(row[c[2+i]] not in (first[c[0]], second[c[1]])
                       for i, row in enumerate(rows))
        for rows in product(palette_lists, repeat=4):
            ok, naive_missed = core_check(rows, proper)
            ans["instances"] += 1
            ans["pass" if ok else "fail"] += 1
            ans["naive_disagreements"] += naive_missed
    require(all(ans[name] > 0 for name in ("pass", "fail", "naive_disagreements")))
    return dict(ans)


def check_correspondence_twins():
    # Each leaf of K_{2,5} carries two designated perfect matchings on two slots.
    # A parity bit records whether the matching is parallel or crossed.
    patterns = list(product(range(2), repeat=2))
    def proper(c, rows):
        return all(c[2+i] != (c[0]^p) and c[2+i] != (c[1]^q)
                   for i, (p, q) in enumerate(rows))
    ans = Counter()
    for rows in product(patterns, repeat=5):
        ok, naive_missed = core_check(rows, proper)
        ans["instances"] += 1
        ans["pass" if ok else "fail"] += 1
        ans["naive_disagreements"] += naive_missed
    require(all(ans[name] > 0 for name in ("pass", "fail", "naive_disagreements")))
    return dict(ans)


def check_three_slot_subtrees():
    # Each two-vertex branch forms a triangle with the common root.
    lists = [(0, 1, 2), (2, 0, 1), (1, 2, 0)]
    packings = {}
    for i, perm in enumerate(permutations(range(3))):
        c = tuple(lists[v].index(perm[v]) for v in range(3))
        packings[c] = Fraction(1 if i in (0, 3, 4) else 2, 9)
    require(sum(packings.values()) == 1)
    for copies in (1, 2, 3, 4):
        full_lists = [lists[0]]+lists[1:]*copies
        full_edges = [(0, 2*j+1) for j in range(copies)]
        full_edges += [(2*j+1, 2*j+2) for j in range(copies)]
        full_edges += [(0, 2*j+2) for j in range(copies)]
        available = proper_slots(full_lists, full_edges)
        marginals = Counter()
        for c, w in packings.items():
            copied = c[:1]+c[1:]*copies
            require(copied in available)
            for i, val in enumerate(copied):
                marginals[i,val] += w
        require(set(marginals.values()) == {Fraction(1,3)})
        require(len(marginals) == 3*len(full_lists))
    return 4


if __name__ == "__main__":
    print("unassigned induced-kernel checks", check_unassigned_kernel())
    print("unchanged restriction counterexamples", check_restriction_counterexample())
    print("rational marginal linear programs", check_fractional_lp())
    print("palette assignments", check_palette())
    print("ordinary binary twin checks", check_list_twins())
    print("correspondence binary twin checks", check_correspondence_twins())
    print("three-slot rational distributions", check_three_slot_subtrees())
