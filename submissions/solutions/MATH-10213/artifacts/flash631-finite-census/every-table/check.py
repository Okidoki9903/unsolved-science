"""Construct and independently score windmill labelings from supplied Skolem pairs."""
from collections import Counter
from itertools import combinations
from math import factorial
import json


def check_table(rows):
    n = len(rows)
    if n < 1:
        raise ValueError("positive order required")
    hook = n % 4 in (2, 3)
    if any(len(row) != 2 or any(type(s) is not int for s in row) for row in rows):
        raise ValueError("invalid Skolem table")
    slots = set(range(1, 2*n + 1))
    if hook:
        slots.remove(2*n)
        slots.add(2*n + 1)
    if ({b-a for a, b in rows} != set(range(1, n+1))
            or {s for row in rows for s in row} != slots):
        raise ValueError("invalid Skolem table")
    return hook


def check_loads(n, loads):
    if any(len(g) != 2 or any(type(x) is not int or x < 0 for x in g)
           or sum(g) == 0 for g in loads):
        raise ValueError("expected pairs of nonnegative tip loads with positive sum")
    k = sum(map(sum, loads))
    if len(loads) > n-k or k >= n:
        raise ValueError("too few retained hub triangles")
    return k


def donor_counts(rows):
    """A donor (p,q) is eligible exactly at physical slots in [q+1,p+n]."""
    n = len(rows)
    delta = [0] * (3*n+3)
    for p, q in rows:
        delta[q+1] += 1
        delta[p+n+1] -= 1
    for s in range(1, len(delta)):
        delta[s] += delta[s-1]
    return delta


def donors(rows, s):
    return tuple(i for i, (p, q) in enumerate(rows) if q < s <= p+len(rows))


def choose_hosts(rows, loads, single_sided=False):
    n = len(rows)
    k = check_loads(n, loads)
    if not k:
        return (), ()
    if single_sided:
        if any(a and b for a, b in loads):
            raise ValueError("prescription requires both tips")
        hosts = sorted(range(n), key=lambda i: rows[i][1], reverse=True)[:len(loads)]
        groups = sorted(zip(hosts, loads), key=lambda entry: sum(entry[1]))
        return tuple(hosts), tuple(rows[i][1] for i, g in groups for _ in range(sum(g)))
    counts = donor_counts(rows)
    hosts = [i for i, row in enumerate(rows) if min(counts[s] for s in row) >= 4*k]
    if len(hosts) < len(loads):
        raise ValueError("insufficient rows with two good tips")
    hosts = hosts[:len(loads)]
    anchors = tuple(s for i, loads_i in zip(hosts, loads)
                    for s, amount in zip(rows[i], loads_i) for _ in range(amount))
    return tuple(hosts), anchors


def choices(rows, anchor, pool, occupied_rows, low_marks):
    for i in pool:
        p, q = rows[i]
        if (i not in occupied_rows and q < anchor <= p+len(rows)
                and anchor-p not in low_marks and anchor-q not in low_marks):
            yield i


def triangles(rows, moves):
    """One triangle per input row; moves lists (donor row index, anchor slot)."""
    n = len(rows)
    out = [(0, n+p, n+q) for p, q in rows]
    for i, s in moves:
        p, q = rows[i]
        out[i] = (n+s, s-p, s-q)
    return tuple(out)


def construct(rows, loads, single_sided=False):
    """Return literal vertex triples in input row order; accept either tip order."""
    check_table(rows)
    hosts, anchors = choose_hosts(rows, loads, single_sided)
    occupied = set(hosts)
    marks = set()
    moves = []
    if single_sided and anchors:
        first_anchor = min(anchors)
        pool = tuple(i for i, (p, q) in enumerate(rows)
                     if p > len(rows) and q < first_anchor)
    else:
        pool = range(len(rows))
    for s in anchors:
        i = next(choices(rows, s, pool, occupied, marks), None)
        if i is None:
            raise ValueError("donor pool exhausted")
        moves.append((i, s))
        occupied.add(i)
        marks.update(s-x for x in rows[i])
    return triangles(rows, moves)


def mixed_plan(rows, loads):
    """Place the two-sided hosts below the largest right endpoints."""
    n = len(rows)
    k = check_loads(n, loads)
    one = tuple(g for g in loads if 0 in g)
    both = tuple(g for g in loads if 0 not in g)
    largest = sorted(range(n), key=lambda i: rows[i][1], reverse=True)[:len(one)]
    protected = set(largest)
    counts = donor_counts(rows)
    t = 3*k+len(both)
    hosts = [i for i, row in enumerate(rows)
             if i not in protected and min(counts[s] for s in row) >= t][:len(both)]
    if len(hosts) < len(both):
        raise ValueError("insufficient rows for two-sided hosts")
    protected.update(hosts)
    stages = [(s, range(n)) for i, g in zip(hosts, both)
              for s, amount in zip(rows[i], g) for _ in range(amount)]
    if largest:
        cutoff = min(rows[i][1] for i in largest)
        pool = tuple(i for i, (p, q) in enumerate(rows) if p > n and q < cutoff)
        stages.extend((rows[i][1], pool) for i, g in zip(largest, one)
                      for _ in range(sum(g)))
    return protected, stages


def construct_mixed(rows, loads):
    check_table(rows)
    occupied, stages = mixed_plan(rows, loads)
    moves = []
    marks = set()
    for s, pool in stages:
        i = next(choices(rows, s, pool, occupied, marks), None)
        if i is None:
            raise ValueError("donor pool exhausted")
        occupied.add(i)
        marks.update(s-x for x in rows[i])
        moves.append((i, s))
    return triangles(rows, moves)


def inventory(rows, blocks):
    """Validate literal row spectra and the full vertex, edge and difference inventories."""
    hook = check_table(rows)
    n = len(rows)
    if len(blocks) != n:
        raise ValueError("wrong triangle count")
    vertex_set = set()
    edges = set()
    lengths = []
    for (p, q), block in zip(rows, blocks, strict=True):
        if len(block) != 3:
            raise ValueError("triangle must have three vertices")
        a, b, c = sorted(block)
        if not 0 <= a < b < c <= 3*n+hook:
            raise ValueError("vertex label out of range or repeated within triangle")
        ds = sorted((b-a, c-b, c-a))
        if ds != [q-p, n+p, n+q]:
            raise ValueError("row difference triple changed")
        lengths.extend(ds)
        vertex_set.update(block)
        edges.update(combinations((a, b, c), 2))
    expected = set(range(1, 3*n+1))
    if hook:
        expected.remove(3*n)
        expected.add(3*n+1)
        if 3*n in vertex_set:
            raise ValueError("forbidden hooked vertex mark")
    if (len(vertex_set), len(edges), set(lengths)) != (2*n+1, 3*n, expected):
        raise ValueError("incorrect distinct vertex, edge, or difference inventory")
    return frozenset(vertex_set)


def score(rows, loads, blocks):
    """Reconstruct unordered pairs of tip loads from physical incidence."""
    vertex_set = inventory(rows, blocks)
    n = len(rows)
    k = check_loads(n, loads)
    hubs = []
    leaves = Counter()
    for block in blocks:
        a, b, c = sorted(block)
        if a == 0 and b > n:
            hubs.append((b, c))
        elif 0 < a < b <= n < c:
            leaves[c] += 1
        else:
            raise ValueError("incorrect triangle incidence")
    hub_tips = [s for row in hubs for s in row]
    if (len(set(hub_tips)) != 2*(n-k) or len(hubs) != n-k
            or set(leaves).difference(hub_tips)):
        raise ValueError("incorrect hub or attachment")
    actual = sorted(sorted((leaves[x], leaves[y])) for x, y in hubs if leaves[x]+leaves[y])
    if actual != sorted(sorted(g) for g in loads):
        raise ValueError("incorrect loads on the two tips")
    return vertex_set


def shape(blocks):
    """Canonical tree of triangles rooted at the actual vertex 0."""
    incident = {}
    for i, tri in enumerate(blocks):
        for x in tri:
            incident.setdefault(x, []).append(i)
    seen = set()
    def vertex(x, parent):
        children = []
        for i in incident[x]:
            if i == parent:
                continue
            if i in seen:
                raise ValueError("cycle in triangle incidence")
            seen.add(i)
            children.append(tuple(sorted(vertex(y, i) for y in blocks[i] if y != x)))
        return tuple(sorted(children))
    rooted = vertex(0, None)
    if len(seen) != len(blocks):
        raise ValueError("disconnected block graph")
    return rooted


def single_stem(n, length, leaves):
    """Independent abstract incidence: one extended vane, with a fan on its last tip."""
    width = n-length-leaves
    hub = [(0, 2*j+1, 2*j+2) for j in range(width)]
    root = 1
    fresh = 2*width+1
    for _ in range(length):
        hub.append((root, fresh, fresh+1))
        root = fresh
        fresh += 2
    for _ in range(leaves):
        hub.append((root, fresh, fresh+1))
        fresh += 2
    return hub


def broom(rows, chosen=None):
    n = len(rows)
    check_table(rows)
    lower = sorted((q, i) for i, (p, q) in enumerate(rows) if q <= n)
    if not lower:
        raise ValueError("no complete lower-half row for the stem")
    q, stem = lower[-1]
    p = rows[stem][0]
    g = q-p
    pool = tuple(i for _, i in lower[:-1])
    selected = pool if chosen is None else chosen
    if len(set(selected)) != len(selected) or not set(selected) <= set(pool):
        raise ValueError("invalid lower-half donor set")
    blocks = list(triangles(rows, ((i, q) for i in selected)))
    blocks[stem] = (g, n+q, n+q+g)
    return tuple(blocks), pool


def broom_cases():
    results = []
    small = maximal = 0
    for n in range(2, 9):
        for rows in tables(n):
            blocks, pool = broom(rows)
            inventory(rows, blocks)
            require(shape(blocks) == shape(single_stem(n, 1, len(pool))), "incorrect broom")
            small += 1
            maximal = max(maximal, len(pool))
    for n in (24, 25, 26, 27):
        rows = bank(n)
        _, pool = broom(rows)
        k = min(3, len(pool))
        sets = set()
        count = 0
        expected = shape(single_stem(n, 1, k))
        for selected in combinations(pool, k):
            blocks, _ = broom(rows, selected)
            sets.add(inventory(rows, blocks))
            require(shape(blocks) == expected, "incorrect broom subset")
            count += 1
        require(len(sets) == count, "broom vertex sets repeated")
        results.append(dict(n=n, available=len(pool), k=k, distinct_sets=count))
    for n in (256, 513, 1026, 2051):
        rows = bank(n)
        blocks, pool = broom(rows)
        inventory(rows, blocks)
        require(shape(blocks) == shape(single_stem(n, 1, len(pool))), "incorrect large broom")
        results.append(dict(n=n, available=len(pool), k=len(pool), distinct_sets=1))
    return dict(all_small=small, largest_small_fan=maximal, cases=results)


def tables(n):
    """Generate all oriented input tables in physical slots, using largest remaining gap."""
    hook = n % 4 in (2, 3)
    top = 2*n+hook
    free = (1 << (top+1))-2
    if hook:
        free ^= 1 << (2*n)
    stack = []
    def visit(gap, mask):
        if not gap:
            yield tuple(stack)
            return
        starts = mask & (mask >> gap)
        while starts:
            bit = starts & -starts
            starts -= bit
            p = bit.bit_length()-1
            stack.append((p, p+gap))
            yield from visit(gap-1, mask ^ bit ^ (bit << gap))
            stack.pop()
    yield from visit(n, free)


def bank(n):
    """Published Skolem (0,1), O'Keefe (3), Hilton (2) slot formulas; see CHECKS.md."""
    e = (0, 1, 2, -1)[n % 4]
    m = (n-e)//4
    def pair(i):
        if e == 2:
            if i == 0:
                return 6*m+2, 8*m+5
            if i < m-1:
                return 4*m+3+i, 8*m+4-i
            if i == m-1:
                return 7*m+4, 7*m+5
            if i < 2*m:
                return 4*m+2+i, 8*m+3-i
            if i == 2*m:
                return 2*m+2, 6*m+3
            h = i-2*m-1
            return h+1, 4*m+3-h
        if e == -1:
            if i == 0:
                return 4*m, 8*m-1
            if i < 2*m-1:
                return 4*m+i, 8*m-2-i
            if i == 2*m-1:
                return 2*m+1, 6*m-1
            if i == 2*m:
                return 2*m, 4*m-1
            if i == 4*m-2:
                return m, m+1
            h = i-2*m
            return h+2*(h >= m), 4*m-1-h
        if i < 2*m:
            return 4*m+2*e+i, 8*m+2*e-i
        if i == 2*m:
            return 2*m+1, 6*m+2*e
        if i == 2*m+1:
            return 2*m+2*e, 4*m-1+2*e
        if i == 4*m+e-1:
            return m+e, m+1+e
        h = i-2*m-1
        return h+2*(h >= m+e), 4*m-1+2*e-h
    rows = tuple(pair(i) for i in range(n))
    check_table(rows)
    return rows


def require(test, message):
    if not test:
        raise RuntimeError(message)


def exhaustive_small():
    results = []
    for n, reference in enumerate((1, 1, 2, 6, 10, 38, 124, 504), 1):
        table_count = menu_count = moves = 0
        last_hook_losses = cut_comparisons = 0
        for rows in tables(n):
            table_count += 1
            check_table(rows)
            score(rows, (), construct(rows, ()))
            counts = donor_counts(rows)
            by_spectrum = {(q-p, n+p, n+q): i for i, (p, q) in enumerate(rows)}
            for s in sorted(x for row in rows for x in row):
                menu_count += 1
                literal = {}
                for a, b in combinations(range(1, n+1), 2):
                    triple = tuple(sorted((b-a, n+s-b, n+s-a)))
                    if triple in by_spectrum:
                        literal[by_spectrum[triple]] = (a, b)
                eligible = donors(rows, s)
                require(set(eligible) == set(literal) and len(eligible) == counts[s],
                        "disagreement with exhaustive low-label placements")
                for i in eligible:
                    blocks = list(triangles(rows, ()))
                    blocks[i] = (*literal[i], n+s)
                    score(rows, ((1, 0),), blocks)
                    moves += 1
                if s == 2*n+1:
                    last_hook_losses += sum(p == n and q < 2*n for p, q in rows)
            rank_rows = tuple((p, min(q, 2*n)) for p, q in rows)
            windows = {z: set(range(z-n, z)) for z in range(n+2, 2*n+1)}
            for (z, first), (v, second) in combinations(windows.items(), 2):
                d = v-z
                leaving, entering = first-second, second-first
                kk = sum(p in w and q in w for w in (first, second) for p, q in rank_rows)
                bridge = [(p, q) for p, q in rank_rows if p in leaving and q in entering]
                r = len(bridge)
                total = sum(n-(q-p) for p, q in bridge)
                require(d-r <= kk and r*(r-1)//2 <= total <= r*(d-r)
                        and d <= 3*kk+1, "two-window inequality failed")
                cut_comparisons += 1
        require(table_count == reference, "unexpected number of oriented tables")
        results.append(dict(n=n, tables=table_count, menus=menu_count,
                            physical_moves=moves, endpoint_compression_losses=last_hook_losses,
                            window_pairs=cut_comparisons))
    return results


def exact_counts(n, loads):
    rows = bank(n)
    hosts, anchors = choose_hosts(rows, loads)
    high_sets = Counter()
    labels = set()
    k = len(anchors)

    def visit(moves, used, low):
        if len(moves) == k:
            full = score(rows, loads, triangles(rows, moves))
            labels.add(full)
            high_sets[frozenset(x for x in full if x > n)] += 1
            return
        s = anchors[len(moves)]
        options = tuple(choices(rows, s, range(n), used, low))
        require(len(options) >= 3*(k-len(moves)), "too few choices")
        for i in options:
            visit(moves+((i, s),), used | {i}, low | {s-x for x in rows[i]})
    visit((), set(hosts), set())
    require(len(labels) >= len(high_sets) >= 3**k
            and sum(high_sets.values()) >= 3**k * factorial(k)
            and max(high_sets.values()) <= factorial(k), "multiplicity bound failed")
    return dict(n=n, loads=loads, hosts=[rows[i] for i in hosts],
                orders=sum(high_sets.values()), high_sets=len(high_sets),
                complete_label_sets=len(labels), max_orders_per_high_set=max(high_sets.values()))


def mixed_counts(n, loads):
    """Score every branch of a subtree with the guaranteed number of children."""
    rows = bank(n)
    protected, stages = mixed_plan(rows, loads)
    sets = Counter()
    k = len(stages)
    def visit(moves, used, low):
        if len(moves) == k:
            final = score(rows, loads, triangles(rows, moves))
            sets[frozenset(x for x in final if x > n)] += 1
            return
        s, pool = stages[len(moves)]
        options = tuple(choices(rows, s, pool, used, low))
        need = 3*(k-len(moves))
        require(len(options) >= need, "too few choices in mixed subtree")
        for i in options[:need]:
            visit(moves+((i, s),), used | {i}, low | {s-x for x in rows[i]})
    visit((), protected, set())
    require(sum(sets.values()) == 3**k * factorial(k) and len(sets) >= 3**k
            and max(sets.values()) <= factorial(k), "mixed multiplicity bound failed")
    return dict(n=n, loads=loads, orders=sum(sets.values()), high_sets=len(sets),
                max_orders_per_high_set=max(sets.values()))


def large_cases():
    results = []
    cases = [(256, ((1, 0),)), (513, ((1, 1),)), (1794, ((2, 3), (1, 1))),
             (4099, ((1, 1),)*8), (8192, ((7, 3), (5, 4), (2, 5), (0, 6)))]
    for n, loads in cases:
        rows = bank(n)
        counts = donor_counts(rows)
        k = sum(map(sum, loads))
        require(n >= 256*k, "test case outside theorem")
        good = sum(min(counts[s] for s in row) >= 4*k for row in rows)
        require(good >= k, "too few two-good rows")
        check = score(rows, loads, construct(rows, loads))
        results.append(dict(n=n, loads=loads, k=k, two_good_rows=good, vertices=len(check)))
    return results


def sharper_cases():
    results = []
    for residue in range(4):
        for loads in (((1, 0),), ((1, 1),), ((1, 1), (0, 2), (1, 0)),
                      ((1, 1),)*4, ((4, 1), (3, 3), (2, 0), (0, 1))):
            k = sum(map(sum, loads))
            n = 86*k+(residue-86*k)%4
            rows = bank(n)
            protected, stages = mixed_plan(rows, loads)
            used, marks = set(protected), set()
            smallest_slack = n
            for position, (s, pool) in enumerate(stages):
                eligible = tuple(choices(rows, s, pool, used, marks))
                smallest_slack = min(smallest_slack, len(eligible)-3*(k-position))
                require(smallest_slack >= 0, "mixed-menu theorem failed")
                donor = eligible[0]
                used.add(donor)
                marks.update(s-x for x in rows[donor])
            final = score(rows, loads, construct_mixed(rows, loads))
            results.append(dict(n=n, loads=loads, k=k, least_choice_slack=smallest_slack,
                                vertices=len(final)))
    return results


def fan_cases():
    results = []
    for n, loads in ((61, ((0, 9),)), (62, ((9, 0),)), (181, ((3, 0), (0, 2), (11, 0))),
                     (183, ((0, 2), (1, 0), (0, 4), (1, 0)))):
        k = sum(map(sum, loads))
        limit = (n+4)//6
        needed = len(loads) + 3*k-2*max(map(sum, loads))
        require(needed <= limit, "fan case outside bound")
        rows = bank(n)
        check = score(rows, loads, construct(rows, loads, single_sided=True))
        results.append(dict(n=n, loads=loads, required=needed, guaranteed=limit, vertices=len(check)))
    return results


def reject(why, fn):
    try:
        fn()
    except ValueError as error:
        require(why in str(error), ("unexpected rejection", str(error)))
        return
    raise RuntimeError(("expected rejection", why))


def negatives():
    rows = bank(32)
    bad = list(rows)
    bad[1] = bad[0]
    reject("invalid Skolem table", lambda: construct(bad, ()))
    hooked = tuple(tuple(4 if s == 5 else s for s in row) for row in next(tables(2)))
    reject("invalid Skolem table", lambda: check_table(hooked))
    reject("positive order", lambda: check_table(()))
    reject("no complete lower-half row", lambda: broom(next(tables(1))))
    reject("nonnegative", lambda: construct(rows, ((-1, 2),)))
    reject("too few retained", lambda: construct(rows, ((32, 0),)))
    reject("requires both tips", lambda: construct(rows, ((1, 1),), True))
    reject("two tips", lambda: score(rows, ((2, 0),), construct(rows, ((1, 1),))))
    corrupt = list(construct(rows, ()))
    corrupt[0], corrupt[1] = corrupt[1], corrupt[0]
    reject("row difference triple", lambda: score(rows, (), corrupt))
    for host, (s, t) in enumerate(rows):
        for i in donors(rows, s):
            for j in donors(rows, t):
                if i == j or host in (i, j):
                    continue
                if {s-x for x in rows[i]} & {t-x for x in rows[j]}:
                    blocks = triangles(rows, ((i, s), (j, t)))
                    reject("incorrect distinct vertex", lambda: score(rows, ((1, 1),), blocks))
                    return 10
    raise RuntimeError("missing distinct-row low-mark collision control")


def main():
    receipt = dict(small=exhaustive_small(), growing=large_cases(), sharper=sharper_cases(),
                   fans=fan_cases(), brooms=broom_cases(),
                   mixed_subtrees=[mixed_counts(n, ((1, 1), (0, 1))) for n in range(258, 262)],
                   multiplicity=[exact_counts(24, ((1, 1),)), exact_counts(25, ((0, 2),)),
                                 exact_counts(34, ((1, 0), (0, 1))), exact_counts(35, ((1, 2),))],
                   negative_controls=negatives())
    print(json.dumps(receipt, indent=2))


if __name__ == "__main__":
    main()
