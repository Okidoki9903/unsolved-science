"""Construct literal triangles, test every orbit split, and assemble prescribed loads."""

from collections import defaultdict


def require(condition):
    if not condition:
        raise ValueError("modular completion check failed")


def extremal(d):
    a = d - 1
    return ([(y + 1, 3 * a + 2 - y) for y in range(a + 1)] +
            [(a + 1 + x, 4 * a + 3 - x) for x in range(1, a + 1)])


def pairing(g, d):
    # Two explicit extremal Langford pairings avoid a sequence library.
    tail = extremal(d)
    front = extremal(d + len(tail))
    base = front + [(p + 2 * len(front), q + 2 * len(front)) for p, q in tail]
    m = len(base) * g
    ell = (g - 1) // 2
    A = (d - 1) * g + ell
    z = A + m
    groups = defaultdict(list)
    for p, q in base:
        for a in range(1, g + 1):
            b = (ell - a) % g + 1
            group = tuple(sorted({a, b}))
            groups[group].append((g * (p - 1) + a, g * (q - 1) + b))
    all_pairs = [pair for pairs in groups.values() for pair in pairs]
    require(sorted(x for pair in all_pairs for x in pair) == list(range(1, 2 * m + 1)))
    require(sorted(q - p for p, q in all_pairs) == list(range(A + 1, z + 1)))
    return A, z, m, groups


def orbit_choices(pairs, z, H, low, high, reserve):
    # Enumerate actual high-vs-low label coincidences by dictionary lookup.
    low_owners = {z + slot + low: i for i, pair in enumerate(pairs) for slot in pair}
    adj = [set() for _ in pairs]
    for i, pair in enumerate(pairs):
        for slot in pair:
            j = low_owners.get(high - z - slot)
            if j is not None and i != j:
                adj[i].add(j)
                adj[j].add(i)
    forced = {i for i, pair in enumerate(pairs) if z + max(pair) + reserve > H}
    require(all(not adj[i] for i in forced))
    require(sum(map(len, adj)) < len(pairs) - len(forced))
    unseen = set(range(len(pairs))) - forced
    components = []
    while unseen:
        stack = [unseen.pop()]
        component = []
        while stack:
            i = stack.pop()
            component.append(i)
            for j in adj[i] & unseen:
                unseen.remove(j)
                stack.append(j)
        components.append(component)
    paths = {0: 0}
    for comp in components:
        mask = sum(1 << i for i in comp)
        for count, old in list(paths.items()):
            paths[count + len(comp)] = old | mask
    require(set(paths) == set(range(len(pairs) - len(forced) + 1)))
    return paths


def check_witness(rows, A, H, z, expected, low_max, check_edges=True):
    labels, gaps = set(), set()
    observed = defaultdict(int)
    for hub, outer in rows:
        x, y = outer
        require(x != y and x not in labels and y not in labels)
        require(low_max < min(x, y) <= max(x, y) <= H)
        labels.update((x, y))
        observed[hub] += 1
        if check_edges:
            delta = {abs(hub - x), abs(hub - y), abs(x - y)}
            require(len(delta) == 3 and not delta & gaps)
            gaps.update(delta)
    require(all(observed[h] == count for h, count in expected.items()))
    if check_edges:
        require(gaps == set(range(A + 1, H + 1)))


def placed(pairs, mask, z, low, high):
    for i, pair in enumerate(pairs):
        if mask & (1 << i):
            yield low, tuple(z + q + low for q in pair)
        else:
            yield high, tuple(high - z - q for q in pair)


def run(g, d, minor_low, minor_high):
    A, z, m, groups = pairing(g, d)
    H = z + 2 * m
    high, other_high = H + 3 * g, H + 2 * g
    low = g
    samples = 0
    for pairs in groups.values():
        for W, hub, guard in [(0, high, 0), (low, high, g), (0, other_high, 0)]:
            masks = orbit_choices(pairs, z, H, W, hub, guard)
            for count, mask in masks.items():
                check_witness(placed(pairs, mask, z, W, hub), A, H, z,
                              {W: count, hub: len(pairs) - count}, low, False)
                samples += 1
    double = [orb for orb in groups if len(orb) == 2]
    quota = 2 * (m // g - 1)
    available = set(groups)
    rows = []
    for count, W, hub in [(minor_low, low, high), (minor_high, 0, other_high)]:
        while count:
            orb = double.pop()
            available.remove(orb)
            pairs = groups[orb]
            use = min(quota, count)
            count -= use
            take_low = use if W else len(pairs) - use
            masks = orbit_choices(pairs, z, H, W, hub, W)
            rows.extend(placed(pairs, masks[take_low], z, W, hub))
    root_load = (m - minor_low - minor_high) // 2
    remain = root_load - sum(hub == 0 for hub, _ in rows)
    require(remain >= 0)
    for orb in sorted(available):
        pairs = groups[orb]
        use = min(remain, len(pairs))
        masks = orbit_choices(pairs, z, H, 0, high, 0)
        rows.extend(placed(pairs, masks[use], z, 0, high))
        remain -= use
    require(remain == 0)
    check_witness(rows, A, H, z,
                  {0: root_load, low: minor_low, other_high: minor_high,
                   high: m - root_load - minor_low - minor_high}, low)
    return samples, len(rows)


if __name__ == "__main__":
    cases = [(11, 7, 90, 100), (17, 8, 210, 90), (31, 7, 300, 337)]
    for case in cases:
        samples, count = run(*case)
        print(f"g={case[0]} d={case[1]}: {samples} checked orbit allocations; "
              f"all {count} triangles assigned and full difference interval verified")
