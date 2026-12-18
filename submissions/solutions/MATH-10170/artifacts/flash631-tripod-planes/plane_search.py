"""Exactly reoptimize one coordinate plane at a time, with seeded restarts."""

from hashlib import sha256
from itertools import combinations, product
from random import Random

from verify import two_comparable


def legal_rows(points, n, axis, level):
    """Yield legal (u, v) pairs grouped by u for a plane with the outside fixed."""
    u_axis, v_axis = (axis + 1) % 3, (axis + 2) % 3
    low_v, high_v = [0] * n, [n - 1] * n
    low_u, high_u = [0] * n, [n - 1] * n
    for point in points:
        fixed, u, v = point[axis], point[u_axis], point[v_axis]
        if fixed < level:
            if v >= low_v[u]:
                low_v[u] = v + 1
            if u >= low_u[v]:
                low_u[v] = u + 1
        elif fixed > level:
            if v <= high_v[u]:
                high_v[u] = v - 1
            if u <= high_u[v]:
                high_u[v] = u - 1
    for u, (low, high) in enumerate(zip(low_v, high_v)):
        yield [v for v in range(low, high + 1) if low_u[v] <= u <= high_u[v]]


def longest_chain(rows, n, rng):
    """Maximize chain length, using seeded weights only to break ties."""
    # Each entry stores the best score and endpoint for a Fenwick prefix.
    scores, endpoints = [0] * (n + 1), [-1] * (n + 1)
    links = []
    length_weight = n * 256 + 1
    best_score, best_endpoint = 0, -1
    for u, row in enumerate(rows):
        pending = []
        for v in row:
            score, previous = 0, -1
            prefix = v  # Prefix excludes v because positions start at one.
            while prefix:
                if scores[prefix] > score:
                    score, previous = scores[prefix], endpoints[prefix]
                prefix &= prefix - 1
            score += length_weight + rng.getrandbits(8)
            endpoint = len(links)
            links.append((u, v, previous))
            pending.append((v + 1, score, endpoint))
            if score > best_score:
                best_score, best_endpoint = score, endpoint
        # Two candidates in the same row cannot follow one another.
        for index, score, endpoint in pending:
            while index <= n:
                if score > scores[index]:
                    scores[index], endpoints[index] = score, endpoint
                index += index & -index

    chain = []
    while best_endpoint != -1:
        u, v, best_endpoint = links[best_endpoint]
        chain.append((u, v))
    return chain[::-1]


def replacement(points, n, axis, level, rng):
    chain = longest_chain(legal_rows(points, n, axis, level), n, rng)
    new_plane = set()
    for u, v in chain:
        point = [level, level, level]
        point[(axis + 1) % 3] = u
        point[(axis + 2) % 3] = v
        new_plane.add(tuple(point))
    return new_plane


def witness_bytes(points):
    return "".join(f"{x} {y} {z}\n" for x, y, z in sorted(points)).encode("ascii")


def search(initial, n, rng, restarts, sweeps, max_kick):
    planes = list(product(range(3), range(n)))
    surface = []
    probe = Random(0)
    for axis, level in planes:
        original_size = sum(point[axis] == level for point in initial)
        gain = len(replacement(initial, n, axis, level, probe)) - original_size
        if gain > 0:
            surface.append((axis, level, gain))

    best = initial.copy()
    events = []
    restart_results = []
    for restart in range(restarts):
        points = (best if restart % 3 else initial).copy()
        muted_plane = None
        if restart > 0 and max_kick:
            original = rng.choice(sorted(points))
            axis = rng.randrange(3)
            muted_plane = (axis, original[axis])
            on_plane = sorted(point for point in points if point[axis] == original[axis])
            kick_size = rng.randint(1, min(max_kick, len(on_plane)))
            points.difference_update(rng.sample(on_plane, kick_size))
        else:
            kick_size = 0

        neutral_moves = 0
        gains = 0
        restart_best = len(points)
        for sweep in range(sweeps):
            rng.shuffle(planes)
            for axis, level in planes:
                if sweep == 0 and (axis, level) == muted_plane:
                    continue
                old = {point for point in points if point[axis] == level}
                new = replacement(points, n, axis, level, rng)
                if len(new) < len(old):
                    raise RuntimeError("exact replacement lost centers")
                if old == new:
                    continue
                points.difference_update(old)
                points.update(new)
                if len(new) == len(old):
                    neutral_moves += 1
                else:
                    gains += 1
                    restart_best = max(restart_best, len(points))
                if len(points) > len(best):
                    best = points.copy()
                    events.append({
                        "start": restart + 1,
                        "sweep": sweep + 1,
                        "axis": axis,
                        "level": level,
                        "count": len(best),
                        "witness_sha256": sha256(witness_bytes(best)).hexdigest(),
                    })
        restart_results.append({
            "start": restart + 1,
            "removed_for_perturbation": kick_size,
            "best_count": restart_best,
            "equal_size_changes": neutral_moves,
            "increasing_plane_changes": gains,
        })
    return best, surface, events, restart_results


def self_test():
    cases = 0
    for n in (2, 3):
        grid = list(product(range(n), repeat=3))
        if n == 2:
            subsets = (
                group for count in range(len(grid) + 1)
                for group in combinations(grid, count)
            )
        else:
            subsets = ((), *combinations(grid, 1), *combinations(grid, 2))
        for points in subsets:
            if not all(two_comparable(a, b) for a, b in combinations(points, 2)):
                continue
            for axis, level in product(range(3), range(n)):
                outside = [p for p in points if p[axis] != level]
                brute_legal = {
                    p for p in grid
                    if p[axis] == level and all(two_comparable(p, q) for q in outside)
                }
                actual_legal = set()
                for u, row in enumerate(legal_rows(points, n, axis, level)):
                    for v in row:
                        center = [level, level, level]
                        center[(axis + 1) % 3], center[(axis + 2) % 3] = u, v
                        actual_legal.add(tuple(center))
                assert actual_legal == brute_legal, (n, points, axis, level)
                brute_size = max(
                    count for count in range(n + 1)
                    if any(all(two_comparable(a, b) for a, b in combinations(group, 2))
                           for group in combinations(brute_legal, count))
                )
                found = replacement(points, n, axis, level, Random(cases))
                assert len(found) == brute_size and found <= brute_legal
                assert all(two_comparable(a, b) for a, b in combinations(found, 2))
                cases += 1
    return cases
