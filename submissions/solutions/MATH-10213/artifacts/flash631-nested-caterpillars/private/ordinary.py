"""Explicit private-pendant placements at order 4m."""

from collections import Counter
from itertools import combinations
from pathlib import Path
import json


def require(condition, description):
    if not condition:
        raise ValueError(description)


def ordinary_widths(m):
    widths = [(12 * m - i, 4 * m - 2 * i) for i in range(2 * m)]
    widths += [(10 * m, 4 * m - 1), (8 * m - 1, 2 * m - 1)]
    widths += [(8 * m - 1 - j, 4 * m - 1 - 2 * j) for j in range(1, m)]
    widths += [(8 * m - 1 - j, 4 * m - 3 - 2 * j) for j in range(m, 2 * m - 2)]
    return widths + [(5 * m + 1, 1)]


def make_outline(widths, right_first, shift=0):
    left, right = shift, shift + widths[0][0]
    outline = []
    for i, (width, gap) in enumerate(widths):
        if i:
            if (i % 2 == 1) == right_first:
                right = left + width
            else:
                left = right - width
        outline.append((left, right, gap))
    return outline


def layout(m):
    outline = make_outline(ordinary_widths(m)[:-1], False)
    labels = []
    for i, (left, right, gap) in enumerate(outline):
        from_right = i in (2 * m, 2 * m + 1) or i < 2 * m and left + gap > 3 * m
        labels.append(right - gap if from_right else left + gap)
    return outline, labels


def alternate_site(m):
    if m % 3 == 0:
        return None
    return 2 * (m // 3) + (m % 3 == 2)


def construct_alternate(m, site):
    k, residue = divmod(m, 3)
    last = ordinary_widths(m)
    if residue == 1:
        omit = 2 * m - 7
        pendant = (3 * m + 1, 3 * m + 12, 9 * m + 7)
        second_private = 3 * m - 1
    else:
        omit = 4 * k
        pendant = (3 * m, 3 * m + 4 * k + 5, 3 * m + 20 * k + 15)
        second_private = 7 * m
    del last[2 * m + 1 + omit]
    outline = make_outline(last, True)
    endpoints = {v for left, right, _ in outline for v in (left, right)}
    used = endpoints | set(pendant[1:]) | {second_private}
    core = []
    for i, (left, right, gap) in enumerate(outline):
        if i < 2 * m:
            private = left + gap if left + gap not in used else right - gap
        elif i == 2 * m:
            private = left + gap
        elif i == 2 * m + 1:
            private = second_private
        else:
            private = right - gap
        core.append((left, right, private))
    return core, pendant, site


def construct(m, site):
    """Place a cap on minimum-distance site from an end, counted from zero."""
    require(m >= 12 and 0 <= site <= 2 * m - 1, "site or order outside the theorem")
    if site == alternate_site(m):
        return construct_alternate(m, site)
    outline, labels = layout(m)

    def flip(row, from_right):
        left, right, gap = outline[row]
        labels[row] = right - gap if from_right else left + gap

    def move_late_collision(tip):
        for row in range(2 * m + 2, len(outline)):
            if labels[row] == tip:
                flip(row, True)
                return labels[row]
        return None

    p = labels[site]
    if p <= 3 * m:
        actual_site = site
        if p >= 2 * m:
            if p >= 3 * m - 1:
                flip(0, False)
            if p in (2 * m, 2 * m + 1):
                if move_late_collision(5 * m - 1) == 9 * m + 1:
                    flip(2 * m + 1, False)
                flip(2 * m, False)
            pendant = (p, p + 5 * m, p + 5 * m + 1)
        else:
            high = p + 5 * m + int(site % 2 == 0)
            move_late_collision(high)
            neighbor = p + 1 if site % 2 == 0 else p - 1
            pendant = (p, neighbor, high)
    else:
        actual_site = 4 * m - 2 - site
        p = labels[actual_site]
        if p <= 5 * m - 1:
            pendant = (p, p + 5 * m, p + 5 * m + 1)
        elif m % 3 == 0:
            flip(actual_site, True)
            flip(2 * m + 1, False)
            pendant = (4 * m, 9 * m, 9 * m + 1)
        elif m % 3 == 1:
            flip(actual_site, True)
            flip(2 * m + 1, False)
            pendant = (4 * m, 4 * m + 1, 9 * m + 1)
        else:
            move_late_collision(5 * m - 1)
            pendant = (5 * m - 1, 5 * m, 10 * m)
    core = [(left, right, private) for (left, right, _), private in zip(outline, labels)]
    return core, pendant, actual_site


def verify(m, site, core, pendant, actual_site):
    n = 4 * m
    require(len(core) == n - 1 and min(actual_site, n - 2 - actual_site) == site,
            "core order or attachment position")
    seen, preceding, previous_joint = set(), set(), set()
    for i, row in enumerate(core):
        points = set(row)
        joined = points & seen
        require(len(points) == 3 and len(joined) == bool(i)
                and joined <= preceding and not joined & previous_joint, "literal pure path")
        seen.update(points)
        preceding, previous_joint = points, joined
    joined = set(pendant) & seen
    require(len(set(pendant)) == 3 and len(joined) == 1
            and joined == {core[actual_site][2]}, "pendant meets the private vertex")
    rows = [*core, pendant]
    multiplicities = Counter(label for row in rows for label in row)
    require(len(multiplicities) == 2 * n + 1 and min(multiplicities) == 0
            and max(multiplicities) == 3 * n and max(multiplicities.values()) == 2,
            "injective labeling and maximum degree four")
    differences = sorted(abs(x - y) for row in rows for x, y in combinations(row, 2))
    require(differences == list(range(1, 3 * n + 1)), "complete edge spectrum")
    pairs = []
    for row in rows:
        g, a, b = sorted(abs(x - y) for x, y in combinations(row, 2))
        require(1 <= g <= n < a < b and b - a == g, "Skolem edge grouping")
        pairs.extend((a - n, b - n))
    require(sorted(pairs) == list(range(1, 2 * n + 1)), "Skolem positions")


def verify_small():
    data = json.loads(Path(__file__).with_name("small-ordinary.json").read_text(encoding="utf-8"))
    require(sorted(map(int, data)) == list(range(1, 12)), "small order coverage")
    total = 0
    for key, values in data.items():
        m = int(key)
        require(len(values["witnesses"]) == 2 * m, "small site coverage")
        for site, entry in enumerate(values["witnesses"]):
            removed, right_first, shift, actual, sides, pendant = entry
            widths = values["widths"][:removed] + values["widths"][removed + 1:]
            outline = make_outline(widths, bool(right_first), shift)
            require(len(sides) == len(outline) and set(sides) <= {"L", "R"}, "small witness")
            core = [(left, right, left + gap if side == "L" else right - gap)
                    for (left, right, gap), side in zip(outline, sides)]
            verify(m, site, core, pendant, actual)
            total += 1
    return total


if __name__ == "__main__":
    small = verify_small()
    checks = 0
    for m in range(12, 81):
        for site in range(2 * m):
            verify(m, site, *construct(m, site))
            checks += 1
    print(json.dumps({"ordersFrom": 4, "ordersThrough": 320, "formulaPlacements": checks,
                      "orderStep": 4, "smallPlacements": small}))
