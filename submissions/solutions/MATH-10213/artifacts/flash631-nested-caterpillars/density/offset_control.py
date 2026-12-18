"""Independent literal controls for the two hooked unit-row offset transforms."""

from collections import Counter
from itertools import combinations
import json
from random import Random


def pair_rows(m, hilton):
    rows = [(8 * m + 5, 2 * m + 3 if hilton else 4 * m + 2)]
    rows.extend((8 * m + 4 - j, 4 * m + 1 - 2 * j) for j in range(1, m - int(hilton)))
    rows.append((7 * m + 4 + int(hilton), 1))
    if hilton:
        rows.extend((8 * m + 3 - j, 4 * m + 1 - 2 * j) for j in range(m, 2 * m))
        rows.append((6 * m + 3, 4 * m + 1))
        rows.extend((4 * m + 3 - j, 4 * m + 2 - 2 * j) for j in range(2 * m + 1))
    else:
        rows.extend((7 * m + 3 - j, 2 * m + 1 - 2 * j) for j in range(1, m))
        rows.extend(((6 * m + 3, 2 * m + 1), (6 * m + 2, 4 * m + 1)))
        rows.extend((4 * m + 2 - j, 4 * m + 2 - 2 * j) for j in range(1, 2 * m + 1))
    return rows


def rails(m, word, rows, unit, turn):
    n = 4 * m + 2
    left, right = 0, 3 * n + 1
    result = [(left, right)]
    for i, (q, _) in enumerate(rows[1:], start=1):
        w = n + q - int(turn and i == unit)
        if word[i - 1]:
            left = right - w
        else:
            right = left + w
        result.append((left, right))
    return result


def check(m, word, hilton, totals):
    n = 4 * m + 2
    unit = m - int(hilton)
    rows = pair_rows(m, hilton)
    if len(rows) != n:
        raise ValueError("incorrect row inventory")
    normalized = word if hilton else tuple(1 - w for w in word)
    baseline, turned = (rails(m, normalized, rows, unit, mode) for mode in (0, 1))
    movement = normalized[unit - 1] - normalized[unit]
    if baseline[:unit] != turned[:unit] or any((l + movement, r + movement) != updated
                                               for (l, r), updated in zip(baseline[unit + 1:], turned[unit + 1:], strict=True)):
        raise ValueError("incorrect tail translation", m, hilton)
    totals["tailRowComparisons"] += len(rows) - unit - 1
    l, r = turned[unit]
    out = l - 1 if normalized[unit - 1] else r + 1
    if sorted(abs(x - y) for x, y in combinations((l, r, out), 2)) != [1, n + rows[unit][0] - 1, n + rows[unit][0]]:
        raise ValueError("turned unit row has changed its edge inventory")
    for turn, track in enumerate((baseline, turned)):
        bonus = unit - turn
        if hilton:
            for i in range(m, 2 * m):
                l, r = track[i]
                if l != sum(word[:i]) + word[0] + word[bonus]:
                    raise ValueError("Hilton bonus at wrong index", m, turn, i)
                if (r - rows[i][1] == 10 * m + 4) != (i + l == 2 * m):
                    raise ValueError("incorrect Hilton target", m, turn, i)
                totals["HiltonTargets"] += 1
        else:
            left_e = track[2 * m][0]
            high = track[2 * m + 2][1]
            for i in range(1, m):
                k = 2 * m - i
                l, r = track[i]
                if 2 * k - (left_e - l) != k + sum(word[i:2 * m]) - 1 + word[bonus]:
                    raise ValueError("O'Keefe bonus at wrong index", m, turn, i)
                if l + rows[i][1] == left_e + 2 * m + 1:
                    if r - rows[i][1] - high != 3 * i - 2 * m + 1:
                        raise ValueError("incorrect O'Keefe target threshold", m, turn, i)
                    totals["OKeeffeThresholdHits"] += 1
                totals["OKeeffeTargets"] += 1
    totals["wordsAndPairings"] += 1


if __name__ == "__main__":
    rng = Random(17471)
    counts = Counter()
    for m in (9, 20, 47, 62):
        for occurrence in range(24):
            word = [rng.randrange(2) for _ in range(4 * m + 1)]
            word[2 * m - 1:2 * m + 2] = (1, 0, 1)
            for oriented in (word, word[::-1]):
                for hilton in (False, True):
                    check(m, oriented, hilton, counts)
    print(json.dumps(dict(counts)))
