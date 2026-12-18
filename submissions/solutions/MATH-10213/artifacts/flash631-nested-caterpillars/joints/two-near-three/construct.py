"""Construct the labels for any two prescribed joints, including one chosen twice."""

from collections import Counter
from itertools import combinations_with_replacement
import json
from pathlib import Path
from runpy import run_path


HERE = Path(__file__).resolve().parent
FLEX = run_path(str(HERE / "flexible.py"))
FAMILIES = run_path(str(HERE / "families.py"))
SCAN = FLEX["SCAN"]
CASES = {tuple(line[:4]): line[4] for line in
         json.loads((HERE / "cases.json").read_text(encoding="utf-8"))}


def construct(s, a, b):
    if s < 2 or not 0 <= a <= b < 4 * s - 4:
        raise ValueError("expected two valid joint indices in increasing order")
    n = 4 * s - 1
    last = n - 4
    a, b = min((a, b), (last - b, last - a))
    variants = SCAN["words"](s, a, b)
    if s < 8:
        for _, keep, caps in SCAN["templates"](s, 4):
            for word in variants:
                rows = SCAN["match_prefix"](n, keep, caps, word)
                if rows is not None:
                    return rows, word, "small same" if a == b else "small distinct"
        raise ValueError("small matching failed", (s, a, b))
    if a == b:
        site = last - a
        rows = FAMILIES["end_same"](s) if site == last else FAMILIES["center_same"](s) if site == 2 * s - 2 else (
            FAMILIES["late"](s, site, site))
        return rows, SCAN["words"](s, site, site)[0], "same"
    if (a, b) == (0, last):
        return FAMILIES["ends"](s), variants[0], "both ends"
    first, second = a + 1, b + 2
    if first >= 2 and second <= 2 * s - 2:
        i, j = last - b, last - a
        return FAMILIES["late"](s, i, j), SCAN["words"](s, i, j)[0], "late"
    if second >= 2 * s:
        key = ("cross", s % 3, first % 2, second % 2)
    elif second == 2 * s - 1:
        key = ("central", s % 3, first % 2, None)
    else:
        key = ("end", s % 3, second % 2, None)
    side, mode, flags, target = CASES[key]
    target = tuple(target) if target is not None else None
    word = variants[min(side, len(variants) - 1)]
    for descriptor, rows in FLEX["choices"](s, word, mode, flags):
        if descriptor == target:
            return rows, word, key[0]
    raise ValueError("certified layout did not replay", (s, a, b), key)


if __name__ == "__main__":
    counts = Counter()
    for s in (*range(2, 17), 20, 25, 32):
        for a, b in combinations_with_replacement(range(4 * s - 4), 2):
            if a + b <= 4 * s - 5:
                rows, word, branch = construct(s, a, b)
                SCAN["literal"](s, rows, word)
                counts[branch] += 1
    print(json.dumps({"checked": sum(counts.values()), "byConstruction": dict(counts)}))
