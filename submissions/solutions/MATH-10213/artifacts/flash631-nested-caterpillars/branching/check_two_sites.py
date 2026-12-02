"""Replay literal early two-site labelings with the standard library."""

from itertools import combinations
import json
from pathlib import Path
from runpy import run_path


HERE = Path(__file__).resolve().parent
LITERAL = run_path(str(HERE / "literal.py"))
RECIPES = run_path(str(HERE / "recipes.py"))


def construct(m, rows, sites):
    n = 4 * m
    i, j = sites
    choices = RECIPES["adjacent"](i) if j == i + 1 else RECIPES["separated"](i, j)
    ((depths, shapes),) = [(depth, shape) for applies, depth, shape in choices[m % 3] if applies]
    omitted = [n - 1 - depth for depth in depths]
    anchors = {site: 4 * m - (3 * site + 1) // 2 for site in sites}
    caps = [LITERAL["triangle"](anchors[site], *rows[row], shape)
            for site, row, shape in zip(sites, omitted, shapes, strict=True)]

    def fixed_side(row):
        if row >= 2 * m:
            return row <= 2 * m + 1 or row == n - 1
        return None

    reserved = [x for row in caps for x in row]
    return LITERAL["nested_core"](rows, set(omitted), fixed_side, anchors, reserved), caps


if __name__ == "__main__":
    result = {}
    for m in (60, 61, 62, 93, 104, 115):
        count = 0
        rows = LITERAL["pairing"](m, 0)
        for sites in combinations(range(1, m // 2 + 1), 2):
            LITERAL["score"](4 * m, sites, *construct(m, rows, sites))
            count += 1
        result[4 * m] = count
    print(json.dumps({"orders": result, "verifiedLabelings": sum(result.values())}))
