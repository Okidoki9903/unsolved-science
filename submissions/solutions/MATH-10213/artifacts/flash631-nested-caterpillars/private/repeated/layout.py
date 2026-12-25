"""Integer endpoint and collision formulas for the two ordinary order classes."""

from itertools import combinations
from pathlib import Path
from runpy import run_path

import z3


HERE = Path(__file__).resolve().parent
LITERAL = run_path(str(HERE / "literal.py"))
ZERO_DATA = run_path(str(HERE.parents[1] / "branching" / "prove_two_sites.py"))["Geometry"].data


class Layout:
    def __init__(self, m, residue, a, b):
        self.m, self.residue, self.n = m, residue, 4 * m + residue
        self.first, self.second = a, b
        self.last = self.n - 3
        self.minimum = 2 * m + 1 - residue
        self.safe_left = a == 2 * m if residue else z3.BoolVal(False)
        if residue:
            self.specials = (m, 2 * m - 1, 2 * m)
            macro = 2 * m + 1 - z3.If(self.safe_left, 1, 0)
            self.events = ((m + 1, 1), (macro, 2 * m - 1), (a, 1), (b - 1, 1))
        else:
            self.specials = (2 * m, 2 * m + 1, self.n - 1)
            final = self.last + z3.If(b == self.n - 1, 1, 0)
            self.events = ((2 * m + 1, 2 * m), (a, 1), (b - 1, 1), (final, m))

    def data(self, orig):
        m = self.m
        if not self.residue:
            return ZERO_DATA(self, orig)
        p = orig + 1 + z3.If(orig > m, 1, 0) + z3.If(orig > 2 * m, 2 * m - 1, 0)
        gap = z3.If(orig > 2 * m, 12 * m + 4 - 2 * p,
                    z3.If(orig == 2 * m, 2 * m - 1, z3.If(orig == 2 * m - 1, 4 * m + 1,
                                                          z3.If(orig == m, 1, 4 * m - 1 - 2 * orig))))
        return 12 * m + 4 - p, gap

    def row(self, i):
        if isinstance(i, int):
            i = z3.IntVal(i)
        orig = i + z3.If(i >= self.first, 1, 0) + z3.If(i >= self.second - 1, 1, 0)
        left = i / 2
        for event, extra in self.events:
            left += z3.If(z3.And(i >= event, event % 2 == 0), extra, 0)
        width, gap = self.data(orig)
        return orig, left, left + width, gap

    def families(self, orig):
        if self.residue:
            return z3.And(orig < 2 * self.m - 1, orig != self.m), orig > 2 * self.m
        return orig < 2 * self.m, z3.And(2 * self.m + 2 <= orig, orig < self.n - 1)

    def rails(self, x):
        breaks = (0, *(index for index, _ in self.events), self.last + 1)
        intervals = []
        for a, b in zip(breaks, breaks[1:]):
            _, l, r, _ = self.row(a)
            _, ll, rr, _ = self.row(b - 1)
            intervals.append(z3.And(a < b, z3.Or(z3.And(l <= x, x <= ll), z3.And(rr <= x, x <= r))))
        return z3.Or(*intervals)

    def failure(self, host, side, shapes, pins, tag):
        _, l, r, g = self.row(host)
        anchor = r - g if side else l + g
        reserved = [(anchor, z3.BoolVal(True))]
        for row, shape in zip((self.first, self.second), shapes, strict=True):
            reserved.extend((anchor + d, z3.BoolVal(True)) for d in LITERAL["offsets"](*self.data(row), shape))
        for orig, bit in zip(self.specials, pins, strict=True):
            actual = orig - z3.If(self.first < orig, 1, 0) - z3.If(self.second < orig, 1, 0)
            _, l, r, g = self.row(actual)
            active = z3.And(orig != self.first, orig != self.second, actual != host)
            reserved.append((r - g if bit else l + g, active))

        def blocked(x):
            return z3.Or(self.rails(x), *(z3.And(active, x == y) for y, active in reserved))

        def choices(row):
            orig, l, r, g = self.row(row)
            exists = z3.And(0 <= row, row <= self.last, row != host)
            early, late = self.families(orig)
            return (z3.And(exists, early), z3.And(exists, late),
                    z3.If(self.safe_left, l + g, r - g), z3.If(self.safe_left, r - g, l + g))

        i, j = z3.Ints(f"first_{tag} second_{tag}")
        early, late, safe, other = choices(i)
        _, another_late, second_safe, second_other = choices(j)
        blocked_row = z3.And(z3.Or(early, late), blocked(safe), blocked(other))
        forced_collision = z3.And(early, another_late, blocked(safe), blocked(second_safe), other == second_other)
        duplicates = [z3.And(ax, ay, x == y) for (x, ax), (y, ay) in combinations(reserved, 2)]
        invalid = [z3.And(use, z3.Or(x < 0, x > 3 * self.n, self.rails(x))) for x, use in reserved]
        return z3.Or(self.first < self.minimum, self.first >= self.second, self.second >= self.n,
                     host < 0, host > self.last, *duplicates, *invalid, blocked_row, forced_collision)


def counterexample(m, residue, host, recipe, tag):
    a, b, reverse, side, shapes, pins = recipe
    if reverse:
        host = 4 * m + residue - 3 - host
    layout = Layout(m, residue, LITERAL["omitted"](m, residue, a), LITERAL["omitted"](m, residue, b))
    return layout.failure(host, side, shapes, pins, tag)
