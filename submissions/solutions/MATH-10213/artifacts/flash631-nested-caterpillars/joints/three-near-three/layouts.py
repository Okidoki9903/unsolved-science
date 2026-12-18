"""Exact arithmetic and literal constructions of the hooked three-joint layouts."""

from pathlib import Path
from runpy import run_path

import z3


HERE = Path(__file__).resolve().parent
SHARED = HERE.parent / "two-near-three"
ARITHMETIC = run_path(str(SHARED / "arithmetic.py"))
FLEXIBLE = run_path(str(SHARED / "flexible.py"))
SCAN = FLEXIBLE["SCAN"]
WORDS = run_path(str(HERE / "small.py"))["words"]


class TripleLayout(ARITHMETIC["LAYOUT"]):
    def __init__(self, s, repeats, mode, flags):
        super().__init__(s, None, None, 0, "full" if mode == "O" else mode, flags)
        self.repeats = repeats

    def left_moves(self, i):
        if isinstance(i, int):
            i = z3.IntVal(i)
        a, b, c = self.repeats
        u = z3.If(i <= a, a, z3.If(i <= b, i, b))
        first = z3.If((u - a) % 2 == 0, 0, z3.If(a % 2 == 0, 1, -1))
        last = z3.If(z3.Or(i <= c, (i - c) % 2 == 0), 0, z3.If(c % 2 == 0, 1, -1))
        return i / 2 + first + last


class EndLayout(TripleLayout):
    def __init__(self, s, repeats, flags):
        super().__init__(s, repeats, "F", flags[:2] + "00" + flags[2])
        self.length = self.n - 2

    def left_moves(self, i):
        # The reserved starting row is attached at zero. Its right move has no left contribution.
        return super().left_moves(i + 1)


def failure_double(s, repeats, recipe, tag):
    start_f, start_side, flags, finish, orientation = recipe
    if orientation:
        repeats = tuple(4 * s - 2 - x for x in reversed(repeats))
    geom = EndLayout(s, repeats, flags)
    index = 4 * s - 4
    start_w, start_g, _ = geom.data(2 * s if start_f else 4 * s - 2)
    end_w, end_g, _ = geom.data(4 * s - 2 if start_f else 2 * s)
    initial = [start_w, start_w - start_g if start_side else start_g]
    left, right, _, _, tip = geom.raw(index)
    last_left = geom.moves_left(index - 1)
    repeat = last_left == geom.moves_left(index)
    old, other = z3.If(last_left, right, left), z3.If(last_left, left, right)
    at_tip, shape = finish
    anchor = tip if at_tip else z3.If(repeat, old, other)
    span = (0, end_g if shape < 3 else end_w - end_g, end_w)
    final = [anchor + x - span[shape % 3] for i, x in enumerate(span) if i != shape % 3]
    reserved = [geom.raw(z3.IntVal(0))[-1], geom.raw(2 * s - 1)[-1], *initial, *final]
    if at_tip:
        reserved.append(tip)
    intervals = []
    for first, last in ((z3.IntVal(0), z3.IntVal(0)), (z3.IntVal(1), 2 * s - 1), (2 * s, index)):
        l, r, *_ = geom.raw(first)
        ll, rr, *_ = geom.raw(last)
        intervals.extend(((l, ll), (rr, r)))

    def rail(x):
        return z3.Or(*(z3.And(lo <= x, x <= hi) for lo, hi in intervals))

    def blocked(x):
        return z3.Or(rail(x), x == geom.top - 1, *(x == y for y in reserved))

    safe_left = geom.moves_left(2 * s - 1)

    def tips(row):
        l, r, g, _, _ = geom.raw(row)
        return z3.If(safe_left, l + g, r - g), z3.If(safe_left, r - g, l + g)

    i, j = z3.Ints(f"i_{tag} j_{tag}")
    u, v = tips(i)
    x, y = tips(j)
    early_i = z3.And(1 <= i, i <= 2 * s - 2)
    late_i = z3.And(2 * s <= i, i <= index - at_tip)
    late_j = z3.And(2 * s <= j, j <= index - at_tip)
    return z3.Or(z3.BoolVal(bool(at_tip)) & repeat, repeats[0] != 1,
                 z3.Not(z3.Distinct(*reserved)),
                 *(z3.Or(label < 0, label > geom.top, label == geom.top - 1, rail(label)) for label in reserved),
                 z3.And(z3.Or(early_i, late_i), blocked(u), blocked(v)),
                 z3.And(early_i, late_j, blocked(u), blocked(x), v == y))


def construct_double(s, sites, recipe):
    start_f, start_side, flags, finish, orientation = recipe
    variants = WORDS(s, sites)
    word = variants[min(orientation, len(variants) - 1)]
    if word[:2] != "RR":
        return None
    rows = [row[:2] for row in SCAN["OKEEFE"](s)]
    f, c = rows[2 * s], rows[-1]
    keep = rows[:2 * s] + rows[2 * s + 1:-1]
    frame = SCAN["frames"](keep, word[1:])
    start, end = (f, c) if start_f else (c, f)
    initial = (0, start[0], start[0] - start[1] if start_side else start[1])
    left, right, gap = frame[-1]
    at_tip, shape = finish
    repeat = word[-1] == word[-2]
    if at_tip and repeat:
        return None
    old, other = (left, right) if word[-2] == "R" else (right, left)
    anchor = left + gap if flags[2] == "1" else right - gap
    if not at_tip:
        anchor = old if repeat else other
    final = (anchor, *list(SCAN["translations"](anchor, *end))[shape])
    pinned = {i: l + g if bit == "1" else r - g for i, bit in zip((0, 2 * s - 1), flags[:2], strict=True)
              for l, r, g in (frame[i],)}
    if at_tip:
        pinned[len(frame) - 1] = anchor
    fixed = [*initial[1:], *final[1:], *pinned.values()]
    rails = {v for l, r, _ in frame for v in (l, r)} | {12 * s - 3}
    if len(set(fixed)) != len(fixed) or any(x in rails or not 0 <= x <= 12 * s - 2 for x in fixed):
        return None
    occupied = rails | set(fixed)
    rows = [initial]
    for i, (l, r, g) in enumerate(frame):
        first, second = (l + g, r - g) if word[2 * s] == "L" else (r - g, l + g)
        tip = pinned.get(i, first if first not in occupied else second)
        if i not in pinned and tip in occupied:
            return None
        rows.append((l, r, tip))
        occupied.add(tip)
    rows.append(final)
    SCAN["literal"](s, rows, word)
    return rows


def failure(s, repeats, recipe, tag):
    if recipe[0] == 1:
        return failure_double(s, repeats, recipe[1:], tag)
    _, mode, flags, cap, direction = recipe
    oriented = tuple(4 * s - 2 - x for x in reversed(repeats)) if direction else repeats
    geom = TripleLayout(s, oriented, mode, flags)
    return ARITHMETIC["fails"](geom, cap, tag)


def supports(s, sites, recipe):
    if recipe[0] == 1:
        return construct_double(s, sites, recipe[1:]) is not None
    _, mode, flags, cap, direction = recipe
    variants = WORDS(s, sites)
    word = variants[min(direction, len(variants) - 1)]
    return any(key == cap for key, _ in FLEXIBLE["choices"](s, word, mode, flags))
