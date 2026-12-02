"""Exact two-pass matching after choosing the O'Keefe special rows."""

from itertools import product
from pathlib import Path
from runpy import run_path


SCAN = run_path(str(Path(__file__).with_name("scan.py")))


def choices(s, word, mode, flags):
    n = 4 * s - 1
    source = [row[:2] for row in SCAN["OKEEFE"](s)]
    removed = {"O": None, "C": n - 1, "F": 2 * s}[mode]
    kept = [(i, row) for i, row in enumerate(source) if i != removed]
    outline = SCAN["frames"]([row for _, row in kept], word)
    rails = {v for l, r, _ in outline for v in (l, r)} | {3 * n}
    fixed = {}
    for index, (orig, _) in enumerate(kept):
        flag = {0: 0, 2 * s - 1: 1, 2 * s: 2, n - 1: 3}.get(orig)
        if flag is not None:
            l, r, g = outline[index]
            fixed[index] = l + g if flags[flag] == "1" else r - g

    caps = [(None, None, ())]
    if removed is not None:
        l, r, g = outline[-1]
        old, other = (l, r) if word[-2] == "R" else (r, l)
        repeat = word[-2] == word[-1]
        private = fixed.get(len(outline) - 1, l + g if flags[4] == "1" else r - g)
        anchors = (old,) if repeat else (other, private)
        caps = [((mode, idx), anchor, tail) for mode, anchor in enumerate(anchors)
                for idx, tail in enumerate(SCAN["translations"](anchor, *source[removed]))]

    safe_left = word[2 * s - 1] == "L"
    for cap, anchor, additions in caps:
        pins = fixed.copy()
        if cap is not None and cap[0]:
            pins[len(outline) - 1] = anchor
        reserved = [*pins.values(), *additions]
        if (len(set(reserved)) != len(reserved) or
            any(v in rails or not 0 <= v <= 3 * n + 1 for v in reserved)):
            continue
        occupied = rails | set(reserved)
        core = []
        for i, (left, right, gap) in enumerate(outline):
            a, b = (left + gap, right - gap) if safe_left else (right - gap, left + gap)
            tip = pins.get(i, a if a not in occupied else b)
            if i not in pins and tip in occupied:
                break
            core.append((left, right, tip))
            occupied.add(tip)
        else:
            if cap is not None:
                core.append((anchor, *additions))
            SCAN["literal"](s, core, word)
            yield cap, core


def recipes(s, pair):
    for orient, word in enumerate(SCAN["words"](s, *pair)):
        for mode in ("O", "C", "F"):
            for bits in product("01", repeat=5):
                if mode != "C" and bits[4] == "1" or mode == "C" and bits[3] == "1" or mode == "F" and bits[2] == "1":
                    continue
                flags = "".join(bits)
                for case, rows in choices(s, word, mode, flags):
                    yield (orient, mode, flags, case), rows
