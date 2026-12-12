"""Translate row placements and expand explicitly supplied Langford pairings."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from uniform import build, verify
from check import check_table, inventory


def check_langford(rows, defect, hooked=False):
    length = len(rows)
    slots = list(range(1, 2*length+1))
    if hooked:
        slots[-1] += 1
    if sorted(x for row in rows for x in row) != slots:
        raise ValueError("invalid Langford slots")
    if sorted(q-p for p, q in rows) != list(range(defect, defect+length)):
        raise ValueError("invalid Langford gaps")


def extremal(d):
    return ([(x, 3*d-x) for x in range(1, d+1)] +
            [(x, 5*d-1-x) for x in range(d+1, 2*d)])


def shift(rows, offset):
    return [(a+offset, b+offset) for a, b in rows]


def triple(rows, defect, mask):
    """One adjacent transposition per pair at three consecutive copies of each slot."""
    check_langford(rows, defect)
    if type(mask) is not int or not 0 <= mask < 1 << len(rows):
        raise ValueError("mask outside the base table")
    expanded = []
    for i, (a, b) in enumerate(rows):
        perm = (-1, 1, 0) if (mask >> i) & 1 else (0, -1, 1)
        for u, v in zip((-1, 0, 1), perm, strict=True):
            expanded.append((3*a-1+u, 3*b-1+v))
    check_langford(expanded, 3*defect-1)
    return expanded


def parameters(seed_order, final_order):
    if seed_order < 4 or seed_order % 12 != 4:
        raise ValueError("seed order must equal 4 modulo 12")
    if final_order < 9*seed_order+13:
        raise ValueError("final order too small for the counted family")
    d = (seed_order+2)//3
    t = 4*((final_order-1-3*seed_order)//36)
    return d, t, seed_order+3*t


def complete(seed, base, mask, tail, final_order, *, seed_last=False):
    """Assemble one ordinary or hooked target; for a hooked target keep the hook last."""
    m = len(seed)
    check_table(seed)
    d, t, r = parameters(m, final_order)
    if len(base) != t or len(tail) != final_order-r:
        raise ValueError("wrong base or terminal length")
    prefix = triple(base, d, mask)
    hooked = final_order % 4 >= 2
    check_langford(tail, r+1, hooked)
    if seed_last and not hooked:
        offset = 2*(final_order-m)
        target = prefix + shift(tail, 2*len(prefix)) + shift(seed, offset)
    elif seed_last:
        offset = 2*len(prefix)
        target = prefix + shift(seed, offset) + shift(tail, 2*r)
    else:
        offset = 0
        target = list(seed) + shift(prefix, 2*m) + shift(tail, 2*r)
    check_table(target)
    return target, offset


def translate(seed, seed_blocks, target, offset):
    """Keep low labels and move the high slot marks from M+h to n+offset+h."""
    m, n = len(seed), len(target)
    if check_table(seed) or type(offset) is not int or offset < 0 or n < m:
        raise ValueError("ordinary seed and nonnegative translation required")
    inventory(seed, seed_blocks)
    check_table(target)
    row_index = {tuple(row): i for i, row in enumerate(target)}
    blocks = [(0, n+p, n+q) for p, q in target]
    mapping = []
    for (p, q), tri in zip(seed, seed_blocks, strict=True):
        i = row_index.get((offset+p, offset+q))
        if i is None:
            raise ValueError("translated seed row absent")
        result = tuple(x if x <= m else n+offset+x-m for x in tri)
        # Portability requires each short edge to stay within one label range.
        a, b, c = sorted(result)
        if sorted((b-a, c-b, c-a)) != [q-p, n+offset+p, n+offset+q]:
            raise ValueError("seed placement lacks two cross-range long edges")
        blocks[i] = result
        mapping.append(i)
    return blocks, mapping
