"""Construct and score bulk branch examples in all four order classes."""

from itertools import product
import json
from pathlib import Path
from random import Random
from runpy import run_path


LITERAL = run_path(str(Path(__file__).with_name("literal.py")))


def order(m, residue):
    return 4 * m + (residue if residue != 3 else -1)


def layout(m, residue, k):
    if residue == 0:
        return (k, m // 2, 2) if m >= 32 and 2 <= k <= m // 8 and k % 2 == 0 and (k // 2 - 2 * m) % 3 == 0 else None
    if m < 64 or k > m // 16:
        return None
    if residue in (1, 2):
        return (2 * k + 2, m // 2, 4) if k >= 2 else None
    return ((3 * m + 1) // 2, 5 * m // 3, 2) if k >= 4 and k % 2 == 0 and (k // 2 - m) % 3 == 0 else None


def depths(residue, k):
    return range(1, 2 * k, 2) if residue in (1, 2) else range(1, k + 1)


def anchor(m, residue, i):
    return 4 * m + (0, -1, 1, -2)[residue] - (3 * i + 1) // 2


def construct(m, residue, sites):
    k = len(sites)
    limits = layout(m, residue, k)
    if limits is None:
        raise ValueError("order or pendant count outside the construction")
    low, high, modulus = limits
    if sites[0] < low or sites[-1] > high or any(b < a + 2 for a, b in zip(sites, sites[1:])):
        raise ValueError("hosts outside the interval or too close together")
    marks = {i: anchor(m, residue, i) for i in sites}
    if len({(marks[i] - d) % modulus for i, d in zip(sites, depths(residue, k), strict=True)}) != 1:
        raise ValueError("anchor residues")

    n = order(m, residue)
    rows = LITERAL["pairing"](m, residue)
    omitted = [n - int(residue in (0, 3)) - d for d in depths(residue, k)]
    pendants = [LITERAL["triangle"](marks[i], *rows[j]) for i, j in zip(sites, omitted, strict=True)]
    tail = []
    if residue == 3:
        omitted.append(2 * m)
        h = k // 2
        tail.append((2 * m - h, 4 * m - 1 - h, 10 * m - 2 - h))

    def fixed_side(i):
        if residue == 0:
            if i >= 2 * m:
                return i <= 2 * m + 1 or i == n - 1
        elif residue == 1:
            if i == m:
                return m % 2 == 1
            if i >= 2 * m - 1:
                return i == 2 * m - 1
        elif residue == 2:
            if i == m - 1:
                return m % 2 == 0
            if i == 0 or i >= 2 * m:
                return i in (0, 2 * m)
        elif i == 0 or i >= 2 * m - 1:
            return i not in (0, 2 * m - 1)
        return None

    reserved = [z for row in pendants + tail for z in row]
    core = LITERAL["nested_core"](rows, set(omitted), fixed_side, marks, reserved)
    return core + tail, pendants


def slots(m, residue, k):
    if residue in (1, 2):
        return 8, [2 * k + 2 + 12 * j for j in range(k)]
    low = k if residue == 0 else (3 * m + 1) // 2
    first = 6 * ((low + 5) // 6)
    return 1, [first + 6 * j for j in range(k)]


def one_replay(m, residue, k, rng):
    low, high, modulus = layout(m, residue, k)
    n = order(m, residue)
    total = 0
    for phase in range(modulus):
        sites = []
        for d in depths(residue, k):
            start = sites[-1] + 2 if sites else low
            sites.append(rng.choice([i for i in range(start, start + 8)
                                     if (anchor(m, residue, i) - d) % modulus == phase]))
        if sites[-1] <= high:
            LITERAL["score"](n, sites, *construct(m, residue, sites))
            total += 1
    return total


def slot_replay(m, residue, k, rng, exhaustive):
    n = order(m, residue)
    step, bases = slots(m, residue, k)
    words = (set(product((0, 1), repeat=k)) if exhaustive else
             {(0,) * k, (1,) * k, tuple(rng.randrange(2) for _ in range(k))})
    signatures = set()
    for word in words:
        sites = [start + step * bit for start, bit in zip(bases, word, strict=True)]
        signatures.add(LITERAL["score"](n, sites, *construct(m, residue, sites)))
    if len(signatures) != len(words):
        raise ValueError("slot choices did not yield distinct block trees")
    return len(signatures)


def negative_controls():
    count = 0
    for residue, m, k in ((0, 84, 6), (1, 64, 2), (2, 64, 2), (3, 420, 6)):
        _, sites = slots(m, residue, k)
        core, caps = construct(m, residue, sites)
        a, x, y = caps[0]
        bad = ((sites, [(a, x, y + 1), *caps[1:]]), ([sites[0] + 1, *sites[1:]], caps))
        for changed_sites, changed_caps in bad:
            try:
                LITERAL["score"](order(m, residue), changed_sites, core, changed_caps)
            except ValueError:
                count += 1
            else:
                raise ValueError("a corrupt control passed")
    return count


if __name__ == "__main__":
    rng = Random(10213)
    result = {}
    for residue in range(4):
        total = 0
        parameters = (*range(64, 150), 201, 421, 840, 1659)
        if residue == 0:
            parameters = (*range(32, 140), 200, 501, 1024, 2000)
        elif residue == 3:
            parameters = (*range(420, 485), 602, 843, 1245, 2000)
        for m in parameters:
            for k in sorted({2, 3, 4, 5, 6, 7, 8, m // 16}):
                if layout(m, residue, k) is not None:
                    total += one_replay(m, residue, k, rng)
            upper = m // (14, 28, 28, 42)[residue]
            options = [k for k in range(2, upper + 1) if layout(m, residue, k) is not None]
            if options:
                k = options[-1]
                total += slot_replay(m, residue, k, rng, k <= 10 and m in (84, 85, 86, 420, 421, 422))
        result[residue] = total
    print(json.dumps({"verifiedByResidue": result, "rejectedControls": negative_controls()}))
