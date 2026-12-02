"""Replay the tripod grid-exponent certificate. Only the Python standard library is needed."""

import argparse
from bisect import bisect_left
import hashlib
import json
from itertools import accumulate, combinations
from math import isqrt, prod
from pathlib import Path
from urllib.request import urlopen

HERE = Path(__file__).resolve().parent
SOURCE = ("https://raw.githubusercontent.com/aomussi/ai-math-open-problems/"
          "ec547e4bd7301927a3208579792f146a16aac306/"
          "results/green-problem-88/certificate/boxes-1882.json")
DIGEST = "107223f71a138809abe458e1540ec231b06ff43018de708d958b6c75196d8425"
SCALE = 1 << 100


def remap_boundaries(boxes, old_widths, splits):
    if len(splits) != 3:
        raise ValueError("expected split locations on three axes")
    for axis, locations in zip(old_widths, splits):
        if (any(type(i) is not int or not 0 <= i < len(axis) for i in locations)
                or locations != sorted(set(locations))):
            raise ValueError("invalid split interval indices")
    return [
        [[lo + bisect_left(locations, lo), hi + bisect_left(locations, hi)]
         for (lo, hi), locations in zip(box, splits)]
        for box in boxes
    ]


def check_boxes(boxes, widths, denominator):
    if type(denominator) is not int or denominator <= 0 or len(widths) != 3:
        raise ValueError("invalid unit cube")
    if any(any(type(w) is not int or w <= 0 for w in axis) or sum(axis) != denominator
           for axis in widths):
        raise ValueError("invalid axis widths")
    prefix = [[0, *accumulate(axis)] for axis in widths]
    volumes = []
    for box in boxes:
        if len(box) != 3 or any(len(pair) != 2 or any(type(v) is not int for v in pair)
                                or not 0 <= pair[0] < pair[1] < len(axis)
                                for pair, axis in zip(box, prefix)):
            raise ValueError(f"invalid interval indices in {box}")
        volumes.append(prod(p[hi] - p[lo] for p, (lo, hi) in zip(prefix, box)))
    count = 0
    for a, b in combinations(boxes, 2):
        forward = sum(a[i][1] <= b[i][0] for i in range(3))
        reverse = sum(b[i][1] <= a[i][0] for i in range(3))
        if max(forward, reverse) < 2:
            raise ValueError(f"incomparable cuboids {a}, {b}")
        count += 1
    return volumes, count


def mass(volumes, denominator, tick, bits):
    """Bound sum(v**(tick/2**bits)) by integers in units of 1/SCALE."""
    if not 0 < tick < 1 << bits:
        raise ValueError("expected exponent in (0, 1)")
    total_lo = total_hi = 0
    for volume in volumes:
        lo = (volume * SCALE) // denominator
        hi = -(-volume * SCALE // denominator)
        product_lo = product_hi = SCALE
        for j in reversed(range(bits)):
            lo = isqrt(lo * SCALE)
            hi = isqrt(hi * SCALE - 1) + 1
            if (tick >> j) & 1:
                product_lo = product_lo * lo // SCALE
                product_hi = -(-product_hi * hi // SCALE)
        total_lo += product_lo
        total_hi += product_hi
    return total_lo, total_hi


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, help="local copy of Sato's pinned boxes-1882.json")
    args = parser.parse_args()
    if args.source:
        raw = args.source.read_bytes()
    else:
        with urlopen(SOURCE, timeout=30) as response:
            raw = response.read()
    if hashlib.sha256(raw).hexdigest() != DIGEST:
        raise ValueError("Sato source hash mismatch")
    source = json.loads(raw)
    cert = json.loads((HERE / "certificate.json").read_bytes())
    base = source["boxes"]
    splits = cert["split_interval_indices"]
    remapped = remap_boundaries(base, source["axis_widths"], splits)
    boxes = list(remapped)
    seen = set()
    for i, replacement in cert["replacements"]:
        if type(i) is not int or not 0 <= i < len(base) or i in seen:
            raise ValueError("invalid replacement index")
        if len(replacement) != 3 or not all(a <= x < y <= b for (a, b), (x, y)
                                            in zip(replacement, remapped[i])):
            raise ValueError("an extension must contain the old interval in boundary indices")
        seen.add(i)
        boxes[i] = replacement
    boxes.extend(cert["additions"])
    expected_width_counts = [len(axis) + len(locations)
                             for axis, locations in zip(source["axis_widths"], splits)]
    if list(map(len, cert["axis_widths"])) != expected_width_counts:
        raise ValueError("number of elementary intervals changed")
    bits = cert["exponent_bits"]
    tick = cert["lower_tick"]
    target = cert["claimed_decimal"]
    numerator, digits = target.split(".")
    if 3 * tick * 10**len(digits) < int(numerator + digits) * (1 << bits):
        raise ValueError("the certificate exponent falls below the claimed decimal")
    for label, layout, data in (("Sato", base, source), ("modified", boxes, cert)):
        volumes, count = check_boxes(layout, data["axis_widths"], data["denominator"])
        lo, hi = mass(volumes, data["denominator"]**3, tick, bits)
        print(f"{label}: {len(layout)} boxes, {count} pairs, mass = [{lo}, {hi}]/{SCALE}")
        if (label == "Sato" and hi >= SCALE) or (label == "modified" and lo <= SCALE):
            raise ValueError("the power sums do not separate at the claimed exponent")
    print(f"rho_3 > {3*tick}/{1<<bits} >= {target}")


if __name__ == "__main__":
    main()
