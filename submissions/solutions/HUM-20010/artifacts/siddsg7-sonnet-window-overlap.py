"""Measure the mechanical overlap in neighboring sonority windows."""
import argparse
from collections import Counter
import hashlib
from itertools import accumulate
import json
import math
from pathlib import Path
import random
import re
from statistics import mean

SONNET_HASH = "e3580b25135e2d89467dd4cef0ccdcdd5f50f8779247fc24612ef653d27dc9d5"
DICTIONARY_HASH = "81917843c7f44ce2b094ac63873c2c7a4cf802040792c455ba3ca406891c3d22"
WIDTHS = ((8, 13), (13, 21), (21, 34), (8, 12), (13, 20), (21, 33))
TOKEN = re.compile(r"[a-z]+(?:'[a-z]+)*")
SEED = 20261130
SHUFFLES = 99


def pinned(path, checksum):
    contents = path.read_bytes()
    if hashlib.sha256(contents).hexdigest() != checksum:
        raise ValueError(f"Unexpected input revision: {path}")
    return contents.decode("utf-8")


def roman(n):
    letters = []
    for value, label in ((100, "C"), (90, "XC"), (50, "L"), (40, "XL"),
                         (10, "X"), (9, "IX"), (5, "V"), (4, "IV"), (1, "I")):
        count, n = divmod(n, value)
        letters.append(count * label)
    return "".join(letters)


def poem_lines(text):
    stripped = text.split("*** START OF THIS PROJECT", 1)[1].split("*** END OF THIS PROJECT", 1)[0]
    poems = []
    for line in stripped.splitlines():
        line = line.strip()
        if line == roman(len(poems) + 1):
            poems.append([])
        elif poems and line:
            poems[-1].append(line)
    if len(poems) != 154:
        raise ValueError(f"Expected 154 sonnets, found {len(poems)}")
    return poems


def pronunciation_table(text):
    pronunciations = {}
    for row in text.splitlines():
        if not row.strip() or row.startswith(";;;"):
            continue
        token, *phones = row.split("#", 1)[0].split()
        if "(" in token:
            continue
        pronunciations[token] = [
            int(phone[-1].isdigit() or phone in ("L", "R")) for phone in phones
        ]
    return pronunciations


def convert(poems, pronunciations):
    missing = Counter()
    tokens = 0
    signals = []
    for lines in poems:
        signal = []
        for token in TOKEN.findall(" ".join(lines).lower()):
            tokens += 1
            phones = pronunciations.get(token)
            if phones is None:
                missing[token] += 1
                signal.append(None)
            else:
                signal.extend(phones)
        signals.append(signal)
    return signals, tokens, missing


def correlation(pairs):
    count = sx = sy = sxx = syy = sxy = 0
    for x, y in pairs:
        count += 1
        sx += x
        sy += y
        sxx += x * x
        syy += y * y
        sxy += x * y
    vx, vy = count * sxx - sx * sx, count * syy - sy * sy
    return (count * sxy - sx * sy) / math.sqrt(vx * vy) if count >= 10 and vx and vy else None


def correlations(signal):
    sums = list(accumulate((v or 0 for v in signal), initial=0))
    missing = list(accumulate((v is None for v in signal), initial=0))
    results = {}
    for small, large in WIDTHS:
        shared, disjoint = [], []
        for start in range(len(signal) - small - large + 1):
            end = start + small + large
            if missing[end] != missing[start]:
                continue
            small_count = sums[start + small] - sums[start]
            shared.append((small_count, sums[start + large] - sums[start]))
            disjoint.append((small_count, sums[end] - sums[start + small]))
        results[small, large] = (correlation(shared), correlation(disjoint))
    return results


def shuffled(signal, rng):
    values = [v for v in signal if v is not None]
    rng.shuffle(values)
    known = iter(values)
    return [next(known) if v is not None else None for v in signal]


def across_poems(signals):
    all_results = [correlations(signal) for signal in signals]
    estimates, included = {}, {}
    for width in WIDTHS:
        pairs = [result[width] for result in all_results if None not in result[width]]
        estimates[width] = tuple(mean(values) for values in zip(*pairs))
        included[width] = len(pairs)
    return estimates, included


def summarize(values):
    values = sorted(values)
    return {
        "mean": round(mean(values), 6),
        "middle_95pct_range": [round(values[2], 6), round(values[-3], 6)],
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sonnets", type=Path)
    parser.add_argument("dictionary", type=Path)
    args = parser.parse_args()
    poems = poem_lines(pinned(args.sonnets, SONNET_HASH))
    pronunciations = pronunciation_table(pinned(args.dictionary, DICTIONARY_HASH))
    signals, tokens, missing = convert(poems, pronunciations)
    observed, included = across_poems(signals)
    rng = random.Random(SEED)
    controls = [across_poems([shuffled(signal, rng) for signal in signals])[0] for _ in range(SHUFFLES)]
    print(json.dumps({
        "poems": len(poems),
        "word_tokens": tokens,
        "unmapped_tokens": sum(missing.values()),
        "unmapped_types": dict(sorted(missing.items())),
        "shuffles": SHUFFLES,
        "seed": SEED,
        "windows": [
            {
                "widths": list(width),
                "fibonacci_pair": index < 3,
                "iid_population_correlation_nested": round(math.sqrt(width[0] / width[1]), 6),
                "iid_population_correlation_disjoint": 0,
                "included_poems_observed": included[width],
                "observed_mean_nested": round(observed[width][0], 6),
                "observed_mean_disjoint": round(observed[width][1], 6),
                "shuffled_nested": summarize([trial[width][0] for trial in controls]),
                "shuffled_disjoint": summarize([trial[width][1] for trial in controls]),
            }
            for index, width in enumerate(WIDTHS)
        ],
    }, indent=2))


if __name__ == "__main__":
    main()
