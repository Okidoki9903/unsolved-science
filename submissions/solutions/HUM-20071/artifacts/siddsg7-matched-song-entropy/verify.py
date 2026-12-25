#!/usr/bin/env python3
"""Exact matched spectral-entropy comparison on released song-feature tables."""

import argparse
from collections import Counter, defaultdict
import csv
from fractions import Fraction
from functools import cache
import hashlib
from itertools import combinations, product
import json
from pathlib import Path
import tempfile
from urllib.request import urlretrieve

MUSICLAB = "https://raw.githubusercontent.com/themusiclab/nhs-expanded/a9233d12fa7b7fbe3f6ebc422caed4655d057b12/data"
DPLACE = "https://raw.githubusercontent.com/D-PLACE/dplace-dataset-ccmc/a350265d9befa96dc5c9faa73c9068cf457b4778/raw"
SOURCES = {
    "metadata_plus.csv": (MUSICLAB, "79b917769642e3070c9efd128f7088ee2e9126f881a7b6625c50910fbe4634f5"),
    "metadata.csv": (MUSICLAB, "620b9f02ea918017fe393d2b370d54fb89161e9b823c938bd1451000518da411"),
    "audio_Extraction_raw_median_all.csv": (
        MUSICLAB, "086077d29ca83637e3cf99a2c73589be28dfeb4245c92af087470f627106bb6c"
    ),
    "languoidGlottolog.csv": (MUSICLAB, "bb756ebe9b5ed4c9b92dd158da8318b2b5b32159154b2795be7eab03ffc5f4da"),
    "original.csv": (DPLACE, "66490dbf82f15e43e88fc14c767decf6b3ed1bf1ff15d25054390fbefd9ad887"),
}
FEATURE = "ex_spectral_spectenropy_mean"
PRIMARY = ("Dance", "Lullaby")


def read_tables(folder):
    result = {}
    for local, (_, digest) in SOURCES.items():
        path = folder / local
        assert hashlib.sha256(path.read_bytes()).hexdigest() == digest
        with path.open(newline="", encoding="utf-8-sig") as stream:
            reader = csv.DictReader(stream)
            id_col = "id" if local == "languoidGlottolog.csv" else "song"
            mapping = {}
            for row in reader:
                assert row[id_col] not in mapping
                mapping[row[id_col]] = row
            result[local] = mapping
    return result


def ordered_matching(a, b, weak):
    """Count matched pairs a > b or a >= b, from ascending feature values."""
    used = 0
    for x in a:
        if used < len(b) and (x > b[used] or (weak and x == b[used])):
            used += 1
    return used


def augmenting_matching(a, b, weak):
    edges = [[j for j, v in enumerate(b) if v < u or (weak and v == u)] for u in a]
    partner = [None] * len(b)

    def augment(i, visited):
        for j in edges[i]:
            if j not in visited:
                visited.add(j)
                if partner[j] is None or augment(partner[j], visited):
                    partner[j] = i
                    return True
        return False

    return sum(augment(i, set()) for i in range(len(a)))


@cache
def one_stratum(a, b):
    pairs = min(len(a), len(b))
    minimum = sum(a[:pairs])-sum(b[-pairs:])
    maximum = sum(a[-pairs:])-sum(b[:pairs])
    most_positive = ordered_matching(a, b, False)
    most_nonpositive = ordered_matching(b, a, True)
    assert most_positive == augmenting_matching(a, b, False)
    assert most_nonpositive == augmenting_matching(b, a, True)
    return (
        pairs, minimum, maximum, pairs-most_nonpositive, most_positive,
        min(a)-max(b), max(a)-min(b),
    )


def record(metadata_row):
    return tuple(metadata_row[k] for k in ("type", "region", "glottocode"))


def strata(labels, values, convert, regional, pair):
    by = defaultdict(lambda: defaultdict(list))
    for song, (context, region, code) in labels.items():
        if context not in pair:
            continue
        lang = convert(code)
        if lang is not None:
            by[(lang, region if regional else "")][context].append(values[song])
    return [
        (key, one_stratum(*(tuple(sorted(bysong[context])) for context in pair)))
        for key, bysong in sorted(by.items()) if all(c in bysong for c in pair)
    ]


def summarize(entries):
    if not entries:
        return None
    summary = [sum(metrics[i] for _, metrics in entries) for i in range(7)]
    pairs, lo, hi, sign_lo, sign_hi, one_lo, one_hi = summary
    by_region = sorted({key[1] for key, _ in entries if key[1]})
    delete_region_means = []
    for region in by_region:
        keep = [metrics for (_, r), metrics in entries if r != region]
        if keep:
            minimum = sum(row[1] for row in keep)
            denominator = sum(row[0] for row in keep)
            delete_region_means.append(minimum / denominator)
    delete_single = [
        (lo - metrics[1]) / (pairs - metrics[0])
        for _, metrics in entries if pairs > metrics[0]
    ]
    return {
        "pairs": pairs, "strata": len(entries), "regions": len(by_region),
        "mean_difference": [lo/pairs, hi/pairs],
        "positive_pairs": [sign_lo, sign_hi],
        "one_pair_per_stratum_mean": [one_lo/len(entries), one_hi/len(entries)],
        "minimum_mean_after_omitting_any_one_region":
            min(delete_region_means) if delete_region_means else None,
        "minimum_mean_after_omitting_any_one_stratum":
            min(delete_single) if delete_single else None,
    }


def compute(tables):
    meta = {i: record(v) for i, v in tables["metadata_plus.csv"].items()}
    manuscript = {i: record(v) for i, v in tables["metadata.csv"].items()}
    dplace = {i: record(v) for i, v in tables["original.csv"].items()}
    values = {i: Fraction(v[FEATURE]) for i, v in tables["audio_Extraction_raw_median_all.csv"].items()}
    assert len(meta) == 1007 and meta.keys() == manuscript.keys() == dplace.keys() == values.keys()
    languoids = tables["languoidGlottolog.csv"]
    assert set(g for _, _, g in meta.values()) <= languoids.keys()

    @cache
    def nearest_language(code):
        while code in languoids:
            row = languoids[code]
            if row["level"] == "language":
                return code
            if row["level"] != "dialect":
                return None
            code = row["parent_id"]
        return None

    contexts = sorted({c for c, _, _ in meta.values()})
    exact_code = lambda code: code
    primary = {}
    for label, labels, convert, regional in (
        ("final_region_exact_code", meta, exact_code, True),
        ("final_exact_code_only", meta, exact_code, False),
        ("final_region_language_ancestor", meta, nearest_language, True),
        ("final_language_ancestor_only", meta, nearest_language, False),
        ("manuscript_region_exact_code", manuscript, exact_code, True),
        ("dplace_region_exact_code", dplace, exact_code, True),
        ("consensus_region_exact_code",
         {i: row for i, row in meta.items() if row == manuscript[i] == dplace[i]}, exact_code, True),
    ):
        primary[label] = summarize(strata(labels, values, convert, regional, PRIMARY))

    all_pairs = {}
    for pair in combinations(contexts, 2):
        all_pairs[" vs ".join(pair)] = summarize(strata(meta, values, exact_code, True, pair))

    def relevant(row):
        return row if row[0] in PRIMARY else ("", "", "")

    disputed = {}
    taken = {}
    for song, label in meta.items():
        choices = sorted({relevant(label), relevant(manuscript[song]), relevant(dplace[song])})
        if len(choices) > 1:
            disputed[song] = choices
        elif choices[0][0]:
            taken[song] = choices[0]

    alt_summaries = []
    for alternatives in product(*disputed.values()):
        coding = {**taken, **dict(zip(disputed, alternatives, strict=True))}
        alt = summarize(strata(coding, values, exact_code, True, PRIMARY))
        assert alt
        alt_summaries.append(alt)
    alt_bounds = {
        "codings": len(alt_summaries),
        "records_with_relevant_disagreement": len(disputed),
        "minimum_and_maximum_pair_counts": [
            min(x["pairs"] for x in alt_summaries), max(x["pairs"] for x in alt_summaries)
        ],
        "mean_difference": [min(x["mean_difference"][0] for x in alt_summaries),
                            max(x["mean_difference"][1] for x in alt_summaries)],
        "fraction_positive": [
            min(Fraction(x["positive_pairs"][0], x["pairs"]) for x in alt_summaries),
            max(Fraction(x["positive_pairs"][1], x["pairs"]) for x in alt_summaries),
        ],
        "minimum_mean_after_omitting_any_one_region": min(
            x["minimum_mean_after_omitting_any_one_region"] for x in alt_summaries
        ),
    }
    return {
        "songs": len(meta), "languoid_levels": dict(Counter(languoids[g]["level"] for _, _, g in meta.values())),
        "contexts": contexts,
        "metadata_disagreements": sum(not (row == manuscript[i] == dplace[i]) for i, row in meta.items()),
        "dance_lullaby": primary,
        "arbitrary_label_choices": alt_bounds,
        "all_context_pairs_final_region_exact_code": all_pairs,
    }


def describe(x):
    if isinstance(x, Fraction):
        return {"exact": str(x), "decimal": float(x)}
    raise TypeError(f"Unexpected result type: {type(x)}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input-dir", type=Path)
    parser.add_argument("--write-results", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        folder = args.input_dir or Path(directory)
        if not args.input_dir:
            for local, (base, _) in SOURCES.items():
                remote = "NHS2-metadata.csv" if local == "original.csv" else local
                urlretrieve(f"{base}/{remote}", folder / local)
        result = compute(read_tables(folder))
    formatted = json.dumps(result, default=describe, indent=2, sort_keys=True) + "\n"
    if args.write_results:
        args.write_results.write_text(formatted)
    else:
        assert formatted == Path(__file__).with_name("results.json").read_text()
        print("PASS: five pinned tables, exact mean bounds and independent maximum matchings")


if __name__ == "__main__":
    main()
