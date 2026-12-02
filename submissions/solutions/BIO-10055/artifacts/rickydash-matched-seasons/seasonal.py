"""Measure the effect of seasonal pairing on the richness of identical lake surveys."""

import argparse
from collections import Counter, defaultdict
import csv
from datetime import date
from hashlib import sha256
import json
from pathlib import Path
from urllib.request import Request, urlopen

import numpy as np


ARCHIVES = {
    "madison": (
        254,
        "cdb7cc8c3f270a1fbe343fc131e688ca1bf7ca4431615f9e5dde02897c4315fd",
    ),
    "zurich": (426, "3efc26a2fea48de76350d6a7d33d772358807f14249b38ae9982afd0426eecf2"),
}
DESIGNS = {
    "primary": ("genus", False, 1, (6, 1), (8, 15)),
    "reported_names": ("name", False, 1, (6, 1), (8, 15)),
    "one_percent_biovolume": ("genus", True, 1, (6, 1), (8, 15)),
    "even_first_year": ("genus", False, 0, (6, 1), (8, 15)),
    "wider_seasons": ("genus", False, 1, (5, 15), (9, 1)),
}


def download(study, cache):
    study_id, expected = ARCHIVES[study]
    path = cache / f"{study}-biotime.csv"
    if not path.exists():
        url = f"https://biotime.st-andrews.ac.uk/dl_request.php?dl=rawdata&study={study_id}"
        with urlopen(
            Request(
                url, headers={"User-Agent": "Community-diversity-reproduction/1.0"}
            ),
            timeout=45,
        ) as fd:
            data = fd.read()
        if sha256(data).hexdigest() != expected:
            raise ValueError(f"Unexpected source bytes for {study}")
        cache.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
    if sha256(path.read_bytes()).hexdigest() != expected:
        raise ValueError(f"Source checksum differs for {study}")
    return path


def load(study, path):
    samples = defaultdict(lambda: defaultdict(Counter))
    duplicate = Counter()
    names = set()
    first_tokens = set()
    n = excluded = 0
    with path.open(newline="", encoding="utf-8-sig") as fd:
        for r in csv.DictReader(fd):
            n += 1
            label = r["valid_name"].strip()
            biomass = float(r["BIOMAS"])
            if not label or not np.isfinite(biomass) or biomass <= 0:
                excluded += 1
                continue
            t = date(int(r["YEAR"]), int(r["MONTH"]), int(r["DAY"]))
            chunks = r["SAMPLE_DESC"].split("_")
            assert list(map(int, chunks[-3:])) == [t.year, t.month, t.day]
            lake = chunks[0] if study == "madison" else "Zurich"
            assert len(chunks) == (4 if study == "madison" else 3)
            first = label.split()[0]
            assert first.isalpha() and first[0].isupper()
            names.add(label)
            first_tokens.add(first)
            duplicate[lake, t, label] += 1
            samples[lake][t][label] += biomass
    return samples, dict(
        rows=n,
        excluded_nonpositive_or_empty=excluded,
        standardized_names=len(names),
        distinct_first_tokens=len(first_tokens),
        duplicate_date_name_rows=sum(x - 1 for x in duplicate.values()),
        lake_dates={k: len(v) for k, v in sorted(samples.items())},
    )


def community(taxa, level, threshold):
    grouped = Counter()
    for name, value in sorted(taxa.items()):
        grouped[name if level == "name" else name.split()[0]] += value
    total = sum(grouped.values())
    normalized = {k: v / total for k, v in grouped.items()}
    keep = (
        {k for k, v in normalized.items() if v >= 0.01}
        if threshold
        else set(normalized)
    )
    # Composition uses all positive biomass. The 1% sensitivity changes only incidence.
    return keep, normalized


def nearest(dates, year, month_day):
    target = date(year, *month_day)
    valid = [d for d in dates if abs((d - target).days) <= 21]
    return min(valid, key=lambda d: (abs((d - target).days), d)) if valid else None


def bray(a, b):
    return 0.5 * sum(
        abs(a.get(k, 0) - b.get(k, 0)) for k in sorted(a.keys() | b.keys())
    )


def block(lake, year, times, communities):
    a, b, c, d = [communities[t][0] for t in times]
    v, w, x, y = [communities[t][1] for t in times]
    t0, t1, t2, t3 = times
    assert t0 < t1 < t2 < t3
    matched_days = ((t2 - t0).days + (t3 - t1).days) / 2
    cross_days = ((t3 - t0).days + (t2 - t1).days) / 2
    assert matched_days == cross_days
    matched = (len(a | c) + len(b | d)) / 2
    crossed = (len(a | d) + len(b | c)) / 2
    intersection = (len(a & c) + len(b & d)) / 2
    crossed_intersection = (len(a & d) + len(b & c)) / 2
    assert crossed - matched == intersection - crossed_intersection
    same_phase = len((a - b) & (c - d)) + len((b - a) & (d - c))
    reversed_phase = len((a - b) & (d - c)) + len((b - a) & (c - d))
    assert 2 * (crossed - matched) == same_phase - reversed_phase

    def jaccard(first, second):
        union = first | second
        return len(first & second) / len(union) if union else 1.0

    matched_jaccard = (jaccard(a, c) + jaccard(b, d)) / 2
    matched_bray = (bray(v, x) + bray(w, y)) / 2
    crossed_bray = (bray(v, y) + bray(w, x)) / 2
    return dict(
        lake=lake,
        first_year=year,
        date_a=str(t0),
        date_b=str(t1),
        date_c=str(t2),
        date_d=str(t3),
        richness_a=len(a),
        richness_b=len(b),
        richness_c=len(c),
        richness_d=len(d),
        mean_single_richness=(len(a) + len(b) + len(c) + len(d)) / 4,
        matched_union=matched,
        crossed_union=crossed,
        union_difference=crossed - matched,
        matched_intersection=intersection,
        crossed_intersection=crossed_intersection,
        same_phase_exclusive=same_phase,
        reversed_phase_exclusive=reversed_phase,
        matched_jaccard_similarity=matched_jaccard,
        short_cross_jaccard_similarity=jaccard(b, c),
        long_cross_jaccard_similarity=jaccard(a, d),
        short_cross_days=(t2 - t1).days,
        long_cross_days=(t3 - t0).days,
        matched_mean_days=matched_days,
        crossed_mean_days=cross_days,
        matched_bray=matched_bray,
        crossed_bray=crossed_bray,
        bray_difference=crossed_bray - matched_bray,
    )


def collect(samples, design):
    level, threshold, parity, early, late = design
    rows = []
    missing = {}
    for lake, visits in sorted(samples.items()):
        years = sorted({d.year for d in visits})
        dates = {}
        for year in years:
            candidates = [d for d in visits if d.year == year]
            dates[year] = (
                nearest(candidates, year, early),
                nearest(candidates, year, late),
            )
        profiles = {t: community(taxa, level, threshold) for t, taxa in visits.items()}
        missed = []
        for year in range(min(years), max(years)):
            if year % 2 != parity:
                continue
            times = (*dates.get(year, (None, None)), *dates.get(year + 1, (None, None)))
            if None in times:
                missed.append(year)
            else:
                rows.append(block(lake, year, times, profiles))
        missing[lake] = missed
    return rows, missing


def summarize(rows):
    lakes = sorted({r["lake"] for r in rows})
    by_lake = {lake: [r for r in rows if r["lake"] == lake] for lake in lakes}

    def average(group, col):
        return float(np.mean([r[col] for r in group]))

    cols = (
        "mean_single_richness",
        "matched_union",
        "crossed_union",
        "union_difference",
        "matched_intersection",
        "crossed_intersection",
        "same_phase_exclusive",
        "reversed_phase_exclusive",
        "matched_jaccard_similarity",
        "short_cross_jaccard_similarity",
        "long_cross_jaccard_similarity",
        "short_cross_days",
        "long_cross_days",
        "matched_mean_days",
        "matched_bray",
        "crossed_bray",
        "bray_difference",
    )
    within = {
        lake: {col: average(rr, col) for col in cols}
        | {
            "blocks": len(rr),
            "positive_blocks": sum(r["union_difference"] > 0 for r in rr),
        }
        for lake, rr in by_lake.items()
    }
    summary = {col: float(np.mean([within[l][col] for l in lakes])) for col in cols}
    years = sorted({r["first_year"] for r in rows})
    weights = np.zeros(len(years))
    deltas = np.zeros((2, len(years)))
    for r in rows:
        weight = 1 / (len(lakes) * len(by_lake[r["lake"]]))
        i = years.index(r["first_year"])
        weights[i] += weight
        deltas[0, i] += weight * r["union_difference"]
        deltas[1, i] += weight * r["bray_difference"]
    assert np.isclose(weights.sum(), 1)
    rng = np.random.default_rng(10055)
    indices = rng.integers(0, len(years), size=(20000, len(years)))
    boot_weight = weights[indices].sum(axis=1)
    for label, values in zip(("union", "bray"), deltas):
        obs = summary[label + "_difference"]
        assert np.isclose(values.sum(), obs)
        boot = values[indices].sum(axis=1) / boot_weight
        null = np.zeros(1)
        for val in values:
            null = np.concatenate([null + val, null - val])
        summary[label + "_whole_block_bootstrap_95"] = np.quantile(
            boot, [0.025, 0.975]
        ).tolist()
        summary[label + "_exact_two_sided_sign_swap_p"] = float(
            np.mean(np.abs(null) >= abs(obs) - 1e-12)
        )
    summary.update(
        study_lakes=len(lakes),
        lake_year_pair_blocks=len(rows),
        unique_year_pairs=len(years),
        distinct_selected_samples=4 * len(rows),
        positive_blocks=sum(r["union_difference"] > 0 for r in rows),
        zero_blocks=sum(r["union_difference"] == 0 for r in rows),
        per_lake=within,
    )
    return summary


def main(cache, output):
    results = {}
    all_rows = []
    for name in ARCHIVES:
        samples, source = load(name, download(name, cache))
        results[name] = {"source": source, "designs": {}}
        for design, options in DESIGNS.items():
            rows, omitted = collect(samples, options)
            result = summarize(rows)
            result["omitted_year_pairs_by_lake"] = omitted
            if design == "primary":
                well_sampled = {
                    k for k, v in result["per_lake"].items() if v["blocks"] >= 3
                }
                restricted = summarize([r for r in rows if r["lake"] in well_sampled])
                result["at_least_three_blocks_per_lake"] = {
                    k: restricted[k]
                    for k in (
                        "study_lakes",
                        "lake_year_pair_blocks",
                        "union_difference",
                        "union_whole_block_bootstrap_95",
                    )
                }
            results[name]["designs"][design] = result
            all_rows.extend(dict(study=name, design=design, **r) for r in rows)
        print(
            name,
            {
                k: v
                for k, v in results[name]["designs"]["primary"].items()
                if k not in ("per_lake", "omitted_year_pairs_by_lake")
            },
        )
    output.mkdir(parents=True, exist_ok=True)
    with (output / "blocks.csv").open("w", newline="") as fd:
        writer = csv.DictWriter(fd, fieldnames=list(all_rows[0]), lineterminator="\n")
        writer.writeheader()
        writer.writerows(all_rows)
    (output / "results.json").write_text(
        json.dumps(results, indent=2, allow_nan=False) + "\n"
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("cache", type=Path)
    p.add_argument("output", type=Path)
    args = p.parse_args()
    main(args.cache, args.output)
