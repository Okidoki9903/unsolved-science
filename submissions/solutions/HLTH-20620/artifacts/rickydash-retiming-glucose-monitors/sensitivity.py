"""Explore cross-midnight re-pairing and the effect of an audit band after the primary analysis."""

import argparse
import json
from collections import Counter
from pathlib import Path
import re
from zipfile import ZipFile

import numpy as np

from analyze import glucose_rows, metrics, measure, population
from fetch import SHA, digest
from verify import cdf_integral


def audit(archive):
    if digest(archive) != SHA:
        raise ValueError("Unrecognized release")
    all_days = []
    restricted = []
    eligible_counts = []
    totals = Counter()
    for_person_changes = []
    with ZipFile(archive) as source:
        for name in sorted(source.namelist()):
            if not re.fullmatch(r"CGMacros/CGMacros-(\d+)/CGMacros-\1\.csv", name):
                continue
            times, libre, dexcom, _ = glucose_rows(source, name)
            good = np.isfinite(libre) & np.isfinite(dexcom)
            totals["unique_minutes"] += len(times)
            totals["paired_finite_minutes"] += int(good.sum())
            days = times // 1440
            eligible = [
                day
                for day in np.unique(days)
                if np.count_nonzero(good & (days == day)) >= 720
            ]
            eligible_counts.append(len(eligible))
            if len(eligible) < 4:
                continue
            first = good & (days == eligible[0])
            held = good & np.isin(days, eligible[1:])
            offset = float(np.median(dexcom[first] - libre[first]))
            x, y = libre[held], dexcom[held]
            raw, corrected = metrics(x, y), metrics(x + offset, y)
            if abs(raw[1] - cdf_integral(x, y)) > 1e-8:
                raise ValueError("Whole-period CDF disagreement")
            all_days.append(
                dict(
                    days=len(eligible) - 1,
                    pairs=len(x),
                    offset=offset,
                    raw=raw,
                    corrected=corrected,
                )
            )
            day_record = measure(times[good], libre[good], dexcom[good], 720)
            for_person_changes.append(day_record["corrected"][0] - day_record["raw"][0])
            within = (
                good & (libre >= 40) & (libre <= 400) & (dexcom >= 40) & (dexcom <= 400)
            )
            restricted.append(
                measure(times[within], libre[within], dexcom[within], 720)
            )
    return {
        "source_coverage": dict(totals),
        "eligible_day_counts_distribution": dict(
            sorted(Counter(eligible_counts).items())
        ),
        "people_with_lower_synchronous_cost_after_offset": int(
            (np.array(for_person_changes) < 0).sum()
        ),
        "whole_person_evaluation_period": population(all_days),
        "omit_outside_common_40_to_400_band": population([r for r in restricted if r]),
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("archive", type=Path)
    p.add_argument("results_dir", type=Path)
    args = p.parse_args()
    result = audit(args.archive)
    args.results_dir.mkdir(parents=True, exist_ok=True)
    (args.results_dir / "sensitivity.json").write_text(
        json.dumps(result, indent=2) + "\n"
    )
