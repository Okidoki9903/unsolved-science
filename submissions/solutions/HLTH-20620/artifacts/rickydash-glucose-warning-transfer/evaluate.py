"""Develop two early-warning rules in Spain and replay them unchanged in Shanghai."""

import argparse
from dataclasses import dataclass, field
import csv
import json
from pathlib import Path

import numpy as np

from sources import hupa, shanghai


@dataclass
class Segment:
    minutes: float
    all_events: int
    eligible_events: int
    times: np.ndarray
    current: np.ndarray
    trend: np.ndarray
    leads: np.ndarray


def prepare(rows):
    time, glucose = np.asarray(rows, dtype=float).T
    count = len(glucose)
    events = np.zeros(count, dtype=bool)
    events[1:-1] = (glucose[:-2] >= 70) & (glucose[1:-1] < 70) & (glucose[2:] < 70)
    # A forecast at i may require the outcome confirmation at i+3.
    observed = np.arange(2, count - 3)
    duration = np.sum(time[observed + 1] - time[observed])
    origins = observed[(glucose[observed - 1] >= 70) & (glucose[observed] >= 70)]
    recent_change = (glucose[origins] - glucose[origins - 2]) * 30 / (time[origins] - time[origins - 2])
    eligible = np.zeros(count, dtype=bool)
    leads = np.zeros(len(origins))
    for ahead in (1, 2):
        match = events[origins + ahead]
        onsets = origins[match] + ahead
        eligible[onsets] = True
        leads[match] = time[onsets] - time[origins[match]]
    return Segment(float(duration), int(events.sum()), int(eligible.sum()), time[origins],
                   glucose[origins], glucose[origins] + 0.5 * recent_change, leads)


@dataclass
class Totals:
    minutes: float = 0
    all_events: int = 0
    eligible_events: int = 0
    alarms: int = 0
    hits: int = 0
    leads: list = field(default_factory=list)

    def add(self, other):
        self.minutes += other.minutes
        self.all_events += other.all_events
        self.eligible_events += other.eligible_events
        self.alarms += other.alarms
        self.hits += other.hits
        self.leads.extend(other.leads)

    def metrics(self):
        false_alarms = self.alarms - self.hits
        days = self.minutes / 1440
        return {
            "days": days, "all_events": self.all_events, "eligible_events": self.eligible_events,
            "events_with_opportunity_fraction": ratio(self.eligible_events, self.all_events),
            "alarms": self.alarms, "warned_events": self.hits, "false_alarms": false_alarms,
            "sensitivity": ratio(self.hits, self.eligible_events),
            "false_alerts_per_day": ratio(false_alarms, days),
            "positive_predictive_value": ratio(self.hits, self.alarms),
            "median_lead_minutes": float(np.median(self.leads)) if self.leads else None,
        }


def ratio(a, b):
    return a / b if b else None


def evaluate_subject(pieces, rule, cutoff):
    totals = Totals()
    for piece in pieces:
        totals.minutes += piece.minutes
        totals.all_events += piece.all_events
        totals.eligible_events += piece.eligible_events
        if cutoff is None:
            continue
        last = -np.inf
        scores = piece.current if rule == "current" else piece.trend
        for pos in np.flatnonzero(scores <= cutoff):
            t = piece.times[pos]
            if t - last < 60:
                continue
            totals.alarms += 1
            last = t
            lead = piece.leads[pos]
            if lead > 0:
                # Two origins that could warn for the same event are <60 min apart.
                totals.hits += 1
                totals.leads.append(float(lead))
    return totals


def total(items):
    pooled = Totals()
    for item in items:
        pooled.add(item)
    return pooled


def tune(people, rule):
    best_key = None
    best_cutoff = None
    for cutoff in [None, *range(40, 131)]:
        t = total(evaluate_subject(p, rule, cutoff) for p in people.values())
        if (t.alarms - t.hits) * 1440 > 0.5 * t.minutes:
            continue
        key = (t.hits, -(t.alarms - t.hits), -cutoff if cutoff is not None else np.inf)
        if best_key is None or key > best_key:
            best_key, best_cutoff = key, cutoff
    return best_cutoff


def paired_intervals(baseline, trend):
    assert list(baseline) == list(trend)
    n = len(baseline)
    rng = np.random.default_rng(20261202)
    # Resample participants jointly, retaining all visits and repeated observations.
    samples = rng.multinomial(n, np.full(n, 1 / n), size=5000)
    deltas = []
    for name in baseline:
        a, b = baseline[name], trend[name]
        assert (a.minutes, a.eligible_events) == (b.minutes, b.eligible_events)
        deltas.append([b.hits - a.hits, a.eligible_events,
                       (b.alarms - b.hits) - (a.alarms - a.hits), a.minutes / 1440])
    sums = [np.sum(samples * column, axis=1) for column in np.asarray(deltas).T]
    num_sens, den_sens, num_burden, den_burden = sums
    vals = {
        "sensitivity": num_sens[den_sens > 0] / den_sens[den_sens > 0],
        "false_alerts_per_day": num_burden[den_burden > 0] / den_burden[den_burden > 0],
    }
    return {name: {"replicates": len(v), "interval_95": np.quantile(v, [.025, .975]).tolist()}
            for name, v in vals.items()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    args.out.mkdir(exist_ok=True, parents=True)
    loads = {"HUPA": hupa, "ShanghaiT1DM": lambda cache: shanghai(cache, "T1DM"),
             "ShanghaiT2DM": lambda cache: shanghai(cache, "T2DM")}
    result = {"catalog_id": "HLTH-20620", "development": "HUPA", "cohorts": {}}
    cohort_rows = []
    for label, load in loads.items():
        raw, qc = load(args.cache)
        people = {name: [prepare(segment) for segment in pieces] for name, pieces in raw.items()}
        if label == "HUPA":
            cutoffs = {rule: tune(people, rule) for rule in ("current", "trend")}
            result["cutoffs_mg_dl"] = cutoffs
        outcomes = {rule: {name: evaluate_subject(s, rule, cutoff) for name, s in people.items()}
                    for rule, cutoff in cutoffs.items()}
        pooled = {rule: total(subjects.values()).metrics() for rule, subjects in outcomes.items()}
        intervals = paired_intervals(outcomes["current"], outcomes["trend"])
        for metric, entry in intervals.items():
            entry["estimate"] = pooled["trend"][metric] - pooled["current"][metric]
        result["cohorts"][label] = {"participants": len(people), "source_qc": qc,
                                     "rules": pooled, "paired_trend_minus_current": intervals}
        for rule, subjects in outcomes.items():
            for i, totals in enumerate(subjects.values(), 1):
                cohort_rows.append(dict(cohort=label, cluster=i, rule=rule, **totals.metrics()))
    with (args.out / "by-participant.csv").open("w", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=cohort_rows[0].keys(), lineterminator="\n")
        writer.writeheader()
        writer.writerows(cohort_rows)
    (args.out / "results.json").write_text(json.dumps(result, indent=2, allow_nan=False) + "\n")
    print(json.dumps(result, indent=2, allow_nan=False))


if __name__ == "__main__":
    main()
