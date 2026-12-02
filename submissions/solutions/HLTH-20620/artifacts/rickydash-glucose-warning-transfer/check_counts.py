"""Independent chronological recount of eligible events and scored alerts."""

import argparse
import json
import math
from pathlib import Path
from statistics import median

from sources import hupa, shanghai


def replay(rows, rule, cutoff):
    events = set()
    opportunities = []
    fired = []
    last_alarm = -math.inf
    duration = 0
    for i, (time, glucose) in enumerate(rows):
        if i >= 2 and rows[i-2][1] >= 70 and rows[i-1][1] < 70 and glucose < 70:
            events.add(i - 1)
        if i < 2:
            continue
        scoreable = i + 3 < len(rows)
        if scoreable:
            duration += rows[i+1][0] - time
        if glucose < 70 or rows[i-1][1] < 70:
            continue
        if scoreable:
            opportunities.append(i)
        score = glucose
        if rule == "trend":
            previous_time, previous_glucose = rows[i-2]
            score += 15 * (glucose - previous_glucose) / (time - previous_time)
        if cutoff is not None and time >= last_alarm + 60 and score <= cutoff:
            last_alarm = time
            if scoreable:
                fired.append(i)
    opportunities = set(opportunities)
    eligible = {e for e in events if (e-1 in opportunities or e-2 in opportunities)}
    matched = set()
    leads = []
    for i in fired:
        targets = events.intersection((i+1, i+2))
        if targets:
            assert len(targets) == 1 and not matched.intersection(targets)
            matched.update(targets)
            leads.append(rows[targets.pop()][0] - rows[i][0])
    return duration, len(events), len(eligible), len(fired), leads


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path)
    parser.add_argument("results", type=Path)
    args = parser.parse_args()
    results = json.loads(args.results.read_text())
    sources = {"HUPA": hupa, "ShanghaiT1DM": lambda p: shanghai(p, "T1DM"),
               "ShanghaiT2DM": lambda p: shanghai(p, "T2DM")}
    for label, load in sources.items():
        people, _ = load(args.cache)
        for rule, cutoff in results["cutoffs_mg_dl"].items():
            minutes = events = eligible = alerts = 0
            all_leads = []
            for pieces in people.values():
                for rows in pieces:
                    m, n, e, a, leads = replay(rows, rule, cutoff)
                    minutes += m
                    events += n
                    eligible += e
                    alerts += a
                    all_leads.extend(leads)
            expected = results["cohorts"][label]["rules"][rule]
            assert math.isclose(minutes / 1440, expected["days"], abs_tol=1e-8)
            actual = (events, eligible, alerts, len(all_leads), median(all_leads) if all_leads else None)
            recorded = tuple(expected[k] for k in ("all_events", "eligible_events", "alarms",
                                                   "warned_events", "median_lead_minutes"))
            assert actual == recorded, (label, rule, actual, recorded)
    print("PASS. All three cohorts and both rules agree on event counts, alerts, exposure and median lead.")


if __name__ == "__main__":
    main()
