"""Reproduce the public-file census and timestamp pairing. Print aggregates only."""

from bisect import bisect_left, bisect_right
from collections import Counter, defaultdict
from fractions import Fraction
from hashlib import sha256
from itertools import combinations
from statistics import median
from urllib.parse import urlparse
import gzip
import json
import math
import subprocess

import numpy as np
from scipy.optimize import linear_sum_assignment


PUBLIC = 'https://www.openhumans.org/api/public/datatype/{}/datafiles/'
PROJECT = 'https://www.openhumans.org/api/public/project/31/'
BRANDS = {'Dexcom': ('dexcom',), 'Libre': ('libre', 'abbott'), 'Medtronic': ('medtronic', 'enlite', 'guardian')}
HARDWARE = {'transmitterid', 'sensorserial', 'sensorid', 'transmitterserial', 'serialnumber',
            'sensorserialnumber', 'transmitterserialnumber', 'sensorsn', 'transmittersn'}


def fetch(url):
    if urlparse(url).hostname != 'www.openhumans.org':
        raise ValueError('Expected an Open Humans public API or public-download URL.')
    result = subprocess.run(['curl', '-fLsS', '--retry', '2', '--max-time', '45', url], capture_output=True)
    if result.returncode:
        raise RuntimeError('Public download failed, curl exit ' + str(result.returncode))
    return result.stdout


def catalog(type_id):
    result = []
    url = PUBLIC.format(type_id)
    while url:
        listing = json.loads(fetch(url))
        result.extend(listing['results'])
        url = listing['next']
    if len(result) != listing['count'] or len({r['id'] for r in result}) != len(result):
        raise ValueError('Public-file index changed during pagination.')
    return result


def timestamp(value):
    if not isinstance(value, (float, int)) or not math.isfinite(value):
        return None
    if 946684800 <= value < 2208988800:
        value *= 1000
    if 946684800000 <= value < 2208988800000:
        return int(value)
    return None


def census():
    generic, specific = catalog(2), catalog(22)
    entries = [r for r in generic if r['source_project'] == PROJECT and
               r['metadata'].get('description', '').startswith('Nightscout entries data')]
    people = defaultdict(lambda: defaultdict(dict))
    eligible_people, all_people, checksums = set(), set(), []
    counts = Counter()
    for archive in entries:
        person = json.dumps(archive['user'], sort_keys=True)
        all_people.add(person)
        encoded = fetch(archive['download_url'])
        checksums.append(sha256(encoded).hexdigest())
        payload = gzip.decompress(encoded)
        try:
            rows = json.loads(payload)
        except json.JSONDecodeError:
            rows = [json.loads(line) for line in payload.splitlines() if line.strip()]
        if isinstance(rows, dict):
            rows = rows.get('entries', rows.get('data'))
        if not isinstance(rows, list):
            raise ValueError('Unknown public entries format.')
        hardware_seen = False
        for r in rows:
            t, g = timestamp(r.get('date')), r.get('sgv')
            if t is None or r.get('type', 'sgv') != 'sgv' or not isinstance(g, (int, float)) or not math.isfinite(g):
                continue
            eligible_people.add(person)
            counts['numeric_timestamped_sgv_rows_including_repeated_exports'] += 1
            hardware_seen |= any(k.lower().replace('_', '') in HARDWARE and bool(v) for k, v in r.items())
            label = str(r.get('device') or '').lower()
            brands = [brand for brand, aliases in BRANDS.items() if any(alias in label for alias in aliases)]
            if len(brands) != 1 or r.get('isValid') in (False, 'false', 'False'):
                continue
            units = str(r.get('units') or '').lower().replace(' ', '')
            if units not in ('', 'mg/dl', 'mgdl') or not float(g).is_integer():
                continue
            if 20 <= g <= 600:
                by_time = people[person][brands[0]]
                # Most timestamps have one distinct value. A set only materializes on conflict.
                g = int(g)
                old = by_time.get(t)
                if old is None:
                    by_time[t] = g
                elif isinstance(old, set):
                    old.add(g)
                elif old != g:
                    by_time[t] = {old, g}
        counts['archives_with_any_candidate_sensor_or_transmitter_identifier'] += int(hardware_seen)
    meta = {'generic_public_cgm_files': len(generic), 'libre_specific_public_files': len(specific),
            'generic_files_from_nightscout_project_31': sum(r['source_project'] == PROJECT for r in generic),
            'glucose_entry_archives': len(entries), 'donors_with_entry_archives': len(all_people),
            'donors_with_numeric_timestamped_sgv': len(eligible_people), **counts,
            'sha256_of_sorted_archive_sha256s_joined_by_newlines':
                sha256(('\n'.join(sorted(checksums)) + '\n').encode()).hexdigest()}
    return meta, people


def clean(raw, lower, upper):
    result, conflicts = {}, 0
    for t, v in raw.items():
        values = {g for g in v if lower <= g <= upper} if isinstance(v, set) else ({v} if lower <= v <= upper else set())
        if len(values) == 1:
            result[t] = next(iter(values))
        elif len(values) > 1:
            conflicts += 1
    return result, conflicts


def edges_within(x, y, tolerance):
    right = sorted(y)
    edges = []
    for t in sorted(x):
        start, end = bisect_left(right, t - tolerance), bisect_right(right, t + tolerance)
        edges.extend((t, u) for u in right[start:end])
    return edges


def nearest_assignment(edges):
    # A chronological matching is uniquely a chain of edges strictly increasing in both times.
    # Store its score, count of equally optimal chains and one deterministic representative.
    scores, counts, paths = [], [], []
    for i, (t, u) in enumerate(edges):
        eligible = [j for j, (a, b) in enumerate(edges[:i]) if a < t and b < u]
        previous = max((scores[j] for j in eligible), default=(0, 0))
        tied = [j for j in eligible if scores[j] == previous]
        scores.append((previous[0] + 1, previous[1] - abs(t - u)))
        counts.append(sum(counts[j] for j in tied) if tied else 1)
        prefix = min((paths[j] for j in tied), default=())
        paths.append(prefix + (i,))
    if not scores:
        return (), 1
    target = max(scores)
    winners = [j for j in range(len(scores)) if scores[j] == target]
    chosen = min(paths[j] for j in winners)
    return tuple(edges[i] for i in chosen), sum(counts[j] for j in winners)


def verify_time_objective(edges, selected, tolerance):
    if not edges:
        assert not selected
        return
    xs = {t: i for i, t in enumerate(sorted({e[0] for e in edges}))}
    ys = {u: i for i, u in enumerate(sorted({e[1] for e in edges}))}
    penalty = (len(xs) + len(ys) + 1) * (tolerance + 1)
    costs = np.full((len(xs), len(ys) + len(xs)), penalty, dtype=np.int64)
    costs[:, :len(ys)] = 3 * penalty
    for t, u in edges:
        costs[xs[t], ys[u]] = abs(t - u)
    rows, cols = linear_sum_assignment(costs)
    real = [int(costs[i, j]) for i, j in zip(rows, cols) if j < len(ys)]
    assert len(real) == len(selected) and sum(real) == sum(abs(t - u) for t, u in selected)


def glucose_cost(pairs):
    left = [g for g, _ in pairs]
    right = [g for _, g in pairs]
    aligned = sum(abs(g - h) for g, h in pairs)
    best = sum(abs(g - h) for g, h in zip(sorted(left), sorted(right)))
    counts = Counter(left)
    counts.subtract(right)
    balance = integral = 0
    for value in range(min(left + right), max(left + right)):
        balance += counts[value]
        integral += abs(balance)
    assert integral == best <= aligned
    return aligned, best


def summarize(x, y, seconds):
    tol = seconds * 1000
    edges = edges_within(x, y, tol)
    selected, optima = nearest_assignment(edges)
    verify_time_objective(edges, selected, tol)
    data = {'pairs': len(selected), 'number_of_optimal_chronological_matchings': optima}
    if not selected:
        return data
    pairs = [(x[t], y[u]) for t, u in selected]
    aligned, best = glucose_cost(pairs)
    midpoint2 = [t + u for t, u in selected]
    gaps2 = [b - a for a, b in zip(midpoint2, midpoint2[1:])]
    blocks = [[]]
    for i, pair in enumerate(pairs):
        if i and gaps2[i-1] > 2 * 15 * 60_000:
            blocks.append([])
        blocks[-1].append(pair)
    best_by_block = sum(glucose_cost(block)[1] for block in blocks)
    lag = [abs(t - u) for t, u in selected]
    data.update(sum_absolute_glucose_differences=aligned, minimum_sum_after_reassignment=best,
                mean_chronological_mg_dl=str(Fraction(aligned, len(pairs))),
                mean_reassigned_mg_dl=str(Fraction(best, len(pairs))),
                retained_fraction=str(Fraction(best, aligned)) if aligned else None,
                mean_signed_first_minus_second=str(Fraction(sum(g-h for g, h in pairs), len(pairs))),
                exact_value_agreements=sum(g == h for g, h in pairs),
                median_clock_difference_seconds=median(lag)/1000,
                maximum_clock_difference_seconds=max(lag)/1000,
                first_to_last_midpoint_minutes=(midpoint2[-1]-midpoint2[0])/120000,
                longest_midpoint_gap_minutes=max(gaps2, default=0)/120000,
                paired_counts_per_contiguous_block=list(map(len, blocks)),
                minimum_sum_reassigning_within_blocks=best_by_block)
    leave_out = []
    if len(pairs) > 1:
        for i in range(len(pairs)):
            observed, reassigned = glucose_cost(pairs[:i] + pairs[i+1:])
            if observed:
                leave_out.append(Fraction(reassigned, observed))
    data['leave_one_pair_out_fraction_range'] = [str(min(leave_out)), str(max(leave_out))] if leave_out else []
    return data


def audit():
    metadata, people = census()
    cases = []
    for labels in people.values():
        for a, b in combinations(sorted(labels), 2):
            case = {'manufacturer_strings': [a, b]}
            for lo, hi in ((40, 400), (20, 600)):
                x, cx = clean(labels[a], lo, hi)
                y, cy = clean(labels[b], lo, hi)
                cutoffs = (0, 60, 120, 150, 300, 900) if lo == 40 else (120,)
                case[f'range_{lo}_{hi}'] = {
                    'distinct_eligible_timestamps': [len(x), len(y)],
                    'discarded_conflicting_timestamps': [cx, cy],
                    'common_utc_days': len({t//86400000 for t in x} & {u//86400000 for u in y}),
                    'by_maximum_clock_difference_seconds': {str(d): summarize(x, y, d) for d in cutoffs}}
            cases.append(case)
    return {'public_file_census': metadata, 'same_person_distinct_manufacturer_cases': cases}


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O so the validation checks execute.')
    print(json.dumps(audit(), indent=2, sort_keys=True))
