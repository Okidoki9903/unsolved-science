"""Between-sensor retiming on the pinned Sensors 26, 7297 bench recordings."""

import argparse
from bisect import bisect_right
from collections import Counter, defaultdict
import csv
from datetime import datetime
from decimal import Decimal, getcontext
import hashlib
from io import BytesIO, StringIO
from itertools import combinations
import json
from pathlib import Path
import subprocess
import sys
from zipfile import ZipFile

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'openhumans'))
from audit import edges_within, nearest_assignment, verify_time_objective


SOURCE = 'https://www.mdpi.com/article/10.3390/s26227297/s1'
SHA256 = '0d819f0d57c67381803a3f8237f74b1a082d7c43803d2f9ce562cc2b907cdac4'
UNIT = 10**15  # Smallest decimal place in the released glucose strings.
getcontext().prec = 65


def open_source(path):
    if path is None:
        bundle = subprocess.check_output(['curl', '-fsSL', '--max-time', '45', SOURCE])
    else:
        bundle = path.read_bytes()
    if hashlib.sha256(bundle).hexdigest() != SHA256:
        raise ValueError('Supplementary bundle SHA-256 differs from the pinned release')
    with ZipFile(BytesIO(bundle)) as outer:
        return ZipFile(BytesIO(outer.read('Sensors_Supplementary_File_S1.zip')))


def csv_rows(source, name, expected_hash=None):
    data = source.read('data/' + name)
    if expected_hash and hashlib.sha256(data).hexdigest() != expected_hash:
        raise ValueError('The source manifest checksum differs for ' + name)
    return list(csv.DictReader(StringIO(data.decode('utf-8-sig'))))


def clock(raw):
    return datetime.strptime(raw, '%Y-%m-%d %H:%M:%S')


def clean(rows, column, origin, factor):
    observed = defaultdict(set)
    stats = dict(rows=len(rows), outside_window=0, blank=0, invalid_or_out_of_range=0,
                 duplicate_records=0, conflicting_timestamps=0, conflicting_records=0)
    counts = Counter()
    for row in rows:
        t = int((clock(row['datetime']) - origin).total_seconds())
        if not 0 <= t <= 380 * 60:
            stats['outside_window'] += 1
            continue
        raw = row[column].strip()
        if not raw:
            stats['blank'] += 1
            continue
        value = Decimal(raw.replace(',', '.')) * factor
        if not value.is_finite() or not 40 <= value <= 400:
            stats['invalid_or_out_of_range'] += 1
            continue
        scaled = value * UNIT
        if scaled != scaled.to_integral_value():
            raise ValueError('Released glucose precision exceeds the integer scale')
        observed[t].add(int(scaled))
        counts[t] += 1
    readings = {}
    for t, values in observed.items():
        if len(values) == 1:
            readings[t] = next(iter(values))
            stats['duplicate_records'] += counts[t] - 1
        else:
            stats['conflicting_timestamps'] += 1
            stats['conflicting_records'] += counts[t]
    stats['retained'] = len(readings)
    assert len(rows) == sum(stats[key] for key in (
        'outside_window', 'blank', 'invalid_or_out_of_range', 'duplicate_records',
        'conflicting_records', 'retained'))
    return readings, stats


def runs(source):
    provenance = json.loads(source.read('data/STAGE1_PROVENANCE.json'))
    ref = csv_rows(source, 'stage1_reference.csv')
    origin = clock(ref[0]['datetime'])
    assert origin == min(clock(r['datetime']) for r in ref)
    streams, qc = {}, {}
    for sensor in ('S1', 'S2', 'S3', 'S4'):
        record, = [p for p in provenance if p.get('sensor') == sensor]
        rows = csv_rows(source, f'stage1_cgm_{sensor}.csv', record['normalized_csv_sha256'])
        assert len(rows) == record['rows']
        streams[sensor], qc[sensor] = clean(rows, 'glucose_mg_dL', origin, 1)
    yield 'stage1_supporting', origin, streams, qc

    for record in sorted(json.loads(source.read('data/PROVENANCE.json')), key=lambda p: p['run']):
        run = record['run']
        rows = csv_rows(source, f'stage2_run_{run}.csv', record['anonymized_sha256'])
        origin = clock(rows[0]['datetime'])
        assert origin == min(clock(r['datetime']) for r in rows)
        offset = 0 if run <= 2 else 4
        streams, qc = {}, {}
        for i in range(1, 5):
            name = f'S{i + offset}'
            streams[name], qc[name] = clean(rows, f'sensor_{i}', origin, 18)
        yield f'stage2_run_{run}', origin, streams, qc


def costs(pairs):
    if not pairs:
        return 0, 0
    a, b = zip(*pairs)
    observed = sum(abs(x - y) for x, y in pairs)
    minimum = sum(abs(x - y) for x, y in zip(sorted(a), sorted(b)))
    counts = Counter(a)
    counts.subtract(b)
    grid = sorted(counts)
    balance = integral = 0
    for lo, hi in zip(grid, grid[1:]):
        balance += counts[lo]
        integral += abs(balance) * (hi - lo)
    assert integral == minimum <= observed
    return observed, minimum


def amount(value):
    return format(Decimal(value).scaleb(-15).normalize(), 'f')


def six(numerator, denominator):
    if denominator == 0:
        return None
    return format(Decimal(numerator) / Decimal(denominator), '.6f')


def metrics(n, observed, minimum):
    return {'paired_comparisons': n, 'observed_sum_mg_dl': amount(observed),
            'minimum_sum_mg_dl': amount(minimum), 'observed_mae_mg_dl': six(observed, n*UNIT),
            'minimum_mae_mg_dl': six(minimum, n*UNIT), 'fraction_remaining': six(minimum, observed)}


def quartets(streams, tolerance):
    times = [sorted(s) for s in streams]
    indices = [0] * len(times)
    selected = []
    while all(i < len(t) for i, t in zip(indices, times)):
        heads = tuple(t[i] for t, i in zip(times, indices))
        cutoff = max(heads) - tolerance
        if min(heads) >= cutoff:
            selected.append(heads)
            indices = [i + 1 for i in indices]
        else:
            indices = [i + (t < cutoff) for i, t in zip(indices, heads)]
    return selected


def joint_costs(rows):
    observed = minimum = 0
    for i, j in combinations(range(4), 2):
        a, b = costs([(row[i], row[j]) for row in rows])
        observed += a
        minimum += b
    return observed, minimum


def summarize(streams, tolerance):
    pairs = {}
    all_n = all_observed = all_minimum = 0
    remaining = []
    for a, b in combinations(streams, 2):
        edges = edges_within(streams[a], streams[b], tolerance)
        selected, optima = nearest_assignment(edges)
        verify_time_objective(edges, selected, tolerance)
        observed, minimum = costs([(streams[a][s], streams[b][t]) for s, t in selected])
        result = metrics(len(selected), observed, minimum)
        result.update(optimal_time_matchings=optima,
                      max_clock_separation_seconds=max((abs(s-t) for s, t in selected), default=None),
                      total_clock_separation_seconds=sum(abs(s-t) for s, t in selected))
        pairs[f'{a}-{b}'] = result
        all_n += len(selected)
        all_observed += observed
        all_minimum += minimum
        if observed:
            remaining.append(Decimal(minimum) / observed)
    summary = metrics(all_n, all_observed, all_minimum)
    summary['pair_fraction_range'] = [format(f(remaining), '.6f') for f in (min, max)] if remaining else []

    sensors = list(streams.values())
    selected = quartets(sensors, tolerance)
    rows = [tuple(s[t] for s, t in zip(sensors, times)) for times in selected]
    observed, minimum = joint_costs(rows)
    phase_rows = [[] for _ in range(5)]
    cuts = [4 * 60 * m for m in (60, 160, 220, 320)]
    for row, times in zip(rows, selected):
        phase_rows[bisect_right(cuts, sum(times))].append(row)
    phase_minimum = sum(joint_costs(p)[1] for p in phase_rows)
    assert minimum <= phase_minimum <= observed
    joint = metrics(6 * len(rows), observed, minimum)
    joint.update(quartets=len(rows), phase_quartets=[len(p) for p in phase_rows],
                 phase_minimum_sum_mg_dl=amount(phase_minimum),
                 phase_fraction_remaining=six(phase_minimum, observed))
    return {'pairwise': pairs, 'sum_across_pairs': summary, 'four_sensors': joint}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', type=Path, help='read the pinned publisher ZIP locally')
    args = parser.parse_args()
    output = {'doi': '10.3390/s26227297', 'archive_sha256': SHA256, 'primary_seconds': 120, 'runs': {}}
    with open_source(args.archive) as source:
        for name, origin, streams, qc in runs(source):
            output['runs'][name] = {'time_origin': origin.isoformat(), 'sensor_counts': qc,
                                    'tolerance_seconds': {str(s): summarize(streams, s) for s in (0, 120, 300)}}
    print(json.dumps(output, indent=2, sort_keys=True))
