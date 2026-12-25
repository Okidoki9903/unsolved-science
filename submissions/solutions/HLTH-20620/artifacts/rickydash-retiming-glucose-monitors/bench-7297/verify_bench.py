"""Independent replay from the publisher ZIP using rational data and assignment solvers."""

import argparse
from collections import defaultdict
from fractions import Fraction as Q
import hashlib
from io import BytesIO
from itertools import combinations, product
import json
from pathlib import Path
from urllib.request import urlopen
from zipfile import ZipFile

import numpy as np
import pandas as pd
from scipy.optimize import linear_sum_assignment


def inputs(path, checksum):
    if path:
        data = path.read_bytes()
    else:
        with urlopen('https://www.mdpi.com/1424-8220/26/22/7297/s1', timeout=40) as response:
            data = response.read()
    assert hashlib.sha256(data).hexdigest() == checksum
    with ZipFile(BytesIO(data)) as outer:
        inner_bytes = outer.read('Sensors_Supplementary_File_S1.zip')
    with ZipFile(BytesIO(inner_bytes)) as z:
        def read(name):
            return pd.read_csv(BytesIO(z.read('data/' + name + '.csv')), dtype=str, keep_default_na=False)

        for run in range(5):
            if run:
                frame = read(f'stage2_run_{run}')
                start = pd.Timestamp(frame['datetime'].iloc[0])
                series = [(frame, f'sensor_{i}', f'S{i + (4 if run > 2 else 0)}', 18)
                          for i in range(1, 5)]
            else:
                start = min(pd.Timestamp(t) for t in read('stage1_reference')['datetime'])
                series = [(read(f'stage1_cgm_S{i}'), 'glucose_mg_dL', f'S{i}', 1) for i in range(1, 5)]
            streams, audit = {}, {}
            for frame, column, sensor, factor in series:
                values = defaultdict(list)
                outside = blank = ineligible = 0
                for ts, v in zip(frame['datetime'], frame[column]):
                    seconds = int((pd.Timestamp(ts) - start).total_seconds())
                    if seconds < 0 or seconds > 22800:
                        outside += 1
                    elif not v.strip():
                        blank += 1
                    else:
                        g = Q(v.strip().replace(',', '.')) * factor
                        if 40 <= g <= 400:
                            values[seconds].append(g)
                        else:
                            ineligible += 1
                streams[sensor] = {t: vs[0] for t, vs in values.items() if min(vs) == max(vs)}
                audit[sensor] = {
                    'rows': len(frame), 'retained': len(streams[sensor]), 'outside_window': outside,
                    'blank': blank, 'invalid_or_out_of_range': ineligible,
                    'duplicate_records': sum(len(v)-1 for v in values.values() if min(v) == max(v)),
                    'conflicting_timestamps': sum(min(v) != max(v) for v in values.values()),
                    'conflicting_records': sum(len(v) for v in values.values() if min(v) != max(v))}
            yield ('stage2_run_' + str(run) if run else 'stage1_supporting'), streams, audit, start.isoformat()


def match_times(x, y, tolerance):
    # Suffix dynamic program. Inclusion-exclusion removes duplicate assignments
    # counted by both skip operations. Matching both heads is disjoint from them.
    a, b = sorted(x), sorted(y)
    m, n = len(a), len(b)
    score = [[(0, 0) for _ in range(n + 1)] for _ in range(m + 1)]
    ways = [[1] * (n + 1) for _ in range(m + 1)]
    for i in range(m - 1, -1, -1):
        for j in range(n - 1, -1, -1):
            skip_a, skip_b = score[i+1][j], score[i][j+1]
            diagonal = score[i+1][j+1]
            lag = abs(a[i] - b[j])
            use = (diagonal[0] + 1, diagonal[1] - lag) if lag <= tolerance else (-1, 0)
            best = score[i][j] = max(skip_a, skip_b, use)
            ways[i][j] = ((skip_a == best)*ways[i+1][j] + (skip_b == best)*ways[i][j+1]
                          + (use == best)*ways[i+1][j+1] - (diagonal == best)*ways[i+1][j+1])
    selected = []
    i = j = 0
    while score[i][j][0]:
        goal = score[i][j]
        # The first feasible optimal edge in lexicographic order matches the protocol tie-break.
        for k, l in product(range(i, m), range(j, n)):
            lag = abs(a[k] - b[l])
            suffix = score[k+1][l+1]
            if lag <= tolerance and (suffix[0] + 1, suffix[1] - lag) == goal:
                selected.append((a[k], b[l]))
                i, j = k + 1, l + 1
                break
        else:
            raise AssertionError('Could not reconstruct the optimal time matching')
    return selected, ways[0][0]


def assign(a, b):
    if not a:
        return Q(0), Q(0)
    # Positive lengths of consecutive gaps can vary without changing which
    # assignments attain every cut's lower bound. Ranks give an integer cost
    # matrix even for source decimals that differ below double precision.
    rank = {v: i for i, v in enumerate(sorted(set(a) | set(b)))}
    costs = np.abs(np.array([rank[v] for v in a])[:, None] - np.array([rank[v] for v in b]))
    rr, cc = linear_sum_assignment(costs)
    return sum(abs(x-y) for x, y in zip(a, b)), sum(abs(a[i]-b[j]) for i, j in zip(rr, cc))


def verify_quartets(streams, tolerance):
    times = [sorted(s) for s in streams]
    cand = []
    for t in times[0]:
        options = [[v for v in other if abs(v-t) <= tolerance] for other in times[1:]]
        for rest in product(*options):
            q = (t, *rest)
            if max(q) - min(q) <= tolerance:
                cand.append(q)
    if not cand:
        return []
    selected = []
    for q in cand:
        if not selected or all(v > w for v, w in zip(q, selected[-1])):
            selected.append(q)
    # Every chronological sequence is a chain of candidates in four coordinates.
    # Longest-chain DP establishes global maximum cardinality independently.
    coords = np.array(cand, dtype=np.int32)
    lengths = np.zeros(len(cand), dtype=np.int32)
    for k, q in enumerate(coords):
        eligible = np.all(coords[:k] < q, axis=1)
        lengths[k] = 1 + lengths[:k][eligible].max(initial=0)
    assert len(selected) == int(lengths.max())
    return [tuple(s[t] for s, t in zip(streams, q)) + (sum(q),) for q in selected]


def joint(rows):
    observed = minimum = Q(0)
    for i, j in combinations(range(4), 2):
        a, b = assign([v[i] for v in rows], [v[j] for v in rows])
        observed += a
        minimum += b
    return observed, minimum


def verify(result_path, archive):
    result = json.loads(result_path.read_text())
    pair_checks = quartet_checks = 0
    for name, streams, counts, origin in inputs(archive, result['archive_sha256']):
        run = result['runs'][name]
        assert run['time_origin'] == origin and counts == run['sensor_counts']
        for seconds in (0, 120, 300):
            section = run['tolerance_seconds'][str(seconds)]
            total_n = total_observed = total_floor = 0
            for a, b in combinations(streams, 2):
                published = section['pairwise'][a + '-' + b]
                matched, optima = match_times(streams[a], streams[b], seconds)
                lags = [abs(s - t) for s, t in matched]
                observed, minimum = assign([streams[a][s] for s, _ in matched],
                                           [streams[b][t] for _, t in matched])
                assert len(matched) == published['paired_comparisons']
                assert optima == published['optimal_time_matchings']
                assert sum(lags) == published['total_clock_separation_seconds']
                assert max(lags, default=None) == published['max_clock_separation_seconds']
                assert (observed, minimum) == tuple(Q(published[k]) for k in
                    ('observed_sum_mg_dl', 'minimum_sum_mg_dl'))
                total_n += len(matched)
                total_observed += observed
                total_floor += minimum
                pair_checks += 1
            pooled = section['sum_across_pairs']
            assert (total_n, total_observed, total_floor) == (
                pooled['paired_comparisons'], Q(pooled['observed_sum_mg_dl']), Q(pooled['minimum_sum_mg_dl']))
            published = section['four_sensors']
            rows = verify_quartets(list(streams.values()), seconds)
            assert len(rows) == published['quartets'] and 6 * len(rows) == published['paired_comparisons']
            assert joint(rows) == (Q(published['observed_sum_mg_dl']), Q(published['minimum_sum_mg_dl']))
            phases = [[] for _ in range(5)]
            for row in rows:
                phase = sum(row[-1] >= 4*t for t in (3600, 9600, 13200, 19200))
                phases[phase].append(row)
            assert [len(phase) for phase in phases] == published['phase_quartets']
            assert sum(joint(phase)[1] for phase in phases) == Q(published['phase_minimum_sum_mg_dl'])
            quartet_checks += 1
    print(f'{pair_checks} pairwise and {quartet_checks} four-sensor checks passed, including all phase costs.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', type=Path)
    parser.add_argument('--results', type=Path, default=Path(__file__).with_name('results.json'))
    options = parser.parse_args()
    verify(options.results, options.archive)
