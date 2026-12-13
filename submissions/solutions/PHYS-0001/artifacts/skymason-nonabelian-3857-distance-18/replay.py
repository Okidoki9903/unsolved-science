"""Generate the explicit regular cover, check its ranks, and replay its distance proof.

Run `python3 replay.py --help`. Only the Python standard library is required
for matrix and witness checks. The lower-bound searches also need C++20.
"""
import argparse
from collections import Counter
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent


def matrices(model):
    q, m, multiplier = (model[key] for key in ('q', 'm', 'multiplier'))
    assert pow(multiplier, m, q) == 1
    assert all(pow(multiplier, i, q) != 1 for i in range(1, m))
    fiber = m * q
    n = model['qubit_blocks'] * fiber
    # A right-labelled X and Z row meet in a block precisely when their
    # labels have the prescribed relative group element x*z^(-1).
    for xbase in model['checks']['X']:
        xlabels = {u: (a, b) for u, a, b in xbase}
        for zbase in model['checks']['Z']:
            relative = Counter()
            for u, az, bz in zbase:
                if u in xlabels:
                    ax, bx = xlabels[u]
                    b = (bx - bz) % m
                    relative[(ax - pow(multiplier, b, q) * az) % q, b] += 1
            if any(count % 2 for count in relative.values()):
                raise ValueError('odd relative-label multiplicity')
    checks = {}
    for family, base_rows in model['checks'].items():
        lifted = []
        for base in base_rows:
            assert len(base) == len({u for u, a, b in base}) == 6
            assert all(0 <= u < model['qubit_blocks'] and 0 <= a < q and 0 <= b < m
                       for u, a, b in base)
            for j in range(m):
                scale = pow(multiplier, j, q)
                for i in range(q):
                    lifted.append([u * fiber + ((j + b) % m) * q + (i + scale * a) % q
                                   for u, a, b in base])
        checks[family] = lifted
    return n, fiber, checks


def integer_word(row):
    return sum(1 << q for q in row)


def reduce(word, pivots):
    while word:
        pivot = pivots.get(word.bit_length())
        if pivot is None:
            break
        word ^= pivot
    return word


def echelon(rows):
    pivots = {}
    for row in rows:
        remainder = reduce(row, pivots)
        if remainder:
            pivots[remainder.bit_length()] = remainder
    return pivots


def connected_components(n, checks):
    parent = list(range(n))

    def find(u):
        while u != parent[u]:
            parent[u] = parent[parent[u]]
            u = parent[u]
        return u

    for rows in checks.values():
        for row in rows:
            root = find(row[0])
            for u in row[1:]:
                parent[find(u)] = root
    return len({find(u) for u in range(n)})


def check_witness(support, opposite_checks, stabilizers, n):
    if not support or len(set(support)) != len(support) or min(support) < 0 or max(support) >= n:
        raise ValueError('invalid witness coordinates')
    word = integer_word(support)
    if any((word & h).bit_count() % 2 for h in opposite_checks):
        raise ValueError('nonzero logical syndrome')
    if not reduce(word, stabilizers):
        raise ValueError('witness belongs to the stabilizer row space')


def write_payload(path, n, checks, distance):
    header = {'name': 'Regular C29 semidirect C7 pair-partition CSS cover',
              'claimed_distance': distance, 'max_weight_limit': 6}
    with open(path, 'w') as out:
        out.write(json.dumps(header)[:-1])
        for key in ('X', 'Z'):
            out.write(',"H_' + key + '":[')
            for j, support in enumerate(checks[key]):
                if j:
                    out.write(',')
                row = bytearray(b'0,' * n)
                for u in support:
                    row[2 * u] = ord('1')
                out.write('[' + row[:-1].decode() + ']')
            out.write(']')
        out.write('}\n')


def search(executable, n, orbit, checks, stabilizers, cap):
    header = f'{n} {len(checks)} {len(stabilizers)} {cap}'
    rows = [' '.join(map(str, (len(row), *row))) for family in (checks, stabilizers) for row in family]
    result = subprocess.run([str(executable), str(orbit)], text=True, check=True,
                            input='\n'.join([header, *rows]) + '\n', capture_output=True)
    nodes, *witness = map(int, result.stdout.split())
    return {'nodes': nodes, 'witness': witness}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--payload', type=Path, help='write dense JSON for the registered verifier')
    parser.add_argument('--search', choices=['both', 'logical', 'parity', 'none'], default='both',
                        help='select complete lower-bound searches (default: both)')
    parser.add_argument('--report', type=Path, help='also save this replay as JSON')
    parser.add_argument('--sector-distance', action='store_true',
                        help='also exhaust the X sector through weight 19 using the single-site search')
    args = parser.parse_args()
    if args.sector_distance and args.search not in ('logical', 'both'):
        parser.error('--sector-distance needs --search logical or --search both')
    model = json.loads((HERE / 'construction.json').read_text())
    evidence = json.loads((HERE / 'evidence.json').read_text())
    n, orbit, checks = matrices(model)
    bits = {k: list(map(integer_word, v)) for k, v in checks.items()}
    pivots = {k: echelon(v) for k, v in bits.items()}
    ranks = {k: len(v) for k, v in pivots.items()}
    degrees = {k: Counter(q for row in v for q in row) for k, v in checks.items()}
    dimensions = dict(n=n, k=n-sum(ranks.values()), ranks=ranks,
                      max_weight=max(len(row) for hs in checks.values() for row in hs),
                      max_qubit_degrees={k:max(d.values()) for k,d in degrees.items()},
                      connected_components=connected_components(n, checks),
                      commutation_violations=sum((x & z).bit_count() % 2 for x in bits['X'] for z in bits['Z']))
    if dimensions != evidence['matrix']:
        raise ValueError(f'matrix differs from recorded dimensions: {dimensions}')
    for side, support in evidence['witnesses'].items():
        opposite = 'X' if side == 'Z' else 'Z'
        check_witness(support, bits[opposite], pivots[side], n)
    overlap = set(evidence['witnesses']['X']) & set(evidence['witnesses']['Z'])
    if len(overlap) % 2 != 1:
        raise ValueError('provided logicals must anticommute')
    distance = evidence['distance']
    if min(map(len, evidence['witnesses'].values())) != distance:
        raise ValueError('missing upper bound witness')
    if args.payload:
        write_payload(args.payload, n, checks, distance)
    report = {'matrix': dimensions, 'verified_witness_weights':
              {k: len(v) for k, v in evidence['witnesses'].items()}, 'searches': {}}
    if args.search != 'none':
        names = ('logical', 'parity') if args.search == 'both' else (args.search,)
        with TemporaryDirectory() as tmp:
            for name in names:
                binary = Path(tmp) / name
                subprocess.run([os.environ.get('CXX', 'c++'), '-std=c++20', '-O3',
                                str(HERE / f'{name}_search.cpp'), '-o', str(binary)], check=True)
                report['searches'][name] = {}
                for side, opposite in (('Z', 'X'), ('X', 'Z')):
                    outcome = search(binary, n, orbit, checks[opposite], checks[side], distance - 1)
                    if outcome['witness']:
                        raise ValueError(f'lower-bound failure: {side} {outcome}')
                    if outcome['nodes'] != evidence['exclusion_nodes'][name][side]:
                        raise ValueError(f'unexpected search size: {name} {side} {outcome}')
                    report['searches'][name][side] = outcome
                    print(f'{name}, {side}: exhausted {outcome["nodes"]} nodes through weight {distance - 1}',flush=True)
                if args.sector_distance and name == 'logical':
                    cap = evidence['sector_distances']['X'] - 1
                    outcome = search(binary, n, orbit, checks['Z'], checks['X'], cap)
                    if outcome['witness'] or outcome['nodes'] != evidence['X_exclusion_through_19_nodes']:
                        raise ValueError(f'X sector certification failure: {outcome}')
                    report['exact_X_distance'] = cap + 1
                    report['X_exclusion_through_19'] = outcome
        report['exact_distance'] = distance
    print(json.dumps(report, indent=2))
    if args.report:
        args.report.write_text(json.dumps(report, indent=2) + '\n')

if __name__ == '__main__':
    main()
