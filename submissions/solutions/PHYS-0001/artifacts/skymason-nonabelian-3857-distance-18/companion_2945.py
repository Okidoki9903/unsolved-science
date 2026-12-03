"""Check the exact [[2945,465,17]] code and classify its marked affine covers.

Place this file beside evidence_2945.json, solution_2945.json.gz and the
replay.py, logical_search.cpp and parity_search.cpp files from the parent
construction. A different location for those three files can be supplied
with --certifier-dir.
"""
import argparse
from collections import Counter
import gzip
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


HERE = Path(__file__).resolve().parent
Q, M, ACTION = 31, 5, 2


def modular_kernel(equations, prime):
    """Return the RREF free indices and the corresponding kernel basis."""
    rows = [[v % prime for v in row] for row in equations]
    width = len(rows[0])
    pivots = []
    for col in range(width):
        r = len(pivots)
        target = next((j for j in range(r, len(rows)) if rows[j][col]), None)
        if target is None:
            continue
        rows[r], rows[target] = rows[target], rows[r]
        inv = pow(rows[r][col], -1, prime)
        rows[r] = [inv * v % prime for v in rows[r]]
        for j, row in enumerate(rows):
            coefficient = row[col]
            if j != r and coefficient:
                rows[j] = [(v - coefficient * w) % prime for v, w in zip(row, rows[r])]
        pivots.append(col)

    free = [j for j in range(width) if j not in pivots]
    basis = []
    for j in free:
        vector = [0] * width
        vector[j] = 1
        for index, row in zip(pivots, rows):
            vector[index] = -row[j] % prime
        basis.append(vector)
    return free, basis


def mark_template(template):
    edges = [(side, j, u) for side in 'XZ'
             for j, row in enumerate(template[side]) for u in row]
    edge_number = {edge: i for i, edge in enumerate(edges)}
    components = {}

    def representative(vertex):
        components.setdefault(vertex, vertex)
        while components[vertex] != vertex:
            vertex = components[vertex]
        return vertex

    tree_indices = []
    for i, (side, j, u) in enumerate(edges):
        check = representative((side, j))
        data = representative(('data', u))
        if check != data:
            tree_indices.append(i)
            components[check] = data
    if len(tree_indices) != 34 or len(edges) != 96:
        raise ValueError('unexpected marked template size or tree')
    tree = [[int(i == j) for i in range(len(edges))] for j in tree_indices]
    squares = [(edge_number['X', x, u], edge_number['Z', z, u],
                edge_number['X', x, v], edge_number['Z', z, v])
               for x, z, u, v in template['pairing']]
    return edges, tree, squares


def square_rows(size, squares, rotations=None):
    equations = []
    for a, b, c, d in squares:
        factor = 1
        if rotations is not None:
            if (rotations[a] - rotations[b] - rotations[c] + rotations[d]) % M:
                raise ValueError('square rotation mismatch')
            factor = pow(ACTION, (rotations[a] - rotations[b]) % M, Q)
        row = [0] * size
        row[a] += 1
        row[b] -= factor
        row[c] -= 1
        row[d] += factor
        equations.append(row)
    return equations


def row_data(replay, model):
    n, orbit, checks = replay.matrices(model)
    words = {side: list(map(replay.integer_word, sector)) for side, sector in checks.items()}
    pivots = {side: replay.echelon(rows) for side, rows in words.items()}
    return n, orbit, checks, words, pivots


def marked_representatives(template):
    edges, tree, squares = mark_template(template)
    free, rotation_basis = modular_kernel(tree + square_rows(len(edges), squares), M)
    if len(rotation_basis) != 2:
        raise ValueError('unexpected rotation dimension')

    for t in range(M):
        for u in range(M):
            if t == u == 0:
                continue
            b = [(t * x + u * y) % M for x, y in zip(*rotation_basis)]
            free_a, basis = modular_kernel(tree + square_rows(len(edges), squares, b), Q)
            if len(basis) != 2:
                raise ValueError('unexpected translation dimension')
            shift = [(1 - pow(ACTION, v, Q)) % Q for v in b]
            x, y = [shift[j] for j in free_a]
            if (x, y) == (0, 0):
                raise ValueError('missing common conjugation direction')
            if [(x * h + y * k) % Q for h, k in zip(*basis)] != shift:
                raise ValueError('conjugation vector is outside the translation plane')
            # Choose the first basis vector outside the line of common conjugations.
            a = basis[0] if y else basis[1]
            checks = {s: [[] for _ in template[s]] for s in 'XZ'}
            for (side, j, block), translation, rotation in zip(edges, a, b):
                checks[side][j].append([block, translation, rotation])
            yield f'{t}{u}', dict(q=Q, m=M, multiplier=ACTION, qubit_blocks=19, checks=checks)


def check_archived_matrix(replay, checks, expected_digest):
    with gzip.open(HERE / 'solution_2945.json.gz', 'rb') as reader:
        data = reader.read()
    if hashlib.sha256(data).hexdigest() != expected_digest:
        raise ValueError('matrix file digest mismatch')
    payload = json.loads(data)
    n = len(payload['H_X'][0])
    if n != 2945 or payload['claimed_distance'] != 17 or payload['max_weight_limit'] != 6:
        raise ValueError('native matrix payload metadata mismatch')
    for side, rows in checks.items():
        stored = payload['H_' + side]
        if len(stored) != len(rows):
            raise ValueError('native check count mismatch')
        for support, dense in zip(rows, stored):
            if (len(dense) != n or not all(a in (0, 1) for a in dense)
                    or set(support) != {j for j, a in enumerate(dense) if a}):
                raise ValueError('native matrix differs from the explicit lift')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--certifier-dir', type=Path, default=HERE)
    parser.add_argument('--quick', action='store_true', help='skip the two exhaustive lower-bound searches')
    args = parser.parse_args()
    spec = importlib.util.spec_from_file_location('parent_replay', args.certifier_dir / 'replay.py')
    replay = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(replay)
    evidence = json.loads((HERE / 'evidence_2945.json').read_text())

    matrix = None
    checked = set()
    for key, model in marked_representatives(evidence['template']):
        n, orbit, checks, words, pivots = row_data(replay, model)
        if replay.connected_components(n, checks) != 1:
            raise ValueError('disconnected representative ' + key)
        checked.add(key)
        if key != '11':
            witness = evidence['other_cover_witnesses'][key]
            side = witness['sector']
            if len(witness['support']) > 16:
                raise ValueError('invalid excluding weight in ' + key)
            replay.check_witness(witness['support'], words['Z' if side == 'X' else 'X'], pivots[side], n)
            continue
        if model != evidence['construction']:
            raise ValueError('canonical labels differ from the explicit winning construction')
        if n != 2945 or {side: len(p) for side, p in pivots.items()} != {'X': 1240, 'Z': 1240}:
            raise ValueError('unexpected code size or ranks')
        if any((x & z).bit_count() % 2 for x in words['X'] for z in words['Z']):
            raise ValueError('noncommuting physical parity checks')
        for side, rows in checks.items():
            degrees = Counter(q for row in rows for q in row)
            if {len(row) for row in rows} != {6} or len(degrees) != n or max(degrees.values()) != 3:
                raise ValueError('unexpected check or qubit degrees')
            opposite = 'Z' if side == 'X' else 'X'
            support = evidence['logical_witnesses'][side]
            if len(support) != 17:
                raise ValueError('unexpected logical weight')
            replay.check_witness(support, words[opposite], pivots[side], n)
        overlap = set(evidence['logical_witnesses']['X']) & set(evidence['logical_witnesses']['Z'])
        if overlap != {841}:
            raise ValueError('explicit pair must anticommute at qubit 841')
        check_archived_matrix(replay, checks, evidence['payload_sha256'])
        matrix = (n, orbit, checks)
    if matrix is None or checked != set(evidence['other_cover_witnesses']) | {'11'} or len(checked) != 24:
        raise ValueError('incomplete marked census')
    print('All 24 marked representatives checked. The 23 alternatives have a logical of weight at most 16.')
    print('n=2945, k=465, ranks=1240,1240, check weight=6, max sector degree=3, weight-17 X/Z witnesses.')
    if args.quick:
        return
    n, orbit, checks = matrix
    with TemporaryDirectory() as directory:
        for name in ('logical', 'parity'):
            exe = Path(directory) / name
            subprocess.run([os.environ.get('CXX', 'c++'), '-std=c++20', '-O3',
                            str(args.certifier_dir / f'{name}_search.cpp'), '-o', str(exe)], check=True)
            for side, opposite in (('Z', 'X'), ('X', 'Z')):
                result = replay.search(exe, n, orbit, checks[opposite], checks[side], 16)
                if result['witness'] or result['nodes'] != evidence['exclusion_nodes'][name][side]:
                    raise ValueError(f'unexpected branch result: {name}, {side}, {result}')
                print(f'{name} {side} excluded all weights through 16 in {result["nodes"]} nodes.')
    print('Exact CSS distances d_X=d_Z=d=17.')


if __name__ == '__main__':
    main()
