"""Confirm the deck symmetries and the logical witness orbits on the native matrices."""
import argparse
import gzip
import json
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
FIELD, HEIGHT, SCALE = 29, 7, 7
FIBER = FIELD * HEIGHT


def translate(site, offset, level):
    block, fiber = divmod(site, FIBER)
    j, i = divmod(fiber, FIELD)
    return block * FIBER + ((j + level) % HEIGHT) * FIELD + (offset + pow(SCALE, level, FIELD) * i) % FIELD


def word(support):
    return sum(1 << index for index in support)


def insert(vector, pivots):
    # Use least-index pivots, independently of the certificate's high-pivot elimination.
    while vector:
        pivot = vector & -vector
        if pivot not in pivots:
            pivots[pivot] = vector
            return True
        vector ^= pivots[pivot]
    return False


def audit(payload, seeds):
    fibers = {translate(0, a, b) for b in range(HEIGHT) for a in range(FIELD)}
    if fibers != set(range(FIBER)):
        raise ValueError('the action is not transitive on a fiber')
    rows = {}
    report = {}
    for basis in ('X', 'Z'):
        supports = []
        for row in payload['H_' + basis]:
            if len(row) != 19 * FIBER or any(type(x) is not int or x not in (0, 1) for x in row):
                raise ValueError('invalid dense parity-check row')
            support = tuple(i for i, value in enumerate(row) if value)
            if len(support) != 6:
                raise ValueError('unexpected check weight')
            supports.append(support)
        keys = set(supports)
        if len(keys) != len(supports):
            raise ValueError('duplicate check')
        for a, b in [(1, 0), (0, 1)]:
            if {tuple(sorted(translate(i, a, b) for i in row)) for row in supports} != keys:
                raise ValueError('left translation does not permute the check set')
        rows[basis] = [word(v) for v in supports]
    base_overlap = sorted(set(seeds['X']) & set(seeds['Z']))
    if len(base_overlap) % 2 != 1:
        raise ValueError('the two seed witnesses must anticommute')
    for basis, other in [('X', 'Z'), ('Z', 'X')]:
        seed = seeds[basis]
        orbit = [word(translate(i, a, b) for i in seed) for b in range(HEIGHT) for a in range(FIELD)]
        pool = {}
        for check in rows[basis]:
            insert(check, pool)
        initial_rank = len(pool)
        for logical in orbit:
            if logical.bit_count() != len(seed) or any((logical & row).bit_count() % 2 for row in rows[other]):
                raise ValueError('translated logical has changed weight or syndrome')
            insert(logical, pool)
        # The translates of the dual witness detect every orbit member by covariance.
        dual_action = word(seeds[other])
        signature_weights = Counter((v & dual_action).bit_count() for v in orbit)
        report[basis] = dict(weight=len(seed), distinct_supports=len(set(orbit)),
                             stabilizer_rank=initial_rank, orbit_plus_stabilizer_rank=len(pool),
                             independent_logical_classes=len(pool) - initial_rank,
                             intersections_with_opposite_seed={str(k): v for k, v in sorted(signature_weights.items())})
    return dict(check_automorphisms=['(1,0)', '(0,1)'], fiber_size=FIBER,
                anticommuting_seed_overlap=base_overlap, sectors=report)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--input', type=Path, default=HERE / 'solution.json.gz')
    parser.add_argument('--evidence', type=Path, default=HERE / 'evidence.json')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    opener = gzip.open if args.input.suffix == '.gz' else open
    with opener(args.input, 'rt') as file:
        payload = json.load(file)
    result = audit(payload, json.loads(args.evidence.read_text())['witnesses'])
    output = json.dumps(result, indent=2) + '\n'
    if args.output:
        args.output.write_text(output)
    print(output, end='')


if __name__ == '__main__':
    main()
