"""Check that both finite archives prescribe identical partitions at shared orders."""

import gzip
import json
from pathlib import Path


HERE = Path(__file__).resolve().parent


def read_archive(path):
    return json.loads(gzip.decompress(path.read_bytes()))


def main():
    chains = read_archive(HERE / 'finite' / 'depth-three.json.gz')
    split = read_archive(HERE.parent / 'mixed-windmills' / 'finite' / 'finite.json.gz')
    orders = {str(n) for n in range(1, 68)}
    if chains.keys() != orders or split.keys() != orders:
        raise ValueError('The two archives must cover exactly orders 1–67.')
    if chains['1'] is not None or chains['2'] is not None:
        raise ValueError('There are no chain profiles before order 3.')
    for n in range(3, 68):
        if chains[str(n)]['triples'] != split[str(n)]['triples']:
            raise ValueError(f'The difference partitions differ at order {n}.')
    print(json.dumps({'first_shared_order': 3, 'last_shared_order': 67, 'equal_partitions': 65}))


if __name__ == '__main__':
    main()
