"""Check the complete tight Hamilton decompositions for edge sizes 4 and 7.

Run `python3 verify_k11.py` beside k11_starters.json. Each cycle follows its
listed order cyclically, including the windows crossing the final position.
"""
from collections import Counter
from itertools import combinations
import json
from pathlib import Path


def verify(path):
    witness = json.loads(path.read_text())
    fixed = witness['fixed_vertex']
    modulus = witness['translation_modulus']
    if (fixed, modulus) != (10, 10):
        raise ValueError('Unexpected vertex action')
    vertices = set(range(11))
    cycles = []
    for starter in witness['starters']:
        order = starter['order']
        if len(order) != 11 or set(order) != vertices:
            raise ValueError('A starter must list every vertex once')
        for t in range(starter['shifts']):
            cycles.append([fixed if x == fixed else (x+t) % modulus for x in order])
    if len(cycles) != 30:
        raise ValueError('Expected 30 Hamilton cycles')
    for size in (4, 7):
        edges = Counter()
        for cycle in cycles:
            wrapped = cycle + cycle[:size-1]
            edges.update(tuple(sorted(wrapped[i:i+size])) for i in range(11))
        target = Counter(combinations(sorted(vertices), size))
        if edges != target:
            raise ValueError(f'Invalid partition for {size}-element edges')
        print(f'k={size}: {len(cycles)} tight Hamilton cycles partition all {len(target)} edges.')


if __name__ == '__main__':
    verify(Path(__file__).with_name('k11_starters.json'))
