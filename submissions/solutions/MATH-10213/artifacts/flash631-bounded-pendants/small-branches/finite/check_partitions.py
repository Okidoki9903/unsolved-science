"""Compare the four finite difference partitions, and count disjoint profile classes."""
import gzip
import json
from pathlib import Path


HERE = Path(__file__).resolve().parent
FAMILY = HERE.parent.parent


def load(path):
    return json.loads(gzip.decompress(path.read_bytes()))


def main():
    split = load(FAMILY / 'mixed-windmills/finite/finite.json.gz')
    stack = load(FAMILY / 'stacked-windmills/finite/stacks.json.gz')
    chain = load(FAMILY / 'depth-three-mixtures/finite/depth-three.json.gz')
    mixed = load(HERE / 'five-shapes.json.gz')['orders']
    receipt = json.loads((HERE / 'replay.json').read_bytes())
    counts = [0, 0, 0, 0]
    for n in range(1, 68):
        key = str(n)
        reference = split[key]['triples']
        if n >= 3 and (stack[key]['triples'] != reference or chain[key]['triples'] != reference):
            raise ValueError(f'Boundary archives disagree at order {n}.')
        if n >= 6 and mixed[key]['partition'] != reference:
            raise ValueError(f'Mixed archive disagrees at order {n}.')
        current = [0, 0, 0, 0]
        for p in range(n // 3 + 1):
            for c in range((n - 3*p) // 3 + 1):
                for d in range((n - 3*(p+c)) // 3 + 1):
                    residual = n - 3*(p+c+d)
                    current[int(p > 0) + 2*int(c > 0)] += 1 + residual // 2
        if n >= 6 and current[3] != receipt['orders'][key]:
            raise ValueError(f'Wrong number of mixed profiles at order {n}.')
        counts = [old + new for old, new in zip(counts, current)]
    if counts != [9725, 52338, 52338, 214940]:
        raise ValueError(counts)
    print(json.dumps(dict(neither=counts[0], stack_only=counts[1], chain_only=counts[2],
                          stack_and_chain=counts[3], total=sum(counts))))


if __name__ == '__main__':
    main()
