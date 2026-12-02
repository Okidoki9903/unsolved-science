"""Rigorous connected-cycle-of-blocks local MaxCut values on safe box corners."""
from collections import defaultdict, deque
from itertools import product
import argparse
import gzip
import json
from math import comb
from pathlib import Path
from time import monotonic

from flint import acb, acb_mat, arb, ctx
import numpy as np

ctx.prec = 110
I = acb(0, 1)
SOURCE_CUTOFF = "0x1.473bb99c3c5eap-1"


def check_affine_anchor():
    vertices = [(side, x, y) for side in range(2) for x in range(11) for y in range(11)]
    neighbors = {v: set() for v in vertices}
    for _, x, y in vertices[:121]:
        for shift in range(9):
            a = (x + shift) % 11
            p, line = (0, x, y), (1, a, (y - a*x) % 11)
            neighbors[p].add(line)
            neighbors[line].add(p)
    assert {len(n) for n in neighbors.values()} == {9}
    seen = {vertices[0]}
    queue = deque(seen)
    while queue:
        for neighbor in neighbors[queue.popleft()]:
            if neighbor not in seen:
                seen.add(neighbor)
                queue.append(neighbor)
    assert seen == set(vertices)
    for j, p in enumerate(vertices[:121]):
        assert all(len(neighbors[p] & neighbors[q]) <= 1 for q in vertices[j+1:121])
    print("Anchor certified connected, 9-regular, with 1089 edges and no C4", flush=True)


def chain_edges(count):
    inside = {
        ((block, 0, x), (block, 1, y))
        for block in range(count) for x in range(9) for y in range(9)
        if x or y
    }
    return inside | {((j, 0, 0), ((j + 1) % count, 1, 0)) for j in range(count)}


def cone_data(edges, target):
    assert target in edges
    active = set(target)
    for u, v in edges:
        if u in target or v in target:
            active.update((u, v))
    assert len(active) == 18
    assert sum(u in target or v in target for u, v in edges) == 17
    present = {(u,v) for u,v in edges if u in active or v in active}
    incidence = defaultdict(set)
    for u, v in present:
        incidence[u].add(v)
        incidence[v].add(u)
    different_types = {}
    groups = [[u] for u in target]
    for x in sorted(set(incidence) - set(target)):
        key = frozenset(incidence[x])
        if key not in different_types:
            different_types[key] = len(groups)
            groups.append([])
        groups[different_types[key]].append(x)
    group = {v: j for j, vertices in enumerate(groups) for v in vertices}
    sizes = [len(g) for g in groups]
    quotient = {(group[u], group[v]) for u, v in present}
    assert all(i != j for i, j in quotient)
    assert len(present) == sum(sizes[i] * sizes[j] for i, j in quotient)
    shape = tuple(n + 1 for n in sizes)
    weights = np.ogrid[tuple(slice(0,n) for n in shape)]
    phases = np.zeros(shape, dtype=np.int64)
    for i, j in quotient:
        phases += (sizes[i]-weights[i])*weights[j] + weights[i]*(sizes[j]-weights[j])
    measurements = np.broadcast_to(weights[0]+weights[1]-2*weights[0]*weights[1], shape)
    assert phases.max() == len(present)
    return sizes, phases, measurements


def joined_safe_boxes(certificate):
    """Read the leaf positions of the separately replayed Theorem 8 certificate."""
    with gzip.open(certificate, 'rt') as file:
        header = json.loads(next(file))
        assert header['order'] == 'b1,g1,b2,g2'
        assert header['b_hex'] == SOURCE_CUTOFF
        domain = tuple(tuple(map(float.fromhex, bounds)) for bounds in header['dom_hex'])
        stack = [domain]
        clusters = defaultdict(list)
        for line in file:
            box = stack.pop()
            kind, value = line.split()
            if kind == 'N':
                axis = int(value)
                lo, hi = box[axis]
                mid = 0.5 * (lo + hi)
                assert lo < mid < hi
                stack.append(box[:axis] + ((mid, hi),) + box[axis+1:])
                stack.append(box[:axis] + ((lo, mid),) + box[axis+1:])
            elif kind == 'P':
                assert value in {'n','c'}
            else:
                assert kind == 'S' and float.fromhex(value) < 0
                key = tuple(round((lo + hi) / 2, 2) for lo, hi in box)
                clusters[key].append(box)
        assert not stack
    assert len(clusters) == 4
    assert sum(map(len, clusters.values())) == 13024
    return [
        [(min(b[d][0] for b in boxes), max(b[d][1] for b in boxes)) for d in range(4)]
        for _, boxes in sorted(clusters.items())
    ]


def fold_safe_boxes(boxes):
    """Enclose the four covers in one box using odd-regular QAOA symmetries."""
    precision_margin = arb("0.000000000001")
    reference = [(arb(lo) - precision_margin, arb(hi) + precision_margin) for lo, hi in boxes[0]]
    pi = arb.pi()
    for j, box in enumerate(boxes):
        equivalent = [(arb(lo), arb(hi)) for lo, hi in box]
        if j >= 2:
            lo, hi = equivalent[1]
            equivalent[1] = (pi-hi, pi-lo)
            lo, hi = equivalent[3]
            equivalent[3] = (-hi, -lo)
        if j % 2:
            lo, hi = equivalent[2]
            equivalent[2] = (-hi, -lo)
            lo, hi = equivalent[3]
            equivalent[3] = (lo-pi, hi-pi)
        assert all(ref_lo < lo and hi < ref_hi for (ref_lo,ref_hi),(lo,hi) in zip(reference,equivalent))
    # An Arb decimal can be a ball; outward endpoints make its enclosing box
    # unambiguous and keep each exact comparison independent of roundoff.
    return [(lo.lower(), hi.upper()) for lo, hi in reference]


def rotation(size, beta):
    s, c = -I * beta.sin(), acb(beta.cos())
    sinpow = [s**k for k in range(size + 1)]
    cospow = [c**k for k in range(size + 1)]
    rows = []
    for output in range(size + 1):
        row = []
        for input_ in range(size + 1):
            ratio = (arb(comb(size, input_)) / comb(size, output)).sqrt()
            entry = acb(0)
            for both in range(max(0, input_ + output - size), min(input_, output) + 1):
                flips = input_ + output - 2*both
                coefficient = comb(input_, both) * comb(size - input_, output - both)
                entry += coefficient * sinpow[flips] * cospow[size - flips]
            row.append(ratio * entry)
        rows.append(row)
    return acb_mat(rows)


class ExactCone:
    def __init__(self, data):
        sizes, phases, measurements = data
        self.sizes = sizes
        self.phases = phases.astype(np.int64)
        self.measurements = measurements.astype(np.int64)
        shape = phases.shape
        roots = [[(arb(comb(n, k)) / 2**n).sqrt() for k in range(n + 1)] for n in sizes]
        self.initial = np.empty(shape, dtype=object)
        for indices in np.ndindex(shape):
            amp = acb(1)
            for i, k in enumerate(indices):
                amp *= roots[i][k]
            self.initial[indices] = amp

    def evaluate(self, point):
        state = self.initial
        for beta, gamma in (point[:2], point[2:]):
            base = (-I * gamma).exp()
            phase = [acb(1)]
            for j in range(int(self.phases.max())):
                phase.append(phase[-1] * base)
            state = state * np.array(phase, dtype=object)[self.phases]
            matrices = {n: rotation(n, beta) for n in set(self.sizes)}
            for axis, n in enumerate(self.sizes):
                first = np.moveaxis(state, axis, 0)
                flat = acb_mat(first.reshape(n + 1, -1).tolist())
                product_ = matrices[n] * flat
                state = np.moveaxis(np.array(product_.tolist(), dtype=object).reshape(first.shape), 0, axis)
        result = arb(0)
        for amplitude in state[self.measurements == 1]:
            result += amplitude.real**2 + amplitude.imag**2
        return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('certificate', type=Path)
    parser.add_argument('--direct', action='store_true', help='evaluate all four boxes without extra graph symmetries')
    args = parser.parse_args()
    check_affine_anchor()
    edges = chain_edges(6)
    targets = [
        ((0,0,1),(0,1,1)), ((0,0,0),(0,1,1)), ((0,0,1),(0,1,0)), ((0,0,0),(1,1,0)),
    ]
    cones = [ExactCone(cone_data(edges, target)) for target in targets]
    assert [int(cone.phases.max()) for cone in cones] == [82, 89, 89, 145]
    raw_boxes = joined_safe_boxes(args.certificate)
    boxes = [[(arb(lo), arb(hi)) for lo, hi in box] for box in raw_boxes] if args.direct else [fold_safe_boxes(raw_boxes)]
    weights = (64, 8, 8, 1)
    # Mixer 1 acts only on the first neighborhood of the observed edge.
    # Cost 2 acts only on edges incident to its two endpoints.
    # Mixer 2 acts only on its endpoints. Cost generators are centered by
    # subtracting half the local edge count without changing expectations.
    generator_bounds = [(18, arb(int(c.phases.max())) / 2, 2, arb(17) / 2) for c in cones]
    for index, endpoints in enumerate(boxes):
        t0 = monotonic()
        allowance = sum(
            w * sum((g * (hi-lo)/2)**2 for g, (lo, hi) in zip(norms, endpoints))
            for w, norms in zip(weights, generator_bounds)
        ) / sum(weights)
        worst = arb(0)
        for point in product(*endpoints):
            value = sum(w * cone.evaluate(point) for w, cone in zip(weights, cones)) / sum(weights)
            worst = worst.max(value)
        bound = worst + allowance
        print(f'{index=}, {worst=}, {allowance=}, {bound=}, wall={monotonic()-t0:.2f}s', flush=True)
        assert bound < arb(639)/1000, 'safe fractional cutoff is not certified'


if __name__ == '__main__':
    main()
