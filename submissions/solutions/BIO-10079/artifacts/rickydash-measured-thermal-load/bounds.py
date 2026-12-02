"""Sharp monotone area-response error with additive sampling-block offsets."""

from dataclasses import dataclass
from fractions import Fraction as F
from math import lcm


@dataclass(frozen=True)
class Edge:
    start: int
    end: int
    base: int
    factor: int
    source: str
    kind: str


def solve(records, outcome):
    blocks = sorted({r["block"] for r in records})
    areas = sorted({r["area"] for r in records})
    index = {a: i for i, a in enumerate(areas)}
    group = {b: i + len(areas) for i, b in enumerate(blocks)}
    unit = lcm(*(r[outcome].denominator for r in records))
    edges = [Edge(j + 1, j, 0, 0, "", "monotonicity") for j in range(len(areas) - 1)]
    for r in records:
        point = index[r["area"]]
        b = group[r["block"]]
        y = int(r[outcome] * unit)
        edges.extend(
            [
                Edge(b, point, y, 1, r["id"], "upper"),
                Edge(point, b, -y, 1, r["id"], "lower"),
            ]
        )
    nodes = len(areas) + len(blocks)

    def relax(t):
        num, den = t.numerator, t.denominator
        weights = [e.base * den + e.factor * num for e in edges]
        distance = [0] * nodes
        pred = [None] * nodes
        for _ in range(nodes):
            last = None
            for j, e in enumerate(edges):
                proposed = distance[e.start] + weights[j]
                if distance[e.end] > proposed:
                    distance[e.end] = proposed
                    pred[e.end] = j
                    last = e.end
            if last is None:
                return [F(d, unit * den) for d in distance], None
        current = last
        for _ in range(nodes):
            current = edges[pred[current]].start
        root = current
        cycle = []
        while True:
            j = pred[current]
            cycle.append(j)
            current = edges[j].start
            if current == root:
                break
        cycle = list(reversed(cycle))
        assert sum(weights[j] for j in cycle) < 0
        return None, cycle

    t = F(0)
    witness = []
    while True:
        potentials, cycle = relax(t)
        if cycle is None:
            break
        part = [edges[j] for j in cycle]
        bound = F(-sum(e.base for e in part), sum(e.factor for e in part))
        assert bound > t
        t = bound
        witness = part
    tol = t / unit
    predictions = {
        r["id"]: potentials[index[r["area"]]] - potentials[group[r["block"]]]
        for r in records
    }
    assert max(abs(predictions[r["id"]] - r[outcome]) for r in records) == tol
    if witness:
        assert sum(F(e.base, unit) + e.factor * tol for e in witness) == 0
        assert all(
            e.end == witness[(j + 1) % len(witness)].start
            for j, e in enumerate(witness)
        )

    def node(j):
        return (
            "area " + str(areas[j])
            if j < len(areas)
            else "offset " + blocks[j - len(areas)]
        )

    return tol, {
        "sharp_error_fraction": str(tol),
        "sharp_error_celsius": float(tol),
        "curve": [
            {"area_cm2": str(a), "value": str(potentials[index[a]])} for a in areas
        ],
        "offsets": {b: str(-potentials[group[b]]) for b in blocks},
        "cycle": [
            {
                "start": node(e.start),
                "end": node(e.end),
                "kind": e.kind,
                "record": e.source,
                "constant": str(F(e.base, unit)),
                "error_coefficient": e.factor,
            }
            for e in witness
        ],
    }


def simple_bounds(records, outcome):
    groups = {
        b: [r for r in records if r["block"] == b]
        for b in {r["block"] for r in records}
    }
    constant = F(0)
    independent = F(0)
    for part in groups.values():
        y = [r[outcome] for r in part]
        constant = max(constant, (max(y) - min(y)) / 2)
        independent = max(
            independent,
            max(
                (a[outcome] - b[outcome]) / 2
                for a in part
                for b in part
                if a["area"] <= b["area"]
            ),
        )
    return independent, constant
