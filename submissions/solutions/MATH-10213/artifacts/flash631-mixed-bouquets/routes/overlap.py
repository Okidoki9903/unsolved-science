"""Bound the number of observable overlapping two-site words by integer weights."""
from math import log2
from pathlib import Path
import json

from runpy import run_path

source = run_path(str(Path(__file__).with_name("pair_count.py")))
BASES, np, table = (source[name] for name in ("BASES", "np", "table"))


def transitions(matrix, weights, schedule):
    result = np.empty(len(weights),dtype=np.int64)
    for i, (order, starts) in enumerate(schedule):
        result[i] = np.maximum.reduceat(weights[order], starts).sum(dtype=np.int64)
    return result


def certificate(matrix):
    n = len(matrix)
    schedule = []
    for row in matrix:
        order = np.argsort(row).astype(np.int16)
        ordered = row[order]
        starts = np.r_[0,np.flatnonzero(ordered[1:] != ordered[:-1])+1].astype(np.int16)
        schedule.append((order,starts))
    weights = np.ones(n,dtype=np.int64)
    for _ in range(8):
        values = transitions(matrix,weights,schedule)
        weights = np.maximum(1, 1000000*values//int(values.max()))
    values = transitions(matrix,weights,schedule)
    lower = int((values//weights).min())
    if not np.all(values >= lower*weights):
        raise AssertionError("invalid transition bound")
    return dict(states=n, multiplier=lower, min_weight=int(weights.min()),
                max_weight=int(weights.max()), min_slack=int((values-lower*weights).min()))


def main():
    records = []
    for s, base in BASES.items():
        shifts, parts, occ, arr = table(base)
        if len(parts) != len(shifts):
            raise AssertionError("indexed state list required")
        target = {o:i for i,o in enumerate(occ)}
        idx = [target[tuple(z.count(j) for j in range(-s,s+1))] for z in parts.values()]
        matrix = arr[:,idx]
        item = dict(s=s,t=2*s+1,forward=certificate(matrix),backward=certificate(matrix.T))
        item["exponent"] = log2(max(item[k]["multiplier"] for k in ("forward","backward")))/(2*s+1)
        records.append(item)
    print(json.dumps(records,indent=2))


if __name__ == "__main__":
    main()
