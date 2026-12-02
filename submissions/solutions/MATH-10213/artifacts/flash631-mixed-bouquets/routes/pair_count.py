"""Exact two-site rooted signature counts. Uses at most one CPU worker."""
import os
for _library in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ[_library] = "1"

from math import log2
from pathlib import Path
from runpy import run_path
import json
import numpy as np


BASES = {
    4: (2,3,-1,4,-4,1,-3,-2,0),
    5: (0,2,3,1,5,-4,4,-5,-2,-1,-3),
    6: (0,2,6,-1,3,-4,4,5,-3,-5,1,-2,-6),
}


def families(base):
    source = Path(__file__).with_name("routes.py")
    shifts = tuple(run_path(str(source))["solutions"](base))
    t = len(base)
    s = t//2
    partitions, occupancies = {}, {}
    for z in shifts:
        digits = set(range(-s, s+1))
        left = [a+v for a,v in zip(base,z,strict=True)]
        right = [x+i-s for i,x in enumerate(left)]
        if set(left) != digits or set(right) != digits or not set(z) <= digits:
            raise AssertionError("invalid shift")
        cells = [[] for _ in base]
        for x, a in zip(left,z,strict=True):
            cells[a+s].append(x+s)
        partition = tuple(sorted(tuple(sorted(c)) for c in cells if c))
        counts = tuple(map(len, cells))
        partitions.setdefault(partition,z)
        occupancies.setdefault(counts,z)
    return shifts, partitions, occupancies


def literal(partition, occupancy):
    """Omit empty outer groups; their count follows from the fixed number of digits."""
    return tuple(sorted(tuple(sorted(occupancy[i] for i in group)) for group in partition))


def unary(code, number):
    return (code << (number+1)) | ((1 << (number+1))-2)


def fixed_code(signature):
    parts = []
    for group in signature:
        code = unary(1,len(group))
        for x in group:
            code = unary(code,x)
        parts.append(code)
    out = 0
    for code in sorted(parts):
        n = code.bit_length()-1
        out = (out << n) | (code-(1 << n))
    return out


def table(base):
    shifts, partitions, occupancies = families(base)
    t = len(base)
    outer, inner = tuple(partitions), tuple(occupancies)
    occupancy = np.asarray(inner, dtype=np.uint64)
    cells = {group for partition in outer for group in partition}
    cache = {}
    for group in cells:
        ordered = np.sort(occupancy[:, group], axis=1)
        encoded = np.full(len(inner),unary(1,len(group)),dtype=np.uint64)
        for vals in ordered.T:
            width = vals+np.uint64(1)
            encoded = (encoded << width) | ((np.uint64(1) << width)-np.uint64(2))
        cache[group] = encoded
    out = np.empty(len(outer)*len(inner),dtype=np.uint64)
    for j, partition in enumerate(outer):
        codes = np.sort(np.column_stack([cache[c] for c in partition]),axis=1)
        merged = np.zeros(len(inner),dtype=np.uint64)
        for word in codes.T:
            # Group words have at most 3t+2 bits, below double's exact-integer limit.
            width = (np.frexp(word.astype(np.float64))[1]-1).astype(np.uint64)
            merged = (merged << width) | (word-(np.uint64(1) << width))
        out[j*len(inner):(j+1)*len(inner)] = merged
    if 4*t >= 64:
        raise ValueError("signature exceeds the exact unsigned-integer representation")
    return shifts, partitions, occupancies, out.reshape(len(outer),len(inner))


def count(base):
    t = len(base)
    shifts, partitions, occupancies, arr = table(base)
    outer, inner = tuple(partitions), tuple(occupancies)
    out = arr.reshape(-1)
    distinct = np.unique(out)
    if t <= 11:
        reference = {literal(p,m) for p in outer for m in inner}
        if {fixed_code(s) for s in reference} != set(map(int,distinct)) or len(reference) != len(distinct):
            raise AssertionError("disagreement with direct tuple counting")
    else:
        for j in range(0,len(outer),73):
            for k in range(0,len(inner),59):
                if fixed_code(literal(outer[j],inner[k])) != out[j*len(inner)+k]:
                    raise AssertionError("word disagrees with direct tuple")
    p = len(distinct)
    return dict(s=t//2, t=t, base=base, shifts=len(shifts), outer_menus=len(outer),
                indexed_inner_occupancies=len(inner), combinations=len(out), signatures=p,
                exponent=log2(p)/(2*t))


def main():
    records = [count(base) for base in BASES.values()]
    print(json.dumps(records,indent=2))


if __name__ == "__main__":
    main()
