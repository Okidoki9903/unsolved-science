#!/usr/bin/env python3
"""Generate the five-block Cayley CSS code on 2,750 physical qubits.

Python 3.10+, standard library only. With no arguments, check commutation,
rank, generator weight, and explicit weight-ten X/Z logical supports. Supply
--check BINARY to run an exhaustive support checker through weight nine in
both CSS sectors. --sparse FILE and --dense FILE export the same physical
matrices. A .gz filename requests reproducible gzip.

Let L_a and R_b multiply a group basis vector on the left and right. Put
A_i = I+L_a[i], D_j = I+R_inverse(b[j]). The two CSS boundary maps are

  HX^T(w) = ((A_i w_j)_{i,j}, sum_j D_j w_j),
  HZ(q,s) = (sum_j D_j q_ij + A_i s)_i.

The compositions vanish because left and right translations commute and the
field has characteristic two. Physical indices are (2i+j)*550+g on the four
large-block coordinates and 2200+g on the fifth coordinate, beginning at zero.

The checker protocol is one plaintext invocation per sector. Its first line
is 'n number_of_checks number_of_stabilizers maximum_weight'. Next come the
opposite check rows and the own stabilizer rows, each prefixed by row weight.
The checker returns a visited-node count followed by a short logical support,
if found. A minimum logical support has no proper nonempty zero-syndrome
subset: either that subset or its complement would be a lighter logical.
At any nonterminal step its remaining support must meet each odd check an
odd number of times. Branching over all compatible assignments, under a
fixed minimum or maximum occupied index, therefore includes a minimum logical.
A completed weight-nine search with no logical and the two checked upper
witnesses certifies both sector distances.
"""

import argparse
from contextlib import contextmanager
import gzip
import json
from pathlib import Path
import subprocess


ORDER = 550
N = 5 * ORDER
K = 554
A = (119, 249)
B = (115, 247)
LOGICAL_X = (0, 5, 110, 115, 220, 225, 330, 335, 440, 445)
LOGICAL_Z = (0, 5, 114, 119, 223, 228, 332, 337, 441, 446)
PAIRED_Z = (0, 114, 223, 332, 441, 1105, 1277, 1349, 1446, 1638)
NAME = "Five-block Cayley lifted product [[2750,554,10]]"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def components(g):
    quotient, z = divmod(g, 10)
    e, x = divmod(quotient, 11)
    return x, e, z


def index(x, e, z):
    return 10 * ((x % 11) + 11 * (e % 5)) + (z % 10)


def product(g, h):
    """(x,e,z)(y,f,w)=(x+3^e y,e+f,z+w) in (C11:C5) x C10."""
    x, e, z = components(g)
    y, f, w = components(h)
    return index(x + pow(3, e, 11) * y, e + f, z + w)


def inverse(g):
    x, e, z = components(g)
    return index(-pow(3, (-e) % 5, 11) * x, -e, -z)


def build_code():
    """Return n, H_X and H_Z, representing each row by its sorted physical indices."""
    hx = []
    hz = []
    for j, b in enumerate(B):
        for h in range(ORDER):
            row = []
            for i, a in enumerate(A):
                start = (2 * i + j) * ORDER
                row.extend((start + h, start + product(a, h)))
            row.extend((4 * ORDER + h, 4 * ORDER + product(h, inverse(b))))
            hx.append(sorted(row))
    for i, a in enumerate(A):
        for h in range(ORDER):
            row = []
            for j, b in enumerate(B):
                start = (2 * i + j) * ORDER
                row.extend((start + h, start + product(h, b)))
            row.extend((4 * ORDER + h, 4 * ORDER + product(inverse(a), h)))
            hz.append(sorted(row))
    return N, hx, hz


def bitmap(support):
    return sum(1 << q for q in support)


def remainder(word, basis):
    while word and word.bit_length() in basis:
        word ^= basis[word.bit_length()]
    return word


def echelon(rows):
    basis = {}
    for row in rows:
        reduced = remainder(bitmap(row), basis)
        if reduced:
            basis[reduced.bit_length()] = reduced
    return basis


def columns(n, rows):
    result = [0] * n
    for r, row in enumerate(rows):
        require(len(row) == len(set(row)) == 6, "unexpected generator support")
        for q in row:
            require(0 <= q < n, "physical site out of range")
            result[q] |= 1 << r
    return result


def syndrome(word, check_columns):
    result = 0
    for q in word:
        result ^= check_columns[q]
    return result


def verify(n, hx, hz):
    require(all(product(i, inverse(i)) == product(inverse(i), i) == 0 for i in range(ORDER)),
            "incorrect group inverse")
    require(len(hx) == len(hz) == 2 * ORDER, "unexpected number of checks")
    xcols, zcols = columns(n, hx), columns(n, hz)
    require(all(syndrome(row, zcols) == 0 for row in hx), "nonzero commutation syndrome")
    xbasis, zbasis = echelon(hx), echelon(hz)
    rx, rz = len(xbasis), len(zbasis)
    k = n - rx - rz
    require((rx, rz, k) == (1098, 1098, K), "unexpected ranks or code dimension")
    for support, opposite, own in ((LOGICAL_X, zcols, xbasis), (LOGICAL_Z, xcols, zbasis),
                                   (PAIRED_Z, xcols, zbasis)):
        require(len(support) == len(set(support)) == 10 and all(0 <= q < n for q in support),
                "invalid witness support")
        require(syndrome(support, opposite) == 0, "logical witness has nonzero syndrome")
        require(remainder(bitmap(support), own), "logical witness belongs to the stabilizer span")
    require(len(set(LOGICAL_X).intersection(PAIRED_Z)) % 2 == 1, "logical pair commutes")
    return {"n": n, "k": k, "rank_HX": rx, "rank_HZ": rz, "rows_HX": len(hx),
            "rows_HZ": len(hz), "commutation_violations": 0, "max_check_weight": 6,
            "max_qubit_degree_per_sector": max(c.bit_count() for c in xcols + zcols),
            "A": list(A), "B": list(B), "logical_x": list(LOGICAL_X), "logical_z": list(LOGICAL_Z),
            "anticommuting_z": list(PAIRED_Z), "paired_overlap": sorted(set(LOGICAL_X).intersection(PAIRED_Z)),
            "d_X_upper_bound": 10, "d_Z_upper_bound": 10, "distance_status": "upper_bound_only"}


def checker_input(n, checks, stabilizers, limit):
    lines = [f"{n} {len(checks)} {len(stabilizers)} {limit}"]
    for rows in (checks, stabilizers):
        lines.extend(" ".join(map(str, (len(row), *row))) for row in rows)
    return "\n".join(lines) + "\n"


def run_checker(path, n, checks, stabilizers, limit):
    process = subprocess.run([str(path.resolve())],
                             input=checker_input(n, checks, stabilizers, limit),
                             text=True, capture_output=True, check=True)
    fields = process.stdout.strip().split()
    require(fields, "support checker returned no result")
    numbers = [int(field) for field in fields]
    nodes, support = numbers[0], numbers[1:]
    require(nodes > 0 and (support or nodes >= n), "incomplete support-checker receipt")
    if support:
        require(len(support) == len(set(support)) <= limit and all(0 <= q < n for q in support),
                "checker returned an invalid support")
        require(syndrome(support, columns(n, checks)) == 0 and
                remainder(bitmap(support), echelon(stabilizers)),
                "checker returned a support that is not logical")
        raise ValueError(f"short logical found at weight {len(support)}: {support}")
    return {"greatest_weight_checked": limit, "nodes": nodes, "short_logicals": []}


@contextmanager
def output_stream(path):
    with path.open("wb") as raw:
        if path.suffix.lower() == ".gz":
            with gzip.GzipFile(filename="", fileobj=raw, mode="wb", mtime=0) as compressed:
                yield compressed
        else:
            yield raw


def write_sparse(path, n, hx, hz):
    payload = {"n": n, "k": K, "hx": hx, "hz": hz,
               "logical_x": LOGICAL_X, "logical_z": LOGICAL_Z}
    with output_stream(path) as stream:
        stream.write((json.dumps(payload, separators=(",", ":")) + "\n").encode())


def write_dense(path, n, hx, hz):
    """Write H_X,H_Z as binary rows for the registered PHYS-0001 adapter."""
    header = {"name": NAME, "max_weight_limit": 6, "claimed_distance": 10}
    blank = bytearray(b"[" + b"0," * (n - 1) + b"0]")
    with output_stream(path) as stream:
        stream.write(json.dumps(header, separators=(",", ":")).encode()[:-1])
        for key, rows in (("H_X", hx), ("H_Z", hz)):
            stream.write((',"' + key + '":[').encode())
            for i, support in enumerate(rows):
                if i:
                    stream.write(b",")
                line = blank.copy()
                for q in support:
                    line[1 + 2 * q] = ord("1")
                stream.write(line)
            stream.write(b"]")
        stream.write(b"}\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--sparse", type=Path, metavar="PATH", help="write sparse rows and logical support indices")
    parser.add_argument("--dense", type=Path, metavar="PATH", help="write dense H_X/H_Z for the registered verifier")
    parser.add_argument("--check", type=Path, metavar="BINARY", help="run an exhaustive support checker in both sectors")
    args = parser.parse_args()
    if args.sparse and args.dense and args.sparse.resolve() == args.dense.resolve():
        parser.error("the sparse and dense export paths must differ")
    n, hx, hz = build_code()
    receipt = verify(n, hx, hz)
    if args.check:
        receipt["lower_bound_search"] = {
            "X": run_checker(args.check, n, hz, hx, 9),
            "Z": run_checker(args.check, n, hx, hz, 9)}
        receipt.update(distance_status="exact", d_X=10, d_Z=10, distance=10)
    if args.sparse:
        write_sparse(args.sparse, n, hx, hz)
    if args.dense:
        write_dense(args.dense, n, hx, hz)
    print(json.dumps(receipt, indent=2))


if __name__ == "__main__":
    main()

