"""Verify both cyclic lifted-product CSS witnesses using standard-library Python.

The default invocation checks both neighboring JSON artifacts. Pass
--write-json to generate witness136.json and verify the existing witness72.json.
"""

import argparse
import json
from itertools import combinations, product
from pathlib import Path


L72 = (((0,), (0,), (0,)), ((0,), (2,), (1,)), ((0,), (1,), (2,)))
R72 = (((0,), (0,), (0,)), ((0,), (2,), (1,)), ((0,), (1,), (3,)))
L136 = (((0, 1), (0,)), ((11,), (0, 4)))
R136 = (((0, 2), (0,)), ((5,), (0, 8)))
SUPPORTS72 = ((0, 1, 2, 3, 4, 5, 6, 7), (1, 8, 12, 16, 25, 36, 57, 67))
SUPPORTS136 = ((1, 34, 37, 54, 59, 68, 69, 131), (9, 10, 65, 77, 103, 106, 120, 125))


def construct(order, left, right):
    size = len(left) * len(right) * order
    a = [[0] * size for _ in range(size)]
    b = [[0] * size for _ in range(size)]

    def index(i, j, x):
        return (len(right) * i + j) * order + x % order

    for i, j, x in product(range(len(left)), range(len(right)), range(order)):
        source = index(i, j, x)
        for target, row in enumerate(left):
            for shift in row[i]:
                a[index(target, j, x + shift)][source] ^= 1
        for target, row in enumerate(right):
            for shift in row[j]:
                b[index(i, target, x + shift)][source] ^= 1
    hx = [a_row + b_row for a_row, b_row in zip(a, b)]
    hz = [list(b_col + a_col) for b_col, a_col in zip(zip(*b), zip(*a))]
    return hx, hz


def masks(matrix):
    return [sum(bit << column for column, bit in enumerate(row)) for row in matrix]


def span_remainder(word, basis):
    while word:
        pivot = word & -word
        if pivot not in basis:
            break
        word ^= basis[pivot]
    return word


def span_basis(rows):
    basis = {}
    for row in rows:
        remainder = span_remainder(row, basis)
        if remainder:
            basis[remainder & -remainder] = remainder
    return basis


def require(condition, message):
    if not condition:
        raise ValueError(message)


def verify_sector(label, columns, stabilizers, support):
    # The sum of all check rows gives the all-ones row since each column has
    # degree three. Thus every zero-syndrome word has even weight. To find
    # a logical of weight below eight, it suffices to cover weights up to six.
    # Split a word of weight at most six into two supports of size at most
    # three. They have equal syndrome if and only if the word has zero
    # syndrome. Comparing each support to one representative per syndrome
    # suffices because the stabilizer span is closed under addition.
    representatives = {}
    examined = 0
    for weight in range(4):
        for subset in combinations(range(len(columns)), weight):
            syndrome = 0
            word = 0
            for qubit in subset:
                syndrome ^= columns[qubit]
                word |= 1 << qubit
            difference = word ^ representatives.setdefault(syndrome, word)
            if difference and span_remainder(difference, stabilizers):
                raise ValueError(f"Found a {label} logical below weight eight")
            examined += 1
    print(
        f"{label} lower bound 8 from {examined} supports, {len(representatives)} syndromes, "
        f"and {examined - len(representatives)} nonzero comparisons"
    )

    word = sum(1 << qubit for qubit in support)
    require(word.bit_count() == 8, f"Expected the {label} witness to have weight eight")
    syndrome = 0
    for qubit in support:
        syndrome ^= columns[qubit]
    require(syndrome == 0, f"The {label} witness has nonzero syndrome")
    require(span_remainder(word, stabilizers) != 0, f"The {label} witness is a stabilizer")
    print(f"{label} distance 8 with witness {list(support)}")


def verify(hx, hz, expected_rank, supports):
    n = len(hx[0])
    rows_x, rows_z = masks(hx), masks(hz)
    cols_x, cols_z = masks(zip(*hx)), masks(zip(*hz))
    require(all(row.bit_count() == 6 for row in rows_x + rows_z), "Expected row weight six")
    require(all(col.bit_count() == 3 for col in cols_x + cols_z), "Expected column degree three")
    require(
        all((x & z).bit_count() % 2 == 0 for x, z in product(rows_x, rows_z)),
        "The checks do not commute",
    )
    basis_x, basis_z = span_basis(rows_x), span_basis(rows_z)
    rank_x, rank_z = len(basis_x), len(basis_z)
    require(rank_x == rank_z == expected_rank, f"Unexpected ranks {rank_x} and {rank_z}")
    print(
        f"Both matrices have {len(hx)} rows, {n} columns, rank {rank_x}, "
        "row weight 6, and column degree 3"
    )
    print(f"All {len(rows_x) * len(rows_z)} pairs of X and Z checks commute")
    verify_sector("X", cols_z, basis_x, supports[0])
    verify_sector("Z", cols_x, basis_z, supports[1])
    return n, n - rank_x - rank_z


def check_artifact(filename, order, left, right, rank, supports, write_json=False):
    hx, hz = construct(order, left, right)
    n, k = verify(hx, hz, rank, supports)
    parameters = f"[[{n},{k},8]]"
    print(f"Verified {parameters} with encoding rate {k}/{n}")
    payload = {
        "name": f"C{order} lifted product with parameters {parameters}",
        "max_weight_limit": 6,
        "claimed_distance": 8,
        "H_X": hx,
        "H_Z": hz,
    }
    path = Path(__file__).with_name(filename)
    if write_json:
        lines = [
            f"  {json.dumps(key)}: {json.dumps(payload[key])}"
            for key in ("name", "max_weight_limit", "claimed_distance")
        ]
        for key in ("H_X", "H_Z"):
            matrix = ",\n".join(f"    {json.dumps(row)}" for row in payload[key])
            lines.append(f'  "{key}": [\n{matrix}\n  ]')
        path.write_text("{\n" + ",\n".join(lines) + "\n}\n", encoding="utf-8", newline="\n")
        print(f"Wrote {path.name}")
    else:
        saved = json.loads(path.read_text(encoding="utf-8"))
        require(
            json.dumps(saved, sort_keys=True) == json.dumps(payload, sort_keys=True),
            f"{path.name} differs from the construction",
        )
        print(f"{path.name} matches the construction")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-json", action="store_true", help="Generate witness136.json")
    args = parser.parse_args()
    check_artifact("witness72.json", 4, L72, R72, 32, SUPPORTS72)
    check_artifact("witness136.json", 17, L136, R136, 60, SUPPORTS136, args.write_json)


if __name__ == "__main__":
    main()
