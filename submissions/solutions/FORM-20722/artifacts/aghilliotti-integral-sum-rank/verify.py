"""Exact row-span recognition and labeled checks for simple integral sum graphs."""

import argparse
from fractions import Fraction
from itertools import combinations, product
from math import lcm


def row(n, positive, negative):
    coefficients = [0] * n
    for vertex in positive:
        coefficients[vertex] += 1
    for vertex in negative:
        coefficients[vertex] -= 1
    return coefficients


def reduce_row(coefficients, basis):
    remaining = list(map(Fraction, coefficients))
    for pivot in sorted(basis):
        factor = remaining[pivot]
        if factor:
            remaining = [x - factor * y for x, y in zip(remaining, basis[pivot])]
    return remaining


def echelon(rows):
    basis = {}
    for coefficients in rows:
        remaining = reduce_row(coefficients, basis)
        pivot = next((i for i, x in enumerate(remaining) if x), None)
        if pivot is not None:
            basis[pivot] = [x / remaining[pivot] for x in remaining]
    return basis


def nullspace(n, basis):
    vectors = []
    for free in range(n):
        if free in basis:
            continue
        coordinates = [Fraction(i == free) for i in range(n)]
        for pivot in sorted(basis, reverse=True):
            coordinates[pivot] = -sum(
                basis[pivot][i] * coordinates[i] for i in range(pivot + 1, n)
            )
        vectors.append(coordinates)
    return vectors


def dot(first, second):
    return sum(a * b for a, b in zip(first, second))


def choose_point(n, basis, forbidden):
    directions = nullspace(n, basis)
    point = [Fraction(0)] * n
    previous = []
    for form in forbidden:
        if not dot(form, point):
            direction = next(candidate for candidate in directions if dot(form, candidate))
            excluded = {
                -dot(other, point) / dot(other, direction)
                for other in [*previous, form]
                if dot(other, direction)
            }
            t = next(t for t in range(len(excluded) + 1) if t not in excluded)
            point = [x + t * y for x, y in zip(point, direction)]
        previous.append(form)
    scale = lcm(*(x.denominator for x in point))
    return tuple(int(scale * x) for x in point)


def edges_of(labels):
    values = set(labels)
    return {
        (u, v)
        for u, v in combinations(range(len(labels)), 2)
        if labels[u] + labels[v] in values
    }


def recognize(n, edges):
    edges = tuple(sorted(edges))
    pairs = list(combinations(range(n), 2))
    all_nonedge_sums = [
        row(n, (u, v), (w,))
        for u, v in pairs
        if (u, v) not in edges
        for w in range(n)
    ]
    all_distinctions = [row(n, (u,), (v,)) for u, v in pairs]
    forbidden = all_distinctions + all_nonedge_sums
    for witnesses in product(range(n), repeat=len(edges)):
        basis = echelon(
            row(n, (u, v), (w,)) for (u, v), w in zip(edges, witnesses)
        )
        if all(any(reduce_row(form, basis)) for form in forbidden):
            labels = choose_point(n, basis, forbidden)
            assert len(labels) == len(set(labels)) and edges_of(labels) == set(edges)
            return labels
    return None


def replay(maximum):
    total = 0
    for n in range(maximum + 1):
        pairs = list(combinations(range(n), 2))
        bound = 2**n
        represented = {
            frozenset(edges_of(labels))
            for labels in product(range(-bound, bound + 1), repeat=n)
            if len(set(labels)) == n
        }
        for flags in product((False, True), repeat=len(pairs)):
            edges = frozenset(edge for edge, present in zip(pairs, flags) if present)
            assert (recognize(n, edges) is not None) == (edges in represented), (n, edges)
        total += 2 ** len(pairs)
        print(f"n={n}: {len(represented)} of {2 ** len(pairs)} labeled graphs")
    print(f"Exact recognition agrees with signed enumeration on {total} graphs")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-vertices", type=int, choices=range(5), default=4)
    replay(parser.parse_args().max_vertices)
