"""Finite exact checks for the strict-partition calculations in transition.md."""

from itertools import combinations
from math import comb, factorial, fsum, log, log1p, pi, sqrt


def strict_partitions(total, largest):
    if total == 0:
        yield ()
    for first in range(min(total, largest), 0, -1):
        for tail in strict_partitions(total - first, first - 1):
            yield (first,) + tail


def shifted_predecessors(shape):
    for index, part in enumerate(shape):
        if index + 1 < len(shape) and shape[index + 1] == part - 1:
            continue
        reduced_row = (part - 1,) if part > 1 else ()
        yield shape[:index] + reduced_row + shape[index + 1:]


def product_dimension(shape, size, factorials):
    numerator = factorials[size]
    denominator = 1
    for part in shape:
        denominator *= factorials[part]
    for left, right in combinations(shape, 2):
        numerator *= left - right
        denominator *= left + right
    dimension, remainder = divmod(numerator, denominator)
    assert remainder == 0, shape
    return dimension


def generating_function_counts(limit, marked):
    coefficients = [1] + [0] * limit
    for part in range(1, limit + 1):
        factor = 2 ** (part - 1) if marked else 1
        for size in range(limit, part - 1, -1):
            coefficients[size] += factor * coefficients[size - part]
    return coefficients


def audit():
    if not __debug__:
        raise RuntimeError("Run this audit without Python's -O option.")

    limit = 50
    factorials = [factorial(size) for size in range(limit + 1)]
    unweighted_counts = generating_function_counts(limit, marked=False)
    marked_counts = generating_function_counts(limit, marked=True)
    assert tuple(shifted_predecessors((2, 1))) == ((2,),)
    assert tuple(shifted_predecessors((3, 1))) == ((2, 1), (3,))

    previous = {(): 1}
    partition_count = 0
    for size in range(1, limit + 1):
        dimensions = {}
        totals = [0] * 6
        length_totals = [0] * 6
        for shape in strict_partitions(size, size):
            assert shape not in dimensions, (size, shape)
            assert sum(shape) == size and all(
                left > right > 0 for left, right in zip(shape, shape[1:])
            ) and shape[-1] > 0, (size, shape)
            dimension = sum(previous[parent] for parent in shifted_predecessors(shape))
            assert dimension > 0, (size, shape)
            assert dimension == product_dimension(shape, size, factorials), (size, shape)
            dimensions[shape] = dimension

            length = len(shape)
            marks = 2 ** (size - length)
            square = dimension * dimension
            weights = (1, marks, dimension, dimension * marks, square, square * marks)
            for index, weight in enumerate(weights):
                totals[index] += weight
                length_totals[index] += length * weight

        assert totals[0] == unweighted_counts[size], size
        assert totals[1] == marked_counts[size], size
        assert totals[5] == factorials[size], size
        if size == 3:
            assert dimensions[(2, 1)] == 1
        if size == 4:
            assert dimensions[(3, 1)] == 2
        partition_count += len(dimensions)
        previous = dimensions

    binomial_checks = 0
    for sites in range(1, limit + 1):
        for chosen in range(sites + 1):
            # Multiply (10) by the denominator of exp(sites * h(chosen / sites)).
            scale = chosen**chosen * (sites - chosen) ** (sites - chosen)
            scaled_count = scale * comb(sites, chosen)
            assert scaled_count <= sites**sites <= (sites + 1) * scaled_count, (
                sites, chosen
            )
            binomial_checks += 1

    half_gamma_squared = fsum((-1)**(k + 1) / (2**k * k * k) for k in range(1, 61))
    uniform_height = sqrt(12) * log(2) / pi
    marked_height = log1p(0.5) / sqrt(half_gamma_squared)
    tableau_height = sqrt(8) / pi
    limits = (uniform_height, marked_height) + (tableau_height,) * 4

    print(f"Checked {partition_count} strict partitions at sizes 1 through {limit}.")
    print("Corner recursion, dimension product, generating functions and Plancherel mass agree.")
    print(f"Checked equation (10) for {binomial_checks} pairs of site and occupancy counts.")
    print(f"Size {limit} exact sums and diagnostic heights at x = 0")
    print("Weight\tExact sum\tMean height\tAnalytic limit")
    labels = ("1", "c", "g", "g*c", "g^2", "g^2*c")
    for label, total, length_total, limit_height in zip(labels, totals, length_totals, limits):
        mean_height = (length_total / total) / sqrt(limit)
        print(f"{label}\t{total}\t{mean_height:.9f}\t{limit_height:.9f}")
    print("The finite mean heights are diagnostic only.")


if __name__ == "__main__":
    audit()
