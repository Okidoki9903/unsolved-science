"""Exact Gram-matrix and phase checks for the flat-torus volume results."""

from fractions import Fraction as F
from itertools import product
from math import isqrt
import json


def det(g):
    a, b, c = g[0]
    d, e, f = g[1]
    h, i, j = g[2]
    return a * (e*j - f*i) - b * (d*j - f*h) + c * (d*i - e*h)


def coefficient_limits(g):
    determinant = det(g)
    values = []
    for i in range(3):
        a, b = [x for x in range(3) if x != i]
        inverse_diagonal = (g[a][a] * g[b][b] - g[a][b] ** 2) / determinant
        values.append(isqrt(inverse_diagonal.numerator // inverse_diagonal.denominator))
    return values


def short_vectors(g):
    """Integer coefficients of lattice vectors of squared norm below one."""
    limits = coefficient_limits(g)
    short = set()
    for v in product(*(range(-n, n + 1) for n in limits)):
        length_squared = sum(g[i][j] * v[i] * v[j] for i in range(3) for j in range(3))
        if 0 < length_squared < 1:
            short.add(v)
    return short


def rank_one_gram(d, height2):
    return [[d**2, F(0), d**2/2],
            [F(0), F(1), F(1, 2)],
            [d**2/2, F(1, 2), F(1, 4) + height2 + d**2/4]]


def rank_two_gram(side, height2):
    q = side**2
    return [[q, F(0), q/2], [F(0), q, q/2], [q/2, q/2, q/2 + height2]]


def verify_families():
    cases = []
    for d in (F(1, 5), F(2, 5), F(3, 5), F(4, 5), F(99, 100), F(1)):
        h2 = (3 - d**2) / 4
        g = rank_one_gram(d, h2)
        s = short_vectors(g)
        expected = {(j, 0, 0) for j in range(-5, 6) if 0 < abs(j)*d < 1}
        assert s == expected
        assert det(g) == d**2 * (3 - d**2) / 4
        assert short_vectors(rank_one_gram(d, 100*h2)) == s
        cases.append({"primitive_length": str(d), "short_vectors": len(s),
                      "minimum_volume_squared": str(det(g))})

    rank_two = []
    for side in (F(1, 2), F(3, 5), F(4, 5), F(99, 100)):
        h2 = 1 - side**2/2
        g = rank_two_gram(side, h2)
        s = short_vectors(g)
        expected = {(a, b, 0) for a, b in product(range(-2, 3), repeat=2)
                    if 0 < side**2 * (a*a+b*b) < 1}
        assert s == expected
        assert det(g) == side**4 * h2
        assert short_vectors(rank_two_gram(side, 100*h2)) == s
        rank_two.append({"square_side": str(side), "short_vectors": len(s),
                         "minimum_volume_squared": str(det(g))})

    # The observed coordinate vectors need not themselves form a lattice basis.
    side = F(4, 5)
    centered = [[side**2, F(0), side**2/2],
                [F(0), side**2, side**2/2],
                [side**2/2, side**2/2, 3*side**2/4]]
    end_basis = {(1, 0, 0), (0, 1, 0), (0, 0, 1)}
    assert end_basis <= short_vectors(centered)
    assert short_vectors(centered) >= {(0, 0, 1), (-1, -1, 2)}
    assert det(centered) == side**6/4
    return cases, rank_two, {
        "short_vectors": len(short_vectors(centered)),
        "lattice_volume": str(side**3/2),
        "coordinate_translation_subgroup_volume": str(side**3),
    }


def check_phases():
    phases = [F(i, 48) for i in range(48)]
    def wrapped_abs(d):
        d = abs(d)
        return min(d, 1-d)
    count = 0
    for t, s in product(phases, repeat=2):
        u, v, w = wrapped_abs(t), wrapped_abs(s), wrapped_abs(t-s)
        assert u*u + v*v + w*w <= F(1, 2)
        for d in (F(1, 5), F(1, 2), F(99, 100), F(1)):
            x, y, z = (1 - d*d*j*j for j in (u, v, w))
            four_area_squared = 2*(x*y+x*z+y*z) - (x*x+y*y+z*z)
            assert four_area_squared >= 3-d*d
            count += 1
    return count


def main():
    rank_one, rank_two, rank_three = verify_families()
    print(json.dumps({
        "unit_translation_cutoff": 1,
        "rank_zero_squared_volume": "1/2",
        "rank_one_cases_including_empty_catalog_endpoint": rank_one,
        "rank_two_cases": rank_two,
        "rank_three_centered_case": rank_three,
        "exact_phase_grid_area_checks": check_phases(),
    }, indent=2))


if __name__ == "__main__":
    main()
