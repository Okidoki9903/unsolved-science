"""Independent integer residue and symmetry-reduced checks. Python 3.10+."""

from itertools import combinations, product
from math import isqrt, perm, prod


def primes(limit):
    return [n for n in range(3, limit + 1, 2)
            if all(n % d for d in range(3, isqrt(n) + 1, 2))]


def patterns(size):
    """Equality types of the four labels in one coordinate, with the first zero."""
    result = [(0,)]
    for _ in range(3):
        result = [prefix + (v,) for prefix in result
                  for v in range(min(size, max(prefix) + 2))]
    return result


def residue_mask(n, modulus, residue):
    return sum(1 << k for k in range(residue, n, modulus))


def coordinate_masks(n, p):
    return [residue_mask(n, p, t) for t in range(min(4, p))]


def direct_crt_witness(p, q, r):
    """Select integer congruences independently of any coordinate-bitmask operations."""
    coordinates = (
        ((p, 0),), ((q, 0),), ((r, 0),),
        ((p, 1), (q, 1)), ((p, 2), (r, 1)), ((q, 2), (r, 2)),
        ((p, 2), (q, 1), (r, 2)),
    )
    classes = []
    for specification in coordinates:
        d = prod(prime for prime, _ in specification)
        a = next(i for i in range(d)
                 if all(i % prime == value for prime, value in specification))
        classes.append((d, a))
    n = p*q*r
    assert {d for d, _ in classes} == {d for d in range(2, n+1) if n % d == 0}
    holes = sum(all(i % d != a for d, a in classes) for i in range(n))
    return holes, classes


def exhaustive(p, q, r):
    """Evaluate every orbit's union via integer bitsets over the entire period."""
    n = p*q*r
    x, y, z = (coordinate_masks(n, prime) for prime in (p, q, r))
    pure = x[0] | y[0] | z[0]
    catalogs = [[(pat, perm(size-1, max(pat))) for pat in patterns(size)]
                for size in (p, q, r)]
    minimum, tested = n, 0
    optimal_patterns, optimal_normalized, all_normalized = 0, 0, 0
    for (i, wi), (j, wj), (k, wk) in product(*catalogs):
        # Coordinates list occurrences in the pure, two mixed, and point classes.
        xy = x[i[1]] & y[j[1]]
        xz = x[i[2]] & z[k[1]]
        yz = y[j[2]] & z[k[2]]
        xyz = x[i[3]] & y[j[3]] & z[k[3]]
        holes = n - (pure | xy | xz | yz | xyz).bit_count()
        weight = wi*wj*wk
        all_normalized += weight
        if holes < minimum:
            minimum, optimal_patterns, optimal_normalized = holes, 0, 0
        if holes == minimum:
            optimal_patterns += 1
            optimal_normalized += weight
        tested += 1
    assert all_normalized == n**3
    return minimum, tested, optimal_patterns, optimal_normalized


def literal_105():
    """All remaining integer class residues after fixing the three prime classes."""
    n = 105
    pure = residue_mask(n, 3, 0) | residue_mask(n, 5, 0) | residue_mask(n, 7, 0)
    pair_classes = [[residue_mask(n, d, a) for a in range(d)] for d in (15, 21, 35)]
    minimum, tested, optimal, affine = n, 0, 0, 0
    for (a, xy), (b, xz), (_, yz) in product(*(enumerate(row) for row in pair_classes)):
        covered = pure | xy | xz | yz
        # After the three translations, force each designated first line label to one.
        affine_normalized = a % 3 == 1 and a % 5 == 1 and b % 7 == 1
        for point in range(n):
            holes = n - (covered | (1 << point)).bit_count()
            if holes < minimum:
                minimum, optimal, affine = holes, 0, 0
            if holes == minimum:
                optimal += 1
                affine += affine_normalized
            tested += 1
    return minimum, tested, optimal, affine


if __name__ == '__main__':
    # All three-prime moduli in the range from 1 through 999.
    triples = [(p, q, r) for p, q, r in combinations(primes(67), 3) if p*q*r < 1000]
    assert len(triples) == 42
    triples += [(5, 11, 23), (7, 13, 17), (11, 13, 17)]
    total = 0
    for p, q, r in sorted(triples, key=prod):
        n = p*q*r
        conjectured = n-p*q-p*r-q*r+1
        minimum, tested, pattern_optima, normalized = exhaustive(p, q, r)
        a, b, c = p-1, q-1, r-1
        free_points = a*b*c-a-b-c
        predicted = a*(a-1)*b*(b-1)*c*(c-1)*free_points
        assert normalized == predicted
        quotient_sizes = [min(s, 3) for s in (a, b, c)]
        assert pattern_optima == prod(quotient_sizes) - sum(quotient_sizes)
        witness, classes = direct_crt_witness(p, q, r)
        assert minimum == witness == conjectured, (p, q, r, minimum, witness)
        print(f'{p}*{q}*{r}={n}: min {minimum}, {pattern_optima}/{tested} optimal patterns, '
              f'{normalized} normalized optimizers')
        if n == 105:
            print('105 witness (modulus, residue):', classes)
        total += tested
    minimum, tested, normalized, affine = literal_105()
    assert (minimum, tested, normalized, affine) == (35, 15*21*35*105, 25920, 540)
    print(f'{len(triples)} moduli; {total} patterns; '
          f'{tested} literal normalized assignments for 105; min {minimum}, '
          f'{normalized} optimizers, {affine} affine orbits')
