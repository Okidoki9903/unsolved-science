"""Exact coloring certificates for prime orders 13 through 65. Python 3.8+, no dependencies.

A coordinate is red iff its bit is set. Each proposed coloring is checked on every
translate. No statistical sampling or solver assumptions enter the verification.
"""
from itertools import combinations
from math import comb, isqrt


# Supplemental red masks for the three primes where progressions alone did not
# cover every anchored family. Their provenance is irrelevant to verification.
EXTRA_COLORS = {
    17: [11469, 3527, 7563, 4671, 11673, 21837],
    19: [46261, 15453, 20173, 54471, 55605, 11327, 24121, 11675, 52531,
         43663, 43861, 46259, 51833, 23311, 84691, 53707, 14999, 12137,
         42667, 25557, 21819, 62793],
    31: [10911593, 322095541, 313084623, 14462637, 161722137, 44233071, 173467277],
}


def mask(vertices):
    return sum(1 << v for v in vertices)


def shift(x, k, p):
    # Bit t in the returned mask is bit (t+k) mod p in the input.
    return (x >> k) | ((x % (1 << k)) << (p - k))


def translation_rep(vertices, p):
    edge = mask(vertices)
    # A minimum can be found among rotations with a set bit in position zero:
    # from any other rotation, shift off its trailing zeros to get a smaller mask.
    return min(shift(edge, k, p) for k in vertices)


def edge_orbits(p):
    representatives = []
    for other in combinations(range(1, p), 4):
        vertices = (0,) + other
        edge = mask(vertices)
        if edge == translation_rep(vertices, p):
            representatives.append((edge, vertices))
    representatives.sort()
    if p * len(representatives) != comb(p, 5):
        raise ValueError('edge orbits do not partition the 5-subsets')
    return representatives


def multiplier_anchors(p, representatives):
    index = {edge: j for j, (edge, _) in enumerate(representatives)}
    seen = set()
    anchors = []
    for j, (_, vertices) in enumerate(representatives):
        if j in seen:
            continue
        anchors.append(j)
        for u in range(1, p):
            image = tuple((u * v) % p for v in vertices)
            seen.add(index[translation_rep(image, p)])
    return anchors


def coloring_roster(p):
    if p == 13:
        # All balanced 6|7 colorings modulo translation of the six red vertices.
        return sorted({translation_rep(red, p) for red in combinations(range(p), 6)})
    roster = {translation_rep(tuple((u * j) % p for j in range(p // 2)), p)
              for u in range(1, p)}
    roster.update(EXTRA_COLORS.get(p, ()))
    if any(red < 0 or red >= 1 << p for red in roster):
        raise ValueError('color outside vertex set')
    return sorted(roster)


def good_colorings(vertices, color_rotations, full):
    # For one color, bit t of all_red (resp. any_red) is set iff every (resp.
    # some) vertex of vertices+t is red. No translate may be all-red or all-blue.
    a, b, c, d, e = vertices
    good = 0
    for j, rot in enumerate(color_rotations):
        all_red = rot[a] & rot[b] & rot[c] & rot[d] & rot[e]
        any_red = rot[a] | rot[b] | rot[c] | rot[d] | rot[e]
        if not all_red and any_red == full:
            good |= 1 << j
    return good


def check_prime(p):
    full = (1 << p) - 1
    roster = coloring_roster(p)
    rotations = [[shift(red, k, p) for k in range(p)] for red in roster]
    k = 65 // p
    checks = 0
    if k == 1:
        # Any single orbit can be relabeled to contain a block with 0 and 1:
        # send two distinct vertices a,b to 0,1 by x -> (x-a)/(b-a) mod p.
        for rest in combinations(range(2, p), 3):
            points = (0, 1) + rest
            if not good_colorings(points, rotations, full):
                raise ValueError((p, points, 'uncovered orbit'))
            checks += 1
    else:
        representatives = edge_orbits(p)
        good = [good_colorings(vertices, rotations, full) for _, vertices in representatives]
        for anchor in multiplier_anchors(p, representatives):
            other = [i for i in range(len(good)) if i != anchor]
            for rest in combinations(other, k - 1):
                possible = good[anchor]
                for i in rest:
                    possible &= good[i]
                if not possible:
                    raise ValueError((p, anchor, rest, 'uncovered orbit family'))
                checks += 1
    return k, len(roster), checks


if __name__ == '__main__':
    print('prime  max_orbits  coloring_roster  families_checked_with_repetition')
    for prime in range(13, 66):
        if all(prime % d for d in range(2, isqrt(prime) + 1)):
            print(prime, *check_prime(prime), flush=True)
