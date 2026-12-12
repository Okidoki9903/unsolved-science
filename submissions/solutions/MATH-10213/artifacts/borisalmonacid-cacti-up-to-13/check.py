"""Checker: complete list of cacti and their labellings.

Usage: python check.py T CACTUS_T.txt LABELS...
Checks that every line is a connected triangular cactus, that no two are isomorphic, that
the total equals OEIS A003081, and that each one has a valid (near-)graceful labelling.
"""
import sys

from generate import canonical_code

# OEIS A003081: number of triangular cacti with t triangles.
A003081 = [1, 1, 1, 2, 4, 8, 19, 48, 126, 355, 1037, 3124, 9676, 30604, 98473, 321572, 1063146]


def is_cactus(triangles, t):
    """Connected, t triangles and 2t+1 vertices: then the triangles form a tree."""
    vertices = {v for x in triangles for v in x}
    if len(triangles) != t or vertices != set(range(2 * t + 1)) or any(len(set(x)) != 3 for x in triangles):
        return False
    seen, rest = set(triangles[0]), list(triangles[1:])
    while rest:
        for x in rest:
            if len(seen & set(x)) >= 1:
                seen |= set(x)
                rest.remove(x)
                break
        else:
            return False
    return True


def is_valid_labelling(triangles, t, labels):
    m = 3 * t
    near = t % 4 in (2, 3)
    top = m + 1 if near else m
    if len(labels) != 2 * t + 1 or len(set(labels)) != len(labels) or any(not 0 <= x <= top for x in labels):
        return False
    differences = sorted(abs(labels[a] - labels[b]) for x in triangles
                         for a, b in ((x[0], x[1]), (x[0], x[2]), (x[1], x[2])))
    if not near:
        return differences == list(range(1, m + 1))
    # Near-graceful allows m or m+1 as the largest difference, but 1..m cannot occur here: in a
    # graph with all degrees even the differences add up to an even number, and 1+...+m is odd.
    return differences == list(range(1, m)) + [m + 1]


def main():
    t = int(sys.argv[1])
    with open(sys.argv[2]) as f:
        cacti = [[tuple(map(int, p.split(","))) for p in line.split()] for line in f if line.strip()]
    assert all(is_cactus(c, t) for c in cacti), "some lines are not triangular cacti"
    assert len({canonical_code(c) for c in cacti}) == len(cacti), "isomorphic cacti are repeated"
    assert len(cacti) == A003081[t], f"total {len(cacti)} != A003081({t}) = {A003081[t]}"
    done = set()
    for path in sys.argv[3:]:
        with open(path) as f:
            for line in f:
                i, rest = line.split(":")
                i = int(i)
                assert 0 <= i < len(cacti), f"index {i} out of range"
                assert is_valid_labelling(cacti[i], t, [int(x) for x in rest.split()]), f"invalid labelling {i}"
                done.add(i)
    assert len(done) == len(cacti), f"{len(cacti) - len(done)} labellings are missing"
    kind = "near-graceful" if t % 4 in (2, 3) else "graceful"
    print(f"t={t}: {len(cacti)} cacti, all {kind}. VERIFIED", flush=True)


if __name__ == "__main__":
    main()
