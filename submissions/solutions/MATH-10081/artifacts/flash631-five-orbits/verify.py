"""Check coverage of the three red blocks, then all remaining edge orbits."""

import ctypes as ct
from hashlib import sha256
from itertools import permutations, product
from pathlib import Path
import sys

from extend43 import GROUPS, X_BLOCKS, _multiplication, verify

REPS = {
    "C8": (
        0x17e8b8282828,
    ),
    "Q8": (
        0xe52833f00a50, 0xe52833f00a5a,
    ),
    "C4xC2": (
        0xd9619db040b0, 0xd96195b040b0, 0xd9619db040a0, 0xc9211fb040aa,
        0xa9349bb040a0, 0x9cda0610aaaa, 0x9cda0650aaaa, 0x9cda06500aaa,
        0x9cda06100aaa, 0xcbe946100a0a, 0xa36a590a0a0a,
    ),
    "E": (
        0xb23e56a08208, 0xba6c5b200814, 0xba6c5b240814, 0xba6c5b200810,
        0xba6c4b200814,
    ),
    "D8": (
        0xd184e33a048a, 0xd184e33a04d0, 0xd184e36a048a, 0xd184e36a04d0,
        0xd184e36a148a, 0xd184e36a108a, 0xe49ed5506080, 0xe49ed5106080,
        0xe41ed5506080, 0xc784879a20ca, 0xe982973a10ca, 0x6b02679a803a,
        0x3a50a33a0aca, 0x87ecb850c080, 0x87ecb840c080, 0xa7ecb8404080,
        0xa6ecb9404040, 0xa7ecb84040a0, 0xa7e8b84040a0, 0xb6ecdc208080,
    ),
}

COUNTS = (256, 9216, 25088, 225792, 49664)
CHARACTERS = (2, 4, 4, 8, 4)


def relabelings(m):
    # Three generators suffice for right translations in each block.
    for block, h in product(range(3), (1, 2, 4)):
        yield [(i, m[x][h] if i == block else x) for i in range(3) for x in range(8)]
    for swap in ((1, 0, 2), (0, 2, 1)):
        yield [(swap[i], x) for i in range(3) for x in range(8)]

    # Generate a subgroup of the simultaneous automorphisms. Checking
    # coverage below means we need not assume this is the entire group.
    known = {tuple(range(8))}
    generators = []
    for p in permutations(range(1, 8)):
        a = (0,) + p
        if a in known or any(a[m[x][y]] != m[a[x]][a[y]] for x, y in product(range(8), repeat=2)):
            continue
        yield [(i, a[x]) for i in range(3) for x in range(8)]
        generators.append(a)
        while True:
            size = len(known)
            known.update(tuple(g[x] for x in f) for f in tuple(known) for g in generators)
            if len(known) == size:
                break


def byte_tables(m, action):
    # A red bit for (i, identity) -- (j, x) moves to the orbit of
    # (k, a) -- (l, b), indexed by a^{-1} b in block pair (k, l).
    for i, j in X_BLOCKS:
        bits = []
        for x in range(8):
            (k, a), (l, b) = action[8*i], action[8*j+x]
            if k > l:
                k, l, a, b = l, k, b, a
            offset = m[m[a].index(0)][b]
            bits.append(1 << (8*X_BLOCKS.index((k, l)) + offset))
        if len(set(bits)) != 8:
            raise RuntimeError("invalid permutation of mask bits")
        yield [sum(bit for j, bit in enumerate(bits) if mask >> j & 1) for mask in range(256)]


def check_cover(group, models):
    table = _multiplication(group)
    moves = [tuple(byte_tables(table, action)) for action in relabelings(table)]
    for rep in REPS[group]:
        models.remove(rep)
        todo = [rep]
        while todo:
            a, b, c, d, e, f = todo.pop().to_bytes(6, "little")
            for r, s, t, u, v, w in moves:
                image = r[a] | s[b] | t[c] | u[d] | v[e] | w[f]
                if image in models:
                    models.remove(image)
                    todo.append(image)
    if models:
        raise RuntimeError(f"{len(models)} uncovered colorings for {group}")


def main():
    library = "check24.dll" if sys.platform == "win32" else "check24.so"
    enumerate24 = ct.CDLL(str(Path(__file__).resolve().with_name(library))).enumerate24
    enumerate24.argtypes = (ct.c_int, ct.POINTER(ct.c_uint64), ct.c_int)
    enumerate24.restype = ct.c_longlong
    total = 0
    for i, name in enumerate(GROUPS):
        n = COUNTS[i]
        array = (ct.c_uint64*n)()
        if enumerate24(i, array, n) != n or len(set(array)) != n:
            raise RuntimeError(f"unexpected number of distinct colorings for {name}")
        digest = sha256(b"".join(x.to_bytes(6, "little") for x in sorted(array))).hexdigest()
        check_cover(name, set(array))
        print(name, n, len(REPS[name]), digest, flush=True)
        cases = verify(name, REPS[name])
        if len(cases) != CHARACTERS[i]:
            raise RuntimeError(f"unexpected number of characters for {name}")
        for case in cases:
            print(name, case, flush=True)
        total += sum(case.rup_steps for case in cases)
    print("Verified", sum(COUNTS), "colorings,", sum(CHARACTERS), "actions,", total, "RUP steps")


if __name__ == "__main__":
    main()
