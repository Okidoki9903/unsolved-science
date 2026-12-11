"""Check both GF(2) row constructions on literal mirror assignments."""

from itertools import product
from random import Random
import json


def mirror(bits, n):
    return sum(1 << (2*n-1-i) for i in range(n) if bits & (1 << i))


def check_profile(states, exhaustive):
    n, L = len(states), 2*len(states)
    # Slots are free, 00, 01, 10, 11 in the left-to-right order of the ends.
    mirror_slots = [i for i, state in enumerate(states) if state == 0]
    free = sum(1 << i for i in mirror_slots)
    diff = sum(1 << i for i, state in enumerate(states) if state in (2,3))
    equal = ((1 << n)-1)^diff
    fixed = (sum(1 << i for i, state in enumerate(states) if state in (3,4)) |
             mirror(sum(1 << i for i, state in enumerate(states) if state in (2,4)),n))
    err = diff|mirror(diff,n)
    if exhaustive:
        values = [sum(1 << i for i, x in zip(mirror_slots, assignment) if x)
                  for assignment in product((0,1), repeat=len(mirror_slots))]
    else:
        values = [0, free, free & 0xAAAAAAAAAAAAAAAA] + [1 << i for i in mirror_slots]
    literal = [(value, fixed|value|mirror(value,n)) for value in values]

    for d in range(1,L):
        self_pair = (1 << ((L-1-d)//2)) if d%2 else 0
        closed = free & ((err >> d)^(err << d)^((1 << min(d,L-d))-1)^self_pair)
        reflected = 0
        for i in range((L-d)//2):
            j = i+d
            pair = (1 << min(i,L-1-i))|(1 << min(j,L-1-j))
            if equal & pair == pair:
                reflected ^= pair
        if closed != reflected & free:
            raise ValueError(f'different parity masks at n={n}, d={d}, slots={states}')
        constant = ((fixed >> d)&~fixed).bit_count()
        for x, word in literal:
            actual = ((word >> d)&~word).bit_count()
            if (actual ^ constant ^ (x&closed).bit_count()) & 1:
                raise ValueError(f'literal parity mismatch at n={n}, d={d}, slots={states}, x={x}')
    return len(literal)*(L-1)


if __name__ == '__main__':
    rng = Random(63024)
    profiles = checks = 0
    for n in range(1,6):
        for states in product(range(5), repeat=n):
            checks += check_profile(states, exhaustive=True)
            profiles += 1
    for n in (17,31,62,63):
        structured = [[0]*n, [0]*(n-1)+[4], [2]+[0]*(n-1), [i%5 for i in range(n)]]
        samples = structured + [[rng.randrange(5) for _ in range(n)] for _ in range(24)]
        for states in samples:
            checks += check_profile(states, exhaustive=False)
            profiles += 1
    print(json.dumps(dict(profiles=profiles,literalLagParities=checks,seed=63024)))
