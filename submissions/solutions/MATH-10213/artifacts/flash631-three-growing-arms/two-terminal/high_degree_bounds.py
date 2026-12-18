"""Independent integer checks of the junction rail and marker inequalities."""

from collections import Counter
import json
from random import Random


def half(j, phase):
    return (j + 1 - phase) // 2


def check(m, e, q, left_count):
    phase = q % 2
    shift = left_count - q // 2
    if e == 2 and shift > 0:
        return Counter()
    b = int(e == -1 and m % 3 == 1)
    beta = int(m % 2 == 0)
    if e == -1:
        ell, start, gap = 2*m-3, m+1+b, 3
        h1 = max(j for j in range(3*m//4-5, 3*m//4+1)
                 if j % 2 == phase and (j+b+1+phase+shift) % 3 == 0)
    else:
        ell, start, gap = (2*m, m+beta, 2) if e == 2 else (2*m-3+e, m, 3)
        h1 = max(j for j in range(7*m//8-1, 7*m//8+1) if j % 2 == phase)
    h2 = max(j for j in range(15*m//16-1, 15*m//16+1) if j % 2 != phase)
    U = start + half(ell, phase) - 1 + shift
    z = U + gap
    delta = shift - int(phase and ell % 2)
    if e == -1:
        x1, y1 = 4*m-1+h1, 8*m-2-h1
        x2, y2 = 6*m+b+1-2*h2+delta, 10*m+b-h2+delta
    elif e == 2:
        x1, y1 = 4*m+2+h1, 8*m+5+2*h1
        x2, y2 = 6*m+beta+3-2*h2+delta, 10*m+beta+6-h2+delta
    else:
        x1, y1 = 4*m+1+h1, 8*m+1+e+2*h1
        x2, y2 = 6*m+2*e-2*h2+delta, 10*m+3*e-h2+delta
    pad = 16+4*q
    assert 4*m+pad <= x2 <= x1 <= 5*m-pad
    assert 4*(x2+2) <= 17*m-4*q-8 and 37*m+8*q+32 <= 8*(x1-2)
    assert 9*m+4 < y2 < 10*m-q-4
    assert 9*m+pad-1 > 9*m+4 and 10*m-pad+2 < 10*m-q-4
    assert U < z <= 2*m+3+q and (e != 2 or z < 2*m+3)
    assert U+6*m+{-1: 1, 0: 2, 1: 4, 2: 5}[e] < 9*m-2
    tally = Counter(parameter_cases=1)
    if e != -1:
        assert y2 < y1 < 10*m-q-4
    else:
        assert 5*m+b+(3*m+1)//2+q < y1
        assert all((5*m+b+1+shift+j+half(j, phase)-y1) % 3 for j in (m,m+1))
        j = 7*m//4
        assert 5*m+b+1+shift+j+half(j, phase) > y1
    if b:
        j = m//2
        assert 5*m+1+(3*j+1)//2+q < 6*m+1
        assert 5*m+1+shift+(h1+1)+half(h1+1,1-phase)-1 > 6*m+1
        for j in range(2*(m-shift)//3-2, 2*(m-shift)//3+3):
            if j+half(j, phase) != m-shift:
                continue
            low = start+half(j,phase)+shift+4*m-1-2*j
            assert m//2 < j < h1 and low == 6*m+1-3*j
            assert low % 3 == (4*m) % 3
            assert all((4*m-1-3*i//2-low) % 3 for i in (1,2))
            assert 4*m-2*q <= low < 4*m+pad-1
            assert low not in (4*m-1,5*m-1,3*m+1,z,y1,y2)
            tally["repair_checks"] += 1
            if shift < 0:
                tally["negative_shift_repairs"] += 1
    if e != 2 and not b:
        width = 5*m + (0 if e == -1 else 1+2*e)
        for marker in (y1,y2):
            assert not (74*m-8*q-24 <= 8*marker <= 77*m+8*q+48)
            assert not (73*m-8*q-16 <= 8*marker <= 73*m+8*q+80)
            assert all(x+width-1 != marker and x+width != marker for x in (x1,x2))
    return tally


def check_schedules():
    rng = Random(289)
    for _ in range(512):
        m = rng.randrange(4000,20000)
        j = m//4+3
        moves = {}
        for _ in range(rng.randrange(1,6)):
            a = j+rng.randrange(4)
            r = rng.randrange(1,13)
            right = (a-len(moves)) % 2 == 0
            moves.update({k:right for k in range(a+1,a+r+1)})
            j = a+r+3
        first = min(moves)-1
        left = first//2
        total_extra = extra_left = 0
        for j in range(first,max(moves)+7):
            if j in moves:
                right = moves[j]
                total_extra += 1
                extra_left += not right
            else:
                right = (j-total_extra) % 2 == 0
            left += not right
            assert left == (j-total_extra+1)//2+extra_left
    return 512


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that all arithmetic checks execute.")
    counts = Counter()
    for q in (1,2,3,4,5,6,7,8,9,11,16,17,28,31,64,127,128,1023):
        for left_count in range(q+1):
            for e in (-1,0,1,2):
                for offset in range(12):
                    m = 1024*(q+1)+216+offset
                    counts.update(check(m,e,q,left_count))
    counts["rail_schedules"] = check_schedules()
    print(json.dumps(counts,sort_keys=True))
