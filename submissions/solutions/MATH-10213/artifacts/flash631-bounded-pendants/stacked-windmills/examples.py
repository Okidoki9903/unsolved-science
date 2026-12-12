"""Check seven whole-graph examples at order 77, including the cap fallback."""
import gzip
from itertools import combinations
import json
from pathlib import Path
from runpy import run_path

HERE = Path(__file__).resolve().parent
CHECK = run_path(str(HERE / 'check.py'))
BASE = CHECK['BASE']
RULERS6 = ((0,3,28,33), (0,4,24,36), (0,6,22,35),
           (0,7,21,38), (0,8,23,34), (0,10,19,37))


def build(rulers, cap_size, gap, groups, cap_rows, expected):
    L = len(rulers)
    m = 6 * L
    K = 2 * m + 4 + gap
    n = 12 * L + cap_size
    assert n == 77 and len(groups) == L
    assert sorted(y-x for ruler in rulers for x,y in combinations(ruler,2)) == list(range(3,m+3))
    all_rows = []
    all_marks = []
    for ruler, rows in zip(rulers, groups):
        a,b,c = (y-x for x,y in zip(ruler,ruler[1:]))
        gaps = (a,b,c,a+b,b+c,a+b+c)
        marks = [0, *(j*K+sign*z for j,sign in BASE['LAYERS'] for z in gaps)]
        all_marks.extend(marks[1:])
        all_rows.extend(tuple(marks[v] for v in row) for row in rows)
    marks = [0, *(q*m+b for q,b in BASE['cap_forms'](cap_size,gap))]
    all_marks.extend(marks[1:])
    all_rows.extend(tuple(marks[v] for v in row) for row in cap_rows)
    assert sorted(all_marks) == sorted(BASE['target'](n))
    assert len(all_rows) == n and CHECK['shape'](all_rows) == expected
    partition = tuple(sorted(tuple(sorted(abs(x-y) for x,y in combinations(row,2))) for row in all_rows))
    assert sorted(x for row in partition for x in row) == sorted(BASE['target'](n))
    return partition


def main():
    if not __debug__:
        raise RuntimeError('Run without -O to enable certificate checks')
    menu = CHECK['read']('bulk-menu')['menu']
    compact = CHECK['read']('compact-tails')['17']
    ordinary = []
    for k in range(6):
        groups = [menu['base']['0,4,0']]*k + [menu['1']['0,0,4']]*(5-k)
        ordinary.append(build(BASE['RULERS'], 17, compact['g'], groups,
                              compact['profiles']['0,0,0'], (0,4*k,4*(5-k))))
    cap = CHECK['read']('5')
    fallback = build(RULERS6, 5, cap['g'], [menu['base']['0,4,0']]*6,
                     cap['profiles']['1,1,0'], (1,25,0))
    assert len(set(ordinary + [fallback])) == 7
    stacks = json.loads(gzip.decompress((HERE / 'finite/stacks.json.gz').read_bytes()))
    split = json.loads(gzip.decompress((HERE.parent / 'mixed-windmills/finite/finite.json.gz').read_bytes()))
    for n in range(3, 68):
        assert stacks[str(n)]['triples'] == split[str(n)]['triples']
    print(json.dumps({'order':77, 'ordinary_partitions':len(ordinary),
                      'fallback_partitions':1, 'distinct_partitions':7,
                      'fallback_profile_s_d_p':[1,25,0],
                      'matched_finite_partitions_orders':[3,67]}, indent=2))


if __name__ == '__main__':
    main()
