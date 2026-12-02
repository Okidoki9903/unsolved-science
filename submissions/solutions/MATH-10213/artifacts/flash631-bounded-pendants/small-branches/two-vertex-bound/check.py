"""Check the two-vertex obstruction on all twelve folded cap alphabets."""

from itertools import combinations, product
import json


CAPS = ((5,1),(8,5),(9,5),(10,5),(11,7),(12,7),(13,9),(14,9),
        (15,11),(16,11),(18,13),(19,13))
LAYERS = ((0,1),(1,-1),(1,1),(2,-1),(2,1),(3,-1))
GAPS = ((1,0,0),(0,1,0),(0,0,1),(1,1,0),(0,1,1),(1,1,1))


def plus(x,y,sign=1):
    return tuple(a+sign*b for a,b in zip(x,y))


def times(x,k):
    return tuple(k*a for a in x)


def scalar(constant=0,m=0):
    return (constant,m,0,0,0,0,0,0,0,0,0)


def cap_forms(t,g):
    a=4+g
    result = [scalar(1),scalar(2)]
    for j in range(3):
        result.extend(scalar(b,2*j+1) for b in range(j*a+3,(j+1)*a-2))
        if j<2:
            result.extend(scalar((j+1)*a+i,2*j+2) for i in range(-2,3))
    last=3*a-3
    result.extend(scalar(b,6) for b in range(last+1,3*t))
    final=3*t+int(t%4 in (2,3))
    if last<final:
        result.append(scalar(final,6))
    assert len(result)==len(set(result))==3*t
    return set(result)


def ruler(K,i):
    gaps=[(*([0]*(2+3*i)),*x,*([0]*(6-3*i))) for x in GAPS]
    return [plus(times(K,j),x,sign) for j,sign in LAYERS for x in gaps]


def verify(t,g):
    zero=scalar()
    K=scalar(4+g,2)
    H=times(K,3)
    regular=[ruler(K,i) for i in range(3)]
    cap=cap_forms(t,g)
    all_marks={zero,*cap,*(x for group in regular for x in group)}
    assert len(all_marks)==1+3*t+108
    forced=[[row[k] for k in (29,30,31,32)] for row in regular]
    for f in forced[0]:
        # Both signs are covered by taking x through the whole alphabet.
        pairs={frozenset((x,plus(x,f))) for x in all_marks if plus(x,f) in all_marks}
        expected={frozenset((zero,f))}
        if H in all_marks:
            expected.add(frozenset((H,plus(H,f,-1))))
        assert pairs==expected
    for a,b in [*combinations(forced[0],2),*product(forced[0],forced[1])]:
        # Any third edge in one triangle must be a sum or absolute difference.
        assert all(plus(times(a,i),times(b,j)) not in all_marks
                   for i,j in product((-1,1),repeat=2))
    return H in cap


def check_local_tightness():
    # Four middle-rooted paths of three triangles on a single regular ruler.
    # Indices are zero for the hub and 1,...,36 in layer-major, then gap order.
    rows=TIGHT_WITNESS
    K=scalar(9,2)
    marks=[scalar(),*ruler(K,0)]
    edges=[]
    for t in rows:
        for a,b in combinations(t,2):
            raw=plus(marks[a],marks[b],-1)
            choices=[x for x in (raw,times(raw,-1)) if x in marks[1:]]
            assert len(choices)==1
            edges.append(choices[0])
    assert len(rows)==12 and sum(0 in t for t in rows)==4
    assert len(set(v for t in rows for v in t))==25
    assert sorted(edges)==sorted(marks[1:])


TIGHT_WITNESS=[[0, 17, 31], [6, 17, 27], [10, 36, 31], [0, 23, 33], [8, 23, 25], [4, 26, 33], [0, 29, 30], [7, 14, 29], [3, 5, 30], [0, 35, 32], [9, 24, 35], [1, 11, 32]]


def main():
    if not __debug__:
        raise RuntimeError("Run without -O to enable certificate checks.")
    available={t:verify(t,g) for t,g in CAPS}
    check_local_tightness()
    bounds={}
    for t in (8,12,16):
        s=t//4
        other=3 if available[t] else 0
        end=2 if available[t] else 0
        bounds[t]={"largest_L_any_four_block_arm":s+other,
                   "largest_n_any_four_block_arm":12*(s+other)+t,
                   "largest_L_end_rooted_path":s+end,
                   "largest_n_end_rooted_path":12*(s+end)+t}
    print(json.dumps({"cap_sizes":len(CAPS),"caps_containing_3K":[t for t,v in available.items() if v],
                      "forced_marks_per_ruler":4,"same_ruler_pairs":6,"different_ruler_pairs":16,
                      "local_minimum_hub_triangles":4,"necessary_bounds":bounds},indent=2))


if __name__=="__main__":
    main()
