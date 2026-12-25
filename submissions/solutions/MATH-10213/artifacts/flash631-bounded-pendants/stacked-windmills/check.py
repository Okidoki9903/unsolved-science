"""Replay stacked windmill placements and the finite arithmetic in the allocation proof."""
from collections import Counter
from itertools import combinations
import json
from pathlib import Path
from runpy import run_path


HERE=Path(__file__).resolve().parent
BASE=run_path(str(HERE.parent/'mixed-windmills/check.py'))
C=(5,8,9,10,11,12,13,14,15,16,18,19)


def profiles(t):
    return {(s,d,p) for p in range(t//3+1) for d in range((t-3*p)//3+1)
            for s in range((t-3*p-3*d)//2+1)}


def read(name):
    return json.loads((HERE/f'{name}.json').read_text(encoding='utf-8'))


def decode(key):
    return tuple(map(int,key.split(',')))


def shape(rows):
    center=[r for r in rows if 0 in r]
    tips=[v for r in center for v in r if v]
    assert len(set(tips))==len(tips)==2*len(center)
    counts=Counter()
    private=set()
    for r in rows:
        assert len(r)==len(set(r))==3
        if 0 in r: continue
        joints,leaves=set(r)&set(tips),set(r)-set(tips)
        assert len(joints)==1 and len(leaves)==2 and not private & leaves
        counts.update(joints)
        private.update(leaves)
    kinds=Counter(tuple(sorted(counts[v] for v in r if v)) for r in center)
    assert kinds.keys()<={(0,0),(0,1),(0,2),(1,1)}
    assert len(tips)+len(private)==2*len(rows)
    return kinds[0,1],kinds[1,1],kinds[0,2]


def check_group(t,forms,cases):
    part=None
    for key,rows in cases.items():
        assert len(rows)==t and shape(rows)==decode(key)
        signature=BASE['symbolic'](rows,forms)
        if part is None: part=signature
        assert part==signature
    return len(cases)


def remainders(n,menu):
    smaller=profiles(n-12)
    covered={tuple(x+y for x,y in zip(q,r)) for q in menu for r in smaller}
    return profiles(n)-covered


def literal_special(t,g,rows,bulk):
    rulers=BASE['RULERS']
    m=6*len(rulers)
    K=2*m+4+g
    n=2*m+t
    assert sorted(y-x for row in rulers for x,y in combinations(row,2))==list(range(3,m+3))
    all_rows=[]
    qtail=shape(rows)
    qfull=list(qtail)
    for i,rr in enumerate(rulers):
        a,b,c=(y-x for x,y in zip(rr,rr[1:]))
        gaps=(a,b,c,a+b,b+c,a+b+c)
        marks=[0,*(j*K+sgn*z for j,sgn in BASE['LAYERS'] for z in gaps)]
        key=('0,0,4','0,4,0','6,0,0','0,0,0','1,1,1')[i]
        for j,num in enumerate(decode(key)): qfull[j]+=num
        all_rows.extend(tuple(marks[v] for v in tr) for tr in bulk[key])
    marks=[0,*(q*m+b for q,b in BASE['cap_forms'](t,g))]
    all_rows.extend(tuple(marks[v] for v in tr) for tr in rows)
    assert len(all_rows)==n and shape(all_rows)==tuple(qfull)
    assert max(max(row) for row in all_rows)<=max(BASE['target'](n))
    assert sorted(abs(x-y) for row in all_rows for x,y in combinations(row,2))==sorted(BASE['target'](n))


def main():
    if not __debug__: raise RuntimeError('Run without -O to enable certificate checks')
    menu=read('bulk-menu')['menu']
    sizes=[check_group(12,BASE['bulk_forms'](),v) for v in menu.values()]
    bulk={key:rows for pack in menu.values() for key,rows in pack.items()}
    accepted={decode(k) for k in bulk}
    assert profiles(12)-accepted=={(0,i,4-i) for i in (1,2,3)}
    caps={}
    for t in C:
        data=read(t)
        assert set(map(decode,data['profiles']))==profiles(t)
        caps[t]=check_group(t,BASE['cap_forms'](t,data['g']),data['profiles'])
    assert sorted(t%12 for t in C)==list(range(12))
    tails=read('tails')
    count=0
    for cap in C:
        t=12+cap
        missing=remainders(t,accepted)
        cases=tails.get(str(t),{})
        assert set(map(decode,cases))==missing
        for key,case in cases.items():
            rows,g=case['triangles'],case['g']
            forms=BASE['cap_forms'](t,g)
            assert check_group(t,forms,{key:rows})==1
            literal_special(t,g,rows,bulk)
            count+=1
    for t in range(23,40): assert not remainders(t,accepted)
    assert 11+2*5+3*3+3*3==39
    assert {(0,0,0),(6,0,0),(0,4,0),(0,0,4)}<=accepted
    pair={decode(k) for n in ('base','1') for k in menu[n]}
    original={decode(k) for k in menu['base']}
    assert len(pair)==35
    assert {(0,0,0),(6,0,0),(0,4,0),(0,0,4)}<=pair
    assert (0,4,0) in original
    for t in (21,*range(23,40)): assert not remainders(t,pair)
    preferred=sorted(set(C)-{5,8,10}|{17,20,22})
    assert sorted(t%12 for t in preferred)==list(range(12))
    assert max(48+t for t in preferred)==70
    compact={}
    for ts,entry in read('compact-tails').items():
        t=int(ts)
        cases=entry['profiles']
        compact[t]=check_group(t,BASE['cap_forms'](t,entry['g']),cases)
        missing=profiles(t)-set(map(decode,cases))
        assert all(d>=4 for s,d,p in missing)
        assert missing.isdisjoint(remainders(t,original))
    assert set(compact)=={17,20,22}
    assert all((k,0,2) in original for k in (0,1,2))
    assert all((s,d,0) in original for s,d,p in profiles(12) if not p)
    for t in range(14,31):
        assert not {q for q in remainders(t,original) if q[2]==0}
    assert 11+2*5+3*3==30 and min(C)-3>=2 and max(48+t for t in C)==67
    print(json.dumps(dict(bulk_menu_partition_profiles=sizes,bulk_union=len(accepted),ordinary_caps=caps,
                          special_tail_profiles=count,allocation_finite_interval=[23,39],
                          literal_special_checks=count,canonical_pair_profiles=len(pair),
                          preferred_caps=preferred,alternative_rooted_caps=compact,
                          all_residues_with_at_least_five_rulers_from=71),indent=2))


if __name__=='__main__': main()
