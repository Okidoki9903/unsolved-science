"""Verify exact spacing in the original scheme and the half-sized list for T=18."""
import contextlib
import gzip
import io
from itertools import combinations_with_replacement
import json
from pathlib import Path
from runpy import run_path

HERE=Path(__file__).resolve().parent
BASE=run_path(str(HERE.parent/'check.py'))
ORIGINAL=run_path(str(HERE/'original_spacing.py'))


def plus(a,b):
    return tuple(x+y for x,y in zip(a,b))


def verify():
    if not __debug__: raise RuntimeError('Use ordinary Python with assertions active.')
    raw=HERE.parent/'placements.json.gz'
    with contextlib.redirect_stdout(io.StringIO()):
        BASE['main']()
        ORIGINAL['main'](raw)
    old=json.loads(gzip.decompress(raw.read_bytes()))
    ext=json.loads((HERE/'extensions.json').read_text())
    t=18
    tail=old['caps'][str(t)]
    g=tail['g']
    regular=BASE['bulk_forms']()
    cap=BASE['cap_forms'](t,g)
    parse=BASE['parse']
    target=BASE['profile_set']
    ordinary={parse(k) for k in tail['profiles']}
    regulars={k:{parse(p) for p in v} for k,v in old['bulk'].items()}
    allreg=regulars['base']|regulars['1']
    assert ordinary==target(18)
    assert not tail['joint']
    assert BASE['sums'](allreg,ordinary)==target(30)
    # Establish the 26-peeling lemma used three times at weights w,w-12,w-24.
    for n in range(26,49): assert BASE['sums'](allreg,target(n-12))==target(n)
    assert 50-24==26 and 11+2*5+3*3*3==48
    assert {(12,0,0,0,0),(0,6,0,0,0),(0,0,4,0,0),(0,0,0,4,0),(0,0,0,0,4)}<=allreg
    tailpart=BASE['symbolic'](next(iter(tail['profiles'].values())),cap)
    parts={name:BASE['symbolic'](next(iter(records.values())),regular) for name,records in old['bulk'].items()}
    forms=[(2*j,a,b,c,(4+g)*j) for j,a,b,c in regular]+[(q,0,0,0,v) for q,v in cap]
    ordinary_cover=set()
    full_cover=set()
    offsets=set(range(7))
    used={}
    for name,group in regulars.items():
        pair={plus(a,b) for a,b in combinations_with_replacement(group,2)}
        ordinary_cover.update(BASE['sums'](pair,ordinary))
        fixed=sorted(parts[name]+[tuple(36+x for x in tri) for tri in tailpart])
        extra,_=BASE['bank'](ext[name],forms,fixed)
        full_cover.update(BASE['sums'](group,extra))
        used[name]=len(extra)
        for p,rows in ext[name].items():
            b,s,d,h,c=parse(p)
            assert b+2*s+3*(d+h+c)==30
            if b==s==c==0: offsets.add(d-4*(name=='base'))
            BASE['literal'](t,tail,old['bulk'],parts,tailpart,name,rows)
    missing=target(42)-ordinary_cover
    assert missing<=full_cover
    assert offsets==set(range(-1,8))
    assert 4*2<=7+1 and 4*3-1>7+1
    return dict(original_schemes_with_exact_L_plus_one=12,
                new_cap=t,terminal_weight=42,total_terminal_profiles=len(target(42)),
                profiles_needing_joint_in_same_bank_pair=len(missing),
                placements_by_bank=used,five_ruler_literal_checks=sum(used.values()),
                three_sequential_removals_from_weight=50,
                large_order_congruence='n=12L+18, L>=5',
                number_of_partitions='1+ceil(L/2)')


if __name__=='__main__': print(json.dumps(verify(),indent=2))
