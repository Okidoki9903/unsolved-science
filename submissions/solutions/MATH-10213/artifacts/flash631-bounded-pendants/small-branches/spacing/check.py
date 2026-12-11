"""Check the smaller fixed lists for all certified residues against the original archive."""
from argparse import ArgumentParser
from collections import Counter
import contextlib
import gzip
import io
from itertools import combinations,combinations_with_replacement
import json
from pathlib import Path
from runpy import run_path

HERE=Path(__file__).resolve().parent


def find_base():
    for path in (HERE.parent,HERE.parents[1]/'cactus-all-short-rulers'/'release'):
        if (path/'placements.json.gz').exists(): return path
    raise FileNotFoundError('Provide the directory containing the original check.py and placements.json.gz.')


def plus(a,b):
    return tuple(x+y for x,y in zip(a,b))


def standard_rows(cap,regular,g,letters):
    r=len(letters)
    forms=[]
    for i in range(r):
        for j,a,b,c in regular:
            forms.append((2*j,*([0]*3*i),a,b,c,*([0]*3*(r-1-i)),j*(4+g)))
    return forms+[(q,*([0]*3*r),v) for q,v in cap]


def literal(rows,t,entry,letters,part,base,aggregate):
    table=aggregate['bulk']; rulers=base['RULERS']; L=len(rulers); m=6*L; n=12*L+t
    K=2*m+4+entry['g']
    alphabets=[]
    for rr in rulers:
        a,b,c=(y-x for x,y in zip(rr,rr[1:]))
        gaps=(a,b,c,a+b,b+c,a+b+c)
        alphabets.append([0,*(j*K+s*x for j,s in base['LAYERS'] for x in gaps)])
    tail=[q*m+v for q,v in base['cap_forms'](t,entry['g'])]
    letterlist=[*letters,*(['base','1','base','1','base'][:L-len(letters)])]
    jointmarks=[0,*[x for a in alphabets[:len(letters)] for x in a[1:]],*tail]
    full=[[jointmarks[z] for z in tr] for tr in rows]
    targetshape=base['profile'](rows)
    for i in range(len(letters),L):
        bank=letterlist[i]
        k='0,0,4,0,0' if bank=='base' else '0,0,0,4,0'
        full.extend([alphabets[i][z] for z in tr] for tr in table[bank][k])
        targetshape=plus(targetshape,base['parse'](k))
    assert len(full)==n and base['profile'](full)==targetshape
    actual=sorted(tuple(sorted(abs(y-x) for x,y in combinations(row,2))) for row in full)
    expected=[tuple(sorted(jointmarks[z] for z in tr)) for tr in part]
    for i in range(len(letters),L):
        p=base['symbolic'](next(iter(table[letterlist[i]].values())),base['bulk_forms']())
        expected.extend(tuple(sorted(alphabets[i][z] for z in tr)) for tr in p)
    assert actual==sorted(expected)
    assert sorted(x for tr in actual for x in tr)==sorted(base['target'](n))
    assert {x for tr in full for x in tr if x}<=base['target'](n)


def main(basepath):
    if not __debug__: raise RuntimeError('Use Python without -O.')
    base=run_path(str(basepath/'check.py'))
    archive=basepath/'placements.json.gz'
    original=run_path(str(HERE/'original_spacing.py'))
    with contextlib.redirect_stdout(io.StringIO()):
        base['main']()
        original['main'](archive)
    data=json.loads(gzip.decompress(archive.read_bytes()))
    additions=json.loads(gzip.decompress((HERE/'extensions.json.gz').read_bytes()))
    reg=base['bulk_forms']()
    menus={k:{base['parse'](p) for p in v} for k,v in data['bulk'].items()}
    parts={k:base['symbolic'](next(iter(v.values())),reg) for k,v in data['bulk'].items()}
    allreg=menus['base']|menus['1']
    assert 26+24==50 and 48+min(base['SIZES'])>=50
    assert 11+2*5+3*3*3==48
    for n in range(26,49): assert base['sums'](allreg,base['profile_set'](n-12))==base['profile_set'](n)
    finished=[];stats={};checks=0
    for t in base['SIZES']:
        entry=data['caps'][str(t)]; extra=additions[str(t)]; g=entry['g'];r=t%3
        cap=base['cap_forms'](t,g)
        cpart=base['symbolic'](next(iter(entry['profiles'].values())),cap)
        capcases={base['parse'](p) for p in entry['profiles']}
        before=set();supp=set();number=0
        offsets=set(range(t//3+1))
        exceptional_small=(0,int(t in (5,8)))
        exceptional_offsets=set(range((t-2*exceptional_small[1])//3+1))
        for name,menu in menus.items():
            ps={plus(p,q) for p,q in combinations_with_replacement(menu,2)}
            before.update(base['sums'](ps,capcases))
            joint={base['parse'](k) for k in entry['joint'].get(name,{})}
            before.update(base['sums'](menu,joint))
            offsets.update(p[2]-4*(name=='base') for p in joint if p[0]==r and p[1]==p[4]==0)
            if t in (5,8,9): exceptional_offsets.update(p[2]-4*(name=='base') for p in joint if p[:2]==exceptional_small and p[4]==0)
            for k,records in extra['new'].get(name,{}).items():
                amt=int(k);assert amt in (1,2)
                letters=[name]*amt
                forms=standard_rows(cap,reg,g,letters)
                part=sorted([tuple(36*i+z for z in tr) for i in range(amt) for tr in parts[name]]
                            +[tuple(36*amt+z for z in tr) for tr in cpart])
                good,_=base['bank'](records,forms,part)
                offsets.update(p[2]-4*amt*(name=='base') for p in good if p[0]==r and p[1]==p[4]==0)
                if t in (5,8,9): exceptional_offsets.update(p[2]-4*amt*(name=='base') for p in good if p[:2]==exceptional_small and p[4]==0)
                supp.update(good if amt==2 else base['sums'](menu,good))
                for rows in records.values():literal(rows,t,entry,letters,part,base,data)
                number+=len(records)
        allp=base['profile_set'](t+24)
        assert len(allp-before)==extra['initial_gaps']
        missing=allp-(before|supp)
        assert missing==set(map(tuple,extra['uncovered']))
        if not missing:
            finished.append(t)
            assert min(offsets)>-4 and max(offsets)<t//3+4
            assert max(offsets)-min(offsets)+1==len(offsets)==8
        else:
            assert t in (5,8,9)
            assert exceptional_offsets==set(range(-2,5 if t==9 else 4))
            assert {e for e in exceptional_offsets if (e-1)%4==0}=={1}
        checks+=number
        stats[t]=dict(weight=t+24,profiles=len(allp),new_placements=number,
                      uncovered=[list(x) for x in sorted(missing)],sparse_offsets=sorted(offsets),
                      exact_menu_minimum='L+1' if missing else '1+ceil(L/2)')
    assert 18 in finished
    print(json.dumps(dict(complete_cap_sizes=finished,fully_reconstructed_new_placements=checks,
                          terminal_checks=stats),indent=2))


if __name__=='__main__':
    parser=ArgumentParser()
    parser.add_argument('--base-dir',type=Path)
    args=parser.parse_args()
    main(args.base_dir or find_base())
