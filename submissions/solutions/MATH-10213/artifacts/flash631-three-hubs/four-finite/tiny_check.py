"""Check the alternate constant gaps and rebuild the named tiny-hole parameter table."""
from collections import Counter
from itertools import permutations,combinations
import json
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from check import HERE,need,skeleton


def ingest(irregular=False):
    reg={}
    for key,rec in json.loads((HERE/('irreg-holes.json' if irregular else 'tiny-seeds.json')).read_bytes()).items():
        name,*fs=key.split(',')
        if irregular:
            o,s,near=map(int,fs);i,j,k=sorted(set(range(4))-{o},key=lambda z:-rec['labels'][str(z)])
        else:o,i,j,k,s,near=map(int,fs)
        lab={int(a):v for a,v in rec['labels'].items()};R=rec['R']
        base=skeleton(name);e=len(base)
        fixed=[tri for tri in base if not(o in tri and sum(v<4 for v in tri)==1)]
        tris=[tuple(lab[v] for v in tri) for tri in fixed]+[tuple(t) for t in rec['extra']]
        need(set(lab)=={x for t in fixed for x in t} and len(lab)==len(set(lab.values())) and lab[o]==0,'old labels')
        need(R>=e and len(tris)==R and all(len(t)==3 and t[0]==0 for t in rec['extra']),'seed order')
        occ=Counter(x for t in tris for x in t);need(len(occ)==2*R+1,'private vertices')
        req=Counter(x for t in base for x in t if x<4);req[o]+=R-e
        need({x:v for x,v in occ.items() if v>1}=={lab[x]:v for x,v in req.items()},'cut positions')
        U,V,W=(-lab[z] for z in (i,j,k))
        need(max(q for q in occ if q>=0)<U<V<W<=2*R+near and (irregular or U%2==V%2==W%2) and min(occ)>=-(2*R+near),'offsets')
        gaps=sorted((int((a<0)!=(b<0)),-a-b if (a<0)!=(b<0) else abs(a-b)) for t in tris for a,b in combinations(t,2))
        if irregular:
            hole=rec['hole'];need(len(hole)==s and sorted(q for pair in hole for q in pair)==list(range(1,2*s+1)),'irregular hole')
            H={y-x for x,y in hole};need(len(H)==s and all(1<=h<=R+s for h in H),'irregular hole gaps')
        else:H={1} if s==1 else {1,3}
        basegaps=set(range(1,s+R+1))-H
        expect=[(0,v) for v in sorted(basegaps)]+[(1,v) for v in [*range(1,2*R),2*R+near]]
        need(gaps==expect,'tiny-hole affine bands')
        cuts=[{q for q in t if q<4} for t in base]
        for p in permutations(range(4)):
            if any({p[v] for v in t} not in cuts for t in cuts):continue
            reg[name,p[o],p[i],p[j],p[k],s,near]=(R,W-U,(U,V,W),rec.get("hole",[])) if irregular else (R,W-U,(U,V,W))
    return reg
