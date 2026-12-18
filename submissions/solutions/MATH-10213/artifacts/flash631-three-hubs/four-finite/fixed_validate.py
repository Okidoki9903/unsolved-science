"""Verify affine cores with the smallest d petals paid exactly."""
import json
from collections import Counter
from itertools import combinations
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from check import HERE,need,skeleton


def check(key,rec):
    name,os,ws,ds,ns=key.split(',');o,w,d,near=map(int,(os,ws,ds,ns))
    core=skeleton(name);e=len(core)
    R=rec['R'];vals={int(k):v for k,v in rec['labels'].items()}
    base=[t for t in core if not(o in t and sum(q<4 for q in t)==1)]
    need(set(vals)=={v for t in base for v in t} and len(vals)==len(set(vals.values())) and vals[o]==0,'fixed names')
    extras=[tuple(t) for t in rec['extra']]
    need(all(len(t)==3 and t[0] in (0,vals[w]) for t in extras) and sum(t[0]==vals[w] for t in extras)==d,'fixed fan count')
    ts=[tuple(vals[v] for v in t) for t in base]+extras
    need(R%4//2==near and len(ts)==R and R>=e+d,'fixed order')
    occ=Counter(x for t in ts for x in t);need(len(occ)==2*R+1,'outer labels')
    req=Counter(x for t in core for x in t if x<4);req[o]+=R-e-d;req[w]+=d
    need({x:k for x,k in occ.items() if k>1}=={vals[x]:v for x,v in req.items()},'named core')
    lo=min(-vals[int(j)] for j in range(4) if j not in (w,o))
    need(max(q for q in occ if q>=0)<lo and min(occ)>=-(2*R+near),'mark clearance')
    diff=sorted((int((x<0)!=(y<0)),-x-y if (x<0)!=(y<0) else abs(x-y)) for t in ts for x,y in combinations(t,2))
    need(diff==[(0,z) for z in range(1,R+1)]+[(1,z) for z in [*range(1,2*R),2*R+near]],'fixed spectrum')
    return R,vals


def inventory():
    return {tuple([k.split(',')[0]]+list(map(int,k.split(',')[1:]))):check(k,v)
            for k,v in json.loads((HERE/'flex-fixed.json').read_bytes()).items()}
