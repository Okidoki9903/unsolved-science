"""Four independent fan sizes using three ordered, same-parity high vertices."""
import json
import sys
from collections import Counter
from itertools import combinations, permutations
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from check import HERE,skeleton,seed,need,double,langford_ok


def registry():
    data=json.loads((HERE/'ordered-four.json').read_bytes())
    layouts={}
    for key,rec in data.items():
        name,*rest=key.split(',')
        o,i,j,k,near=map(int,rest)
        blocks,lab,R,U,V=seed((name,o,i,j),rec)
        e=len(skeleton(name));W=-lab[k]
        need(0<U<V<W<=2*R+int(R%4>=2) and U%2==V%2==W%2,'ordered high offsets')
        need(int(R%4>=2)==near,'order type')
        cuts=[{v for v in t if v<4} for t in skeleton(name)]
        for p in permutations(range(4)):
            if all({p[v] for v in a} in cuts for a in cuts):
                layouts[name,p[o],p[i],p[j],p[k],near]=(key,rec,e,R,W-U)
    expected={(name,*hs,near) for name in ('path','star','mixed')
              for hs in permutations(range(4)) if not(name=='mixed' and hs[0]==3)
              for near in (0,1)}
    need(set(layouts)==expected and len(data)==50,'complete canonical offset inventory')
    return layouts


def parameter(R,e,delta,m,rem):
    for s in range(0,m+1,4):
        if (1+2*s-rem)%3:continue
        if (s>=2*R+1 and 2*s>delta and s+m-1-2*e>=6*delta and
            4*m+e>=max(9*R+5*s+4,6*delta+1+2*s)):
            return s


def selection(layouts,name,sorted_hubs,near,rem,m):
    for o in sorted_hubs[:2]:
        i=sorted_hubs[-1]
        for j,k in permutations(set(range(4))-{o,i}):
            layout=layouts.get((name,o,i,j,k,near))
            if layout:
                key,rec,e,R,delta=layout
                s=parameter(R,e,delta,m,rem)
                if s is not None:return key,s


def main():
    layouts=registry()
    cases=[(name,hs,nr%4//2,nr%3) for name in ('path','star','mixed')
           for hs in permutations(range(4)) for nr in range(12)]
    for m in range(1,100):
        if all(selection(layouts,*case,m) for case in cases):break
    need(m<100,'missing ordered witness')
    keys={selection(layouts,*case,m)[0] for case in cases}
    print(f'{len(layouts)} named and {len(set(v[0] for v in layouts.values()))} canonical typed high orders; '
          f'{len(cases)} fans/order classes; universal minimum extra load {m}; {len(keys)} seeds used.')


if __name__=='__main__':main()
