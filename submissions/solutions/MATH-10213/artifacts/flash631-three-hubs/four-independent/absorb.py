"""Derive a uniform all-profile threshold from the signed table, using one small extra."""
import json
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from check import HERE,seed,skeleton,orientations,need,extremal,langford_ok
from itertools import combinations, permutations
from four_check import registry


def extend(name,hub_ids,rec,d,validated=None):
    o,b,c=hub_ids; w=6-o-b-c
    old,lab,R,U,V=validated if validated is not None else seed((name,o,b,c),rec)
    mark=lab[w]
    lowmax=max(x for t in old for x in t if x>=0)
    e=len(skeleton(name))
    if d==0:
        return R,U,V,('zero',)
    if mark<0:
        W=-mark
        avoid=max(0,W-min(U,V))+max(0,lowmax-W+1)
        p=next(z for z in range(max(2*R+1,d+avoid),1000) if langford_ok(z,R+1))
        return R+p,2*p+U,2*p+V,('high',p)
    W=mark
    guard=max(0,U-V)
    # Put d pairs at W and *all* others at b, protecting the right boundary.
    allhigh=next((q for q in range(max(2*R+1,d+W,R+W+guard),2*d+1)
                  if langford_ok(q,R+1) and d>=guard),None)
    if allhigh is not None:
        return R+allhigh,2*allhigh+U,2*allhigh+V,('cover',allhigh,W)
    return None


def threshold(e,R,U,V,nr):
    # The new front may charge b' or c' (use whichever is the larger residual).
    start=max(2*R+1,2*(2*R+1-min(U,V))+6,3*R+3*abs(V-U)-e+1)
    s=next(i for i in range(start,start+12) if i%4==0 and (nr-1-2*i)%3==0)
    r=max(2*s+4,3*R+s+1)
    n=max(4*R+e,3*r+1+2*s)
    return n+(nr-n)%12


def literal_absorption(name,ids,rec,word,d):
    o,b,c=ids
    old,lab,R,U,V=seed((name,*ids),rec)
    W=lab[6-sum(ids)];p=2*R+1;U+=2*p;V+=2*p
    need(W>0 and len(word)==p,'small absorption input')
    old=[[z-2*p if z<0 else z for z in tri] for tri in old]
    taken={v for tri in old for v in tri};cost=0;low_count=0
    for sym,(x,y) in zip(word,extremal(R+1)):
        j=y-x
        opts=[(0,-x,-y),(0,j,-y),(W,-W-x,-W-y),(W,W+j,-W-y),
              (-U,U-x,U-y),(-U,-U+j,U-y)]
        h,a,b=opts[int(sym)]
        low_count+=h==W;cost+=h==-U
        need(h in taken and a!=b and a not in taken and b not in taken,'small label collision')
        taken.update((a,b))
        gaps=sorted((int((l<0)!=(r<0)),-l-r if (l<0)!=(r<0) else abs(l-r))
                    for l,r in combinations((h,a,b),2))
        need(gaps==[(0,j),(1,x),(1,y)],'small edge expressions')
    need(low_count==d and cost<=d,'small fan counts')
    need(max(v for v in taken if v>=0)<min(U,V) and min(taken)>=-(2*(R+p)+int(R%4>=2)),'small clearance')
    return R+p,U,V,cost


def direct(layouts,name,ids,d,nr):
    a,b,c=ids;v=6-a-b-c
    options=[]
    for o in (v,c):
        for j,k in permutations(set(range(4))-{o,a}):
            row=layouts.get((name,o,a,j,k,nr%4//2))
            if row is None:continue
            _,rec,e,R,delta=row
            for s in range(0,d+1,4):
                if s>=2*R+1 and 2*s>delta and s+d-1-2*e>=6*delta and (1+2*s-nr)%3==0:
                    bound=max(9*R+5*s+4,6*delta+1+2*s)
                    options.append((bound+(nr-bound)%12,R,('direct',)))
    return min(options) if options else None


def main():
    cert=json.loads((HERE/'front-seeds.json').read_bytes())
    ordered=json.loads((HERE/'ordered-four.json').read_bytes())
    extras=json.loads((HERE/'small-absorptions.json').read_bytes())
    layouts=registry()
    allrows=[];small_used=set()
    for name in ('path','star','mixed'):
        e=len(skeleton(name))
        for ids in orientations(name):
            for near in (0,1):
                candidates=[cert[','.join(map(str,(name,*ids,n)))] for n in range(12) if n%4//2==near]
                candidates += [rec for key,rec in ordered.items() if key.startswith(f'{name},{ids[0]},') and rec['R']%4//2==near]
                byseed={json.dumps(rec,sort_keys=True):rec for rec in candidates}
                candidates=[(rec,seed((name,*ids),rec)) for rec in byseed.values()]
                for d in range(53):
                    for nr in range(12):
                        if nr%4//2!=near:continue
                        vals=[]
                        for rec,validated in candidates:
                            result=extend(name,ids,rec,d,validated)
                            if result is None:continue
                            R,U,V,how=result
                            spent=how[1]-d if how[0]=='cover' else 0
                            vals.append((threshold(e+d+spent,R,U,V,nr),R,how))
                        smallkey=','.join(map(str,(name,*ids,near,d)))
                        if smallkey in extras:
                            src,word=extras[smallkey]
                            fields=src.split(',')
                            need(fields[0]==name and tuple(map(int,fields[1:4]))==ids and int(fields[4])%4//2==near, 'small source orientation')
                            need(cert[src]['R']%4//2==near, 'small source type')
                            R,U,V,spent=literal_absorption(name,ids,cert[src],word,d)
                            vals.append((threshold(e+d+spent,R,U,V,nr),R,('literal',)))
                        better=direct(layouts,name,ids,d,nr)
                        if better:vals.append(better)
                        need(bool(vals), (name,ids,nr,d))
                        n,R,how=min(vals)
                        if how[0]=="literal":small_used.add(smallkey)
                        allrows.append((n,name,ids,nr,d,R,how))
    need(len(allrows)==17808 and max(z[0] for z in allrows)<=949,'uniform order bound')
    print('complete',len(allrows),'largest first',max(allrows),'all-profile cutoff',max(a[0]-12 for a in allrows)+1)
    print('distinct literal plans used',len(small_used))
    from collections import Counter
    print('methods',Counter(a[-1][0] for a in allrows),'max seed',max(a[-2] for a in allrows))


if __name__=='__main__':main()
