"""Verify every affine witness and its first valid order; replay literal completions."""
from collections import Counter
from itertools import combinations, permutations
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent


def need(ok, reason):
    if not ok:
        raise ValueError(reason)


def skeleton(name):
    blocks = {
        'mixed': [(0,1,2),(0,3,4)],
        'star': [(0,1,4),(0,2,5),(0,3,6)],
        'path': [(0,1,4),(1,2,5),(2,3,6)],
    }[name].copy()
    counts = Counter(v for t in blocks for v in t)
    new = max(counts) + 1
    for v in range(4):
        if counts[v] == 1:
            blocks.append((v,new,new+1))
            new += 2
    return blocks


def orientations(name):
    cuts = [set(t)&set(range(4)) for t in skeleton(name)]
    mirrors = [p for p in permutations(range(4))
               if all({p[v] for v in g} in cuts for g in cuts)]
    return [z for z in permutations(range(4),3)
            if z == min(tuple(p[v] for v in z) for p in mirrors)]


def seed(task, data):
    name, o, b, c = task
    core = skeleton(name)
    e, R = len(core), data['R']
    eps = int(R%4>=2)
    fixed = [t for t in core if not(o in t and sum(v<4 for v in t)==1)]
    lab = {int(i):v for i,v in data['labels'].items()}
    need(set(lab)==set().union(*map(set,fixed)), 'vertex names')
    need(len(lab)==len(set(lab.values())), 'noninjective core')
    need(lab[o]==0 and data['q']==0, 'root')
    U,V = -lab[b],-lab[c]
    petals = [tuple(t) for t in data['extra']]
    blocks = [tuple(lab[v] for v in t) for t in fixed]+petals
    need(R>=e and len(blocks)==R, 'seed order')
    need(all(len(t)==3 and t[0]==0 for t in petals), 'root petal')
    labels = {v for t in blocks for v in t}
    need(len(labels)==2*R+1, 'petal collision')
    need(max(v for v in labels if v>=0)<min(U,V), 'clearance')
    need(min(labels)>=-(2*R+eps), 'top offset')
    # Independently check which vertices are shared and the precise named bridge sets.
    occ = Counter(v for t in blocks for v in t)
    req = Counter(i for t in core for i in t if i<4)
    req[o] += R-e
    need({v:d for v,d in occ.items() if d>1}=={lab[v]:d for v,d in req.items()}, 'core incidence')
    high = []
    constant = []
    for t in blocks:
        for x,y in combinations(t,2):
            if (x<0)==(y<0):
                constant.append(abs(y-x))
            else:
                high.append(-x-y)
    need(sorted(constant)==list(range(1,R+1)), 'constant differences')
    need(sorted(high)==[*range(1,2*R),2*R+eps], 'affine differences')
    return blocks, lab, R, U, V


def langford_ok(h,d):
    return h>=2*d-1 and h%4 in ((0,1) if d%2 else (0,3))


def fits(task, rec, n):
    name,o,b,c = task
    R,s = rec['R'],rec['s']
    e = len(skeleton(name))
    U,V = (-rec['labels'][str(i)] for i in (b,c))
    if n%4//2 != R%4//2 or (n-1-2*s)%3:
        return False
    r = (n-1-2*s)//3
    t = 2*R+1-U
    B,K = 2*r+s+1,r+s-R
    return (s%4==0 and s>=2*t+6 and r>=2*s+4 and n>2*R+1 and
            langford_ok(s,R+1) and langford_ok(K,R+s+1) and
            0<=t<=r and K>=4 and (n-e)//3<=K-max(0,V-U) and
            (n-e)//2<=B-2 and (n-e+2)//3>=R-e)


def extremal(d):
    return ([(x,3*d-x) for x in range(1,d+1)] +
            [(x,5*d-1-x) for x in range(d+1,2*d)])


def double(d):
    a = extremal(d)
    return a+[(2*len(a)+x,2*len(a)+y) for x,y in extremal(d+len(a))]


def literal(task, data):
    name,o,bh,ch = task
    blocks, labs, R,U,V = seed(task,data)
    e=len(skeleton(name))
    hole=double(R+1)
    s=len(hole)
    suffix=double(R+s+1)
    r=len(suffix)+R-s
    n=3*r+1+2*s
    T=3*n-2*R
    eps=int(n%4>=2)
    need(fits(task,dict(data,s=s),n),'literal order conditions')
    F=[(x,n+1-x if x<=r else 5*r+3+2*s-x) for x in range(1,2*r+2)]
    F.extend((2*r+1+x,2*r+1+y) for x,y in hole)
    M=2*len(F)
    S=[(M+x,M+y) for x,y in suffix]
    # All front components, found from physical positions.
    parent=list(range(len(F)))
    def find(i):
        while parent[i]!=i:
            parent[i]=parent[parent[i]];i=parent[i]
        return i
    own={q:i for i,p in enumerate(F) for q in p}
    for q,i in own.items():
        if n-2*R+U-q in own:
            parent[find(i)]=find(own[n-2*R+U-q])
    groups={}
    for i in range(len(F)):
        groups.setdefault(find(i),set()).add(i)
    groups=list(groups.values())
    bits=[1]
    for g in groups:bits.append(bits[-1]|bits[-1]<<len(g))
    need(all(bits[-1]>>i&1 for i in range(2,len(F)-1)), 'front sums')
    ownS={q:i for i,p in enumerate(S) for q in p}
    def decode(x):
        return x if x>=0 else T-x
    old=[tuple(map(decode,tri)) for tri in blocks]
    oldcounts=Counter(v for tri in old for v in tri)
    for b,c in [(1,1),(2,2),((n-e)//3,(n-e)//3),((n-e)//2,0)]:
        outside=set()
        amount=0 if b==1 else b
        for i in reversed(range(len(groups))):
            if not bits[i]>>amount&1:
                outside.update(groups[i]);amount-=len(groups[i])
        need(amount==0,'front choices')
        Bset={0} if b==1 else set()
        forb=(Bset|{ownS[q+V-U] for i in Bset for q in S[i] if q+V-U in ownS}
              if b==1 else {ownS[q] for q in range(M+1,M+1+max(0,V-U))})
        Cset=set([i for i in range(len(S)) if i not in forb][:c])
        need(len(Cset)==c, 'small allocations')
        tris=old.copy()
        for part,choices1,choices2 in ((F,outside,set()),(S,Bset,Cset)):
            for i,(x,y) in enumerate(part):
                tri=(0,n+x,n+y)
                hub=T+U if i in choices1 else T+V if i in choices2 else 0
                tris.append(tuple(hub-z for z in tri) if hub else tri)
        occ=Counter(v for tri in tris for v in tri)
        need(len(tris)==n and len(occ)==2*n+1 and min(occ)==0 and max(occ)<=3*n+eps, 'vertex counts')
        expectations=oldcounts.copy()
        expectations.update({0:n-R-b-c,T+U:b,T+V:c})
        need(all(occ[x]==d for x,d in expectations.items()), 'literal fan loads')
        need(sorted(abs(x-y) for tri in tris for x,y in combinations(tri,2))==
             [*range(1,3*n),3*n+eps], 'literal spectrum')
    return 4


def main():
    data=json.loads((HERE/'front-seeds.json').read_bytes())
    expected=set()
    examples=0
    maximum=0
    t0=0
    for name in ('path','star','mixed'):
        for orient in orientations(name):
            task=name,*orient
            for nr in range(12):
                key=','.join(map(str,(*task,nr)))
                expected.add(key)
                rec=data[key]
                blocks,lab,R,U,V=seed(task,rec)
                first=rec['threshold']
                need(first%12==nr and fits(task,rec,first) and fits(task,rec,first+12),'first admissible order')
                maximum=max(maximum,first-12)
                t0+=U==2*R+1
                if nr in (0,2):
                    examples+=literal(task,rec)
    need(set(data)==expected,'registry keys')
    print(f'{len(data)} affine seed/residue certificates; {t0} front-top cases; {examples} literal labelled graphs; all eligible orders n >= {maximum+1}.')


if __name__=='__main__':main()
