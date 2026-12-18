from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from four_check import *


def literal(key,rec,suffix_double):
    name,*rest=key.split(',')
    o,i,j,k,near=map(int,rest)
    old,lab,R,U,V=seed((name,o,i,j),rec)
    W=-lab[k];delta=W-U;e=len(skeleton(name))
    hole=double(R+1);s=len(hole);D=R+s+1
    from check import extremal
    suffix=double(D) if suffix_double else extremal(D)
    K=len(suffix);r=K-s+R;n=3*r+1+2*s;m=n-R;T=n+2*m
    F=2*r+1;edge=2*(F+s)
    need(n%4//2==near and r>=2*delta and 2*s>delta,'literal size')
    simple=sorted([(x,n+1-x if x<=r else 5*r+3+2*s-x)
                   for x in range(1,F+1)],key=lambda p:-p[1])
    Z=[(F+x,F+y) for x,y in hole]
    A=[(edge+x,edge+y) for x,y in suffix]
    decode=lambda z:z if z>=0 else T-z
    fixed=[tuple(map(decode,t)) for t in old]
    old_occ=Counter(x for t in fixed for x in t)
    # Each tuple below specifies front quotas at U,V,W (before adding the hole rows);
    # the suffix quota is chosen independently to hit f=2 delta and large values.
    samples=[(0,0,2*delta),(0,F,2*delta),(F,0,2*delta),
             (F//3,F//3,K//3),(F//4, F//2, K//2),
             (r//2,r+1,K-1),(1,r,2*delta),(r+1,1,2*delta)]
    for u,v,f in samples:
        w=F-u-v
        need(w>=0 and 0<=f<=K,'sample budgets')
        offs=[U]*u+[V]*v+[W]*w
        H={W-q for t in Z for q in t}
        seen=set();adjust=set()
        for row,((x,y),off) in enumerate(zip(simple,offs)):
            if x<=delta or off-x in H or off-x in seen:
                adjust.add(row)
            seen.add(off-x)
        # The proof marks every duplicate except its first owner, even if that representative is also repaired.
        potential={2*m+offs[p]-(simple[p][1]-simple[p][0]) for p in adjust}
        mand={h for h,t in enumerate(A) if set(t)&potential}
        need(len(mand)<=2*delta,'pivot-cost estimate')
        need(f>=len(mand),'suffix quota')
        colors=mand|set([h for h in range(K) if h not in mand][:f-len(mand)])
        blocks=fixed.copy()
        for p,((x,y),off) in enumerate(zip(simple,offs)):
            blocks.append((T+off,T+off-(y-x) if p in adjust else 2*m+off-x,2*m+off-y))
        for x,y in Z:blocks.append((T+W,2*m+W-x,2*m+W-y))
        for h,(x,y) in enumerate(A):
            blocks.append((T+U,2*m+U-x,2*m+U-y) if h in colors else (0,n+x,n+y))
        occ=Counter(x for t in blocks for x in t)
        need(len(blocks)==n and len(occ)==2*n+1 and min(occ)==0 and max(occ)<=3*n+near,'four vertex labels')
        expect=old_occ.copy();expect.update({0:K-f,T+U:u+f,T+V:v,T+W:w+s})
        need(all(occ[x]==d for x,d in expect.items()),'four fan multiplicities')
        need(sorted(abs(a-b) for t in blocks for a,b in combinations(t,2))==
             [*range(1,3*n),3*n+near],'four edge differences')
    return n,len(samples)


def main():
    data=json.loads((HERE/'ordered-four.json').read_bytes())
    nsmall=10**9;nbig=0;ns=0
    for k,rec in data.items():
        for mode in (False,True):
            n,count=literal(k,rec,mode)
            ns+=count;nsmall=min(nsmall,n);nbig=max(nbig,n)
    print(f'{ns} complete four-mark graph checks, including minimal permitted f=2delta; orders {nsmall}..{nbig}.')


if __name__=='__main__':main()
