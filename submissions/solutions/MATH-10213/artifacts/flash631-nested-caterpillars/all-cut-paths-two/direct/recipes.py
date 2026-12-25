"""Replay prescribed O'Keefe donor candidates against the original word counts."""
import json
from itertools import combinations
from pathlib import Path
from runpy import run_path
from z3 import And, If, Implies, Int, IntVal, Not, Or, SolverFor, simplify, substitute, unsat

HERE=Path(__file__).resolve().parent
original=run_path(str(HERE/'isolated.py'))
score=run_path(str(HERE.parent/'direct.py'))['place']
projection=original['projection']
old_front=original['old_front']

def peer_failures(m, prefix):
    """A double left graft is needed only if known single grafts failed in both readings."""
    c=2*m;k=(c-1)//3;n=4*m+1
    for reverse in (False,True):
        old=[prefix[n]-prefix[n-i] for i in range(n+1)] if reverse else prefix
        direct=old[c+3]-old[c+2]==1
        for q in sorted(set(range(k-7,k+6))|set(range(m-5,m+2))):
            for r in (0,1):
                pair=old[q+2]-old[q]==2*r
                def left(i):return i-old[i+int(i>q)]+r*int(i>q)
                # H-left at any eligible RR needs a K-high collision for both units.
                if r and q>=k-3:
                    for j in (m-3,m-2):
                        b=left(j+1)-left(j)
                        yield Implies(And(direct,pair),Or(*(i+left(i)==left(c)+b-5 for i in range(1,(2*m-4)//3+1))))
                # O-right at LL and O-left at the selected RR need E-low collisions.
                if (not r and q>=k-2) or (r and q==k-2):
                    for j in (m-1,m):
                        b=left(j+1)-left(j)
                        yield Implies(And(direct,pair),Or(*(2*m-2*i-left(c)+left(i)==b for i in range(1,(2*m-1)//3+1))))
                if r and q>=k-2:yield Implies(Not(direct),Not(pair))

def check(m,right,d,turn,entries,gap=None,site=None):
    c=2*m;n=4*m+1;k=(c-1)//3
    p=site if site is not None else (k-2 if d==1 else m-3)
    mm,conditions,accepted,v=projection('O',d,right,finite_bridge=True)
    old=[Int(f'oldR_{i}') for i in range(n+1)]
    s=SolverFor('QF_LIA');s.set(threads=1,timeout=90000)
    s.add(old[0]==0,*(And(a<=b,b<=a+1) for a,b in zip(old,old[1:])))
    s.add(old[p+d+1]-old[p]==d+1,old[c+3]-old[c+2]==1)
    if d==2:
        s.add(old[p+5]-old[p]==5,old[c+4]-old[c+3]==int(not right))
        s.add(old[c]-old[k]==k,Or(*(old[n-k]-old[c+1]==k+i for i in (0,1))))
    L=[]
    for t in range(n-d+1):
        lost=d*int(t>p)
        rr=old[t+lost]-lost
        L.append(rr if right else t-rr)
    def fixed(e,h=turn):
        rules=[(mm,IntVal(m)),(v['k'],IntVal(k)),(v['p'],IntVal(p)),(v['turn'],IntVal(h))]
        if d==1:rules.append((Int('old_left'),IntVal(1)))
        return simplify(substitute(e,*rules))
    def literal(e,h=turn):
        names=[]
        for t,x in v['prefixes']:
            j=t if isinstance(t,int) else fixed(t,h).as_long()
            names.append((x,L[j]))
        return simplify(substitute(fixed(e,h),*names))
    s.add(*(literal(e) for e in [*conditions,*old_front(m,'O',d,right,v),Not(accepted)]))
    if d==2:s.add(literal(v['frontL'])==k+(0 if right else 2))
    f=L[1];b=L[m-turn+1]-L[m-turn];u=L[c+1]+f+b
    H=literal(v['H'])
    # The selected single-deletion unit clears the E-low obstruction.
    if d==1:
        s.add(*(2*m-2*i-L[c]+L[i]!=b for i in range(1,(c-1)//3+1)))
    if gap is not None:
        s.add(*peer_failures(m,old),u-H==gap,Not(literal(accepted,0)))
    J=u+8*m+3
    E=J+1 if d==2 and not right else u+2*m
    def stream(zs):
        gains=[L[c+2+z-j]-L[c+1+z-j] for j,z in enumerate(zs)]
        U=u+L[-1]-L[c+2]+sum(gains)
        def row(i):
            before=sum(z<i for z in zs)
            t=L[c+2+i-before]+sum(gains[:before])-L[c+2]
            return u+t+4*m-2*i,u+t+4*m+3+i
        return U,row
    for typ,info,*sample in entries:
        if typ=='interval':
            zs=info
            if len(zs)!=2 or not 1<=zs[0]<zs[1]<=2*m-2:raise ValueError('bad interval candidate')
            _,row=stream(zs)
            bad=[]
            for z in zs:
                for y in zs:
                    i,rem=divmod(4*m-z+2*y,3)
                    if not rem and 0<=i<2*m and i not in zs:bad.append(row(i)[1]==H+8*m+3-z)
            applicable=And(literal(v['ordinary']),literal(v['first_donor'])<=zs[0],literal(v['last_donor'])>=zs[1])
            s.add(Implies(applicable,Or(*bad)))
            continue
        if typ!='graft' or len(sample)!=1:raise ValueError('invalid graft')
        zs,alts,Q=info
        if d==1:zs,alts=[zs],[alts]
        if (len(zs)!=d or len(alts)!=d or sorted(set(zs))!=zs or min(zs)<1 or max(zs)>2*m-2
            or any(a not in (0,1) for a in alts) or len(set(Q))!=len(Q)
            or any(i in zs or not 0<=i<2*m for i in Q)):raise ValueError('invalid donor indices',info)
        encoded=int(sample[0],16)
        if not 0<=encoded<2**n:raise ValueError('bad sample word')
        w=''.join('R' if (encoded>>i)&1 else 'L' for i in range(n))
        score(m,w,p,d,'O',turn,zs,[z for z,a in zip(zs,alts) if a],Q)
        U,row=stream(zs);R=U+6*m+4
        marks=[]
        for z,a in zip(zs,alts):
            W=8*m+3-z;g=4*m-2*z;sign=-1 if right else 1
            marks.extend((H+sign*W,H+sign*(W-g if a else g)))
        rules=[u>=2,u<2*m+2,U<4*m+2,*(a!=b0 for a,b0 in combinations(marks,2))]
        for a in marks:
            free=Or(a<R,a>J)
            if d==1:
                z=zs[0];bit=L[c+2+z]-L[c+1+z]
                free=Or(free,And(bit==0,a==u+L[c+1+z]-L[c+2]+8*m+3-z))
            rules.extend((a>U,a<u+10*m+4,a!=4*m+2,a!=E,a!=u+4*m+1,free))
        switched=[]
        for i in range(2*m):
            if i in zs:continue
            low,high=row(i)
            if i in Q:
                switched.append(low)
                rules.extend((low>U,low!=4*m+2,low!=E,low!=u+4*m+1))
                rules.extend(low!=a for a in marks)
            else:rules.extend(high!=a for a in marks)
        for i in range(1,c):
            if i==m:continue
            e=int(i>m);site=L[i]+f+e*b
            low=site+4*m+1-2*i;high=site+8*m+5+i-e
            left=And(low>U,low!=E,*(low!=a for a in [*marks,*switched]))
            alt=And(high>J,high!=E,*(high!=a for a in marks))
            rules.append(Or(left,alt))
        s.add(Not(And(*rules)))
    outcome=s.check()
    if outcome!=unsat:raise ValueError('uncovered recipe domain',m,d,right,turn,gap,outcome)
    print(m,d,'right' if right else 'left','unit',turn,'deletion',p,'gap',gap,'verified candidates',len(entries),flush=True)

def main():
    db=json.loads((HERE/'candidate-recipes.json').read_bytes())
    check_branch=original['check_branch']
    central=run_path(str(HERE/'supplement.py'))['central']
    for m in (22,23,26):
        k=(2*m-1)//3
        for ori in (0,1):
            print(m,'O-right single',ori,check_branch(m,'O',1,True,pmin=k-2,pmax=m if m==22 else None,old_left=ori),flush=True)
        if m==22:
            for p in range(m-2,m+1):
                for t in (0,1):check(m,False,1,t,[],site=p)
            central(m)
            print(m,'paired central units verified',flush=True)
        else:
            print(m,'H-left single',check_branch(m,'H',1,False,pmin=k-3),flush=True)
            print(m,'central single',check_branch(m,'O',1,False,True),flush=True)
    print(26,'double right',check_branch(26,'O',2,True),flush=True)
    check(26,False,2,1,db['26-left-2'])
    for m in (23,26):
        for t in (0,1):check(m,False,1,t,db[f'{m}-left-1-{t}'])
    check(23,True,2,1,db['23-right-2'])
    for g in range(12,18):check(23,False,2,1,db[f'23-left-2-{g}'],g)
if __name__=='__main__':main()
