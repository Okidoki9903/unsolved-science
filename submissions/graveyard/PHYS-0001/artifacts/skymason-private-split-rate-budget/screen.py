"""Exact rank and basis-aware private split budget for the study seeds."""
from collections import Counter
from itertools import product
from math import comb
from pathlib import Path
import json,sys,subprocess

def bounds(n,k,generator_weights):
    budget=20*k//3-n
    needed=sum(max(0,(w-3)//4) for w in generator_weights)
    return dict(extra_qubits_allowed=budget,extra_qubits_required_at_least=needed,
                rate_upper_fraction=[k,n+needed],can_fit=needed<=budget)

def project(mat,n):
    u=list(mat)
    pivots=[]
    i=0
    for p in range(n):
        j=next((j for j in range(i,len(u)) if u[j]>>p&1),None)
        if j is None:continue
        u[i],u[j]=u[j],u[i]; pivots.append(p)
        for j in range(len(u)):
            if j!=i and u[j]>>p&1:u[j]^=u[i]
        i+=1
    assert all(not v for v in u[i:])
    assert [sum(((v>>p)&1)<<j for j,p in enumerate(pivots)) for v in u[:i]]==[1<<j for j in range(i)]
    return u[:i]

def lp(A,B,N,mul):
    ma,mb,na,nb=len(A),len(B),len(A[0]),len(B[0])
    n=(na*nb+ma*mb)*N
    hx=[0]*(ma*nb*N);hz=[0]*(na*mb*N)
    def vv(i,j,g):return (i*nb+j)*N+g
    def cc(i,j,g):return (na*nb+i*mb+j)*N+g
    for i,j,g in product(range(na),range(nb),range(N)):
        q=1<<vv(i,j,g)
        for a in range(ma):
            for h in A[a][i]:hx[(a*nb+j)*N+mul(h,g)]^=q
        for b in range(mb):
            for h in B[b][j]:hz[(i*mb+b)*N+mul(g,h)]^=q
    for a,b,g in product(range(ma),range(mb),range(N)):
        q=1<<cc(a,b,g)
        # transposed incidences: if opposite check-coordinate lookup maps h -> g,
        # add that check at h. This avoids assuming a specific inverse formula.
        for j in range(nb):
            for h in range(N):
                for t in B[b][j]:
                    if mul(h,t)==g:hx[(a*nb+j)*N+h]^=q
        for i in range(na):
            for h in range(N):
                for t in A[a][i]:
                    if mul(t,h)==g:hz[(i*mb+b)*N+h]^=q
    return hx,hz,n

def signature(hx,hz,n):
    assert all((x&z).bit_count()%2==0 for x in hx for z in hz)
    ranks=[len(project(s,n)) for s in (hx,hz)]
    return dict(n=n,k=n-sum(ranks),ranks=ranks,row_weights=[dict(Counter(x.bit_count() for x in s)) for s in (hx,hz)])

def split(row):
    assert len(row)==2 and all(len(u)==3 for u in row)
    a,b=row
    return [[a[:2],[],[0],[],[]],[a[2:],[],[0],[0],[]],
            [[],b[:1],[],[0],[0]],[[],b[1:],[],[],[0]]]

def census(exe,sector,n):
    p=project(sector,n); width=(n+63)//64; mask=(1<<64)-1
    args=f'{len(p)} {width} 6\n'+'\n'.join(' '.join(str((x>>(64*j))&mask) for j in range(width)) for x in p)+'\n'
    rows=[list(map(int,line.split())) for line in subprocess.check_output([exe],input=args,text=True).splitlines()]
    assert [r[0] for r in rows]==[comb(len(p),j) for j in range(7)]
    histogram=[sum(r[i] for r in rows) for i in range(1,7)]
    # The number of distinct nonzero light codewords upper-bounds their rank.
    return dict(rank=len(p),subset_counts=[r[0] for r in rows],light_by_weight=histogram,light_rank_upper=min(len(p),sum(histogram)))

def basis_receipt(exe,hx,hz,n,k):
    result=[census(exe,s,n) for s in (hx,hz)]
    paid=sum(r['rank']-r['light_rank_upper'] for r in result)
    return dict(sectors=result,extra_qubits_at_least=paid,
                extra_qubits_allowed=20*k//3-n,rate_upper_fraction=[k,n+paid],
                can_fit=paid <= 20*k//3-n)

def main(exe):
    def d8(i,j):
        return ((i%4+(-1 if i//4 else 1)*(j%4))%4)+4*((i//4+j//4)%2)
    A=[[0,1,4],[0,2,5]];B=[[0,1,6],[1,3,5]]
    x,z,n=lp([A],[B],8,d8);original=signature(x,z,n)
    assert (n,original['k'],original['ranks'])==(40,8,[16,16])
    reduced=signature(*lp(split(A),split(B),8,d8))
    assert (reduced['n'],reduced['k'],reduced['ranks'])==(328,8,[160,160])
    assert {tuple(sorted(v)) for v in reduced['row_weights']}=={(5,6)}
    return dict(original_control=original,reduced_control=reduced,
        arbitrary_basis_control=basis_receipt(exe,x,z,n,8),
        canonical_control=bounds(n,8,[u.bit_count() for u in x+z]))
if __name__=='__main__':
    print(json.dumps(main(sys.argv[1]),sort_keys=True,indent=2))
