"""Independent exact enumeration using a closed parity row for each signed lag."""

from itertools import combinations
from pathlib import Path
import json
import sys


def reverse(x,n):
    return int(format(x,f"0{n}b")[::-1],2)


def scan(cfg, collect=False):
    n,k,scale=cfg["n"],cfg["cap"],cfg["scale"]
    low=(1<<n)-1
    allbits=(1<<(2*n))-1
    p=[0]*(n+1)
    counts=[0]*5
    words=[]
    def profile(i,left,budget,area,plus,minus):
        if i<n:
            weight_pos,weight_neg=cfg["pos"][i],cfg["neg"][i]
            m=1 if i+1==n else 2
            for step in (-1,0,1):
                val=left+step
                cost=val*weight_pos if val>=0 else -val*weight_neg
                if cost>budget:
                    continue
                p[i+1]=val
                profile(i+1,val,budget-cost,area+m*val,
                        plus+((step==1)<<i),minus+((step==-1)<<i))
            return
        diff=plus|minus
        if diff.bit_count()%2 != n%2 or not cfg["moment_min"]<=abs(area)<=cfg["moment_max"]:
            return
        counts[0]+=1
        free=low^diff
        needed=(n-diff.bit_count())//2
        fixed=plus|(reverse(minus,n)<<n)
        error=diff|(reverse(diff,n)<<n)
        eqs=[(free,needed%2)]
        required=[]
        for d,(wp,wm) in enumerate(zip(cfg["lag_pos"],cfg["lag_neg"]),1):
            if wp+wm<=budget:
                continue
            h=min(d,2*n-d)
            target=min(k,2*n-d)-max(p[h],0)
            required.append((d,target))
            midpoint=1<<((2*n-1-d)//2) if d%2 else 0
            coeff=free&((error>>d)^(error<<d)^((1<<h)-1)^midpoint)
            const=((fixed>>d)&~fixed).bit_count()
            eqs.append((coeff,(target-const)%2))

        # Eliminate the largest variable first, storing homogeneous coefficients
        # above the low right-hand-side bit. This differs from the C# pivot rule.
        piv={}
        for coeff,rhs in eqs:
            row=(coeff<<1)|rhs
            while row>1:
                pivot=row.bit_length()-1
                if pivot not in piv:
                    piv[pivot]=row
                    break
                row^=piv[pivot]
            if row==1:
                return
        counts[1]+=1
        nonpiv=[i for i in range(n) if (free>>i)&1 and i+1 not in piv]
        counts[2]+=1<<len(nonpiv)
        ordered=[(j-1,piv[j]>>1,piv[j]&1) for j in sorted(piv)]
        for choices in range(1<<len(nonpiv)):
            x=sum(1<<v for j,v in enumerate(nonpiv) if choices>>j&1)
            for j,coeff,rhs in ordered:
                x|=(((x&coeff).bit_count()^rhs)&1)<<j
            if x.bit_count()!=needed:
                continue
            counts[3]+=1
            a=fixed|x|(reverse(x,n)<<n)
            b=allbits^a
            if any(((a>>d)&b).bit_count()!=v for d,v in required):
                continue
            if any(max(((a>>d)&b).bit_count(),((b>>d)&a).bit_count())>k for d in range(1,2*n)):
                continue
            counts[4]+=1
            if collect or len(words)<4:
                words.append(a)
    profile(0,0,scale,0,0,0)
    return dict(zip(("profiles","consistent","affine","balanced","survived"),counts)),words


def direct(cfg):
    """Small literal reference. It never solves an affine system or visits a prefix path."""
    n,k=cfg["n"],cfg["cap"]
    answer=set()
    for taken in combinations(range(2*n),n):
        a=set(taken)
        b=set(range(2*n))-a
        counts={d:0 for d in range(-2*n,2*n+1)}
        for i in a:
            for j in b: counts[i-j]+=1
        if max(counts.values())>k:
            continue
        moment=abs(sum(2*i+1-2*n for i in a))
        if not cfg["moment_min"]<=moment<=cfg["moment_max"]:
            continue
        cost=sum((cfg["pos"][d-1]*max(0,counts[-d]-counts[d])+
                  cfg["neg"][d-1]*max(0,counts[d]-counts[-d])) for d in range(1,n+1))
        if cost>cfg["scale"]:
            continue
        if any(cfg["lag_pos"][d-1]+cfg["lag_neg"][d-1]>cfg["scale"]-cost and
               max(counts[d],counts[-d])!=min(k,2*n-d) for d in range(1,2*n)):
            continue
        answer.add(sum(1<<i for i in a))
    return answer


if __name__=="__main__":
    path=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name("paths.json")
    rows=json.loads(path.read_text(encoding="utf-8"))
    for row in rows:
        counts,words=scan(dict({"n":42,"cap":16},**row))
        if words:
            raise ValueError("A balanced word survived the cap conditions")
        print(json.dumps(dict(leaf=row["leaf"],**counts,witnesses=words)),flush=True)
