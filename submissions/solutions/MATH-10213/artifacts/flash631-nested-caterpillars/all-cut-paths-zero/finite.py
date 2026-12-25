'''Exact small-profile scan using two explicit failure conditions.'''
from argparse import ArgumentParser
from collections import Counter,defaultdict
from itertools import combinations,product
from pathlib import Path
from runpy import run_path
from time import perf_counter
import json

HERE=Path(__file__).resolve().parent
L=run_path(str(HERE/"complete_large.py"))
I=L["I"]
FLIP=L["FLIP"]


def text(x,size):
    return "".join("L" if x>>i&1 else "R" for i in range(size))


def left_count(x,i):
    return (x&((1<<i)-1)).bit_count()


def trailing(x,c):
    return c-(((1<<c)-1)^x).bit_length()


def forward_failure(m,x,A,T,unit_turn):
    b=(x>>(m-2 if unit_turn else m-1))&1
    for p in range(m-1):
        P=left_count(x,p)
        if 2*p+A+b-P<=2*m and T-P+b<=p+3:
            return True
    return False


def candidate_right(m):
    banks=defaultdict(list)
    c=2*m-1
    hmax=(2*m-1)//3
    bmax=3*hmax+7-2*m
    for b in range(1,bmax):
        for ones in combinations(range(c),b):
            half=sum(1<<i for i in ones)
            d=trailing(half,c)
            for k in range(d+2,min(m,b+1-d)+1):
                l=k-2-d
                if m-2-d<0:
                    continue
                bonus=(half>>(m-2-d))&1
                if k==b-d-left_count(half,l)+bonus:
                    banks[(d,b+1,k)].append(half)
    return banks


def nonisolated_residual(m):
    c=2*m-1
    banks=candidate_right(m)
    for h in range(1,(2*m-1)//3+1):
        b_max=min(6,3*h+7-2*m)
        if b_max<2:
            continue
        suffix_L=2*m-2*h-2
        for tail in combinations(range(h,c),suffix_L):
            if c-1 not in tail:
                continue
            high_mask=sum(1<<i for i in tail)
            for first in range(1<<h):
                x=high_mask|first
                a=trailing(x,c)
                A=x.bit_count()+1
                route=[]
                for i in range(1,m):
                    P=left_count(x,i)
                    if i+P>A:
                        continue
                    remainder=4*m-A-2*i+P
                    if remainder%3==0:
                        route.append(remainder//3)
                for k in set(route)|{m}:
                    if not 2<=k<=min(m,b_max):
                        continue
                    for d in range(min(a,k-2)+1):
                        for B in range(k+d,b_max+1):
                            key=(d,B,k)
                            if key not in banks:
                                continue
                            T=A+B-1
                            if not (forward_failure(m,x,A,T,False) and
                                    forward_failure(m,x,A,T,True)):
                                continue
                            for y in banks[key]:
                                yield x,y


def try_nonisolated(m):
    c=2*m-1
    seen=set()
    stats=Counter()
    missing=[]
    for x,y in nonisolated_residual(m):
        if (x,y) in seen:continue
        seen.add((x,y))
        w=text(x,c)+"L"+text(y,c)[::-1]
        status,meth,_=L["nonisolated_repair"](m,w)
        if status:
            stats[meth]+=1
            continue
        graph=I["BASE"]["matching"](m,w)
        if graph is not None:
            stats["ordinary frame matching"]+=1
            continue
        for reading in (w,w[::-1]):
            center=2*m-1
            if reading[center-2]==reading[center-1] and I["accepts"](L["TURNED"]["place"](m,reading),w):
                break
        else:
            missing.append(w)
            continue
        stats["turned middle"]+=1
    return dict(stats), missing


if __name__=="__main__":
    cli=ArgumentParser()
    cli.add_argument("lo",type=int,nargs="?",default=4)
    cli.add_argument("hi",type=int,nargs="?",default=11)
    args=cli.parse_args()
    for m in range(args.lo,args.hi+1):
        t=perf_counter()
        d,miss=try_nonisolated(m)
        print(json.dumps({"m":m,"counts":d,"unresolved":len(miss),
                         "sample":miss[:12],"seconds":round(perf_counter()-t,3)}),flush=True)
