"""Count true residuals after also testing both original Hilton unit choices."""
from collections import Counter
from functools import lru_cache
from itertools import accumulate
from pathlib import Path
from runpy import run_path

O=run_path(str(Path(__file__).with_name("overlap.py")))
STEP=O["STEP"]


@lru_cache(None)
def heads(n,first,second):
    if not n:
        return {(0,first):1}
    states={(0,6,-1):1}
    for _ in range(n):
        new=Counter()
        for (q,s,f),multiplicity in states.items():
            for b,p in enumerate(STEP[s]):
                if p>=0:
                    new[q+b,p,b if f<0 else f]+=multiplicity
        states=new
    answer=Counter()
    for (q,s,f),multiplicity in states.items():
        s2=STEP[s][first]
        if s2>=0 and STEP[s2][second]>=0:
            answer[q,f]+=multiplicity
    return answer


def bank(m):
    c=2*m

    @lru_cache(None)
    def tails(i,state,q,total,u0,u1,j0,j1):
        if not 0<=total-q<=c-i:
            return {}
        if i==c:
            if q!=total or state%2 or min(j0,j1)<0:
                return {}
            need=max(2*m+3-u0,2*m+3-u1,6*m-3*j0+1-u0,6*m-3*j1+1-u1)
            return {need:1}
        y=2*i-q
        if j0<0:
            if y>2*m-u0:
                return {}
            if y==2*m-u0:
                j0=i
        if j1<0:
            if y>2*m-u1:
                return {}
            if y==2*m-u1:
                j1=i
        result=Counter()
        for bit,s in enumerate(STEP[state]):
            if s>=0:
                result.update(tails(i+1,s,q+bit,total,u0,u1,j0,j1))
        return result

    profiles=Counter()
    for kind,_,_,lo,w,Rtail in O["half_states"](m,True):
        hi=lo+len(w)
        sums=[0,*accumulate(w)]
        for (q0,first),multiplicity in heads(lo,*w[:2]).items():
            shifts=(2-first-w[m-1-lo],2-first-w[m-2-lo])
            # The D-row hit is unique. Any hit in the known window is fixed.
            j0,j1=(next((i for i in range(m,hi) if 2*i-q0-sums[i-lo]+u==2*m),-1)
                   for u in shifts)
            q=q0+sums[-1]
            total=q+Rtail
            for need,count in tails(hi,2*w[-2]+w[-1],q,total,*shifts,j0,j1).items():
                profiles[kind,c-total,need]+=multiplicity*count
    return profiles


def summarize(m):
    profiles=bank(m)
    t=0
    pal=0
    for (X,p,a),count in profiles.items():
        if O["compatible"](X,X) and 2*p>=a:
            pal+=count
        for (Y,q,b),count2 in profiles.items():
            if p+q>=max(a,b) and O["compatible"](X,Y):
                t+=count*count2
    return {"m":m,"types_with_Hilton_load":len(profiles),"oriented":t,
            "shapes":(t+pal)//2,"palindromes":pal}
