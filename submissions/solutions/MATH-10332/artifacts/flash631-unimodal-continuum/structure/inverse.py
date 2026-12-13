"""Recover rational equal-cell profiles from every signed overlap coefficient."""
import json
from fractions import Fraction as F
from itertools import product
from math import isqrt


def multiply(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j]+=x*y
    return c


def counts(p):
    # Entry j has signed lag j-(n-1). These are unnormalized coefficients.
    return multiply(p[::-1],[1-x for x in p])


def recover(data):
    if not data or len(data)%2!=1:
        raise ValueError("require a nonempty odd-length coefficient list")
    q=list(map(F,data))
    n=(len(q)+1)//2
    remainder=[x-y for x,y in zip(q,reversed(q))]
    odd=[F(0)]*n
    for j in reversed(range(n)):
        odd[j]=remainder[j+n-1]
        for k in range(n):
            remainder[j+k]-=odd[j]
    if any(remainder):
        return []
    s=[1+x for x in odd]
    disc=[x-4*y for x,y in zip(multiply(s,s),q)]
    root=[F(0)]*n
    low=next((i for i,x in enumerate(disc) if x),None)
    if low is not None:
        c=disc[low]
        if low%2 or c<0:
            return []
        a,b=isqrt(c.numerator),isqrt(c.denominator)
        if a*a!=c.numerator or b*b!=c.denominator:
            return []  # This routine works over the rationals.
        k=low//2
        root[k]=F(a,b)
        for h in range(1,n-k):
            cross=sum(root[k+j]*root[k+h-j] for j in range(1,h))
            root[k+h]=(disc[2*k+h]-cross)/(2*root[k])
    if multiply(root,root)!=disc:
        return []
    roots=set()
    for sign in (1,-1):
        p=tuple(1-(x-sign*y)/2 for x,y in zip(s,root))
        if all(0<=x<=1 for x in p) and counts(p)==q:
            roots.add(p)
    return sorted(roots)


if __name__=='__main__':
    tested=0
    for alphabet,maximum in [((0,1),9),((0,F(1,2),1),6)]:
        for n in range(1,maximum+1):
            for p in product(alphabet,repeat=n):
                opposite=tuple(1-x for x in reversed(p))
                if set(recover(counts(p)))!={p,opposite}:
                    raise ArithmeticError(f'inverse mismatch at {p}')
                tested+=1
    for q in [[1,0,0,0,1],[0,0,1,0,0],[-1,2,0]]:
        if recover(q):
            raise ArithmeticError(f'unexpected rational realization: {q}')
    print(json.dumps({'profileInversions':tested,'inconsistentDataRejected':3}))
