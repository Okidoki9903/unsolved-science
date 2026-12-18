"""Count the quarter-balanced reversal/complement orbits independently."""
from itertools import product
from math import comb


def formula(s,t):
    def allowed(h):
        return sum(comb(h,j) for j in range(t,h-t+1))
    H=2**(2*s-1)
    B=allowed(s)*allowed(s-1)
    return (B*B+2*B)//4,(H*H+2*H)//4


def literal(s,t):
    n=4*s-2
    good=all_orbits=0
    for bits in product(range(2),repeat=n):
        opposite=tuple(1-b for b in bits)
        if bits!=min(bits,bits[::-1],opposite,opposite[::-1]):
            continue
        all_orbits+=1
        pieces=bits[:s],bits[s:2*s-1],bits[2*s-1:3*s-2],bits[3*s-2:]
        if all(t<=sum(p)<=len(p)-t for p in pieces):
            good+=1
    return good,all_orbits


if __name__=="__main__":
    cases=[(s,t) for s in range(1,5) for t in range(3)]
    for s,t in cases:
        if formula(s,t)!=literal(s,t):
            raise ValueError(s,t)
    good,total=formula(40,12)
    if 10000*good<=9685*total:
        raise ValueError("order 159 lower bound")
    good,total=formula(64,12)
    if 10**9*(total-good)>=536*total:
        raise ValueError("order 255 upper bound for the missed fraction")
    print("All",len(cases),"orbit counts and both numerical examples agree.")
