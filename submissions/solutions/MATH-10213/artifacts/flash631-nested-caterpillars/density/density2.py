"""A finite frequency control on the two exact D conditions; the limiting proof is analytic."""
from math import asin,pi
from random import Random


def blocked(m,bits,reverse):
    length=4*m+1
    def prefix(i):
        return (bits>>(length-i)).bit_count() if reverse else (bits&((1<<i)-1)).bit_count()
    i_first=length-1 if reverse else 0
    i_after_c=length-m if reverse else m-1
    bonus=((bits>>i_first)&1)+((bits>>i_after_c)&1)
    U=bits.bit_count()+bonus
    if U<2*m+3:return False
    lo,hi=m,2*m-1
    while lo<hi:
        mid=(lo+hi)//2
        if mid+prefix(mid)+bonus<2*m:lo=mid+1
        else:hi=mid
    L=prefix(lo)+bonus
    return lo+L==2*m and 3*L+1<=U


def okeefe_walk(m,bits,reverse):
    """At an isolated central R, O'Keefe reads towards the boundary, with L/R swapped."""
    if (bits>>(2*m-1))&5 != 5:return False
    def original(j):
        return (bits>>(4*m-j if reverse else j))&1
    def T(k):
        start=(2*m+1) if reverse else (2*m-k)
        count=((bits>>start)&((1<<k)-1)).bit_count()
        correction=(k>=m)*(1-original(m))
        return k+count-correction
    lo,hi=2*m-(2*m-1)//3,2*m-1
    while lo<hi:
        mid=(lo+hi)//2
        if T(mid)<2*m:lo=mid+1
        else:hi=mid
    return T(lo)==2*m


if __name__=="__main__":
    rng=Random(109399)
    for m in (100,1000,10000):
        failures=combined=0
        total=12000
        for _ in range(total):
            bits=rng.getrandbits(4*m+1)&~(1<<(2*m))
            both=blocked(m,bits,False) and blocked(m,bits,True)
            failures+=both
            combined+=both and okeefe_walk(m,bits,False) and okeefe_walk(m,bits,True)
        print(f"m={m}: {failures}/{total} simultaneous Hilton obstructions, {combined}/{total} joint four-test obstructions")
    print("Analytic limiting success probability:",1-4/9*(1/8+asin(1/3)/(4*pi)))
