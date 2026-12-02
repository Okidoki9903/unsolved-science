"""A rational enclosure of the ordered four-normal expectation in the density proof."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from math import isqrt

S = 10**10
D = 16


def atan_recip(k):
    terms = [Q((-1)**j, (2*j+1)*k**(2*j+1)) for j in range(25)]
    return sum(terms[:24]), sum(terms)


def inv_sqrt(q):
    v = isqrt((S*S*q.denominator)//q.numerator)
    return Q(v,S), Q(v+1,S)


a,b = atan_recip(5)
c,d = atan_recip(239)
pi_lo,pi_hi = 16*a-4*d,16*b-4*c


def cdf(k, double):
    """Enclose Phi(k/D) or Phi(k/(D sqrt(2))) in integer multiples of 1/S."""
    if k<0:
        lo,hi=cdf(-k,double)
        return S-hi,S-lo
    if k==0:
        return S//2,S//2
    if k>6*D*(2 if double else 1):
        return cdf(6*D*(2 if double else 1),double)[0], S
    factor = 4 if double else 2
    left = inv_sqrt(factor*pi_hi)[0]
    right = inv_sqrt(factor*pi_lo)[1]
    z2=Q(k*k, (4 if double else 2)*D*D)
    term=Q(1)
    partial=Q(1)
    j=0
    while True:
        j+=1
        term=-term*z2*(2*j-1)/(j*(2*j+1))
        if j>z2 and abs(term)<Q(1,10**16):
            break
        partial+=term
    lo,hi=sorted((partial,partial+term))
    lo=Q(1,2)+Q(k,D)*left*lo
    hi=Q(1,2)+Q(k,D)*right*hi
    return max(0,(lo*S).__floor__()),min(S,(hi*S).__ceil__())


def enclosure():
    h=4*D
    plain={k:cdf(k,False) for k in range(-h,h+1)}
    transformed={k:cdf(k,True) for k in range(-4*h-2,4*h+3)}
    cells=range(-h,h)
    mass={i:(plain[i+1][0]-plain[i][1],plain[i+1][1]-plain[i][0]) for i in cells}
    if any(not 0 <= lo <= hi <= S for lo,hi in mass.values()):
        raise ValueError("invalid normal bin enclosure")
    # For normal B ~ N(0,2), P(|B-s|<=g) decreases in |s| and increases in g.
    windows={}
    for s in range(2*h+1):
        for g in range(2*h+1):
            windows[s,g]=(max(0,transformed[s+g][0]-transformed[s-g][1]),
                          min(S,transformed[s+g][1]-transformed[s-g][0]))
    lower=upper=0
    for i,j,k,l in combinations_with_replacement(cells,4):
        # Uniformly permuting independent variables within a tied bin gives this weight.
        mult=24
        if i==l:mult=1
        elif i==k or j==l:mult=4
        elif i==j and k==l:mult=6
        elif i==j or j==k or k==l:mult=12
        tmin=max(0,l-k-1)+max(0,j-i-1)
        tmax=l-k+1+j-i+1
        smin=max(0,i+l,-(i+l+2))
        smax=max(abs(i+l),abs(i+l+2))
        gmin=max(0,k-j-1)
        gmax=k-j+1
        lower+=(mult*mass[i][0]*mass[j][0]*mass[k][0]*mass[l][0]
                *transformed[-tmax][0]*windows[smax,gmin][0])
        upper+=(mult*mass[i][1]*mass[j][1]*mass[k][1]*mass[l][1]
                *transformed[-tmin][1]*windows[smin,gmax][1])
    tail=Q(8*plain[-h][1],S)*Q(1,2)
    return Q(lower,S**6), Q(upper,S**6)+tail


if __name__=="__main__":
    low,high=enclosure()
    print("conditional expectation enclosure",float(low),float(high))
    print("upper bound divided by 1536",float(high/1536))
    if not 0<low<high<Q(1536,24000):
        raise ValueError("requested rational bound not established")
