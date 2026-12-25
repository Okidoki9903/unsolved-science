"""Deterministic balanced rounding from a rational fractional profile."""

import argparse
from fractions import Fraction as F
from math import isqrt, prod
import json
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ValueError(message)


def signed_shifts(length):
    return tuple(d for d in range(1-length,length) if d)


def count(values,shift):
    n=len(values)
    return sum(values[i]*(1-values[i+shift])
               for i in range(max(0,-shift),min(n,n-shift)))


def lag_product(values,shift,tilt):
    """The independent-edge majorant for a fixed signed lag."""
    n=len(values)
    return prod(1+(tilt-1)*values[i]*(1-values[i+shift])
                for i in range(max(0,-shift),min(n,n-shift)))


def path_moment(values,shift,tilt):
    """Evaluate the exact moment by scanning each path of the shift graph."""
    width=abs(shift)
    moment=F(1)
    zero_to_one=tilt if shift<0 else 1
    one_to_zero=tilt if shift>0 else 1
    for start in range(width):
        low,high=1-values[start],values[start]
        for i in range(start+width,len(values),width):
            p=values[i]
            low,high=(1-p)*(low+one_to_zero*high),p*(zero_to_one*low+high)
        moment*=low+high
    return moment


def replace(values,products,shifts,index,tilt):
    """Update all lag products for both choices of the indicated bit."""
    n=len(values)
    old=values[index]
    zero=[]
    one=[]
    for d,value in zip(shifts,products,strict=True):
        out=(tilt-1)*(1-values[index+d]) if 0<=index+d<n else 0
        inc=(tilt-1)*values[index-d] if 0<=index-d<n else 0
        common=value/((1+out*old)*(1+inc*(1-old)))
        zero.append(common*(1+inc))
        one.append(common*(1+out))
    return zero,one


def capped_integer_log(z,limit,cap):
    lo,hi=0,cap
    while lo<hi:
        mid=(lo+hi+1)//2
        if z**mid<=limit:
            lo=mid
        else:
            hi=mid-1
    return lo


def repair_mass(word,eligible):
    n=len(word)//2
    difference=sum(word)-n
    flips=abs(difference)
    color=int(difference>0)
    changed=[i for i in eligible if word[i]==color][:flips]
    require(len(changed)==flips,'insufficient choices for exact mass repair')
    for i in changed:
        word[i]=1-color
    require(sum(word)==n,'word is not balanced')
    return flips


def round_balanced(profile,tilt,*,fast=False):
    values=list(map(F,profile))
    tilt=F(tilt)
    n=len(values)//2
    require(n>=1 and len(values)==2*n,'expected a positive even length')
    require(sum(values)==n and all(0<=a<=1 for a in values),'profile must be balanced in the unit box')
    require(tilt>1,'tilt must exceed one')
    flips_allowed=[i for i,a in enumerate(values) if 0<a<1]
    initial_variance=sum((a*(1-a) for a in values),F(0))
    shifts=signed_shifts(2*n)
    method='edge-product' if fast else 'exact-path-moment'
    if initial_variance==0:
        word=[int(a) for a in values]
        peak=max(count(word,d) for d in shifts)
        return {'word':word,'peak':peak,'beforeRepairPeak':peak,'flips':0,'bound':peak,
                'method':method,'tilt':str(tilt)}

    moment=lag_product if fast else path_moment
    moments=[moment(values,d,tilt) for d in shifts]
    initial_sum=sum(moments)
    mean=F(n)
    variance=initial_variance
    potential=F(2)
    for i in flips_allowed:
        old=values[i]
        variance-=old*(1-old)
        mean-=old
        if fast:
            options=replace(values,moments,shifts,i,tilt)
        else:
            options=[]
            for bit in (0,1):
                values[i]=F(bit)
                options.append([path_moment(values,d,tilt) for d in shifts])
        scores=[sum(p)/initial_sum+((mean+bit-n)**2+variance)/initial_variance
                for bit,p in enumerate(options)]
        bit=int(scores[1]<scores[0])
        require(scores[bit]<=potential,'coordinate choice increased the potential')
        values[i]=F(bit)
        mean+=bit
        moments=options[bit]
        potential=scores[bit]

    word=[int(a) for a in values]
    counts=[count(word,d) for d in shifts]
    require(all(tilt**c==q for c,q in zip(counts,moments,strict=True)),
            'lag moments did not reach the literal counts')
    before=max(counts)
    flips=repair_mass(word,flips_allowed)
    peak=max(count(word,d) for d in shifts)
    raw_bound=capped_integer_log(tilt,2*initial_sum,n)
    mass_limit=2*initial_variance
    mass_bound=isqrt(mass_limit.numerator//mass_limit.denominator)
    bound=min(n,raw_bound+mass_bound)
    require(before<=raw_bound and flips<=mass_bound and peak<=bound,'exact advertised bound failed')
    return {'word':word,'peak':peak,'beforeRepairPeak':before,'flips':flips,'bound':bound,'method':method,
            'tilt':str(tilt),'initialMassVariance':str(initial_variance),
            'initialMomentSum':str(initial_sum),'finalPotential':str(potential)}


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('profile',type=Path,help='JSON array of rational strings, integers, or decimals')
    ap.add_argument('--tilt',type=F,default=F(3,2))
    ap.add_argument('--product',action='store_true',help='use the faster edge-product estimate')
    args=ap.parse_args()
    data=json.loads(args.profile.read_bytes(),parse_float=F)
    print(json.dumps(round_balanced(data,args.tilt,fast=args.product),indent=2))
