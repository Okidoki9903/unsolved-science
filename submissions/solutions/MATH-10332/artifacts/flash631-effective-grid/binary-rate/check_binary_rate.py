"""Exact finite controls for the signed-lag rounding proof and implementation."""

from fractions import Fraction as F
from itertools import product
from math import prod
import json

from round_binary import (
    count, lag_product, path_moment, repair_mass, replace, require, round_balanced,
    signed_shifts,
)


def law(a):
    for bits in product(*[(0,1) if 0<p<1 else (int(p),) for p in a]):
        yield bits,prod(p if bit else 1-p for bit,p in zip(bits,a,strict=True))


def checked_profiles():
    for size in (2,4,6):
        for a in product((F(0),F(1,2),F(1)),repeat=size):
            if sum(a)==size//2:
                yield a
    yield tuple(map(F,('0','1/100','3/7','17/20','1','9/175','33/50','1')))
    yield tuple([F(1,3),F(2,3),F(1,5),F(4,5),F(1,7),F(6,7),F(1,11),F(10,11)])


def check():
    profiles=moment_cases=variance_cases=updates=outputs=mass_repairs=0
    for a in checked_profiles():
        n=len(a)//2
        require(sum(a)==n,'unbalanced control input')
        profiles+=1
        shifts=signed_shifts(2*n)
        samples=list(law(a))
        require(sum(w for _,w in samples)==1,'Bernoulli law lost mass')
        variance=sum(x*(1-x) for x in a)
        require(variance==sum(w*(sum(bits)-n)**2 for bits,w in samples),'variance mismatch')
        require(all(count(bits,0)==0 for bits,_ in samples),'nonzero binary lag zero')
        lag_laws={}
        for d in shifts:
            law_d=[F(0) for _ in range(n+1)]
            for bits,w in samples:
                c=count(bits,d)
                require(0<=c<=n,'signed count exceeded the support cap')
                law_d[c]+=w
            mean=sum(c*w for c,w in enumerate(law_d))
            require(mean==count(a,d),'signed lag expectation')
            edge=[a[i]*(1-a[i+d]) for i in range(max(0,-d),min(2*n,2*n-d))]
            product_variance=sum(u*(1-u) for u in edge)
            require(product_variance<=mean*(1-mean/(2*n)),'product variance upper bound')
            actual_variance=sum((c-mean)**2*w for c,w in enumerate(law_d))
            neighbor_products=sum(a[i]*(1-a[i+d])*a[i+d]*(1-a[i+2*d])
                                  for i in range(max(0,-2*d),min(2*n,2*n-2*d)))
            require(actual_variance==product_variance-2*neighbor_products and
                    actual_variance<=mean*(1-mean/n),'exact signed variance bounds')
            lag_laws[d]=law_d
            variance_cases+=1
        for z in (F(3,2),F(2)):
            products=[lag_product(a,d,z) for d in shifts]
            for d,q in zip(shifts,products,strict=True):
                direct=sum(w*z**c for c,w in enumerate(lag_laws[d]))
                require(direct==path_moment(a,d,z) and direct<=q,'signed lag moment or majorant')
                require(direct<=(1+count(a,d)*(z-1)/n)**n,'binomial moment domination')
                moment_cases+=1
            for i,p in enumerate(a):
                if p in (0,1):
                    continue
                zero,one=replace(a,products,shifts,i,z)
                for bit,proposed in enumerate((zero,one)):
                    b=list(a)
                    b[i]=F(bit)
                    require(proposed==[lag_product(b,d,z) for d in shifts],'incremental product update')
                require(all((1-p)*s+p*t<=q for s,t,q in zip(zero,one,products,strict=True)),
                        'single-coordinate concavity')
                updates+=len(shifts)
            for fast in (False,True):
                output=round_balanced(a,z,fast=fast)
                word=output['word']
                require(len(word)==2*n and sum(word)==n and all(x in (0,1) for x in word),
                        'rounder output')
                require(max(count(word,d) for d in shifts)==output['peak']<=output['bound'],
                        'literal signed peak mismatch')
                require(all(word[i]==p for i,p in enumerate(a) if p in (0,1)),'integral heights changed')
                outputs+=1
                mass_repairs+=int(output['flips']>0)

    forced_repairs=[0,0]
    for size in (2,4,6,8):
        for original in product((0,1),repeat=size):
            offset=sum(original)-size//2
            if not offset:
                continue
            word=list(original)
            changes=repair_mass(word,range(size))
            require(changes==abs(offset)==sum(a!=b for a,b in zip(original,word,strict=True)),
                    'repair flip count')
            for d in signed_shifts(size):
                require(abs(count(word,d)-count(original,d))<=changes,'repair lag change')
            forced_repairs[int(offset>0)]+=1

    # Exact balancing with the same marginals changes the mixed-sign expectation.
    two=F(1,2)*(1-F(1,2))
    balanced=F(1,2)*count((1,0),1)+F(1,2)*count((0,1),1)
    require(two==F(1,4) and balanced==F(1,2),'balance dependence control')
    u=F('0.380927')
    require(2*u-u*u<F('0.786')**2,'claimed asymptotic coefficient')
    require(2*u*(1-u)<F('0.687')**2,'claimed exact-moment asymptotic coefficient')
    bad=0
    for a,z in [([F(1,2)],2),([0,0],2),([-1,2],2),([0,1],1)]:
        try:
            round_balanced(a,z)
        except ValueError:
            bad+=1
        else:
            raise ValueError('invalid input accepted')
    return {'profiles':profiles,'signedMomentChecks':moment_cases,'varianceChecks':variance_cases,
            'concavityAndUpdateChecks':updates,
            'deterministicOutputs':outputs,'outputsRequiringRepair':mass_repairs,
            'forcedRepairsFromUnderweightWords':forced_repairs[0],
            'forcedRepairsFromOverweightWords':forced_repairs[1],
            'balancedDependenceControls':1,'invalidInputsRejected':bad}


if __name__=='__main__':
    print(json.dumps(check(),separators=(',',':')))
