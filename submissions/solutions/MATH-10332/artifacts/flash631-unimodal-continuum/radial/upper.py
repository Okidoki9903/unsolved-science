"""Replay exact symmetric and center-monotone upper witnesses."""

from argparse import ArgumentParser
from fractions import Fraction as F
import json
from math import ceil, lcm
from pathlib import Path

from verify import require


# Haugland (2016), left-side nonzero heights from x=10/51 through x=50/51.
HAUGLAND = (
    '0.0002938681556273', '0.5952882223921177', '0.7844530825484313',
    '0.8950034338013842', '0.0597964076006748', '0.0189602838469592',
    '0.7420501628172980', '0.6444559588500921', '0.3549040817844764',
    '0.8762442385073478', '0.5437907313675501', '0.2679640048997296',
    '0.8518954615823791', '0.5211171156914872', '1',
    '0.5506146790047043', '0.9007715390796991', '0.8229000691941086',
    '0.8879541710440111', '0.9315424878319221',
)


def score(profile):
    n=len(profile)
    require(all(0<=p<=1 for p in profile) and sum(profile)==F(n,2),'profile bound or balance')
    scale=lcm(*(p.denominator for p in profile))
    heights=[int(p*scale) for p in profile]
    lags={d:sum(heights[i]*(scale-heights[i+d])
                for i in range(max(0,-d),min(n,n-d))) for d in range(-n,n+1)}
    peak=max(lags.values())
    return F(2*peak,n*scale**2),[d for d in lags if lags[d]==peak]


def haugland():
    left=[F(0)]*5+list(map(F,HAUGLAND))
    result=left+[F(1)]+left[::-1]
    require(len(result)==51 and left[8]>left[9],'unexpected inward height order')
    return result


def monotone(record):
    n,den,atoms=record['radius_den'],record['mass_den'],record['atoms']
    require(type(n) is int and n>0 and type(den) is int and den>0,'invalid denominator')
    require(all(type(r) is int and 0<=r<=n and (r==0 or r%2==n%2)
                and type(w) is int and w>0 for r,w in atoms),'invalid radius atom or off-grid boundary')
    require(sum(w for _,w in atoms)==den and 2*sum(r*w for r,w in atoms)==n*den,
            'radius mass or mean')
    # Each nonzero radial boundary is a cell endpoint. An atom at zero
    # changes only the singleton at the center, which has measure zero.
    profile=[F(sum(w for r,w in atoms if r>abs(2*i+1-n)),den) for i in range(n)]
    require(profile==profile[::-1] and all(profile[i]<=profile[i+1] for i in range(n//2)),
            'radius profile symmetry or monotonicity')
    return profile


def decimal_upper(value):
    scale=10**18
    integer,fraction=divmod(ceil(value*scale),scale)
    return f'{integer}.{fraction:018d}'


def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('witness',type=Path)
    args=parser.parse_args()
    record=json.loads(args.witness.read_bytes())
    historical=haugland()
    a,d=score(historical)
    radial=monotone(record)
    b,e=score(radial)
    require(a<F('0.380927')<F('0.381663')<b<F('0.381991'),
            'witness comparison failed')
    print(json.dumps({'haugland51':{'mass':str(F(2,51)*sum(historical)),
                                   'peak':str(a),'ceiling':decimal_upper(a),'maximizingLags':d},
                      'monotone':{'cells':len(radial),'signedKnots':2*len(radial)+1,
                                  'mass':str(F(2,len(radial))*sum(radial)),
                                  'peak':str(b),'ceiling':decimal_upper(b),'maximizingLags':e}},separators=(',',':')))


if __name__=='__main__':
    main()
