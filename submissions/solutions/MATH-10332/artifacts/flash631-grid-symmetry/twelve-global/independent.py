"""Exact standard-library audit from scalar overlap evaluations and Bareiss pivots."""

import argparse
from fractions import Fraction as F
from itertools import combinations
import json
from math import lcm
from pathlib import Path
import sys

M = 10**6
W = 10**12
K = 12
PREFIX = [14000,24554,35556,51003,167896,1731241]
ODD = [14000,38554,60109,86559,218898,M]
ROOT = [(986000,M)] + [(-M,M)]*5 + [
    (0 if i==4 else -bound,bound) for i,bound in enumerate(ODD)]
UNITS = [tuple(int(i==j) for i in range(K)) for j in range(K)]


def geometry(z):
    e = list(z[1:6]) + [-sum(z[1:6])]
    y = list(z[6:12])
    p = [sum(y[:i]) for i in range(1,7)]
    s = [x+b for x,b in zip(e,y)] + [x-b for x,b in zip(e,y)][::-1]
    return e,y,p,s


def signed_count(t, s, d):
    return sum((t+s[i])*(t-s[i+d]) for i in range(12) if 0<=i+d<12)


def lag_values(z, box):
    e,y,p,s = geometry(z); t=z[0]
    ans=[signed_count(t,s,0)]
    den=[1]
    for d in range(1,7):
        plus,minus=signed_count(t,s,d),signed_count(t,s,-d)
        assert plus-minus == 4*t*p[d-1]
        center=(plus+minus)//2
        assert 2*center == plus+minus
        ans += [minus,plus]; den += [1,1]
        for value,(lo,hi) in [(y[4],box[10]),(y[5],box[11]),
                              (p[d-1],(-PREFIX[d-1],PREFIX[d-1]))]:
            delta=hi-lo
            term=2*p[d-1]*(2*M*value-(lo+hi)*t)
            ans += [center*delta-term,center*delta+term]
            den += [delta,delta]
    return ans,den


def form_values(z, box):
    e,y,p,_=geometry(z); t=z[0]
    out=[M*t]
    for value,(lo,hi) in zip(e+y+p,box+[(-a,a) for a in PREFIX]):
        out += [M*value-lo*t,hi*t-M*value]
    for a,b in zip(e,y):
        for j in (-1,1):
            for k in (-1,1):
                out.append(M*(t+j*a+k*b))
    return out


def rational_pivots(a):
    prev=1
    for k in range(K):
        pivot=a[k][k]
        if pivot<=0:
            return False
        for i in range(k+1,K):
            for j in range(i,K):
                val,r=divmod(pivot*a[i][j]-a[k][i]*a[k][j],prev)
                assert r==0
                a[i][j]=val
        prev=pivot
    return True


def check_leaf(box,cert,target,extra_forms=()):
    extra=tuple(tuple(map(int,form)) for form in extra_forms)
    assert all(len(form)==K and all(x==u for x,u in zip(form,original))
               for form,original in zip(extra,extra_forms))
    def values(z):
        return form_values(z,box)+[sum(x*u for x,u in zip(form,z)) for form in extra]
    signatures=list(zip(*(values(z) for z in UNITS)))
    representatives=list({v:signatures.index(v) for v in signatures}.values())
    pairs=list(combinations(representatives,2))
    _,den=lag_values(UNITS[0],box)
    ls,rs,pad=cert["lag"],cert["rlt"],cert["pad"]
    assert type(pad) is int and pad>=0
    for entries,lim in [(ls,len(den)),(rs,len(pairs))]:
        assert len({j for j,v in entries}) == len(entries)
        assert all(type(j) is int and type(v) is int and v>0 and 0<=j<lim for j,v in entries)
    total=sum(v for j,v in ls)
    assert total>0
    scale=lcm(W*M*M,target.denominator,*(den[j]*total for j,v in ls))
    lag_coeff=[(j,v*(scale//(den[j]*total))) for j,v in ls]
    rlt_coeff=[(*pairs[j],v) for j,v in rs]
    cost=24*target.numerator*(scale//target.denominator)
    rlt_unit=scale//(W*M*M)
    lift=pad*(scale//W)

    def evaluate(z):
        v,_=lag_values(z,box)
        g=values(z)
        return (sum(a*v[i] for i,a in lag_coeff)-cost*z[0]**2
                -rlt_unit*sum(a*g[i]*g[j] for i,j,a in rlt_coeff)
                +lift*(sum(b*b for b in z[1:])-11*z[0]**2))
    diagonal=[evaluate(z) for z in UNITS]
    gram=[[0]*K for _ in range(K)]
    for i in range(K):
        gram[i][i]=2*diagonal[i]
        for j in range(i+1,K):
            both=tuple(a+b for a,b in zip(UNITS[i],UNITS[j]))
            gram[i][j]=evaluate(both)-diagonal[i]-diagonal[j]
    return rational_pivots(gram)


def verify_localization(target):
    sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"twelve"))
    from weighted_branch import verify
    from fit import replay
    base=Path(__file__).resolve().parent.parent/"twelve"
    fit=json.loads((base/"fits.jsonl").read_bytes().splitlines()[0])
    upper,_=replay(fit["champions"][0]["profile"],fit["scale"])
    loc=verify(json.loads((base/"weighted-certificate.json").read_bytes()),upper)
    assert target<=upper and F(loc["rimMagnitudeLower"])>=F(986,1000)
    assert all(F(x)<=F(y,M) for x,y in zip(loc["exactOddLimits"],ODD))
    assert all(F(x)<=F(y,M) for x,y in zip(loc["exactPrefixLimits"],PREFIX))
    return upper


def audit(tree,box,target,pending):
    if "cert" in tree:
        assert check_leaf(box,tree["cert"],target), "nonpositive Gram"
        return 1
    if "split" not in tree:
        pending.append(box)
        return 0
    i,mid=tree["split"]
    assert type(i) is int and type(mid) is int and 0<=i<12
    lo,hi=box[i]
    assert lo<mid<hi and len(tree["children"])==2
    return sum(audit(child,box[:i]+[part]+box[i+1:],target,pending)
               for child,part in zip(tree["children"],[(lo,mid),(mid,hi)]))


def main():
    if not __debug__:
        raise SystemExit("Run without -O.")
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("certificate",type=Path)
    ap.add_argument("--frontier",type=Path)
    args=ap.parse_args()
    data=json.loads(args.certificate.read_bytes())
    target=F(data["target"])
    upper=verify_localization(target)
    pending=[]
    leaves=audit(data["tree"],ROOT,target,pending)
    if args.frontier:
        args.frontier.write_text(json.dumps({"units":M,"coordinates":["e"+str(i) for i in range(6)]+["y"+str(i) for i in range(6)],"pending":pending},separators=(",",":"))+"\n")
    print(json.dumps({"bound":str(target),"upper":str(upper),"leaves":leaves,"open":len(pending),
                      "status":"PARTIAL" if pending else "CERTIFIED"}))


if __name__=="__main__":
    main()
