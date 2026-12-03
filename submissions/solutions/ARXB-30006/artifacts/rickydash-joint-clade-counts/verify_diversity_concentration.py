"""Certify diversity PMFs by all avoidance moments using integer split arithmetic."""

from fractions import Fraction
import json
from math import comb, lcm
from pathlib import Path
import sys

import numpy as np


def check_summary(n,record):
    law = {int(k):Fraction(p) for k,p in record["diversity_pmf"].items()}
    assert sum(law.values())==1 and min(law.values())>0
    assert all(2<=k<=n-1 for k in law)
    assert Fraction(record["max_atom"])==max(law.values())
    assert record["modal_counts"]==sorted(k for k in law if law[k]==max(law.values()))
    cumulative = {k:sum(p for j,p in law.items() if j<=k) for k in sorted(law)}
    assert record["quartiles"]==[min(k for k,c in cumulative.items() if c>=level)
                                 for level in (Fraction(1,4),Fraction(1,2),Fraction(3,4))]
    # Total variation as one minus the mass common to both probability laws.
    shifted_tv = 1-sum(min(p,law.get(k-1,0)) for k,p in law.items())
    assert shifted_tv==Fraction(record["unit_shift_total_variation"])
    for key,value in record["total_variation_to_uniform_modulo"].items():
        m=int(key)
        common=sum(min(Fraction(1,m),sum(p for k,p in law.items() if k%m==r)) for r in range(m))
        assert 1-common==Fraction(value)
    return law


def verify(records):
    hosts={r["leaves"]:r for r in records}
    maximum=max(hosts)
    den=[1,1,1]
    previous=[None,np.array([1],dtype=object),np.array([1],dtype=object)]
    moment_count=0
    avoided_sets=0
    for s in range(3,maximum+1):
        h=sum((Fraction(1,k) for k in range(1,s)),Fraction(0))
        # Work with each oriented probability before combining mirror splits.
        qs=[(Fraction(1,i)+Fraction(1,s-i))/(2*h*den[i]*den[s-i]) for i in range(1,s)]
        scale=lcm(*(q.denominator for q in qs))
        den.append(scale)
        coeff=[q.numerator*(scale//q.denominator) for q in qs]
        width=1<<(s-3)
        row=np.empty(width,dtype=object) if s<maximum else None
        moments=[0]*(s-2)
        for start in range(0,width,1<<14):
            masks=np.arange(start,min(start+(1<<14),width),dtype=np.uint32)
            total=np.zeros(len(masks),dtype=object)
            for i in range(1,s//2+1):
                k=s-i
                multiple=coeff[i-1] if i==k else coeff[i-1]+coeff[k-1]
                pi=previous[i][masks & (len(previous[i])-1)]
                pk=previous[k][masks & (len(previous[k])-1)]
                total+=multiple*pi*pk
            if row is not None:
                row[start:start+len(total)]=total
            if s in hosts:
                degree=np.bitwise_count(masks)
                for r in range(len(moments)):
                    moments[r]+=sum(total[degree==r])
        if row is not None:
            # The additional high bit forbids the current root, giving zero.
            previous.append(np.concatenate([row,np.zeros(width,dtype=object)]))
        if s in hosts:
            law=check_summary(s,hosts[s])
            for r,count in enumerate(moments):
                claimed=sum(p*comb(s-1-d,r) for d,p in law.items())
                assert Fraction(count,scale)==claimed,(s,r)
                moment_count+=1
            avoided_sets+=width
    return {"all_avoidance_sets_for_reported_hosts":avoided_sets,
            "exact_binomial_moments_of_missing_sizes":moment_count,
            "finite_pmf_hosts":sorted(hosts)}


if __name__=="__main__":
    data=json.loads(Path(sys.argv[1]).read_text())
    print(json.dumps(verify(data["finite"]),indent=2))
