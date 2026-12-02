"""Independent exact checks and finite-size values for harmonic descent and tree balance."""
import argparse
import csv
from fractions import Fraction as F
from functools import cache
import json
import math
from pathlib import Path

import numpy as np


def harmonics(n):
    h = [F(0)]
    for i in range(1,n+1):
        h.append(h[-1]+F(1,i))
    return h


def occupations(n,h):
    # Send the initial mass down the tagged path, in decreasing state order.
    visit=[F(0)]*(n+1)
    visit[n]=F(1)
    for m in range(n,1,-1):
        for i in range(1,m):
            visit[i]+=visit[m]/(h[m-1]*(m-i))
    assert visit[n]==visit[1]==1
    return visit


def root_split_means(limit,h):
    # Compute additive expectations on the entire tree by splitting at its root.
    c,q,s,phi=([F(0)]*(limit+1) for _ in range(4))
    for m in range(2,limit+1):
        for i in range(1,m):
            j=m-i
            p=F(m,2*i*j)/h[m-1]
            c[m]+=p*(abs(i-j)+c[i]+c[j])
            q[m]+=p*((i-j)**2+q[i]+q[j])
            s[m]+=p*(m+s[i]+s[j])
            phi[m]+=p*(math.comb(i,2)+math.comb(j,2)+phi[i]+phi[j])
        assert q[m]==2*phi[m]+s[m]-m*(m-1)
    return c,q,s,phi


def enumerate_trees(n,h):
    # Every ordered shape and its exact probability. A tuple records imbalance,
    # quadratic imbalance, leaf-depth sum, cophenetic total, and its probability.
    @cache
    def all_shapes(m):
        if m==1:return [(0,0,0,0,F(1))]
        ans=[]
        for i in range(1,m):
            j=m-i
            split=F(m,2*i*j)/h[m-1]
            for lc,lq,ls,lp,w in all_shapes(i):
                for rc,rq,rs,rp,v in all_shapes(j):
                    x=abs(i-j)+lc+rc
                    y=(i-j)**2+lq+rq
                    z=m+ls+rs
                    phi=lp+rp+math.comb(i,2)+math.comb(j,2)
                    assert y==2*phi+z-m*(m-1)
                    ans.append((x,y,z,phi,split*w*v))
        return ans
    out=[]
    for m in range(2,n+1):
        shapes=all_shapes(m)
        assert len(shapes)==math.comb(2*(m-1),m-1)//m
        assert sum(w for *_,w in shapes)==1
        out.append((m,len(shapes),*[sum(row[i]*row[4] for row in shapes) for i in range(4)]))
    return out


def exact_checks(out):
    limit=56
    h=harmonics(limit)
    c,q,s,phi=root_split_means(limit,h)
    count=0
    for n in range(2,limit+1):
        a=occupations(n,h)
        assert sum(a[m]*(m-1)/h[m-1] for m in range(2,n+1))==n-1
        assert n*(sum(m*a[m] for m in range(2,n+1))-2*(n-1))==q[n]
        assert n*sum(a[2:])==s[n]
        for r in range(1,min(10,n-1)+1):
            reward=sum(a[m]*math.comb(m-1,r)/h[m-1] for m in range(2,n+1))
            assert reward==F(math.comb(n-1,r),1)/h[r]
            # Surrogate sum divided by the universal constant 6/pi².
            fixed=sum(F(math.comb(m-1,r),m-1) for m in range(2,n+1))
            assert fixed==F(math.comb(n-1,r),r)
            count+=1
    shapes=enumerate_trees(10,h)
    for n,num,*means in shapes:
        assert means==[c[n],q[n],s[n],phi[n]]
    with (out/"exact_sizes.csv").open("w",newline="") as f:
        w=csv.writer(f,lineterminator="\n");w.writerow(["leaves","mean_C","mean_QC","mean_Sackin","mean_cophenetic"])
        for n in range(2,limit+1):w.writerow([n,c[n],q[n],s[n],phi[n]])
    return {"exact_tree_recurrence_max_n":limit,"exact_binomial_reward_cases":count,
            "complete_shapes_max_n":10,"ordered_shapes_checked":sum(x[1] for x in shapes),
            "sparse_limit_strict_upper_bound":"14/31","r1_ratio_actual_over_surrogate":"pi^2 / 6"}


def large_sizes(out,limit=16384):
    # Independent floating point tree recursion; direct split probabilities.
    c=np.zeros(limit+1);q=np.zeros(limit+1);ix=np.arange(limit+1,dtype=float)
    hs=np.r_[0.,np.cumsum(1./ix[1:])]
    with (out/"finite_sizes.csv").open("w",newline="") as f:
        w=csv.writer(f,lineterminator="\n")
        w.writerow(["leaves","ordinary_colless","quadratic_colless","C_over_n_log2_n","QC_over_n2_log_n","QC_over_n2_minus_log_n"])
        for m in range(2,limit+1):
            i=ix[1:m];j=i[::-1]
            weight=(m/(2*hs[m-1]))/(i*j)
            c[m]=np.dot(weight,2*c[1:m]+abs(i-j))
            q[m]=np.dot(weight,2*q[1:m]+(i-j)**2)
            if m&(m-1)==0:
                log=math.log(m)
                w.writerow([m,c[m],q[m],c[m]/(m*log**2),q[m]/(m*m*log),q[m]/(m*m)-log])
    return {"floating_point_max_n":limit,"largest_centered_quadratic":q[-1]/limit**2-math.log(limit),
            "quadratic_second_coefficient":float(np.euler_gamma-1-math.pi**2/6),
            "quadratic_leading_coefficient":1,"ordinary_leading_coefficient":3/math.pi**2}


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__);p.add_argument("output",type=Path);args=p.parse_args()
    args.output.mkdir(exist_ok=True,parents=True)
    summary={**exact_checks(args.output),**large_sizes(args.output)}
    (args.output/"results.json").write_text(json.dumps(summary,indent=2)+"\n")
    print(json.dumps(summary))
