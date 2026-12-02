#!/usr/bin/env python3
"""Exact logical bounds from separate binary-outcome margins, not a clinical estimator."""
import csv, sys

def bounds(N, m, e, a, b, d):
    if not (0<=a<=m<=N and 0<=b<=e<=N and max(0,m+e-N)<=d<=min(m,e)): raise ValueError('Inconsistent margins/overlap')
    # Minimum successes in the overlapping eligible subgroup for each allergen.
    lo_m=max(0,a-(m-d)); lo_e=max(0,b-(e-d))
    return max(0,lo_m+lo_e-d),min(d,a,b)

ARMS={'omalizumab':(118,41,51,27,34),'placebo':(59,21,20,2,0)}

def main():
    w=csv.writer(sys.stdout); w.writerow(['arm','arm_n','milk_eligible','egg_eligible','milk_success','egg_success','dual_eligible_assumed','dual_success_min','dual_success_max','dual_fraction_min','dual_fraction_max'])
    for arm,(N,m,e,a,b) in ARMS.items():
        for d in range(max(0,m+e-N),min(m,e)+1):
            lo,hi=bounds(N,m,e,a,b,d)
            w.writerow([arm,N,m,e,a,b,d,lo,hi,lo/d if d else '',hi/d if d else ''])
if __name__=='__main__':main()
