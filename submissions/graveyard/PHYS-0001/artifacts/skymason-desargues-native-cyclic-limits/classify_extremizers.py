#!/usr/bin/env python3
"""Cross-check which support is needed at the rank frontier."""
import math
from pathlib import Path
from reproduce import R7,R10

def auto(R):
    m=len(R)
    ov=[[(a&b).bit_count() for b in R] for a in R]
    C=[sum(1<<i for i in range(m) if R[i]>>j&1) for j in range(m)]
    src=sorted(C);p=[];used=set()
    def run():
        i=len(p)
        if i==m:
            return int(sorted(sum(1<<p[k] for k in range(m) if c>>k&1) for c in C)==src)
        count=0
        for j in range(m):
            if j in used or any(ov[i][u]!=ov[j][v] for u,v in enumerate(p)):continue
            used.add(j);p.append(j)
            count+=run()
            p.pop();used.remove(j)
        return count
    return run()

def main():
    hist={}
    for line in Path(__file__).with_name("full-support-census.txt").read_text().splitlines():
        words=line.split()
        if words[0]=="hist":
            m,c,g=map(int,words[1:4])
            h=list(map(int,words[4:]))
            hist.setdefault(m,[0]*(m+1))
            assert len(h)==m+1 and (c in (0,1) and g in (0,1))
            if c:hist[m]=[a+b for a,b in zip(hist[m],h)]
    best={m:max(i for i,v in enumerate(h) if v) for m,h in hist.items()}
    assert best=={4:0,5:0,6:2,7:3,8:2,9:3,10:4}
    for m,R in ((7,R7),(10,R10)):
        z=auto(R)
        numerator=math.factorial(m)*m
        denominator=z*math.comb(m,3)
        assert numerator%denominator==0
        matched=numerator//denominator
        print(m,z,matched,hist[m][best[m]])
        assert matched==hist[m][best[m]]
    pairs=[(m,n) for m in sorted(best) for n in sorted(best) if m<=n and 20*best[m]*best[n]>=3*m*n]
    assert pairs==[(7,7),(7,10),(10,10)]
    print('Pairs that survive the limiting-rate screen:',pairs)

if __name__=='__main__':main()
