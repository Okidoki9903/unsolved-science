from collections import Counter
from itertools import combinations
from runpy import run_path
from pathlib import Path
from random import Random
def row_identities():
    oldsource=Path(__file__).resolve().parent.parent/'repeated.py'
    g=run_path(str(oldsource));rng=Random(210013);tests=0;switch=0
    for m in range(13,27):
        for a in range(1,min(m//2+1,7)):
            for d in range(1,min(a+1,m-a)+1):
                ss=min(d,max(0,a-2));r=d-ss
                zs=list(range(m+3,2*m-ss))
                old=''.join(rng.choice('LR') for _ in range(2*m-a-1))+'R'+'L'*(a+d)+'R'+''.join(rng.choice('LR') for _ in range(2*m-d))
                c=2*m;work=(old[:c]+old[c+d:]).translate(g['FLIP'])
                rows=g['H']['raw'](m);A=old[:c].count('L');T=old.count('L')
                bonus=old[m-2]=='R';f=old[0]=='R'
                for it in range(2):
                    chosen=sorted(rng.sample(zs,r)+list(range(2*m-ss,2*m)))
                    omit={c+2+j for j in chosen}
                    frame=g['FRAME']([row for i,row in enumerate(rows) if i not in omit],work)
                    u=frame[c][0]
                    for i,(l,x,small,k) in enumerate(frame[:c]):
                        if k!='early':continue
                        e=i>m-2
                        drop=2*m-A-i+old[:i].count('L')+(1-e)*bonus
                        if (u-l!=drop or x-small!=u+8*m+6+i-e-drop or l+small!=u+4*m-1-2*i-drop):raise ValueError(m,'early')
                        if frame[-1][1]-(x-small)<4*m-2-T+old[:i].count('L')-2*i+ss+(1-e)*bonus+e:raise ValueError(m,'last-right bound')
                        tests+=1
                    tail=old[c+1+d:]
                    for j in range(2*m):
                        if j in chosen:continue
                        before=[z for z in chosen if z<j]
                        ct=tail[:j+1-len(before)].count('L')+sum(tail[z-h]=='L' for h,z in enumerate(before))
                        l,x,small,k=frame[c+2+j-len(before)]
                        q=2*m-j
                        if (q==ct)!=(l+small==u+4*m+1):raise ValueError(m,'K low identification',j,q,ct)
                        if q==ct:
                            switch+=1
                            if x-small!=u+10*m+2-3*q:raise ValueError(m,'G high')
                        tests+=1
    if (tests,switch)!=(54376,455):raise ValueError('row-control domain',tests,switch)
    print(tests,'earlier/late literal rows,',switch,'K-low hits')

def run():
    source=Path(__file__).resolve().parent.parent/'repeated.py'
    raw=run_path(str(source));core=raw['hilton_core'];rng=Random(5801314)
    labels=Counter()
    for m in (13,14,16,19,20):
        c=2*m
        for test in range(110):
            a=rng.randrange(1,6);d=rng.randrange(1,min(a+1,m-a)+1)
            w=list('R'*(4*m+1));w[c-a:c+d]='L'*(a+d)
            rate=rng.choice((.02,.09,.2,.3))
            for i in list(range(c-a-1))+list(range(c+d+1,4*m+1)):
                if rng.random()<rate:w[i]='L'
            old=''.join(w);P=[old[:i].count('L') for i in range(2*m+1)]
            A=P[-1];T=old.count('L');b=int(old[m-2]=='R');ob=int(old[m]=='R')
            if T>2*m or not any(T-P[i]<=i+ob and 2*i+A-P[i]<=2*m+ob-1 for i in range(1,m)):continue
            ss=min(d,max(0,a-2));r=d-ss
            early=[i for i in range(1,2*m-1) if i!=m-2]
            D={i:2*m-A-i+P[i]+(i<=m-2)*b for i in early}
            truehigh={i:8*m+6+i-(i>m-2)-D[i] for i in early}
            chosen={i for i in early if 4*m-1-2*i-D[i]>=2*m-2}
            usecount=0;tail=old[c+1+d:]
            for zs in combinations(range(m+3,2*m-ss),r):
                upper={8*m+5-z for z in zs}
                affected={i for i in early for z in zs if D[i]==2*z-2*i-3}
                allhigh={truehigh[i] for i in affected|chosen}
                if allhigh&upper or any(4*m-2-T+P[i]-2*i+ss+(i<=m-2)*b+(i>m-2)<=0
                       for i in affected for z in zs if z>8*m//5 and D[i]==2*z-2*i-3):continue
                low=8*m+1 in allhigh
                if low:
                    failed=False
                    for j in range(2*m-ss):
                        if j in zs:continue
                        q=2*m-j
                        before=[z for z in zs if z<j]
                        count=tail[:j+1-len(before)].count('L')+sum(tail[z-h]=='L' for h,z in enumerate(before))
                        if q==count and 10*m+2-3*q in upper|allhigh:failed=True;break
                    if failed:continue
                core.__globals__['extra_donors']=lambda *args:tuple(zs)
                graph,method=core(m,old,a,d);raw['AUDIT'](graph,old)
                labels[method[0]]+=1;usecount+=1
                if usecount==2:break
    if dict(labels)!={'K high':584,'K low':25,'K low with late switch':19}:
        raise ValueError('expected both K choices and switched G controls',labels)
    print(dict(labels),sum(labels.values()),'complete words/placement checks')

if __name__=='__main__':row_identities();run()
