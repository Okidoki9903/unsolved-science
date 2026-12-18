"""Construct full graphs for fixed positive cases of the paired inner-run criterion."""
from argparse import ArgumentParser
from itertools import groupby
from pathlib import Path
from random import Random
from runpy import run_path
from collections import Counter

HERE=Path(__file__).resolve().parent

def key(s,l,r,w):
    c=2*s-1;x=w[:s-l[0]];y=w[c:c+s+r[0]-1]
    return M['requirements'](P['bank'],s,l,r,M['outer_record'](x,s+l[2]-l[0]-l[1]),y),tuple(map(len,y.split('R')))
def materialize(s,l,r,w):
    j,x,y,f=l;h,X,Y,F=r;c=2*s-1;p=s-j;k=y-j-x;a=s+k;n=4*s-1
    rows=D['tagged_rows'](s);first=w[:p].index('LL');last=w[:p].rindex('LL')
    if first>last:raise ValueError("no anchor")
    b,B,hits=M['outer_record'](w[:p],a);inner=w[c:c+s+h-1];xx=[u for u,g in enumerate(inner) if g=='L']
    for q in range(max(1,(Y-h-X)-k),min(17,len(xx))):
        hR=xx[q]-q;rr=xx[q]-1;u=a-1+q+f;pat=tuple(int(v=='R') for v in inner[xx[q]+1:xx[q]+4])
        H=u+6*s;Fhigh=u+8*s-1
        for sign,lp,base in ((1,first,b),(-1,last,B)):
            level=q+sign
            if level in hits:continue
            if s<max(12,j+2*x+2,2*j+x+k+q+2,4*b+2-k-level,2*j+4*(x-B)+x+k+level+3):continue
            rp=p
            for ch,seq in groupby(w[p:c]):
                size=sum(1 for _ in seq);start=rp;rp+=size
                if ch!='R' or size<rr+1:continue
                moves=w[:lp]+w[lp+1:start]+w[start+rr:];early=D['tagged_frame'](rows[:c+2],moves[:c+1])
                if any(right-gap==Fhigh for left,right,gap,tag in early if tag=='early'):raise ValueError('predicted absent early hit',q,sign)
                anchor=early[start-1][0];V=early[lp][1];z=k+q+base+2;L=u-anchor
                if L!=q+w[rp:c].count('L'):raise ValueError('R run orientation')
                ds=P['bank'](z,L,rr,Y-hR,pat)
                if ds is None:continue
                maxt,depth,upper,ds=ds
                if s<max((u-s)+upper+2,depth+1,rr+depth-h+3,(depth+maxt+4)//2,maxt+3,
                         rr+2,k+q-(k-(Y-h-X))+3,(depth+(k-(Y-h-X))+rr-k-q-2)//3+1):continue
                omitted={4*s-3-t for t in ds}
                frame=D['tagged_frame']([row for i,row in enumerate(rows[:-1]) if i not in omitted],moves)
                Z=(V,V-5*s,V-5*s+1);caps=[(anchor,anchor+6*s-2-d,anchor+6*s+1+d) for d in ds]
                tips=set(Z[1:])|{v for _,v1,v2 in caps for v in (v1,v2)}
                graph=[]
                for left,right,gap,tag in frame:
                    lo=left+gap;hi=right-gap
                    tip={'A':8*s-1,'H':H,'F':Fhigh,'early':lo if lo<=u+2*s-1 else hi,'late':hi if lo in tips else lo}[tag]
                    graph.append((left,right,tip))
                graph[start:start]=caps;graph.insert(lp+1,Z)
                if f:graph=[tuple(3*n+1-v for v in row) for row in graph]
                D['score'](s,w,graph)
                return q,rr,L-q,lp==last
    raise ValueError('criterion predicted a labeling',s,l,r,w)
def check():
    pick=Random(42017);cnt=Counter();cases=rows()
    for s in (17,23,29,35,36,37):
        for idx in (11,17,53,63,83,113,189,206,259,282,490):
            _,l,r=cases[idx]
            for rep in range(12):
                w=A['half'](s,l,pick)+A['half'](s,r,pick)[::-1].translate(flip)
                a=key(s,l,r,w);v=w[::-1].translate(flip);b=key(s,r,l,v)
                if M['compare'](a,b):
                    q,rr,free,last=materialize(s,l,r,w);cnt['positive']+=1;cnt['prior L in second piece']+=int(free<l[2])
                else:cnt['no claim']+=1
    if cnt!=Counter({'positive':770,'no claim':22,'prior L in second piece':182}):raise ValueError(cnt)
    print(dict(cnt))

if __name__=='__main__':
    c=ArgumentParser();c.add_argument('--base',type=Path,default=HERE.parent);base=c.parse_args().base.resolve()
    old=run_path(str(base/'verify.py'));M=run_path(str(HERE/'paired.py'))
    A=old['load']('donors')['base'];P=old['load']('banks')['P']
    rows=old['load']('donors')['cases'];D=A['direct'];flip=A['flip']
    check()
