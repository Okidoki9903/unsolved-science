"""Construct and independently score a terminal triangle and a band of regular donors."""
from collections import Counter
from itertools import groupby
from pathlib import Path
from random import Random
from runpy import run_path


HERE=Path(__file__).resolve().parent
layout = run_path(str(HERE/"literal_controls.py"))
score = run_path(str(HERE/"native.py"))["verify_graph"]


def require(ok,msg):
    if not ok:raise ValueError(msg)


def run(w,lo,hi,letter,minimum):
    pos=lo
    for ch,seq in groupby(w[lo:hi]):
        count=sum(1 for _ in seq)
        if ch==letter and count>=minimum:return pos,count
        pos+=count
    raise ValueError('the required run was absent')


def tagged_rows(s):
    widths = layout["rows"](s,"direct O")
    roles = ["A"]+["early"]*(2*s-2)+["H","F"]+["late"]*(2*s-3)+["Z"]
    return [(width,gap,role) for (width,gap),role in zip(widths,roles,strict=True)]


def tagged_frame(table,moves):
    placed = layout["frame"]([(width,gap) for width,gap,_ in table],moves)
    return [(*row,item[2]) for row,item in zip(placed,table,strict=True)]


def construct(s,w,p,p_right):
    c=2*s-1; n=4*s-1; top=3*n+1
    require(s>=1000 and len(w)==2*c and w[c-1:c+1]=='RL','opposite-center hypotheses')
    parts=(w[:p],w[p:c],w[c:2*c-p_right],w[2*c-p_right:])
    require(s-4<=min(p,p_right)<=max(p,p_right)<=s-1 and
            sum(part.count(ch) for part,ch in zip(parts,'RLRL'))<=14 and abs(w.count('L')-c)<=2,'four pieces')
    startL,_=run(w,0,p,'L',2);startR,lengthR=run(w,p,c,'R',62)
    rows = tagged_rows(s)
    a=w[:c].count('L'); f=int(w[0]=='L')
    for q in range(32,49):
        posL=[i for i in range(c,c+s) if w[i]=='L'][q]
        d=posL-c; r=d-1
        require(31<=r<=61 and r<lengthR,'R donor count')
        moves=w[:startL]+w[startL+1:startR]+w[startR+r:]
        I=range(250,250+r);donor_rows={2*s+(2*s-3-t) for t in I}
        keep=[row for i,row in enumerate(rows[:-1]) if i not in donor_rows]
        require(moves[c]=='L' and len(keep)==len(moves)+1,'shortened macro')
        frame = tagged_frame(keep,moves)
        u=frame[c][0];H=u+6*s
        require(u==a-1+q+f,'central coordinate')
        Fhigh=u+8*s-1
        if any(right-g==Fhigh for _,right,g,tag in frame if tag=='early'):continue
        V=frame[startL][1];A=frame[startR-1][0];U,R,_,_=frame[-1]
        zrow=(V,V-5*s,V-5*s+1)
        graft=[(A,A+6*s-2-t,A+6*s+1+t) for t in I]
        ztips=set(zrow[1:]);low_graft={b for _,b,_ in graft};hi_graft={b for _,_,b in graft}
        require(32<=u-A<=62 and H+745<8*s-1 and R>Fhigh,'band margins')
        counts=Counter();graph=[]
        extra=U-(w.count('L')-1+f+2*s-1)
        require(extra in (0,r),'omitted block displacement')
        counts['omission moves '+('L' if extra else 'R')]+=1
        counts['initial '+w[0]]+=1
        for left,right,g,tag in frame:
            lo,hi=left+g,right-g
            if tag=='A':tip=8*s-1
            elif tag=='H':tip=H
            elif tag=='F':tip=Fhigh
            elif tag=='early':tip=lo if lo<=u+2*s-1 else hi
            else:
                require(tag=='late','unrecognized bank row')
                tip=hi if lo in ztips or lo in low_graft else lo
                if tip==hi:
                    counts['terminal' if lo in ztips else 'regular']+=1
                    require(H<tip<8*s-1 and tip not in hi_graft,'switched late high')
            graph.append((left,right,tip))
        graph[startR:startR]=graft
        graph.insert(startL+1,zrow)
        if moves[0]=='L':graph=[tuple(top-x for x in tri) for tri in graph]
        score(s,w,graph)
        return q,counts
    raise ValueError('every high F was occupied')


def sample(s,rng):
    p=s-rng.randint(1,4); pr=s-rng.randint(1,4); c=2*s-1
    while True:
        bits=list('L'*p+'R'*(c-p)+'L'*(c-pr)+'R'*pr)
        for i in rng.sample([j for j in range(2*c) if j not in (c-1,c)],rng.randrange(15)):
            bits[i]='R' if bits[i]=='L' else 'L'
        if abs(bits.count('L')-c)<=2:return ''.join(bits),p,pr


if __name__=='__main__':
    rng=Random(38631);stats=Counter();levels=Counter()
    for s in (1000,1017,1350):
        for j in range(15):
            w,p,pr=sample(s,rng);q,counts=construct(s,w,p,pr);stats.update(counts);levels[q]+=1
    s=1000;c=2*s-1;p=s-1
    for k in range(8):
        w=list('L'*p+'R'*(c-p)+'L'*(c-p)+'R'*p)
        i=(s+30)//2+1
        for j in range(k):w[i+j]='R';w[p+20+j]='L'
        if k==0:w[4*s-252]='L'
        q,counts=construct(s,''.join(w),p,p)
        if k:require(q==33+k,'adversarial consecutive F collisions')
        stats.update(counts);levels[q]+=1
    w=list('L'*p+'R'*(c-p)+'L'*(c-p)+'R'*p);w[0]='R'
    q,counts=construct(s,''.join(w),p,p);stats.update(counts);levels[q]+=1
    require(all(stats[k] for k in ('initial L','initial R','omission moves L','omission moves R','terminal','regular')),('missing control',stats))
    print('literal labeled graphs',sum(levels.values()),'choices',dict(levels),'switched late rows',dict(stats))
