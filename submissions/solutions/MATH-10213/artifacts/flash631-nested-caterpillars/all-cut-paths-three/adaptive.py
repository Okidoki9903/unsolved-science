"""Replay every admitted scalar case for the adaptive O'Keefe donors."""
from argparse import ArgumentParser
from collections import Counter
from itertools import product
from pathlib import Path
from random import Random
from runpy import run_path
import json

HERE = Path(__file__).resolve().parent
direct = run_path(str(HERE/"direct.py"))
run, require = direct["run"],direct["require"]
flip = str.maketrans("LR","RL")


def settings(left,right):
    j,x,y,f=left;h,x2,y2,_=right
    k=y-j-x; delta=k-(y2-h-x2)
    q0=max(2,-delta,4-k-f)
    end=q0+x+1
    rmax=end+y2-1
    base=max(12,rmax*(y+1)+y-j+2,j+2*x+2,2*j+x+k+end+2)
    min_s=base
    for q in range(q0,end+1):
        u=k-1+q+f
        dz=k+q+x+2
        r=q+y2-1
        L=q+y
        t=max(1,2*dz-3+L,r-3*q+3*y2)
        D=L+t+r+1
        min_s=max(min_s,u+2*D-1,D+1,r+D-h+3,(D+t+r+4)//2,
                  t+r+2,r+2,k+q-delta+3,(D+delta+r-k-q-2)//3+1)
    return min_s,q0,end


def approved(l,r):
    j,x,y,f=l;h,X,Y,F=r;k=y-j-x;kk=Y-h-X
    delta=k-kk
    return (abs(delta)<=2 and (x or f) and (X or F) and
            x+y+X+Y<=14 and y<=2*j+1 and Y<=2*h+1 and
            x<=3+int(Y>0)+2*F-delta-2*j and X<=3+int(y>0)+2*f+delta-2*h)


def half(s,case,rng):
    j,x,y,f=case;p=s-j;c=2*s-1
    w=list('L'*p+'R'*(c-p))
    if not f:w[0]='R'
    for i in rng.sample(range(1,p),x-(1-f)):w[i]='R'
    for i in rng.sample(range(p,c-1),y):w[i]='L'
    return ''.join(w)


def build(s,w,left,right):
    if settings(right,left)[0]<settings(left,right)[0]:
        left,right=right,left;w=w[::-1].translate(flip)
    floor,q0,qmax=settings(left,right);require(s>=floor,'s outside certified bounds')
    j,x,y,f=left;h,X,Y,_=right;k=y-j-x
    c=2*s-1;n=4*s-1;top=3*n+1;p=s-j
    lpos,_=run(w,0,p,'L',2);rpos,_=run(w,p,c,'R',qmax+Y)
    rows=direct["tagged_rows"](s)
    for q in range(q0,qmax+1):
        pos=next(i for i in range(c,2*c) if w[i]=='L' and w[c:i].count('L')==q)
        d=pos-c;r=d-1;rmax=q+Y-1
        mov=w[:lpos]+w[lpos+1:rpos]+w[rpos+r:]
        u=k-1+q+f+s;dz=k+q+x+2;L=q+y
        t=max(1,2*dz-3+L,rmax-3*q+3*Y)
        donors=range(t,t+r);omitted={2*s+2*s-3-b for b in donors}
        keep=[row for i,row in enumerate(rows[:-1]) if i not in omitted]
        v=direct["tagged_frame"](keep,mov);l=v[c][0];H=u+6*s;F=u+8*s-1
        require(l==u and mov[c]=='L' and d<=q+Y,'central count')
        if any(hi-gap==F for _,hi,gap,kind in v if kind=='early'):continue
        V=v[lpos][1];A=v[rpos-1][0]
        Z=(V,V-5*s,V-5*s+1)
        graft=[(A,A+6*s-2-b,A+6*s+1+b) for b in donors]
        ztips=set(Z[1:]);low={b for _,b,_ in graft};high={b for _,_,b in graft}
        D=L+t+rmax+1
        require(max(x-H for x in ztips)<0 and all(4<=H-x<=dz for x in ztips),'terminal deficits')
        tips=[];counts=Counter()
        for a,b,g,kind in v:
            lo,hi=a+g,b-g
            if kind=='A':vtx=8*s-1
            elif kind=='F':vtx=F
            elif kind=='H':vtx=H
            elif kind=='early':vtx=lo if lo<=u+2*s-1 else hi
            else:
                require(kind=='late','frame tags');vtx=lo
                if lo in ztips|low:
                    vtx=hi;counts['terminal' if lo in ztips else 'regular']+=1
                    require(1<=hi-H<=2*D-3 and hi<8*s-1 and hi not in high,'switched high')
            tips.append((a,b,vtx))
        tips[rpos:rpos]=graft;tips.insert(lpos+1,Z)
        if f:tips=[tuple(top-x for x in triangle) for triangle in tips]
        direct['score'](s,w,tips)
        return q,counts
    raise ValueError('no F gap',left,right)


def replay(controls):
    halves = list(product(range(1,5),range(7),range(10),range(2)))
    rng = Random(42783)
    outcomes = Counter()
    q_choices = Counter()
    cutoff = 0
    records = 0
    for left,right in product(halves,repeat=2):
        if not approved(left,right):
            continue
        records += 1
        s = min(settings(left,right)[0],settings(right,left)[0])
        if s>cutoff:
            cutoff = s
            worst = (left,right)
        if controls:
            word = half(s,left,rng)+half(s,right,rng)[::-1].translate(flip)
            q,moves = build(s,word,left,right)
            outcomes.update(moves)
            q_choices[q] += 1
    require((records,cutoff)==(1468,135),"wrong adaptive inventory")
    result = {"records":records,"s cutoff":cutoff,"limiting record":worst}
    if controls:
        require((outcomes["terminal"],outcomes["regular"])==(2825,4206),"wrong literal controls")
        result["literal graphs"] = sum(q_choices.values())
        result["late switches"] = dict(outcomes)
        result["q choices"] = dict(q_choices)
    print(json.dumps(result))


if __name__=="__main__":
    parser = ArgumentParser()
    parser.add_argument("--bounds-only",action="store_true")
    replay(not parser.parse_args().bounds_only)
