"""Sufficient fixed-special/one-stream layouts for all symbolic end-load pairs."""

from itertools import combinations
from pathlib import Path
from runpy import run_path

import z3

HERE=Path(__file__).resolve().parent
count=run_path(str(HERE/"ordinary_symbolic.py"))["count"]


def frow(lo,hi,role,base_w,base_g,dw=1,dg=2):
    return (lo,hi,role,base_w,dw,base_g,dg)


def point(i,role,width,gap):
    return frow(i,i,role,width,gap)


def shapes(m,name):
    n=4*m if name in ("reverse","original","Davies") else 4*m-1
    if name=="reverse":
        return n,2*m-1,True,[
            frow(0,m-2,"early",12*m,4*m-3),
            point(m-1,"unit",11*m+1,1),
            frow(m,2*m-3,"early",11*m-1,2*m-3),
            point(2*m-2,"H",10*m+1,2*m-1),
            point(2*m-1,"F",10*m,4*m-1),
            frow(2*m,n-1,"late",8*m+1,4*m)]
    if name=="original":
        return n,2*m,True,[
            frow(0,2*m-1,"early",12*m,4*m),
            point(2*m,"H",10*m,4*m-1),
            point(2*m+1,"F",8*m-1,2*m-1),
            frow(2*m+2,3*m,"late",8*m-2,4*m-3),
            frow(3*m+1,4*m-2,"late",7*m-1,2*m-3),
            point(n-1,"Z",5*m+1,1)]
    if name=="Davies":
        return n,2*m,True,[
            point(0,"opening",12*m,1),
            frow(1,m-1,"early",12*m-2,4*m-3),
            point(m,"H",11*m-1,4*m-1),
            frow(m+1,2*m-1,"early",11*m-2,2*m-2),
            point(2*m,"J",10*m-1,4*m),
            point(2*m+1,"F",8*m,2*m),
            frow(2*m+2,3*m,"late",8*m-1,4*m-2),
            frow(3*m+1,n-1,"late",7*m-1,2*m-1)]
    if name=="shifted O":
        return n,2*m-1,False,[
            point(0,"A",12*m-2,4*m-1),
            point(1,"K",12*m-4,2*m-1),
            frow(2,m-1,"early",12*m-5,4*m-5),
            point(m,"unit",11*m-3,1),
            frow(m+1,2*m-2,"early",11*m-5,2*m-3),
            point(2*m-1,"H",10*m-4,4*m-3),
            point(2*m,"F",8*m-2,4*m-2),
            frow(2*m+1,n-1,"late",8*m-3,4*m-4)]
    if name=="shifted Bang":
        return n,2*m-1,True,[
            point(0,"opening",12*m-2,2),
            point(1,"B",12*m-5,4*m-4),
            frow(2,m-1,"early",12*m-6,4*m-7),
            point(m,"unit",11*m-4,1),
            frow(m+1,2*m-3,"early",11*m-6,2*m-5),
            point(2*m-2,"H",10*m-3,4*m-3),
            point(2*m-1,"F",10*m-4,4*m-5),
            point(2*m,"K",8*m,4*m-1),
            point(2*m+1,"J",8*m-2,4*m-2),
            frow(2*m+2,n-2,"late",8*m-3,4*m-6),
            point(n-1,"Z",6*m-1,2*m-3)]
    if name=="shifted neighbor":
        return n,2*m,True,[
            point(0,"opening",12*m-2,2),
            point(1,"B",12*m-5,4*m-2),
            frow(2,m-1,"early",12*m-6,4*m-5),
            point(m,"unit",11*m-4,1),
            frow(m+1,2*m-2,"early",11*m-6,2*m-3),
            point(2*m-1,"H",10*m-4,4*m-1),
            point(2*m,"F",10*m-5,4*m-3),
            point(2*m+1,"K",8*m-2,2*m-1),
            frow(2*m+2,n-1,"late",8*m-4,4*m-4)]
    if name=="direct O":
        return n,2*m-1,True,[
            point(0,"A",12*m-2,4*m-1),
            frow(1,2*m-2,"early",12*m-4,4*m-4),
            point(2*m-1,"H",10*m-2,4*m-2),
            point(2*m,"F",8*m-2,2*m-1),
            frow(2*m+1,3*m-1,"late",8*m-3,4*m-3),
            frow(3*m,n-2,"late",7*m-2,2*m-3),
            point(n-1,"Z",5*m,1)]
    raise ValueError(name)


class Frame:
    def __init__(self,m,load_a,load_b,name,reverse,turn,prefix_override=None):
        self.name=name
        n,center,norm,pieces=shapes(m,name)
        self.n,self.center,self.hook=n,center,name not in ("reverse","original","Davies")
        self.max=3*n+int(self.hook)
        raw=lambda i:count(i,n,load_a,load_b,reverse)
        stays=(raw(center+1)-raw(center)==int(norm))
        self.count=(lambda i:z3.If(stays,raw(i),i-raw(i))) if prefix_override is None else prefix_override
        self.bit=lambda i:self.count(i+1)-self.count(i)
        self.hole=z3.If(self.bit(0)==1,1,self.max-1) if self.hook else -1
        self.parts=[(a,b,tag,basew-int(turn and tag=="unit"),dw,baseg,dg)
                    for a,b,tag,basew,dw,baseg,dg in pieces]
        self.events=[]
        for first,second in zip(self.parts,self.parts[1:]):
            a,b,_,w,dw,_,_=first
            idx,_,_,w2,_,_,_=second
            extra=z3.simplify(w-dw*(b-a)-w2-1)
            if not z3.is_int_value(extra) or extra.as_long()!=0:
                self.events.append((idx,extra))
        rails=[]
        cuts=[0,*[i for i,_ in self.events],n]
        for a,b in zip(cuts,cuts[1:]):
            l,r,_=self.row(a)
            last_l,last_r,_=self.row(b-1)
            rails.append((l,last_l,last_r,r))
        self.rails=rails

    def left(self,i):
        return z3.simplify(self.count(i)+z3.Sum([
            z3.If(z3.And(i>=h,self.bit(h-1)==1),q,0)
            for h,q in self.events]))

    def row(self,i):
        width=gap=0
        for lo,hi,_,w,dw,g,dg in reversed(self.parts):
            width=z3.If(i<=hi,w-dw*(i-lo),width)
            gap=z3.If(i<=hi,g-dg*(i-lo),gap)
        l=self.left(i)
        return l,z3.simplify(l+width),z3.simplify(gap)

    def role(self,i,name):
        return z3.Or(*[z3.And(lo<=i,i<=hi) for lo,hi,tag,*_ in self.parts if tag==name])

    def outside(self,x):
        return z3.Or(x<0,x>self.max,x==self.hole,
                     *[z3.Or(z3.And(l<=x,x<=ll),z3.And(rr<=x,x<=r))
                       for l,ll,rr,r in self.rails])

    def tips(self,idx):
        l,r,g=self.row(idx)
        return l+g,r-g

    def reserved(self, turn, mode):
        U=self.left(self.n-1)
        zidx=self.n-1
        outcome=[]
        for i,_,role,*_ in self.parts:
            if role in ("early","late"):
                continue
            low,high=self.tips(i)
            if role=="unit":
                l,r,_=self.row(i)
                tip=z3.If(self.bit(i-1 if turn else i)==1,l-1 if turn else l+1,r+1 if turn else r-1)
            elif role=="opening":
                g=self.row(0)[2]
                tip=z3.If(self.bit(0)==1,g,self.max-g)
            elif self.name=="reverse" and role=="H":
                tip=z3.If(self.bit(i)==1,low,high)
            elif self.name=="shifted O":
                if role=="K":
                    tip=z3.If(low>U,low,high)
                else:
                    tip=high if role=="A" and mode&1 else low
            elif self.name=="shifted Bang":
                if role=="Z":
                    tip=low if mode&1 else high
                elif role=="B":
                    zhigh=self.tips(zidx)[1]
                    tip=low if mode&8 else z3.If(z3.And(high==zhigh,self.bit(zidx-1)==1, not (mode&1)),low,high)
                elif role in ("K","J") or (role=="H" and mode&4) or (role=="F" and mode&2):
                    tip=low
                else:
                    tip=high
            elif role=="Z":
                tip=z3.If(self.bit(i-1)==0,low,high) if not (mode&1) else z3.If(self.bit(i-1)==0,high,low)
            elif (role=="F" and mode&2) or (role=="K" and mode&4):
                tip=low
            else:
                tip=high
            outcome.append(z3.simplify(tip))
        return outcome

    def failure(self,turn,side,mode,tag):
        fixed=self.reserved(turn,mode)
        j,k,h,i=z3.Ints(" ".join(f"{v}_{tag}" for v in ("j","k","h","i")))
        lt=lambda w:self.tips(w)[0 if side else 1]
        against_fixed=lambda x:z3.Or(self.outside(x),*[x==p for p in fixed])
        rlow,rhigh=self.tips(i)
        return z3.Or(*[self.outside(x) for x in fixed],*[a==b for a,b in combinations(fixed,2)],
                     z3.And(self.role(j,"late"),against_fixed(lt(j))),
                     z3.And(self.role(i,"early"),
                            z3.Or(against_fixed(rlow), z3.And(self.role(k,"late"),rlow==lt(k))),
                            z3.Or(against_fixed(rhigh),z3.And(self.role(h,"late"),rhigh==lt(h)))))


def tried(residue):
    if residue==0:
        for rev in (0,1):
            for turn in (0,1):
                yield "reverse",rev,turn,True,0
        for rev in (0,1):
            for name in ("original","Davies"):
                for mode in ((0,2) if name=="Davies" else range(4)):
                    yield name,rev,0,True,mode
    else:
        for rev in (0,1):
            for turn in (0,1):
                yield "shifted O",rev,turn,False,0
        for rev in (0,1):
            for turn in (0,1):
                yield "shifted Bang",rev,turn,True,0
                yield "shifted neighbor",rev,turn,True,0
        for rev in (0,1):
            for mode in range(4):
                yield "direct O",rev,0,True,mode
