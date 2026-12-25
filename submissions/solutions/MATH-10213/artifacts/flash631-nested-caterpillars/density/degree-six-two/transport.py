"""Four unbounded integer obligations for the adaptive O'Keefe donor."""
from itertools import combinations
from time import perf_counter

import z3

And,Or,If=z3.And,z3.Or,z3.If


def maximum(x,y):
    return If(x>=y,x,y)


def minimum(x,y):
    return If(x<=y,x,y)


class Frame:
    def __init__(self,high):
        self.s=z3.SolverFor("QF_LIA")
        self.m,self.k,self.p,self.z,self.i,self.j=(z3.Int(x) for x in "m k p z i j".split())
        m,k,p,z,i,j=self.m,self.k,self.p,self.z,self.i,self.j
        self.high=high
        self.turn,self.agreed=z3.Bools("turned agreed")
        self.c=2*m
        self.N=4*m+1
        self.qs={}
        self.s.add(m>=22,3*k<=2*m-1,2*m-1<3*k+3)
        self.s.add(Or(And(m-5<=p,p<=m+1),And(k-7<=p,p<=k+5)))
        self.s.add(self.q(0)==0)
        for index,right in ((self.c-1,False),(self.c,True),(self.c+1,False)):
            self.s.add(self.q(index+1)-self.q(index)==If(self.agreed,int(right),1-int(right)))
        self.s.add(self.q(self.c+3)-self.q(self.c+2)==0)
        self.s.add(self.q(p+2)-self.q(p)==2*int(high))
        for a,b in ((k,self.c),(self.N-self.c,self.N-k)):
            actual=self.q(b)-self.q(a)
            normalized_right=If(self.agreed,actual,b-a-actual)
            self.s.add(2*m-1-2*k<=normalized_right,normalized_right<=k+4)
        total_l=If(self.agreed,self.N-self.q(self.N),self.q(self.N))
        self.s.add(total_l>=2*m+1)
        self.s.add(i>=1,i<=self.c-1,i!=m,j>=0,j<2*m,j!=z)
        self.initial=self.move(0)
        self.unit_move=m-If(self.turn,1,0)
        self.bonus=self.move(self.unit_move)
        self.u=self.front_left(self.c+1)

    def q(self,index):
        key=z3.simplify(index if hasattr(index,"sort") else z3.IntVal(index))
        sig=key.sexpr()
        if sig not in self.qs:
            self.qs[sig]=(key,z3.Int("prefix_"+str(len(self.qs))))
        return self.qs[sig][1]

    def v(self,i):
        shift=If(i>self.p,1,0)
        return self.q(i+shift)-int(self.high)*shift

    def move(self,i):
        return self.v(i+1)-self.v(i)

    def front_left(self,i):
        return self.v(i)+If(i>0,self.initial,0)+If(i>self.unit_move,self.bonus,0)

    def late(self,j):
        passed=j>self.z
        skipped=self.c+2+self.z
        l=(self.v(self.c+2+j-If(passed,1,0))+self.initial+self.bonus
           +If(passed,self.move(skipped-1),0)-self.u)
        width=8*self.m+3-j
        g=4*self.m-2*j
        return l,l+width,l+g,l+width-g

    def regular_width(self,i):
        return 12*self.m+6-i-If(i>self.m,1,0)

    def hub_width(self):
        return self.regular_width(self.p)-If(And(self.p==self.m,self.turn),1,0)

    def early(self,i):
        l=self.front_left(i)-self.u
        g=4*self.m+1-2*i
        return l+g,l+self.regular_width(i)-g

    def hub(self):
        return self.front_left(self.p)-self.u+(self.hub_width() if self.high else 0)

    def graft(self):
        h=self.hub()
        m,z=self.m,self.z
        return (h-8*m-3+z,h-4*m+2*z) if self.high else (h+4*m+3+z,h+8*m+3-z)

    def donor(self):
        m=self.m
        h=self.hub()
        B=self.v(4*m)+self.initial+self.bonus-self.u
        a=maximum(4*m+2-self.u,maximum(2*m,B+1))
        if self.high:
            cross=z3.Int("E_low_crossing")
            cl,ch=self.early(cross)
            prev,_=self.early(cross-1)
            self.s.add(1<=cross,cross<=m-1,cl<=2*m,Or(cross==1,prev>2*m))
            threshold=If(self.agreed,8*m+4,If(cl==2*m,maximum(ch,8*m+3),8*m+3))
            z=maximum(1,maximum((threshold+2-h+4*m)/2,a+8*m+4-h))
        else:
            target=minimum(B+6*m+3,2*h+12*m+5-a)
            z0=maximum(1,h+8*m+3-target)
            z=z0+If(h+4*m+3+z0==4*m+1,1,0)
        self.s.add(self.z==z)

    def obstructions(self):
        m=self.m
        G0,G1=self.graft()
        U,V,_,_=self.late(2*m-1)
        low,high=self.early(self.i)
        _,_,l,h=self.late(self.j)
        E=If(self.agreed,8*m+4,8*m+3)
        A=4*m+2-self.u
        if self.high:
            return (Or(G0<=A,G0<=2*m,G0<=U,G0>=4*m+1),
                    Or(G1<=E,G1>=10*m+4),
                    And(low<=U,high==G1),
                    And(z3.Not(self.agreed),low==2*m,high==G1))
        return (Or(G0<=A,G0<=2*m,G0<=U,G0==4*m+1,G1<=4*m+1,G1>=V),
                And(h==G0,Or(l<=A,l<=2*m,l<=U,l>=4*m+1)),
                And(h==G1,Or(l<=U,l>=2*m)),
                And(h==G1,low==l,Or(high<=E,high>=10*m+4)))

    def pin_reachability(self):
        for x,u in self.qs.values():
            self.s.add(0<=x,x<=self.N,0<=u,u<=x)
        for (x,u),(y,v) in combinations(self.qs.values(),2):
            d=z3.simplify(y-x)
            q=v-u
            def interval(n,r):
                return And(0<=r,r<=n,3*r>=n-2,3*r<=2*n+2)
            if z3.is_int_value(d):
                self.s.add(interval(d,q) if d.as_long()>=0 else interval(-d,-q))
            else:
                self.s.add(If(d>=0,interval(d,q),interval(-d,-q)))


def check():
    results=[]
    for high in (False,True):
        for scope in ("donor range","separation"):
            now=perf_counter()
            frame=Frame(high)
            frame.s.set(timeout=60000,threads=1)
            frame.donor()
            valid=And(1<=frame.z,frame.z<=2*frame.m-2)
            if scope=="donor range":
                frame.s.add(z3.Not(valid))
            else:
                frame.s.add(valid,Or(*frame.obstructions()))
            frame.pin_reachability()
            answer=frame.s.check()
            if answer!=z3.unsat:
                evidence=frame.s.model() if answer==z3.sat else frame.s.reason_unknown()
                raise ValueError("unclosed integer obligation",high,scope,str(answer),evidence)
            results.append({"joint":"high" if high else "low","scope":scope,"status":"UNSAT",
                            "wall_seconds":round(perf_counter()-now,3)})
    return results
