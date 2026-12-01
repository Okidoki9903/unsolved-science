"""Ten-cell attaining word and exact even dual, using integer polynomials and intervals."""

from fractions import Fraction as F
from itertools import product

P=[503,-7466,20464,-4924,-9551,10010,-3978,-52,130]
PEAK=[669145130281,-8635549974936,48332861374360,-153106742228000,
      297001016538000,-351051673440000,232834867200000,-70217472000000,5408000000000]
D=322091186940952
X=[2*v for v in [59866266877907,-257242379608827,8531308009149,-26297401551855,
                  89908235837446,-20498895869556,-1922819531126,552371560390]]
Y=[-271115165526565,990212118521303,-139966365357367,-473173662526001,
   346307066772966,-144462497066940,-534911515814,4927688822810]
Z=[0,D]
S=10**24


def check(test,msg):
    if not test: raise ValueError(msg)


def horner(a,x):
    r=0
    for c in reversed(a): r=r*x+c
    return r


def floor(x):return x.numerator//x.denominator
def ceil(x):return -floor(-x)


class I:
    """Closed intervals with integer endpoints in units of 10^-24."""
    def __init__(self,a,b=None):
        if isinstance(a,I): self.l,self.h=a.l,a.h
        elif b is None:self.l,self.h=a*S,a*S
        else:self.l,self.h=a,b
    def __neg__(self):return I(-self.h,-self.l)
    def __add__(self,v):
        v=I(v);return I(self.l+v.l,self.h+v.h)
    __radd__=__add__
    def __sub__(self,v):return self+-I(v)
    def __rsub__(self,v):return I(v)+-self
    def __mul__(self,v):
        v=I(v);p=[x*y for x,y in product((self.l,self.h),(v.l,v.h))]
        return I(min(p)//S,-((-max(p))//S))
    __rmul__=__mul__
    def __truediv__(self,v):
        v=I(v);check(v.l>0 or v.h<0,"zero denominator")
        p=[F(S*x,y) for x,y in product((self.l,self.h),(v.l,v.h))]
        return I(floor(min(p)),ceil(max(p)))
    def __repr__(self):return f"[{self.l}/{S}, {self.h}/{S}]"


def padd(a,b):
    return [(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0)
            for i in range(max(len(a),len(b)))]


def pmul(a,b):
    q=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): q[i+j]+=x*y
    return q


def minus(a):return [-x for x in a]


def vanishes(q):
    q=q.copy()
    while len(q)>=len(P):
        a=F(q.pop(),P[-1])
        for j,b in enumerate(P[:-1]):q[len(q)-len(P)+1+j]-=a*b
    return not any(q)


def dot(a,b):return sum(x*y for x,y in zip(a,b))


def det(a):
    if len(a)==1:return a[0][0]
    return sum((-1)**j*x*det([r[:j]+r[j+1:] for r in a[1:]]) for j,x in enumerate(a[0]))


def certified():
    lo,hi=F(3267139,10**7),F(3267140,10**7)
    coarse=I(floor(lo*S),ceil(hi*S))
    deriv=horner([j*v for j,v in enumerate(P) if j],coarse)
    direction=1 if deriv.l>0 else -1 if deriv.h<0 else 0
    check(direction*horner(P,lo)<0<direction*horner(P,hi),"isolate a unique root")
    for _ in range(105):
        m=(lo+hi)/2
        if direction*horner(P,m)<0:lo=m
        else:hi=m
    t=I(floor(lo*S),ceil(hi*S))
    half=[[-D],X,Y,Z,padd([D],minus(padd(X,padd(Y,Z))))]
    polys=half+half[::-1]
    q=[]
    for d in range(10):
        p=[0]
        for x,y in zip(polys,polys[d:]):p=padd(p,minus(pmul(x,y)))
        q.append(p)
    for d in range(1,4):
        check(vanishes(padd(padd(q[d+1],minus(q[d])),[-D*D])),"equal active lags")
    e=[horner(v,t)/D for v in half]
    check(all(-S<v.l<=v.h<S for v in e[1:]),"height box")
    full=e+e[::-1]
    scores=[(I(10-d)-dot(full,full[d:]))/20 for d in range(10)]
    peak=scores[1]
    check(all(scores[i].h<peak.l for i in (0,5,6,7,8,9)),"inactive lags")
    numerator=padd([9*D**2],q[1]); denominator=20*D**2
    equation=[PEAK[-1]]; power=1
    for c in reversed(PEAK[:-1]):
        power*=denominator
        equation=padd(pmul(equation,numerator),[c*power])
    check(vanishes(equation),"polynomial for the peak")
    bracket=I(38242711*S//10**8,38242712*S//10**8)
    check(bracket.l<peak.l<=peak.h<bracket.h,"peak isolating interval")
    der=horner([i*v for i,v in enumerate(PEAK) if i],bracket)
    check(der.l>0 or der.h<0,"unique root in the peak interval")
    basis=[]
    for i in range(4):
        v=[int(j==i) for j in range(4)]+[-1]
        basis.append(v+v[::-1])
    matrices=[[[-dot(x[:-d],y[d:])-dot(y[:-d],x[d:]) for y in basis] for x in basis]
              for d in range(1,5)]
    matrices.append([[2*int(i==j==0) for j in range(4)] for i in range(4)])
    columns=[[dot(r,e[:4]) for r in a] for a in matrices]
    system=[list(row) for row in zip(*columns)]+[[1,1,1,1,0]]
    base=det(system)
    check(base.h<0,"dual system invertible")
    co=[]
    for col in range(5):
        table=[r[:col]+[int(i==4)]+r[col+1:] for i,r in enumerate(system)]
        co.append(det(table)/base)
    check(all(v.l>0 for v in co),"positive weights and penalty")
    for v,(a,b) in zip(co,((232,233),(343,344),(288,289),(135,136),(24,25))):
        check(1000*v.l>a*S and 1000*v.h<b*S,"weight or endpoint penalty outside certified box")
    # The exact real coefficients are defined by this invertible system, so G e=0.
    G=[[sum(w*a[i][j] for w,a in zip(co,matrices)) for j in range(4)] for i in range(4)]
    minors=[det([r[1:k+1] for r in G[1:k+1]]) for k in range(1,4)]
    check(all(I(v).l>0 for v in minors),"strictly positive 3x3 complementary block")
    bound=(I(10)-sum((j+1)*co[j] for j in range(4))-co[4])/20
    check(max(bound.l,peak.l)<=min(bound.h,peak.h),"matching primal and dual intervals")
    return t,e,peak,co,minors


if __name__=="__main__":
    t,e,peak,co,minors=certified()
    print("Isolated eighth-degree root",t)
    print("Symmetric half-spins",e)
    print("Attained peak",peak)
    print("Positive lag weights and endpoint penalty",co)
    print("Three positive complementary minors",minors)
