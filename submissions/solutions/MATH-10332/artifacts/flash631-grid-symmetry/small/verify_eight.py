"""Exact eight-cell optimum. Requires only the Python standard library."""

from fractions import Fraction as F
from itertools import product


# The entries are the coefficients in ascending degree.
P = [1692,-18768,41360,-33880,9559]


def at(coeff,x):
    r=0
    for c in reversed(coeff): r=r*x+c
    return r


def interval(coeff,lo,hi):
    a=b=0
    for v in reversed(coeff):
        products=[a*lo,a*hi,b*lo,b*hi]
        a,b=min(products)+v,max(products)+v
    return a,b


def require(condition,reason):
    if not condition: raise ValueError(reason)


lo,hi=F(116114,100000),F(116115,100000)
require(at(P,lo)<0<at(P,hi),"quartic root bracket")
require(interval([i*c for i,c in enumerate(P) if i],lo,hi)[0]>0,"unique root on bracket")
for _ in range(155):
    m=(lo+hi)/2
    if at(P,m)<0: lo=m
    else: hi=m


class Algebraic:
    """Polynomial in the isolated real root, reduced modulo its quartic."""

    def __init__(self,v):
        q=list(v.q) if isinstance(v,Algebraic) else list(v) if isinstance(v,(list,tuple)) else [v]
        while len(q)>4:
            leading=F(q.pop(),P[4])
            for j in range(4): q[len(q)-4+j]-=leading*P[j]
        self.q=tuple(q+[0]*(4-len(q)))

    def __add__(self,v):
        return Algebraic([x+y for x,y in zip(self.q,Algebraic(v).q)])
    __radd__=__add__

    def __neg__(self): return Algebraic([-x for x in self.q])
    def __sub__(self,v): return self+-Algebraic(v)
    def __rsub__(self,v): return Algebraic(v)+-self

    def __mul__(self,v):
        result=[0]*7
        for i,x in enumerate(self.q):
            for j,y in enumerate(Algebraic(v).q): result[i+j]+=x*y
        return Algebraic(result)
    __rmul__=__mul__

    def sign(self):
        if not any(self.q): return 0
        a,b=interval(self.q,lo,hi)
        if a>0:return 1
        if b<0:return -1
        raise ValueError("insufficient isolation for nonzero polynomial")


def dot(x,y): return sum(a*b for a,b in zip(x,y))


def even_certificate():
    t=Algebraic([0,1])
    D=Algebraic([102114,-155868,60698])
    A=Algebraic([-6138,31434,-29233,6479])
    W=[A,t*D-2*A,(1-t)*D+A]
    # Actual weights are W/D. These rational enclosures are used in the odd proof.
    bounds=[(367,368),(425,426),(206,207)]
    require(D.sign()>0 and (sum(W)-D).sign()==0,"weight normalization")
    for w,(a,b) in zip(W,bounds):
        require((1000*w-a*D).sign()>0 and (b*D-1000*w).sign()>0,"weight enclosure")
    basis=[]
    for i in range(3):
        v=[int(j==i) for j in range(3)]+[-1]
        basis.append(v+v[::-1])
    # Use twice the weighted symmetric Gram matrix, scaled by D.
    G=[[-sum(w*(dot(x[:-d],y[d:])+dot(y[:-d],x[d:])) for d,w in enumerate(W,1))
        for y in basis] for x in basis]
    k=[G[0][(i+1)%3]*G[1][(i+2)%3]-G[0][(i+2)%3]*G[1][(i+1)%3] for i in range(3)]
    require(G[0][0].sign()>0 and k[2].sign()>0,"first two principal minors positive")
    require(all(dot(v,k).sign()==0 for v in G),"singular matrix with stated kernel")
    e=k+[-sum(k)]
    x=e+e[::-1]
    q=[-dot(x[:8-d],x[d:]) for d in range(8)]
    R=q[2]-q[1]
    require(R.sign()>0 and all((R-v*v).sign()>=0 for v in e),"feasible exact heights")
    # The eight signed entries are x/sqrt(R); their sum is zero.
    # Both directions give the same count because x is symmetric.
    gaps=[((5+t-(8-d))*R-q[d]).sign() for d in range(8)]
    require(gaps==[1,0,0,0,1,1,1,1],"upper witness, all lags including zero")
    return bounds


def odd_certificate(weights):
    # Boxes have integer endpoints in units of 1/H. Every reported lower
    # bound is in units of 1/(1000*H^2). Reflection of all signs covers -1 faces.
    H=128
    leaves=0
    def lower(box):
        signed=box+[(-b,-a) for a,b in reversed(box)]
        result=0
        for d,(wl,wu) in enumerate(weights,1):
            a=sum(v[0] for v in box[:d]); b=sum(v[1] for v in box[:d])
            amount=2*H*max(a,-b,0)
            for first,second in zip(signed,signed[d:]):
                amount-=max(x*y for x,y in product(first,second))
            result+=amount*(wl if amount>=0 else wu)
        return result
    for face in range(4):
        box=[(-H,H)]*4;box[face]=(H,H)
        todo=[box]
        while todo:
            cell=todo.pop()
            if lower(cell)>0:
                leaves+=1
                continue
            j=max(range(4),key=lambda k:cell[k][1]-cell[k][0])
            a,b=cell[j]
            require(b-a>1,"unresolved cube-face cell")
            m=(a+b)//2
            for r in ((a,m),(m,b)): todo.append(cell[:j]+[r]+cell[j+1:])
    return leaves


if __name__=="__main__":
    bounds=even_certificate()
    leaves=odd_certificate(bounds)
    print("PASS. Isolated quartic, positive semidefinite even form, exact feasible heights, and all eight lags.")
    print(f"PASS. Odd form strictly positive on four normalized cube faces in {leaves} closed boxes.")
    print("F_4 = (5+t)/16, approximately",float((5+(lo+hi)/2)/16))
