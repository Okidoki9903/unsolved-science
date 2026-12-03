"""Rational controls for the integral identities and threshold comparison."""

from fractions import Fraction as F
from itertools import product


def sample(x,t,n):
    if t==2:return x[-1]
    i=int(t*n)
    return x[i]+(t*n-i)*(x[i+1]-x[i])


def control(s,a):
    n=len(s)//2
    knots=[F(i,n) for i in range(2*n+1)]
    J=[F(0)]
    for v in s:J.append(J[-1]+v/n)
    assert J==J[::-1]
    C=[sum((x*y for x,y in zip(s,s[d:])),F(0))/n for d in range(2*n+1)]
    cuts=[k for k in knots if k<a]+[a]
    left=sum((q-p)*(sample(C,p,n)+sample(C,q,n))/2 for p,q in zip(cuts,cuts[1:]))
    cuts=sorted({F(0),2-a}|{k for k in knots if k<2-a}|{k-a for k in knots if 0<k-a<2-a})
    right=sum((q-p)*s[int((q+p)*n/2)]*(sample(J,p+a,n)+sample(J,q+a,n))/2
              for p,q in zip(cuts,cuts[1:]))
    assert left==right
    m=1-a/2
    def area(end):
        cuts=sorted({F(0),end}|{k for k in knots if 0<k<end})
        val=F(0)
        for p,q in zip(cuts,cuts[1:]):
            u,v=sample(J,p,n),sample(J,q,n)
            if u*v<0:
                val+=(q-p)*(u*u+v*v)/(2*(abs(u)+abs(v)))
            else:
                val+=(q-p)*(abs(u)+abs(v))/2
        return val
    cuts=sorted({F(0),m}|{k for k in knots if 0<k<m}|{k-a for k in knots if 0<k-a<m})
    mixed=sum((q-p)*s[int(((q+p)/2+a)*n)]*(sample(J,p,n)+sample(J,q,n))/2
              for p,q in zip(cuts,cuts[1:]))
    assert left==sample(J,m,n)**2-2*mixed
    assert sample(J,m,n)**2<=2*area(m)
    assert left<=min(4*area(m),2*area(F(1))-area(a))
    f=[(1+x)/2 for x in s]
    for d in range(n+1):
        pos=sum(x*(1-y) for x,y in zip(f,f[d:]))/n
        neg=sum(y*(1-x) for x,y in zip(f,f[d:]))/n
        assert 4*max(pos,neg)==2-knots[d]-C[d]+2*abs(J[d])


def stability(f):
    n=len(f)//2
    t=[1-x for x in reversed(f)]
    g=[(x+y)/2 for x,y in zip(f,t)]
    e=[x-y for x,y in zip(f,t)]
    for d in range(2*n):
        c=sum(x*y for x,y in zip(e,e[d:]))/n
        for rev in (False,True):
            v=f[::-1] if rev else f
            w=g[::-1] if rev else g
            h=sum(x*(1-y) for x,y in zip(v,v[d:]))/n
            j=sum(x*(1-y) for x,y in zip(w,w[d:]))/n
            assert 4*(j-h)==c


if __name__=="__main__":
    count=0
    for half in product([F(-1),F(-1,2),F(0),F(1,2),F(1)],repeat=3):
        s=list(half)+[-v for v in reversed(half)]
        for a in (F(1,3),F(1,2),F(2,3),F(1)):
            control(s,a)
            count+=1
    profiles=0
    for x in product((F(0),F(1,2),F(1)),repeat=6):
        if sum(x)==3:
            stability(x)
            profiles+=1
    a=F(1,2)
    assert (F(3,4)+a/2-a*a/8)/(2+a)==F(31,80)
    U=F(22932848394620897549335258937,60000000000000000000000000000)
    assert U<F(382215,1000000)<F(31,80)
    assert (1-F(31,80))**2>F(3,8)
    # Coefficients of (constant,A,A_half) and (constant,A,A_two_thirds).
    first=(F(3,8),F(1,4),F(0))
    for rows,w,result in (
        ([first,(F(7,16),-1,F(3,2)),(F(3,8),F(1,2),-1)],[2,2,3],F(11,28)),
        ([first,(F(5,12),-F(3,4),F(9,8)),(F(5,12),0,-F(3,4))],[6,2,3],F(13,33))):
        actual=tuple(sum(v[i]*j for v,j in zip(rows,w))/sum(w) for i in range(3))
        assert actual==(result,0,0)
    assert F(13,33)>F(11,28)>F(31,80)>U
    p=[13,13,5,6,20,21,13,13]
    assert all(a+b==26 for a,b in zip(p,reversed(p)))
    convolution=[sum(x*p[j-i] for i,x in enumerate(p) if 0<=j-i<8) for j in range(15)]
    assert max(convolution)==1126
    assert F(13,66)<F(max(convolution),8*26**2)==F(563,2704)<F(5,24)
    print(count,"exact integral controls;",profiles,"balanced stability controls; threshold and congruent-coloring bracket verified.")
