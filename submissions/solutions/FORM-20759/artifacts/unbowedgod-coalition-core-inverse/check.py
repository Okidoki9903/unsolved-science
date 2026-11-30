"""Exact rational attack on the FORM-20759 formulas (stdlib only)."""
import random
from fractions import Fraction as Q
def inv(A):
    n=len(A); M=[r[:]+[Q(i==j) for j in range(n)] for i,r in enumerate(A)]
    det=Q(1)
    for c in range(n):
        p=next((r for r in range(c,n) if M[r][c]!=0),None)
        if p is None: return None,Q(0)
        if p!=c: M[c],M[p]=M[p],M[c]; det=-det
        det*=M[c][c]; x=M[c][c]; M[c]=[v/x for v in M[c]]
        for r in range(n):
            if r!=c and M[r][c]!=0:
                f=M[r][c]; M[r]=[u-f*v for u,v in zip(M[r],M[c])]
    return [r[n:] for r in M],det
def mul(A,B): return [[sum(x*y for x,y in zip(r,c)) for c in zip(*B)] for r in A]
random.seed(1); ok=0; sing=0; prod=0; zh=0
for _ in range(1500):
    n=random.randint(1,6); h=random.randint(1,n); p=list(range(h))+[random.randrange(h) for _ in range(n-h)]; random.shuffle(p)
    r=lambda: Q(random.randint(1,6),random.randint(1,4))
    a=[r() for _ in range(n)]; b=[r() for _ in range(h)]
    c=[[Q(0)]*h for _ in range(h)]
    for i in range(h):
        for j in range(i): c[i][j]=c[j][i]=r()
    def B(a,b,c): return [[a[k] if k==l else (-b[p[k]] if p[k]==p[l] else -c[p[k]][p[l]]) for l in range(n)] for k in range(n)]
    d=[a[k]+b[p[k]] for k in range(n)]; s=[sum((1/d[k] for k in range(n) if p[k]==i),Q(0)) for i in range(h)]
    C=[[b[i] if i==j else c[i][j] for j in range(h)] for i in range(h)]
    G=[[Q(i==j)-C[i][j]*s[j] for j in range(h)] for i in range(h)]
    Gi,dG=inv(G); Bi,dB=inv(B(a,b,c)); D=Q(1)
    for x in d: D*=x
    assert dB==D*dG
    if dG==0: assert Bi is None; sing+=1
    else:
        M=mul(Gi,C)
        assert all(Bi[k][l]==(1/d[k] if k==l else 0)+M[p[k]][p[l]]/(d[k]*d[l]) for k in range(n) for l in range(n)); ok+=1
    x=Q(random.randint(-9,9),7)
    if all(v!=x for v in d):
        a2=[v-x for v in a]; d2=[v-x for v in d]; s2=[sum((1/d2[k] for k in range(n) if p[k]==i),Q(0)) for i in range(h)]
        _,dl=inv([[v-(x if i==j else 0) for j,v in enumerate(row)] for i,row in enumerate(B(a,b,c))]); D2=Q(1)
        for v in d2: D2*=v
        assert dl==D2*inv([[Q(i==j)-C[i][j]*s2[j] for j in range(h)] for i in range(h)])[1]
    u=[r() for _ in range(h)]; g0=r(); cc=[[g0*u[i]*u[j] for j in range(h)] for i in range(h)]
    g=[1-(b[i]-g0*u[i]**2)*s[i] for i in range(h)]
    if all(g):
        al=g0*sum(u[i]**2*s[i]/g[i] for i in range(h))
        Bi,dB=inv(B(a,b,cc))
        if al!=1:
            assert all(Bi[k][l]==(1/d[k] if k==l else 0)+(((b[p[k]]-g0*u[p[k]]**2)/g[p[k]] if p[k]==p[l] else 0)+g0*u[p[k]]*u[p[l]]/(g[p[k]]*g[p[l]]*(1-al)))/(d[k]*d[l]) for k in range(n) for l in range(n)); prod+=1
print('general inverse ok',ok,'singular agree',sing,'product form ok',prod)
