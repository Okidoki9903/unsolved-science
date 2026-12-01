# numeric check of the criterion: rank of b -> dual part of prod(t-a_i-eps b_i) vs the maps x -> sigma(a_i) x - x a_j
import itertools, random
from fractions import Fraction as F
def rank(M):
    M=[r[:] for r in M]; r=0
    for c in range(len(M[0]) if M else 0):
        p=next((i for i in range(r,len(M)) if M[i][c]!=0),None)
        if p is None: continue
        M[r],M[p]=M[p],M[r]
        for i in range(len(M)):
            if i!=r and M[i][c]!=0:
                f=M[i][c]/M[r][c]; M[i]=[x-f*y for x,y in zip(M[i],M[r])]
        r+=1
    return r
def clifford(sig):
    n=len(sig)
    def mul(a,b): # blades as bitmasks
        s=1; res=a
        for i in range(n):
            if b>>i&1:
                if bin(res>>(i+1)).count('1')%2: s=-s
                if res>>i&1: s*=sig[i]; res^=1<<i
                else: res|=1<<i
        return s,res
    d=1<<n
    T=[[mul(a,b) for b in range(d)] for a in range(d)]
    def prod(x,y):
        z=[F(0)]*d
        for a,xa in enumerate(x):
            if xa:
                for b,yb in enumerate(y):
                    if yb: s,c=T[a][b]; z[c]+=s*xa*yb
        return z
    hat=lambda x:[(-v if bin(i).count('1')%2 else v) for i,v in enumerate(x)]
    return d,prod,hat
def test(sig,twist,N,n,vals):
    d,prod,hat=clifford(sig); sg=hat if twist else (lambda x:x)
    E=[[F(int(i==j)) for j in range(d)] for i in range(d)]
    def pmul(p,q):
        r=[[F(0)]*d for _ in range(len(p)+len(q)-1)]
        for i,x in enumerate(p):
            for j,y in enumerate(q): r[i+j]=[u+v for u,v in zip(r[i+j],prod(x,y))]
        return r
    bad=0; sing=0
    for _ in range(N):
        a=[[F(random.choice(vals)) for _ in range(d)] for _ in range(n)]
        rows=[]
        for i in range(n):
            for e in E:
                # eps-part: sigma(left factors) * e * right factors (sign irrelevant for rank)
                L=[E[0]]
                for k in range(i): L=pmul(L,[[-v for v in sg(a[k])],E[0]])
                Rg=[E[0]]
                for k in range(i+1,n): Rg=pmul(Rg,[[-v for v in a[k]],E[0]])
                q=pmul(pmul(L,[e]),Rg); rows.append([v for c in q for v in c])
        full=rank(rows)==n*d
        ok=all(rank([[u-v for u,v in zip(prod(sg(a[i]),e),prod(e,a[j]))] for e in E])==d for i in range(n) for j in range(i+1,n))
        bad+= full!=ok; sing+= not ok
    return bad,sing,N
random.seed(1)
if __name__=="__main__":
    for sig,tw,name in [((-1,-1),False,"H, eps central (dual quaternions)"),((1,1),True,"Cl(2,0), eps anticommuting: Cl(2,0,1)"),((1,-1),True,"Cl(1,1,1)"),((1,-1),False,"split quaternions, eps central")]:
        for n in (2,3):
            b,s,N=test(sig,tw,60,n,[-1,0,1]); print(name,"n=",n,"mismatches",b,"singular",s,"of",N); assert b==0
