"""Independent finite-only certificate audit by direct directed products and FLINT characteristic polynomials."""
from fractions import Fraction as F
from hashlib import sha256
import json
from math import lcm,ceil,floor
from pathlib import Path
from flint import fmpz_mat

HERE=Path(__file__).resolve().parent
N=42
L=84


def check(ok,message):
    if not ok: raise ValueError(message)


def audit(cert):
    w=cert['weights'];diag=cert['diagonal'];a,b,c=cert['multipliers']
    lo,hi=map(F,cert['interval'])
    den=lcm(2*N*N,lo.denominator,hi.denominator)
    scale=den*den
    check(len(w)==166 and len(diag)==43 and all(t>=0 for t in w+[a,b,c]),'dimensions/signs')
    # Work in one basis for the full 84-dimensional balanced space.
    # Coordinates are the homogenizing scalar and y_0,...,y_82;
    # y_83 is set to minus the sum of the 83 free sign coordinates.
    pairs=[(i,j,w[2*(j-i-1)],w[2*(j-i-1)+1])
           for i in range(L) for j in range(i+1,L)]
    def polynomial(indices):
        t=indices.count(0)
        y=[0]*L
        for q in indices:
            if q: y[q-1]+=1;y[-1]-=1
        minus=[t-v for v in y];plus=[t+v for v in y]
        weighted=sum(p*minus[i]*plus[j]+q*plus[i]*minus[j] for i,j,p,q in pairs)
        diagonal=diag[0]*t*t+sum(diag[1+min(i,L-1-i)]*v*v for i,v in enumerate(y))
        # On balanced vectors h=sum i*y_i/N^2 exactly.
        centroid=sum(i*v for i,v in enumerate(y))*(den//(N*N))
        left=centroid-int(lo*den)*t
        right=int(hi*den)*t-centroid
        return scale*(weighted-diagonal)-a*left*right-b*(den*t)*left-c*(den*t)*right
    diagonal=[polynomial([i]) for i in range(L)]
    gram=[[0]*L for _ in range(L)]
    for i in range(L):
        gram[i][i]=2*diagonal[i]
        for j in range(i):
            val=polynomial([i,j])-diagonal[i]-diagonal[j]
            gram[i][j]=gram[j][i]=val
    # chi_{-G}(t)=det(tI+G). A real symmetric G has real eigenvalues.
    # Strictly positive coefficients exclude every nonnegative root, hence G>0.
    cp=(-fmpz_mat(gram)).charpoly()
    coeffs=list(cp)
    check(len(coeffs)==L+1 and all(v>0 for v in coeffs),'nonpositive eigenvalue or insufficient certificate')
    lower=F(diag[0]+2*sum(diag[1:]),4*sum(w))
    print('interval',lo,hi,'full matrix characteristic polynomial coefficients positive',len(coeffs),
          'weighted lower bound',lower,flush=True)
    ub=sum(weight*min(16,L-(j//2+1)) for j,weight in enumerate(w))
    slack=F(ub)-lower*sum(w)
    if slack<0:return None
    def loss(js):return int(sum(w[2*(abs(j)-1)+(j<0)] for j in js)*1024/slack)
    return {'leaf':0,'scale':1024,'moment_min':ceil(N*N*lo),'moment_max':floor(N*N*hi),
        'pos':[loss({d,L-d}) for d in range(1,N+1)],'neg':[loss({-d,d-L}) for d in range(1,N+1)],
        'lag_pos':[loss([d]) for d in range(1,L)],'lag_neg':[loss([-d]) for d in range(1,L)]}


if __name__=='__main__':
    path=HERE/'coefficients.json'
    coeffs=json.loads(path.read_bytes())
    check([list(map(F,c['interval'])) for c in coeffs]==[[0,F(1,100)],[F(1,100),1]],'coverage')
    print('coefficients SHA256',sha256(path.read_bytes()).hexdigest(),flush=True)
    tables=[row for cert in coeffs if (row:=audit(cert)) is not None]
    check(tables==json.loads((HERE/'paths.json').read_bytes()),'integer path tables differ')
    print('PASS. The standalone finite polynomial identity, positivity and path weights agree.')
