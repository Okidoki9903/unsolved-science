"""Hook decomposition: f(n) = sum over supports (R, M) (equal-size sets of integers >= 2) of (N_{R,M} * h_{R,M})(n).
Checks, for each support, whether the convolution N*h is nondecreasing on [1, NMAX]."""
import sys, itertools
from collections import defaultdict
NMAX=int(sys.argv[1])
def h(R,M,d):
    if d<0: return 0
    A=lambda x: x==0 or (x>=2 and x not in R)
    B=lambda y: y==0 or (y>=2 and y not in M)
    cnt=1 if d==1 else 0
    for x in range(0,d+1):
        y=d-x
        if x==1 or y==1: continue
        if A(x) and B(y): cnt+=1
    return cnt
def Ndist(R,M):
    D=defaultdict(int)
    for perm in itertools.permutations(M):
        D[sum(r*c for r,c in zip(R,perm))]+=1
    return D
# enumerate supports with minimal weight <= NMAX
total=defaultdict(int); bad=[]
def supports():
    # recursive: choose sorted rows R and multiset-free cols M with min matching weight <= NMAX
    out=[((),())]
    def rec(R,M,k):
        pass
    for k in range(1,6):
        if 4*k*(k+1)*(2*k+1)//6//k*0 > NMAX: break
        lowR=list(range(2,2+k)); 
        if sum(a*b for a,b in zip(lowR,reversed(lowR)))>NMAX: break
        for R in itertools.combinations(range(2,NMAX//2+1),k):
            for M in itertools.combinations(range(2,NMAX//2+1),k):
                mn=sum(r*c for r,c in zip(sorted(R),sorted(M,reverse=True)))
                if mn<=NMAX: out.append((R,M))
    return out
for R,M in supports():
    N=Ndist(R,M)
    conv=[sum(cnt*h(R,M,n-W) for W,cnt in N.items()) for n in range(NMAX+2)]
    for n in range(NMAX+1): total[n]+=conv[n]
    dec=[n for n in range(1,NMAX+1) if conv[n+1]<conv[n]]
    if dec: bad.append((R,M,dec[:5]))
print('f check:',[total[n] for n in range(12)])
print('supports with a non-monotone N*h on [1,%d]: %d'%(NMAX,len(bad)))
for b in bad[:15]: print('  ',b)
