"""Independent check from formula (16) itself: numeric n-th derivatives by contour (Cauchy) sums."""
import cmath, math
def fi(i,seq,h,m,sg,x):
    s=len(seq); M=sum(m.values()); tot=0
    a=seq[(i-1)%s]; b=seq[i%s]      # iota_i, iota_{i+1}, 1-based indices mod s
    for j in range(1,s+1):
        c=seq[(i+j-1)%s]
        if c==a: co=-sg*M/m[c]
        elif c==b: co=sg*M/m[c]
        else: co=0
        acc=sum(h[(i+k-1)%s] for k in range(1,j))
        hh=h[(i+j-1)%s]
        tot+=co*cmath.exp(-acc*x)*(1-cmath.exp(-hh*x))/(1-cmath.exp(-x))
    return tot
def F(seq,h,m,sg): return lambda x: sum(fi(i,seq,h,m,sg,x) for i in range(len(seq)))
def deriv(g,n,x,r=1.5,K=48):
    # n-th derivative by the Cauchy integral; poles of g are at 2*pi*i*k, k != 0
    v=sum(g(x+r*cmath.exp(2j*math.pi*k/K))*cmath.exp(-2j*math.pi*k*n/K) for k in range(K))/K
    return (v*math.factorial(n)/r**n).real
def zeros(g,n,lo=1e-3,hi=40.0,M=4000):
    out=[];last=None;px=None
    for k in range(M+1):
        x=lo*(hi/lo)**(k/M); v=deriv(g,n,x)
        if last is not None and v*last<0: out.append(round((x+px)/2,3))
        last=v;px=x
    return out
if __name__=="__main__":
    g=F((1,2,1,2),(.1,.1,.7,.1),{1:1.0,2:1.0},1)
    print("G counterexample, n=4 positive zeros:",zeros(g,4,0.5,30.0,3000))
    g=F((1,2,1,2),(.7,.1,.1,.1),{1:8.0,2:2.0},-1)
    print("G counterexample, m=(8,2), sigma=-1, n=4:",zeros(g,4,0.5,30.0,3000))
    for lam in (.5,.3,.05,.9):
        g=F((1,2),(lam,1-lam),{1:1.0,2:3.0},1)
        print("S",lam,[ (n,len(zeros(g,n,0.05,12.0/min(lam,1-lam) if n<5 else 8,600)),(n-1)//2) for n in range(1,5)])
