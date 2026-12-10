# random numerical test of the Segment Lemma criterion for different degrees
import numpy as np
rng=np.random.default_rng(1)
def rand_hurwitz(n):
    r=[]
    while len(r)<n:
        if n-len(r)>=2 and rng.random()<.8:
            z=-10**rng.uniform(-1.5,.5)+1j*10**rng.uniform(-1,.7); r+=[z,z.conjugate()]
        else: r.append(-10**rng.uniform(-1,.7))
    return np.real(np.poly(r))*10**rng.uniform(-1,1)
def eo(p):  # p high->low; returns even/odd polys in W=w^2, low->high
    a=p[::-1]
    return np.array([(-1)**k*a[2*k] for k in range((len(a)+1)//2)]),np.array([(-1)**k*a[2*k+1] for k in range(len(a)//2)])
ev=lambda c,x: np.polyval(c[::-1],x) if len(c) else 0.0
def crossing(p,q):
    pe,po=eo(p); qe,qo=eo(q)
    P=np.polynomial.polynomial
    f=P.polysub(P.polymul(pe,qo if len(qo) else [0]),P.polymul(qe,po if len(po) else [0]))
    for W in P.polyroots(f):
        if abs(W.imag)<1e-9*(1+abs(W)) and W.real>1e-12:
            W=W.real
            if ev(pe,W)*ev(qe,W)<=1e-9*(abs(ev(pe,W)*ev(qe,W))+1e-12) and ev(po,W)*ev(qo,W)<=1e-9*(abs(ev(po,W)*ev(qo,W))+1e-12): return True
    return False
def stable(p,q):
    n=max(len(p),len(q)); P=np.concatenate([np.zeros(n-len(p)),p]); Q=np.concatenate([np.zeros(n-len(q)),q])
    t=np.concatenate([np.linspace(0,1,400)[1:-1],10.0**np.linspace(-9,-2.6,60),1-10.0**np.linspace(-9,-2.6,60)])
    m=max(np.roots(x*P+(1-x)*Q).real.max() for x in t if n>1)
    return m
bad=0;cnt={True:0,False:0}
for _ in range(400):
    n=rng.integers(1,6); m=rng.integers(0,n)
    p,q=rand_hurwitz(n),rand_hurwitz(m) if m else np.array([10**rng.uniform(-1,1)])
    c=crossing(p,q); s=stable(p,q); cnt[c]+=1
    if c!=(s>=0) and abs(s)>1e-6: bad+=1; print('check',p,q,c,s)
print(cnt,'mismatches',bad)
