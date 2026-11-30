"""Construct a smooth genus-g curve over Q with at least 4g+6 rational points for every g≥2

For d=2g+2 set P(X)=∏_(j=0)^(d−1)(X−j). Consider y²=1+t²P(x) over Q for positive integers t. A repeated root c of the right side must be a root of P′ with P(c)≠0 and t²=−1/P(c). There are at most d−1 such critical values. The d choices 1≤t≤d give distinct squares, so at least one gives a squarefree polynomial. The smooth projective hyperelliptic model then has genus (d−2)/2=g and two distinct rational points at infinity: in coordinates u=1/x, v=y/x^(g+1), the two values at u=0 are v=±t.

At x=j there are the two rational points y=±1, giving 2d+2=4g+6 distinct points in total. Base change includes the same points over every number field K. Thus any uniform bound in this convention must satisfy N(K,g)≥4g+6. The construction supplies a lower bound; it does not prove uniform boundedness. The checker finds squarefree instances for genera 2–20 via independent polynomial gcd tests over a good finite field. The genus and points-at-infinity facts are the standard hyperelliptic model formulas.

Run with Python 3.10 or later.
"""

def trim(a):
    while a and a[-1]==0:a.pop()
    return a
def remainder(a,b,p):
    a=a[:];inv=pow(b[-1],-1,p)
    while len(a)>=len(b):
        q=a[-1]*inv%p;off=len(a)-len(b)
        for i,z in enumerate(b):a[off+i]=(a[off+i]-q*z)%p
        trim(a)
    return a
def squarefree(a,p):
    a=trim([v%p for v in a]);b=trim([i*a[i]%p for i in range(1,len(a))])
    while b:a,b=b,remainder(a,b,p)
    return len(a)==1
for g in range(2,21):
    d=2*g+2;P=[1]
    for j in range(d):
        nxt=[0]*(len(P)+1)
        for k,c in enumerate(P):nxt[k]-=j*c;nxt[k+1]+=c
        P=nxt
    for t in range(1,d+1):
        F=[t*t*c for c in P];F[0]+=1
        if any(F[-1]%p and squarefree(F,p) for p in (101,103,107,109)):break
    else:raise AssertionError("no good reduction located")
    assert all(sum(c*x**i for i,c in enumerate(F))==1 for x in range(d))
    assert F[-1]==t*t and 2*d+2==4*g+6
    print(g,t,2*d+2)
