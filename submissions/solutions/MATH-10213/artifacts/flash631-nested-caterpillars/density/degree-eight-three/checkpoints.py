"""Finite checkpoint queries for words without four equal letters."""
from itertools import combinations
import z3


def risk(s,p,kind,turn):
    c, M = 2*s-1,4*s-2
    bit=lambda i:p[i+1]-p[i]
    f,b=bit(0),bit(s-turn)
    if kind=="bang":
        v=p[c]+2*f+b
        last=bit(M-1)
        R=8*s+p[M]-2*(1-f)-(1-b)-(1-bit(c+1))-2*(1-last)
        C=R-(2*s-3)
        B=8*s-1+3*f
        flip=z3.And(B==C,last==1)
        marks=[v+6*s-bit(c-1),v+6*s+1,v+6*s-5,v+6*s-6+2*bit(c+1),
               C,z3.If(flip,4*s-4+3*f,B)]
        fails=[z3.And(z3.Not(flip),B>=R),*[a==d for a,d in combinations(marks,2)]]
        for i in range(2,2*s-2):
            if i==s:continue
            L=p[i]+2*f+(b if i>s else 0)
            high=L+8*s-1+i-int(i>s)
            forced=L+4*s-3-2*i>v+2*s-5
            fails.append(z3.And(forced,z3.Or(high>=R,*[high==x for x in marks])))
        return z3.Or(*fails)
    u=p[c]+f+b+bit(c-1)
    U=p[M]+f+b+bit(c-1)
    K0=2*s-1+2*f
    K=z3.If(K0>U,K0,10*s-3+2*f)
    fails=[U>=4*s-1,u==1,u==2,z3.And(K0<=U,z3.Or(K<=u+8*s-2,K>=u+10*s-4))]
    for i in range(2,2*s-1):
        if i==s:continue
        L=p[i]+f+(b if i>s else 0)
        low=L+4*s-1-2*i
        high=L+8*s-2+i-int(i>s)
        fails.append(z3.And(z3.Or(low<=U,low==K),z3.Or(high<=u+8*s-2,high==K)))
    return z3.Or(*fails)


def neighbor(s,p,turn):
    M,h=4*s-2,2*s
    bit=lambda i:p[i+1]-p[i]
    b,f=bit(s-turn),bit(0)
    v=p[h]+2*f+b
    K=v+8*s-4
    R=v+10*s-5-(M-h-1-(p[M]-p[h+1]))-(1-bit(h+1))
    B=8*s-3+3*f
    fails=[v+6*s-2>=B,B>=K,K>=R]
    for i in range(2,2*s-1):
        if i==s:continue
        l=p[i]+2*f+(b if i>s else 0)
        hi=l+8*s-3+i-int(i>s)
        fails.append(z3.And(l+4*s-1-2*i>v+2*s-4,z3.Or(hi>=R,hi==K)))
    return z3.Or(*fails)


def tail(s,p,turn):
    c,M=2*s-1,4*s-2
    f=p[1]; b=p[s+1-turn]-p[s-turn]
    u=p[c]+f+b+1
    U=p[M]+f+b
    K0=2*s-1+2*f
    K=z3.If(K0>U,K0,10*s-3+2*f)
    G1=u+10*s-6
    fails=[p[c+2]!=p[c+1],u<=3,U>=4*s-1,
           z3.And(K0<=U,z3.Or(K<=u+8*s-2,K>=u+10*s-4,K==G1))]
    for i in range(2,2*s-1):
        if i==s:continue
        l=p[i]+f+(b if i>s else 0)
        low=l+4*s-1-2*i
        high=l+8*s-2+i-int(i>s)
        fails.append(z3.And(z3.Or(low<=U,low==K),z3.Or(high<=u+8*s-2,high==K)))
    return z3.Or(*fails)


def problem(s,same,seconds,extra):
    c,M=2*s-1,4*s-2
    p=[z3.Int(f"p{i}") for i in range(M+1)]
    sol=z3.SolverFor("QF_LIA")
    sol.set(threads=1,timeout=1000*seconds)
    sol.add(p[0]==0,p[c+1]-p[c]==1,p[c]-p[c-1]==int(same))
    if same:sol.add(p[c+2]==p[c+1]) # read toward the end of this run
    for i in range(M):sol.add(p[i+1]>=p[i],p[i+1]<=p[i]+1)
    for i in range(M-3):sol.add(p[i+4]>=p[i]+1,p[i+4]<=p[i]+3)
    rev=[p[M]-p[M-i] if same else i-p[M]+p[M-i] for i in range(M+1)]
    for norm in [p,rev]:
        complement=[i-norm[i] for i in range(M+1)]
        for turn in (0,1):
            sol.add(risk(s,norm,"bang",turn),risk(s,complement,"O",turn))
            if extra:
                left=norm[c+2]-norm[c+1]==1
                sol.add(z3.If(left,neighbor(s,norm,turn),neighbor(s,complement,turn)))
            if same:
                sol.add(tail(s,norm,turn))
    return sol,p
