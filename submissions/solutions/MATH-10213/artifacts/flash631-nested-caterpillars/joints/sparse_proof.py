"""Prove the two- and three-pendant obstruction queries in quantifier-free integer arithmetic."""
from z3 import And,If,Int,Ints,SolverFor,Xor,unsat


def prove(number):
    m,i,j,k,t=Ints("m i j k t")
    pos=[Int("a"+str(v)) for v in range(number)]
    flips=[a+q+1 for q,a in enumerate(pos)]
    total=4*m+1
    def rawbit(v):
        r=(v%2==0)
        for f in flips:r=Xor(r,v>=f)
        return r
    def raw(v):
        acc=(v+1)/2
        for q,f in enumerate(flips):
            d=If(f%2==0,-1,1)
            acc+=If(And(v>f,(v-f)%2==1),d if q%2==0 else -d,0)
        return acc
    def count(v):return If(rawbit(2*m),v-raw(v),raw(v))
    def left(v):return If(rawbit(v)!=rawbit(2*m),1,0)
    def hilton(rev,idx):
        L=count(total)-count(total-idx) if rev else count(idx)
        bonus=(left(4*m)+left(3*m+1)) if rev else (left(0)+left(m-1))
        L+=bonus
        U=count(total)+bonus
        return And(U>=2*m+3,idx>=m,idx<2*m,idx+L==2*m,3*L+1<=U)
    def okeefe(rev,d):
        C=(count(2*m+1+d)-count(2*m+1)+left(3*m)) if rev else (count(2*m)-count(2*m-d)+left(m))
        return And(d<=2*m-1,d>=2*m-(2*m-1)/3,d+C-1==2*m)
    s=SolverFor("QF_LIA")
    s.set(timeout=120000)
    s.add(m>=13,0<=pos[0],pos[-1]<total-number,*[a<=b for a,b in zip(pos,pos[1:])],
          hilton(False,i),hilton(True,j),left(2*m-1)==1,left(2*m+1)==1,okeefe(False,k),okeefe(True,t))
    status=s.check()
    if status!=unsat:
        raise AssertionError((number,str(status),s.reason_unknown() if str(status)=="unknown" else s.model()))
    print(f"{number} joint pendants including repeated sites: UNSAT for all m >= 13")


if __name__=="__main__":
    for number in (2,3):prove(number)
