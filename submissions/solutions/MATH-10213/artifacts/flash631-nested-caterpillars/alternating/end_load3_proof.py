"""Universal affine label-separation checks for end_load3.py, all s>=3."""
from itertools import combinations_with_replacement
from z3 import And, BoolVal, If, Ints, Or, SolverFor, unsat


def prove(mode):
    s,r,i,j=Ints("s r i j")
    T=12*s-2
    shifted=mode in ("left","right")
    connector=mode=="connector"
    right=mode=="right"
    domain={"right":And(r%2==1,3*(r+1)<=2*s),
            "left":And(r%2==0,r<=2*s-4),
            "connector":r==2*s-2,"majority":r>=2*s}[mode]
    def left_count(h):
        if right:return If(h<=r,0,(h-r+1)/2)
        return If(h<=r,h,r+(h-r)/2)
    def left(h,late=False,at_head=False):
        return left_count(h)+(0 if right else 1)+(2*s-int(not shifted) if late else 0)-int(connector and (late or at_head))
    u=left(2*s-1,at_head=True)
    delta=u-(s-1)
    def row(role,h):
        if role=="A":return 0,8*s-1,T,BoolVal(True)
        if role=="B":
            l=left(h);rr=l+12*s-3-h;gap=4*s-2-2*h
            take=(And(l+gap<=3*s-1+delta,l+gap!=2*s+delta) if shifted else l+gap<=u+2*s-1)
            return l,If(take,l+gap,rr-gap),rr,And(1<=h,h<=2*s-2)
        if role=="H":return u,u+6*s,u+10*s-2,BoolVal(True)
        if role=="F":return u+2*s,u+8*s-1,u+10*s-2,BoolVal(True)
        if role=="C":
            l=left(4*s-3,True)
            return l,l+1,l+5*s,BoolVal(True)
        l=left(2*s-int(shifted)+h,True)
        return l,l+4*s-1-2*h-If(h>=s,2,0),l+8*s-2-h,And(1<=h,h<=2*s-3)
    def check(claim):
        solver=SolverFor("QF_LIA")
        solver.add(s>=3,1<=r,r<=4*s-3,domain,claim)
        result=solver.check()
        if result!=unsat:raise AssertionError((mode,claim,result,solver.model()))
    roles=["A","B","H","D","C" if shifted else "F"]
    p=row("C" if shifted else "D",2*s-3)[1]
    fresh=(p-2*s+1,p+6*s-1) if shifted else (p-1,p+5*s-1)
    hole=T-1 if right else 1
    check(Or(*(Or(x<0,x>T,x==hole) for x in fresh),fresh[0]==fresh[1]))
    for role in roles:
        l,v,a,admiss=row(role,i)
        check(And(admiss,Or(l<0,a>T,l>=v,v>=a,l==hole,v==hole,a==hole,
                            *(x==y for x in fresh for y in (l,v,a)))))
    for one,two in combinations_with_replacement(roles,2):
        l,v,a,ok=row(one,i);L,V,A,OK=row(two,j)
        distinct=BoolVal(one!=two) if one!=two or one not in ("B","D") else i!=j
        check(And(ok,OK,Or(v==L,v==A,V==l,V==a,And(distinct,v==V))))
    return 1+len(roles)+len(roles)*(len(roles)+1)//2


if __name__=="__main__":
    total=0
    for mode in ("right","left","connector","majority"):
        result=prove(mode)
        print(mode,result,"UNSAT",flush=True);total+=result
    print(total,"universal label-separation queries UNSAT")
