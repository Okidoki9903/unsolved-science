"""Hilton affine inequalities for LR L^(4s-6) RL; m=s-1."""
from z3 import And,If,Ints,Or,SolverFor,unsat

m,i,j=Ints("m i j")
n=4*m+3

def row(i):
    t=12*m+10
    q=If(i==0,t,If(i<2*m,12*m+9-i,If(i==2*m,10*m+8,If(i==2*m+1,9*m+8,10*m+8-i))))
    g=If(i==0,2*m+1,If(i<2*m,4*m+3-2*i-If(i>m,2,0),If(i==2*m,4*m+3,If(i==2*m+1,1,8*m+6-2*i))))
    r=t-If(i>=2,1,0)-If(i>=n-2,1,0)
    l=r-q
    v=If(Or(i==0,i==1,i==2*m),r-g,l+g)
    return l,v,r


if __name__=="__main__":
    s=SolverFor("QF_LIA")
    l,v,r=row(i);L,V,R=row(j)
    s.add(m>=2,0<=i,i<n,0<=j,j<n,
          Or(v==L,v==R,And(i!=j,v==V),v<0,v>12*m+10,v==1,l==1,r==1))
    result=s.check()
    if result!=unsat:raise AssertionError(result)
    print("UNSAT for a bad private label or a missed reflected hook, all m >= 2")
