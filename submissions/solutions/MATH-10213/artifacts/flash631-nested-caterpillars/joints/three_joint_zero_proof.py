"""Reduce the ordinary three-attachment proof to an exceptional family."""
import z3


def counts(repeats,x):
    result=(x+1)/2
    for start,end in zip(repeats[::2],list(repeats[1::2])+[x]):
        stop=z3.If(end<x,end,x)
        result+=z3.If(z3.Or(stop<=start,(stop-start)%2==0),0,z3.If(start%2==0,-1,1))
    return result


def fail(m,repeats,turn,i):
    c=2*m-1
    def base(x):return counts(repeats,x)
    macro=base(c+1)-base(c)
    def left(x):return z3.If(macro==1,base(x),x-base(x))
    bonus=m-1-int(turn)
    u=left(c)+left(bonus+1)-left(bonus)
    return z3.And(base(c)-base(c-1)!=macro,i>=0,i<=m-2,3*i<=2*m-3,i+left(i)==u-1)


def classification():
    m,a,b,c=z3.Ints("m a b c")
    n=4*m-1
    solver=z3.SolverFor("QF_LIA")
    solver.add(m>=5,1<=a,a<b,b<c,c<n)
    solver.add(z3.Or(a<n-c,z3.And(a==n-c,2*b<=n)))
    for j,seq in enumerate(((a,b,c),(n-c,n-b,n-a))):
        for turn in (False,True):
            solver.add(fail(m,seq,turn,z3.Int(f"i_{j}_{int(turn)}")))
    solver.add(z3.Not(z3.And(m%2==1,m%3!=0,b==m-1,c==3*m)))
    ans=solver.check()
    print("ordinary three-pendant exceptional family complement",ans,flush=True)
    if ans!=z3.unsat:raise ValueError(solver.model() if ans==z3.sat else solver.reason_unknown())


def rare():
    m,t,i,j=z3.Ints("m t i j")
    seq=(t,m-1,3*m)
    def row(k):
        left=counts(seq,k)+z3.If(k>2*m,2*m,0)
        width=12*m-k-z3.If(k>2*m,2*m,0)
        right=left+width
        last=k-2*m-1
        g=z3.If(k<2*m,4*m-2*k,z3.If(k==2*m,4*m-1,
                z3.If(k==2*m+1,2*m-1,4*m-1-2*last-z3.If(last>=m,2,0))))
        after=counts(seq,2*m+1)+2*m
        high=z3.Or(z3.And(k<2*m,left+g>=after),k==2*m,k==2*m+1)
        return left,right,z3.If(high,right-g,left+g)
    left,right,private=row(i)
    left2,right2,private2=row(j)
    _,_,v=row(4*m-2)
    extras=(v-1,v+5*m)
    bad=z3.Or(left<0,right>12*m,left>=private,private>=right,
              private==left2,private==right2,z3.And(i!=j,private==private2),
              extras[0]<0,extras[1]>12*m,*(q==w for q in extras for w in (left,right,private)))
    s=z3.SolverFor("QF_LIA")
    s.add(m>=5,m%2==1,m%3!=0,t>=1,t<m-1,i>=0,i<=4*m-2,j>=0,j<=4*m-2,bad)
    ans=s.check()
    print("three-pendant exceptional label collision",ans,flush=True)
    if ans!=z3.unsat:raise ValueError(s.model() if ans==z3.sat else s.reason_unknown())


if __name__=="__main__":
    classification()
    rare()
