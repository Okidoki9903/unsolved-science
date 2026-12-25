"""Exclude simultaneous obstructions in the ordinary pair table and its unit turn."""
import z3


def prefixes(a,b,length):
    # The first letter is L. Repeating letters at a and b reverses the
    # alternating colors on the zero-based half-open interval [a,b).
    end = z3.If(length <= a,a,z3.If(length < b,length,b))
    delta = z3.If((end-a)%2 == 0,0,z3.If(a%2==0,-1,1))
    return (length+1)/2+delta


def obstacle(m,a,b,turn,i):
    def base(n):
        return prefixes(a,b,n)
    def step(n):
        return base(n+1)-base(n)
    macro = step(2*m-1)
    def left(n):
        return z3.If(macro==1,base(n),n-base(n))
    bonus = m-1-int(turn)
    u = left(2*m-1)+left(bonus+1)-left(bonus)
    return z3.And(step(2*m-2)!=macro,i>=0,i<=m-2,3*i<=2*m-3,i+left(i)==u-1)


def exceptional(m):
    i,j = z3.Ints("first_row second_row")

    def row(k):
        left = k-prefixes(m-1,3*m,k)+z3.If(k>2*m,2*m,0)
        width = 12*m-k-z3.If(k>2*m,2*m,0)
        right = left+width
        late = k-2*m-1
        gap = z3.If(k<2*m,4*m-2*k,
              z3.If(k==2*m,4*m-1,z3.If(k==2*m+1,2*m-1,
              4*m-1-2*late-z3.If(late>=m,2,0))))
        jump_left = 4*m+1-prefixes(m-1,3*m,2*m+1)
        use_right = z3.Or(z3.And(k<2*m,left+gap>=jump_left),k==2*m,k==2*m+1)
        return left,right,z3.If(use_right,right-gap,left+gap)

    l,r,p = row(i)
    l2,r2,p2 = row(j)
    _,_,v = row(4*m-2)
    q1,q2 = v-1,v+5*m
    bad = z3.Or(l<0,r>12*m,l>=p,p>=r,p==l2,p==r2,
                z3.And(i!=j,p==p2),q1<0,q2>12*m,
                *(q==w for q in (q1,q2) for w in (l,r,p)))
    solver=z3.SolverFor("QF_LIA")
    solver.add(m>=5,m%2==1,m%3!=0,i>=0,i<=4*m-2,j>=0,j<=4*m-2,bad)
    answer=solver.check()
    print("exceptional family, duplicate or out of range:",answer)
    if answer!=z3.unsat:
        raise ValueError(solver.model() if answer==z3.sat else solver.reason_unknown())


def main():
    m,a,b = z3.Ints("m a b")
    size = 4*m-1
    s = z3.SolverFor("QF_LIA")
    s.add(m>=5,a>=1,a+1<=b,b<size)
    for reverse in (False,True):
        x,y = (size-b,size-a) if reverse else (a,b)
        for turn in (False,True):
            i = z3.Int(f"i_{int(reverse)}_{int(turn)}")
            s.add(obstacle(m,x,y,turn,i))
    expected = z3.And(m%2==1,m%3!=0,a==m-1,b==3*m)
    s.add(z3.Not(expected))
    answer = s.check()
    print("outside the exceptional symmetric family:",answer)
    if answer != z3.unsat:
        raise ValueError(s.model() if answer==z3.sat else s.reason_unknown())
    exceptional(m)


if __name__=="__main__":
    main()
