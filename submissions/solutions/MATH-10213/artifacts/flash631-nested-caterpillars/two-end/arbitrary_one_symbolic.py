"""Unbounded pilot for opposite-parity arbitrary joints at order 4m+1."""

import z3


def clamp(x,length):
    return z3.If(x<=0,0,z3.If(x>=length,length,x))


def prefix(p,a,q,b,r,i):
    return ((clamp(i,p)+1-p%2)/2 + clamp(i-p,a)
            + clamp(i-p-a,q)/2 + (clamp(i-p-a-q-b,r)+1)/2)


def blocked(m,p,a,q,b,r,reverse,turn,i):
    if reverse:
        p,a,b,r=r,b,a,p
    raw=lambda h:prefix(p,a,q,b,r,h)
    orientation=raw(2*m+1)>raw(2*m)
    actual=lambda h:z3.If(orientation,raw(h),h-raw(h))
    bonus=actual(m+1-turn)-actual(m-turn)
    left=actual(i)+z3.If(i>m,bonus,0)
    u=actual(2*m)+bonus
    gap=4*m-1-2*i
    width=12*m+3-i-z3.If(i>m,1,0)
    last_r=actual(4*m)+bonus+8*m+2
    return z3.And(0<=i,i<=2*m-2,i!=m,
                  left+gap>u+2*m-2,left+width-gap>=last_r)


def main():
    m,p,a,q,b,r=z3.Ints("m p a q b r")
    for pp,rp in ((0,0),(0,1),(1,0),(1,1)):
        solver=z3.SolverFor("QF_LIA")
        solver.set(threads=1,timeout=14000)
        solver.add(m>=3,p>=0,p<=r,r>=1,p%2==pp,r%2==rp,q>=0,q%2==0,
                   a>=2,b>=2,p+a+q+b+r==4*m)
        for rev in (0,1):
            for turn in (0,1):
                solver.add(blocked(m,p,a,q,b,r,rev,turn,z3.Int(f"x_{rev}_{turn}")))
        result=solver.check()
        print(pp,rp,result,[solver.model()[x].as_long() for x in (m,p,a,q,b,r)] if result==z3.sat
              else solver.reason_unknown() if result==z3.unknown else "",flush=True)


if __name__=="__main__":
    main()
