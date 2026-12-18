"""Integer-cell search for two prescribed fan sites of opposite parity."""
from itertools import product
import z3 as z


def problem(pp,rp,mid,limit,timeout,mask=None,recipe=None,expose=False):
    m,p,a,q,b,r=z.Ints("m p a q b r")
    N=4*m+1
    s=z.SolverFor("QF_LIA")
    s.set(threads=1, timeout=timeout)
    s.add(m>=6,p>=0,p<=r,r>=1,p%2==pp,r%2==rp,q>=0,q%2==0,
          a>=2,b>=2,p+a+q+b+r==N)
    if limit:
        s.add(m<=limit)
    A=(p-pp)/2
    # For a prefix of an alternating block starting L, the left count is
    # ceil(length/2). Both terminal fans and the central alternation are explicit.
    total=A+a+q/2+(r+1)/2
    memo={}
    def pref(t):
        key=str(z.simplify(t) if z.is_expr(t) else t)
        if key not in memo:
            y=z.Int("P"+str(len(memo)))
            memo[key]=y
            def half(start,old,bonus):
                value=t-start+bonus-2*(y-old)
                return z.And(value>=0,value<=1)
            s.add(z.Or(z.And(t<=p,half(0,0,1-pp)),
                       z.And(t>p,t<=p+a,y==A+t-p),
                       z.And(t>p+a,t<=p+a+q,half(p+a,A+a,0)),
                       z.And(t>p+a+q,t<=p+a+q+b,y==A+a+q/2),
                       z.And(t>p+a+q+b,half(p+a+q+b,A+a+q/2,1))))
        return memo[key]
    for off,bit in zip((-1,0,1),mid):
        h=2*m+off
        s.add(pref(h+1)-pref(h)==int(bit=="L"))
    if mask is not None:
        # Specify the one of five original runs containing the first center letter.
        first=2*m-1
        bounds=[0,p,p+a,p+a+q,p+a+q+b,N]
        s.add(first>=bounds[mask],first<bounds[mask+1])
    for rev in (False,True):
        for name in ("O","H0"):
            O=name=="O"
            # Use the original L/R names on reversal. No complement is needed
            # for the shape; the explicit reflection normalizes the large move.
            macro_idx=(0 if not O else (-1 if rev else 1))+1
            macro_L=mid[macro_idx]=="L"
            def phys(t):
                raw=total-pref(N-t) if rev else pref(t)
                return t-raw if macro_L else raw
            # The last alternating segment starts L; r is nonzero. A zero p
            # starts with the L fan, while a positive even p starts L as well.
            f=(rp if rev else 1-pp)^int(macro_L)
            unit=m if O else m-1
            c=2*m+int(O)
            e_low=bool(O and ((mid[1]=="L")!=macro_L))
            for turn in (0,1):
                if recipe is not None and (rev,name,turn)!=recipe:
                    continue
                gapbit=phys(unit+1-turn)-phys(unit-turn)
                def left(t,after):
                    return phys(t)+f+after*gapbit
                e=left(c,1)
                U=left(N,1)
                H=e+8*m+(3 if O else 5)
                F=e+4*m+1
                ep=(left(2*m,1)+2*m+1 if e_low else H+1) if O else -1
                al=4*m+2 if O else 2*m+3
                ah=8*m+5 if O else 10*m+4
                use=z.And(al>U, al!=F,al!=ep) if O else al>U
                ap=z.If(use,al,ah)
                special=z.Or(z.And(e_low,ep<=U),z.And(z.Not(use),z.Or(
                    ah<=H,ah>=e+10*m+(4 if O else 5),z.And(O,ah==ep))))
                i=z.Int(f"i_{name}_{int(rev)}_{turn}")
                s.add(i>=1,i<=2*m-1,i!=unit)
                l=left(i,z.If(i>unit,1,0))
                gap=4*m+1-2*i
                low=l+gap
                high=l+12*m+6-i-z.If(i>unit,1,0)-gap
                early=z.And(z.Or(low<=U,low==ap,low==ep),z.Or(high<=H,high==ap,high==ep))
                s.add(z.Or(special,early))
    if expose:
        return s,(m,p,a,q,b,r)
    ans=s.check()
    return str(ans),([s.model()[v].as_long() for v in (m,p,a,q,b,r)] if ans==z.sat else None)


if __name__=="__main__":
    checked=0
    for pp,rp in product(range(2),repeat=2):
        for letters in product("LR",repeat=3):
            middle="".join(letters)
            status,model=problem(pp,rp,middle,0,30000)
            if status!="unsat":
                raise ValueError(("unresolved unbounded region",pp,rp,middle,status,model))
            checked+=1
    if checked!=32:raise ValueError("incomplete parity and center coverage")
    print("32 unrestricted parity and center regions UNSAT")
