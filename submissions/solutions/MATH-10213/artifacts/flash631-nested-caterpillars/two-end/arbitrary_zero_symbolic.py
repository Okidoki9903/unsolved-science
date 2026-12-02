"""At order 4m, test all choices of two nonzero loads on opposite-parity joints."""
from itertools import product
import z3 as z


def region(pp,rp,mid,recipe=None):
    m,p,a,q,b,r = z.Ints("m p a q b r")
    N = 4*m-1
    s = z.SolverFor("QF_LIA")
    s.set(threads=1,timeout=45000)
    s.add(m>=6, p>=0, p<=r, r>=1, p%2==pp, r%2==rp, q>=0, q%2==0,
          a>=2, b>=2, p+a+q+b+r==N)
    A = (p-pp)/2
    B = A+a+q/2
    total = B+(r+1)/2
    counts = {}
    def prefix(t):
        key = str(z.simplify(t) if z.is_expr(t) else t)
        if key not in counts:
            y = z.Int("prefix_"+str(len(counts)))
            counts[key] = y
            def half(start,old,first_left):
                rem = t-start+first_left-2*(y-old)
                return z.And(rem>=0,rem<=1)
            s.add(z.Or(z.And(t<=p,half(0,0,1-pp)),
                       z.And(t>p,t<=p+a,y==A+t-p),
                       z.And(t>p+a,t<=p+a+q,half(p+a,A+a,0)),
                       z.And(t>p+a+q,t<=p+a+q+b,y==B),
                       z.And(t>p+a+q+b,half(p+a+q+b,B,1))))
        return counts[key]
    for j,letter in enumerate(mid):
        k = 2*m-2+j
        s.add(prefix(k+1)-prefix(k)==int(letter=="L"))
    for rev,layout,v in product((False,True),("reverse","direct"),(0,1)):
        if recipe is not None and recipe != (rev,layout,v):
            continue
        direct = layout=="direct"
        c = 2*m if direct else 2*m-1
        macro = mid[(0 if rev else 2) if direct else 1]
        def P(t):
            raw = total-prefix(N-t) if rev else prefix(t)
            return raw if macro=="L" else t-raw
        tag = f"{int(rev)}_{layout}_{v}"
        i = z.Int("i_"+tag)
        if not direct:
            unit = m-1
            bonus = P(unit+1-v)-P(unit-v)
            u = P(c)+bonus
            L = P(i)+z.If(i>unit,bonus,0)
            theta = int(mid[2 if rev else 0]==macro)
            low = L+4*m-3-2*i
            high = L+8*m+3+i-z.If(i>unit,1,0)
            end = P(N)+bonus+8*m
            middle = u+8*m+2
            s.add(i>=0,i<=2*m-3,i!=unit,
                  z.Or(z.And(theta==0,middle>=end),
                       z.And(low>u+2*m-2-theta,z.Or(high>=end,z.And(theta==0,high==middle)))))
            continue
        u = P(c)
        last_left = (1-pp if rev else rp) == int(macro=="L")
        pre_l = P(N-1)+2*m
        pre_r = pre_l+6*m+2
        zl,zr = (pre_l+m+1,pre_r) if last_left else (pre_l,pre_r-m-1)
        ztip = zr-1 if last_left else zl+1
        ft = u+(4*m if v else 8*m+1)
        ht = u+6*m+1
        j,h = z.Ints("j_"+tag+" h_"+tag)
        def late(k):
            l = P(2*m+1+k)+2*m
            g = 4*m-1-2*k-z.If(k>=m,2,0)
            hi = l+8*m-1-k-g
            change = z.Or(z.And(last_left,l+g==zl),z.And(bool(v),l+g==ft))
            return change,hi
        moved,high = late(j)
        other,high2 = late(h)
        early_high = P(i)+8*m+i
        s.add(i>=0,i<2*m,j>=1,j<=2*m-3,h>=1,h<=2*m-3,
              z.Or(ft==(zl if v else zr),
                   z.And(moved,z.Or(high==zr,high==ft)),
                   z.And(P(i)+4*m-2*i>u+2*m,
                         z.Or(early_high>=pre_r,early_high==zr,early_high==ft,early_high==ht,
                              early_high==ztip,z.And(other,early_high==high2)))))
    return s,(m,p,a,q,b,r)


if __name__ == "__main__":
    for pp,rp,mid in product(range(2),range(2),map("".join,product("LR",repeat=3))):
        solver,_ = region(pp,rp,mid)
        state = solver.check()
        if state != z.unsat:
            raise ValueError(pp,rp,mid,state)
    print("32 of 32 unbounded order-4m two-joint queries UNSAT")
