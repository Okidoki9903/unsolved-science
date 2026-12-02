"""Exact third-residue coverage of two distinct decorated joints of opposite parity."""
from itertools import combinations,product
import z3 as z


def shifted_o(m,P,bit,turn,i):
    f=bit(0)
    gamma=bit(m-turn)
    bonus=f+gamma+bit(2*m-2)
    u=P(2*m-1)+bonus
    U=P(4*m-2)+bonus
    first_late_right=u+8*m-2
    k_low=2*m-1+2*f
    K=z.If(k_low>U,k_low,10*m-3+2*f)
    L=P(i)+f+z.If(i>m,gamma,0)
    lo=L+4*m-1-2*i
    hi=L+8*m-2+i-z.If(i>m,1,0)
    return z.Or(U>=4*m-1,u==1,u==2,
                z.And(k_low<=U,z.Or(K<=first_late_right,K>=u+10*m-4)),
                z.And(z.Or(lo<=U,lo==K),z.Or(hi<=first_late_right,hi==K)))


def direct_o(m,P,bit,flow,hlow,i,j,k):
    u=P(2*m-1)+bit(0)
    last=bit(4*m-3)
    pre_l=P(4*m-3)+bit(0)+2*m-1
    pre_r=pre_l+6*m+1
    zl=pre_l+z.If(last==1,m+1,0)
    zr=pre_r-z.If(last==0,m+1,0)
    Z=z.If(last==1,zr-1,zl+1)
    A=8*m-1
    H=u+(4*m-2 if hlow else 6*m)
    F=u+(4*m-1 if flow else 8*m-1)
    def late(h):
        L=P(2*m+h)+bit(0)+2*m-1
        gap=4*m-1-2*h-z.If(h>=m,2,0)
        lo=L+gap
        changed=z.Or(z.And(last==1,lo==zl),z.And(flow,lo==F),z.And(hlow,lo==H))
        return changed,L+8*m-2-h-gap
    moved,high=late(j)
    other,alt=late(k)
    low=P(i)+bit(0)+4*m-2-2*i
    hi=P(i)+bit(0)+8*m-1+i
    return z.Or(F==(zl if flow else zr),A==zr,A==Z,H==zl,H==zr,H==Z,
                *[a==b for a,b in combinations((A,H,F),2)],
                z.And(moved,z.Or(high==zr,high==Z,high==F,high==A,high==H)),
                z.And(low>u+2*m-1,z.Or(hi>=pre_r,hi==zr,hi==Z,
                      hi==H,hi==F,z.And(other,hi==alt))))


def bang(m,P,bit,turn,i):
    c=2*m-1
    f=bit(0)
    gamma=bit(m-turn)
    v=P(c)+2*f+gamma
    last=bit(4*m-3)
    b_high=8*m-1+3*f
    R=8*m+P(4*m-2)-2*(1-f)-(1-gamma)-(1-bit(c+1))-2*(1-last)
    ztip=R-(2*m-3)
    flip=z.And(b_high==ztip,last==1)
    fixed=[v+6*m-bit(c-1),v+6*m+1,v+6*m-5,v+6*m-6+2*bit(c+1),
           ztip,z.If(flip,4*m-4+3*f,b_high)]
    U=P(4*m-2)+2*f+gamma+2*m-5+bit(c+1)+2*last
    last_low=U-3*last+4
    pre_right=R+3*(1-last)
    special=z.Or(z.And(z.Not(flip),b_high>=R),*[a==b for a,b in combinations(fixed,2)])
    L=P(i)+2*f+z.If(i>m,gamma,0)
    lo=L+4*m-3-2*i
    hi=L+8*m-1+i-z.If(i>m,1,0)
    secondary_low=z.And(lo>U,lo<last_low,*[lo!=x for x in fixed])
    high_bad=z.Or(hi>=pre_right,hi==R,*[hi==x for x in fixed])
    return z.Or(special,z.And(lo>v+2*m-5,z.Not(secondary_low),high_bad))


def neighbor(m,P,bit,turn,i,j,k,b_low,k_low):
    c=2*m
    f=bit(0)
    gamma=bit(m-turn)
    theta=bit(c-1)
    step=bit(c+1)
    u=P(c)+2*f+gamma
    first=u+2*m-3
    U=P(4*m-2)+2*f+gamma+2*m-4+step
    R=U+6*m
    B=3*f+(4*m-2 if b_low else 8*m-3)
    H=u+6*m-3-theta
    F=u+6*m-2
    K=u+(4*m-4 if k_low else 8*m-4)
    def late(h):
        L=P(c+1+h)+2*f+gamma+2*m-4+step
        return L+4*m-2-2*h
    def blocked(x):
        return z.Or(x<=u,z.And(x>=first,x<=U,z.Or(step==0,x!=first+1)),x>=R)
    fixed=z.Or(blocked(B),blocked(K),*[a==b for a,b in combinations((B,H,F,K),2)],
               B==late(k),K==late(k))
    L=P(i)+2*f+z.If(i>m,gamma,0)
    lo=L+4*m-1-2*i
    hi=L+8*m-3+i-z.If(i>m,1,0)
    return z.Or(fixed,z.And(z.Or(blocked(lo),lo==B,lo==H,lo==F,lo==K,lo==late(j)),
                            z.Or(blocked(hi),hi==B,hi==H,hi==F,hi==K)))


def solver_for(pp,rp,mid,extended=False,one=None):
    m,p,a,q,b,r=z.Ints("m p a q b r")
    N=4*m-2
    s=z.SolverFor("QF_LIA")
    s.set(threads=1,timeout=60000 if extended else 4000)
    s.add(m>=8,p>=0,p<=r,r>=1,p%2==pp,r%2==rp,q>=0,q%2==0,
          a>=2,b>=2,p+a+q+b+r==N)
    A=(p-pp)/2
    B=A+a+q/2
    total=B+(r+1)/2
    cache={}
    def prefix(t):
        key=str(z.simplify(t) if z.is_expr(t) else t)
        if key not in cache:
            y=z.Int("prefix_"+str(len(cache)))
            cache[key]=y
            def half(start,old,first_left):
                v=t-start+first_left-2*(y-old)
                return z.And(v>=0,v<=1)
            s.add(z.Or(z.And(t<=p,half(0,0,1-pp)),
                       z.And(t>p,t<=p+a,y==A+t-p),
                       z.And(t>p+a,t<=p+a+q,half(p+a,A+a,0)),
                       z.And(t>p+a+q,t<=p+a+q+b,y==B),
                       z.And(t>p+a+q+b,half(p+a+q+b,B,1))))
        return cache[key]
    for idx,letter in enumerate(mid):
        h=2*m-3+idx
        s.add(prefix(h+1)-prefix(h)==int(letter=="L"))
    specs=[("O",v,0,0) for v in range(2)]+[("Bang",v,0,0) for v in range(2)]
    specs += [("direct",0,f,h) for f,h in product(range(2),repeat=2)]
    if extended:
        specs += [("neighbor",v,f,h) for v,f,h in product(range(2),repeat=3)]
    for rev,(name,v,side,other) in product(range(2),specs):
        if one is not None and (rev,name,v,side,other)!=one:
            continue
        pos=3 if name=="neighbor" else 2
        same=(mid[3-pos if rev else pos]=="L")==(name!="O")
        def P(t):
            raw=total-prefix(N-t) if rev else prefix(t)
            return raw if same else t-raw
        def bit(t):
            return P(t+1)-P(t)
        tag=f"{rev}_{name}_{v}_{side}_{other}"
        i,j,k=z.Ints(" ".join(x+tag for x in ("i","j","k")))
        if name=="direct":
            s.add(i>=1,i<=2*m-2,j>=1,j<=2*m-3,k>=1,k<=2*m-3,
                  direct_o(m,P,bit,bool(side),bool(other),i,j,k))
        else:
            s.add(i>=2,i<=2*m-(3 if name=="Bang" else 2),i!=m)
            if name=="O":
                s.add(shifted_o(m,P,bit,v,i))
            elif name=="Bang":
                s.add(bang(m,P,bit,v,i))
            else:
                s.add(j>=1,j<=2*m-3,k>=1,k<=2*m-3,
                      neighbor(m,P,bit,v,i,j,k,bool(side),bool(other)))
    return s,(m,p,a,q,b,r)


if __name__=="__main__":
    passed=0
    extended_count=0
    for pp,rp,mid in product(range(2),range(2),map("".join,product("LR",repeat=4))):
        solver,_=solver_for(pp,rp,mid)
        if solver.check()!=z.unsat:
            extended_count+=1
            solver,_=solver_for(pp,rp,mid,extended=True)
            state=solver.check()
            if state!=z.unsat:
                raise ValueError(pp,rp,mid,state)
        passed+=1
    print("Opposite-parity two-site queries UNSAT",passed,"of which used the fourth pairing",extended_count)
