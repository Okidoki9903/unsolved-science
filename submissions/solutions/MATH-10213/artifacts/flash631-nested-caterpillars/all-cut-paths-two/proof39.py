'''Integer interval admission for the isolated hooked graft constructions.'''
from itertools import combinations
import json
from z3 import And, If, Int, Not, Or, SolverFor, unsat


def mx(a, b):
    return If(a>=b,a,b)


def mn(a, b):
    return If(a<=b,a,b)


class Interval:
    def __init__(self,m):
        self.lo=1
        self.hi=2*m-2

    def above(self,mark,target):
        # Admit donor indices where mark >= target.
        const,step=mark
        if step>0:
            self.lo=mx(self.lo,-((const-target)/step))
        else:
            self.hi=mn(self.hi,(const-target)/(-step))
        return self

    def below(self,mark,target):
        const,step=mark
        return self.above((-const,-step),-target)

    def size(self):
        return self.hi-self.lo+1


def projection(family,d,right,central=False,finite_bridge=False):
    m,k,p=Int("m"),Int("k"),Int("p")
    is_o=int(family=="O")
    N=4*m+1-d
    c=2*m+is_o
    unit=m if is_o else m-2
    turn=Int("turn")
    j=unit-turn
    anchors=[0,1,k,k-2,p,p+1,j,j+1,m,c,c+1,N-k,4*m+2-k,4*m+2-k-d,N]
    prefix={str(i):Int(f"prefix{n}") for n,i in enumerate(anchors)}
    P=lambda i:prefix[str(i)]
    constraints=[m>=(18 if finite_bridge else 30),3*k<=2*m-1,2*m-1<3*k+3,0<=turn,turn<=1,P(0)==0]
    for a,b in combinations(anchors,2):
        constraints.append(If(a<=b,And(0<=P(b)-P(a),P(b)-P(a)<=b-a),
                              And(0<=P(a)-P(b),P(a)-P(b)<=a-b)))
    constraints.extend((P(p+1)-P(p)==int(right),P(c+1)-P(c)==1-is_o))
    front=P(c)-P(k)
    back=P(N-k)-P(c+1)
    if d==1:
        constraints.append(p==2*m-2 if central else Or(And(k-7<=p,p<=k+5),And(m-5<=p,p<=m+1)))
        old_left=Int("old_left") if is_o else 1
        if is_o:
            constraints += [0<=old_left,old_left<=1]
        # The unshortened two halves have k..k+4 old R moves after k.
        head_delta,tail_delta=Int("head_delta"),Int("tail_delta")
        offset=2*m-3*k
        constraints += [offset-1<=head_delta,head_delta<=4,
                        offset-1<=tail_delta,tail_delta<=4,
                        head_delta+tail_delta<=offset+3]
        old_head=If(old_left==1,2*m-2*k-head_delta,k+head_delta)
        old_tail=If(old_left==1,2*m-2*k-tail_delta,k+tail_delta)
        moved=If(p>=k,int(right),Int("moved"))
        constraints += [0<=moved,moved<=1,
                        old_head+is_o==front+moved,old_tail==back+old_left]
    else:
        constraints.extend((p==m-3,m%3==2,P(m)-P(p)==3*int(right)))
        surplus=Int('two_opposite_delta')
        constraints += [0<=surplus,surplus<=1]
        if is_o:
            bounds=(k-1,k) if right else (k+2,k+3)
            constraints += [front>=bounds[0],front<=bounds[1],back>=k-1+(surplus if right else -surplus), back<=k+(surplus if right else -surplus)]
        else:
            if right:
                raise ValueError("the two-deletion proof never requires Hilton-high")
            constraints += [front==k+2,P(k)-P(k-2)==2,back==k-1-surplus]
    f=(2-is_o)*P(1)
    b=P(j+1)-P(j)
    u=P(c)+f+b
    along=If(p>j,1,0)
    Lp=P(p)+f+along*b
    Wp=12*m+7-p-(2-is_o)-along
    H=Lp+int(right)*Wp
    tail=P(N)-P(c+1)
    e0=0 if is_o else 2*m-2
    finish_width=6*m+(4 if is_o else 6)
    U=u+e0+tail+d
    R=u+e0+tail+finish_width
    G=2*m-k
    Wg=8*m+(3 if is_o else 5)-G
    gg=4*m+(0 if is_o else 2)-2*G
    Lg=u+e0+P(4*m+2-k)-P(c+1)
    gl,gh=Lg+gg,Lg+Wg-gg
    wk=12*m+7-k-(2-is_o)
    gk=4*m+(-1 if not is_o else 1)-2*k
    Lk=P(k)+f
    lo,hi=Lk+gk,Lk+wk-gk
    vals={"m":m,"k":k,"p":p,"turn":turn,"u":u,"H":H,
          "tailL":tail,"frontL":front,"backL":back,
          "early_low":lo,"early_high":hi,"late_low":gl,"late_high":gh,
          "U":U,"R":R,"Pm":P(m),"Pk":P(k),"T":P(N)}
    a=(H-8*m-(3 if is_o else 5),1) if right else (
        H+4*m+(0 if is_o else 2),-2)
    B=(H-4*m-(0 if is_o else 2),2) if right else (
        H+8*m+(3 if is_o else 5),-1)
    xu=u+e0+P(4*m+2-k-d)-P(c+1)+d
    gluc,ghuc=xu+gg,xu+Wg-gg
    normal=Interval(m)
    # Two donors in one permitted residue class have no crossed-tip collision.
    need=2 if d==1 else 5
    E=u+8*m+4
    K=u+8*m+1
    break_left=mx(E,hi+mx(0,2*(lo-u-2*m)+If(lo-u-2*m<m-2-k,0,2)))
    O_ordinary=And(u>=2,u<2*m+2,U<4*m+2,lo>U,
                   2*hi+lo-U-If(b==0,2,0)>=2*(u+8*m+5))
    # Any selected H high after k has low loss at most six. It is still
    # before the unit, so the early factor-of-two comparison is exact.
    H_high_order=hi+2*mx(0,lo-(u+2*m-2))
    if finite_bridge:
        # A selected high can pass the unit at the two smallest bridge orders.
        H_high_order += If(lo-(u+2*m-2)<m-2-k,0,2)
    H_ordinary=And(u>=2,u+6*m+5<8*m+7+f,mx(K,H_high_order)<R)

    if family=="H" and right:
        upper_basis=mx(K,H_high_order)
        normal.above(a,U+1).below(a,u+6*m+2)
        normal.below(a,gl+2*(gh-upper_basis)-3*d-2)
        normal.below((2*a[0],2*a[1]),2*gl+gh-upper_basis-3*d-1)
        normal.above(B,upper_basis+1).below(B,R-1)
        ready=And(H_ordinary,Or(normal.size()>=2,
                  And(normal.size()==1,(4*m+2+normal.lo)%3!=0)))
    elif family=="H":
        normal.above(a,u+1).below(a,u+2*m-3).below(a,lo-1)
        normal.below(a,2*hi+lo-2-2*(K+1))
        normal.above((2*a[0],2*a[1]),hi+2*lo+3-R)
        normal.above(B,u+6*m+6).below(B,8*m+6+f)
        normal.below(B,K-1).below(B,R-1)
        base_v=mx(P(N)+2,2*m+3)
        hilton_0=And(3*P(m)-3*d+1>P(N)+2,u>=d+3,u<=2*m-3,
                     lo-d+1>base_v,
                     2*(hi-d-2)+lo-d+1-base_v-2>2*(u+8*m+6))
        vals["H0"]=hilton_0
        ready=Or(And(H_ordinary,normal.size()>=d),hilton_0)
    elif right:
        forced_high2=2*hi+lo-U-If(b==0,2,0)
        wide=Interval(m)
        wide.above(a,mx(U,u+2*m)+1).below(a,u+4*m)
        wide.above(B,break_left+1).below((2*B[0],2*B[1]),forced_high2-1)
        wide.below(B,u+10*m+3)
        normal=Interval(m)
        normal.lo,normal.hi=wide.lo,wide.hi
        normal.above(a,4*m+2*f)
        wide.above(a,lo+1)
        vals["wide_donors"]=wide.size()
        ahole=4*m+2-a[0]
        safe=Or(normal.size()>=d+1,And(normal.size()>=d,Or(ahole<normal.lo,ahole>normal.hi)))
        vals["opening_donor"]=ahole
        vals["normal_safe"]=safe
        higha=a[0]+wide.hi
        lowa=a[0]+wide.lo
        imin=mx(1,-((higha-4*m-1-2*f)/2))
        imax=mn(k-1,4*m+1+f-lowa)
        variation=mn(P(k)-f,mx(0,imax-imin))
        blockedA=If(And(lowa<=4*m+2,4*m+2<=higha),1,0)
        early_last=mn(higha,4*m-1+2*f)
        early_size=mx(0,early_last-lowa+1)
        possible_hits=mn(mx(0,imax-imin+1),(early_size+1+variation)/2)
        ready=And(O_ordinary,Or(safe,wide.size()>=possible_hits+d+blockedA))
    else:
        max_low=mn(4*m+1,mn(u+2*m-1,mn(lo-1,lo+2*(hi-E)-If(E-hi<m-2-k,1,3))))
        normal.above(a,U+1).below(a,max_low)
        normal.above(B,u+4*m+4).below(B,R-1)
        normal.above(B,mn(mx(ghuc+1,ghuc+2*(gluc-max_low)-1),(2*(R+d-2)-(max_low-U-1))/2+1))
        residue=(4*m+normal.lo)%3
        enough=(Or(normal.size()>=need,And(normal.size()==1,residue!=0)) if d==1
                else Or(normal.size()>=need,And(normal.size()==4,residue!=0)))
        ready=And(O_ordinary,enough)
    vals["ordinary"]=O_ordinary if is_o else H_ordinary
    vals["donors"]=normal.size()
    vals["first_donor"],vals["last_donor"]=normal.lo,normal.hi
    if family=="O" and right:
        vals["first_wide"],vals["last_wide"]=wide.lo,wide.hi
    vals["admitted"]=ready
    vals["prefixes"]=[(i,P(i)) for i in anchors]
    return m,constraints,ready,vals


def main():
    for f,d,r,central in [('H',1,False,False),('H',2,False,False),('O',1,False,False),
              ('O',1,True,False),('O',2,False,False),('O',2,True,False),('O',1,False,True)]:
        m,C,ready,V=projection(f,d,r,central)
        solver=SolverFor('QF_LIA');solver.set(threads=1,timeout=20000)
        solver.add(*C,m>=39,Not(ready))
        if d==2:solver.add(V['turn']==1)
        if central:
            solver.add(Int('old_left')==0,V['u']==V['H']+1,Int('head_delta')==Int('tail_delta'),
                Or(And(m%3==1,Int('head_delta')==2),And(m%3==2,Int('head_delta')==1)))
        elif (f,d,r)==('O',1,False):solver.add(Int('old_left')==1)
        result=solver.check()
        print(json.dumps([f,d,r,central,str(result)]),flush=True)
        if result!=unsat:raise ValueError('unresolved unbounded geometry',result)
    cases=0
    for m in range(30,54):
        for a in range(1,m):
            for d in range(1,min(a+1,m-a)+1):
                s=min(d,max(0,a-2));r=d-s
                if r==0:continue
                cases+=1
                Z=min(8*m//5,2*m-s-1)
                fixed=max(0,min((m-2)//3,(m-a-3)//2))
                if Z-m-2-fixed-2<2*r-1:raise ValueError('K-high donor count',m,a,d)
                if r==3:continue
                if 2*m<=37 or 10*m-34<=max(7*m+2,6*m+5+m//2):
                    raise ValueError('K-low fixed bands',m)
                fixed=min(fixed,max(0,(2*m-4)//3-m//2))
                candidates=min(r+1,sum(10*m+2-3*q<=8*m+4+Z for q in range(0,13-s)))
                if Z-m-2-fixed-1-candidates<2*r-1:raise ValueError('K-low donor count',m,a,d)
    for m in range(54,60):
        D=m//2-2-(m-2)//3
        risk=sum(10*m+2-3*q<=8*m+4+3*m//2 for q in range(13))
        if D-2<5 or D-1-risk<3:raise ValueError('unbounded period failed',m)
    print('all',cases,'finite nonzero-donor cases and six periodic base checks passed')
if __name__=='__main__':main()
