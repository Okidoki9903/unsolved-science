"""Fixed-order isolated-center implications with original crossings and individual donors."""
from pathlib import Path
from runpy import run_path
from z3 import And, If, Implies, Int, IntVal, Not, Or, SolverFor, is_true, sat, simplify, substitute, unsat

projection=run_path(str(Path(__file__).resolve().parent.parent/"proof39.py"))["projection"]
def old_front(order,params,d,right,V):
    m=order;length=4*m+1;c=2*m;k=(c-1)//3
    p=V['p'];left=Int('old_left') if params=='O' and d==1 else int(not (params=='O' and right))
    ix={0,length,c-1,c,c+1,c+2}
    for i in list(range(k-6,k+3))+list(range(m-3,m+2))+[c]:
        ix.update((i,length-i))
    ix=sorted(ix)
    F={i:Int('oldR_'+str(i)) for i in ix}
    cond=[F[0]==0,F[c]-F[c-1]==0,F[c+1]-F[c]==1,F[c+2]-F[c+1]==0]
    for i,t in zip(ix,ix[1:]):cond.append(And(F[t]>=F[i],F[t]-F[i]<=t-i))
    for t,x in V['prefixes']:
        if isinstance(t,int):t=IntVal(t)
        j=If(t<=p,t,t+d)
        oldbit=If(left==1,int(not right),int(right))
        count=If(left==1,t-x,x)+If(t<=p,0,d*oldbit)
        for h in ix:
            cond.append(If(j<=h,And(count<=F[h],F[h]<=count+h-j),And(F[h]<=count,count<=F[h]+j-h)))
    def raw(i,rev):
        return F[length]-F[length-i] if rev else F[i]
    def sigma(i,rev):return raw(c,rev)-raw(i,rev)
    def bit(i,rev):return raw(i+1,rev)-raw(i,rev)
    delta=[Int('delta_L'),Int('delta_R')]
    for rev in (0,1):
        cond.append(Or(*(And(2*t+sigma(t,rev)==2*m-1,delta[rev]==2*m-2-3*t) for t in range(k-6,k+1))))
        for b in (bit(m-3,rev),bit(m-2,rev)):
            cond.append(Or(*(i+5-sigma(i,rev)==b for i in range(k-5,k+1) if 3*i<=2*m-4)))
            cond.append(Or(*(And(2*i+sigma(i,rev)+b<=2*m+1,i-sigma(i,rev)-b+5==delta[1-rev]) for i in range(k-6,k+3))))
        for b in (bit(m-1,rev),bit(m,rev)):
            cond.append(Or(*(2*m-2*i-sigma(i,rev)==b for i in range(k-5,k+1))))
    return cond

def check_branch(order, family, d, right, central=False, pmin=None, pmax=None, old_left=None):
    m,C,ready,v=projection(family,d,right,central,finite_bridge=(order<30))
    k=(2*order-1)//3
    substitutions=[(m,IntVal(order)),(v['k'],IntVal(k))]
    if d==2:substitutions += [(v['p'],IntVal(order-3)),(v['turn'],IntVal(1))]
    elif central:substitutions += [(v['p'],IntVal(2*order-2))]
    elif family=='O' and not right and order in (29,32):substitutions += [(v['p'],IntVal(k-2))]
    def fixed(expr):return simplify(substitute(expr,*substitutions))
    constraints=[*C,Not(ready)]
    if pmin is not None:constraints.append(v['p']>=pmin)
    if pmax is not None:constraints.append(v['p']<=pmax)
    if old_left is not None:constraints.append(Int('old_left')==old_left)
    if central:
        a,b=Int('head_delta'),Int('tail_delta')
        constraints += [Int('old_left')==0,v['u']==v['H']+1,a==b,
                        Or(And(m%3==1,a==2),And(m%3==2,a==1))]
    elif family=='O' and d==1 and not right:constraints.append(Int('old_left')==1)
    if d==2:constraints.append(v['frontL']==v['k']+(0 if right else 2))

    solver=SolverFor('QF_LIA');solver.set(threads=1,timeout=20000)
    solver.add(*(fixed(x) for x in constraints))
    outcome=solver.check()
    if outcome==unsat:return 'interval'
    solver.add(*(fixed(x) for x in old_front(order,family,d,right,v)))
    outcome=solver.check()
    if outcome==unsat:return 'original crossings'
    if central or d!=1 or not (family=='H' or right):
        raise ValueError('unresolved interval',order,family,d,right,central,outcome)
    pref=[(IntVal(t) if isinstance(t,int) else fixed(t),x) for t,x in v['prefixes']]
    f=pref[1][1];bonus=pref[7][1]-pref[6][1]
    u,H,U,R=[fixed(v[name]) for name in ('u','H','U','R')]
    # A genuine compressed word supplies a prefix value at every index. Independent
    # witnesses for different donors enlarge the set of possible failures.
    def checkpoint(i,name):
        x=Int(name)
        rules=[If(t<=i,And(y<=x,x<=y+i-t),And(x<=y,y<=x+t-i)) for t,y in pref]
        return x,And(*rules)
    def shared_at(i):
        x,dom=checkpoint(i,'shared_'+str(i));solver.add(dom)
        return x
    if order<30:
        # A selected single-deletion front has already passed its K/E test.
        e_high=shared_at(2*order+1)==shared_at(2*order)
        for i in range(k-6,k+5):
            if not 1<=i<order-2:continue
            x=shared_at(i)
            if family=='H':solver.add(Or(x+2*f+4*order-1-2*i<=u+2*order-3,
                                        x+2*f+8*order+6+i!=u+8*order+1))
            else:solver.add(Or(e_high,x+f+4*order+1-2*i!=u+2*order,
                               x+f+8*order+5+i>u+8*order+3))
    def donor(z):
        if family=='H':
            a=H+4*order+2-2*z;B=H+8*order+5-z;K=u+8*order+1
            use=And(fixed(v['ordinary']),u<a,a<=u+2*order-3,u+6*order+5<B,
                    B<R,B<K,B<8*order+7+2*f)
            i=Int('hi_'+str(z));x,dom=checkpoint(i,'hx_'+str(z))
            ep=If(i>order-2,1,0)
            site=x+2*f+If(i>order-2,bonus,0)
            low=site+4*order-1-2*i;high=site+8*order+6+i-ep
            collision=And(i>=1,i<2*order-1,i!=order-2,dom,low==a,Or(high<=K,high>=R))
        else:
            a=H-8*order-3+z;B=H-4*order+2*z
            use=And(fixed(v['ordinary']),U<a,u+2*order<a,a<=u+4*order,a!=4*order+2,
                    u+8*order+4<B,B<=u+10*order+3)
            hits=[]
            for side in (0,1):
                i=Int(f'oi_{z}_{side}');x,dom=checkpoint(i,f'ox_{z}_{side}')
                ep=If(i>order,1,0)
                site=x+f+If(i>order,bonus,0)
                low=site+4*order+1-2*i;high=site+8*order+5+i-ep
                bad=low==a if side==0 else And(high==B,Or(low<=U,low==u+2*order))
                hits.append(And(i>=1,i<2*order,i!=order,dom,bad))
            collision=Or(*hits)
        return use,Implies(use,collision)
    cuts={z:donor(z) for z in range(1,2*order-1)}
    used=set()
    while True:
        outcome=solver.check()
        if outcome==unsat:return f'{len(used)} individual donor tests'
        if outcome!=sat:raise ValueError('indeterminate fixed branch',order,family,outcome)
        model=solver.model()
        options=[z for z,(admit,_) in cuts.items() if z not in used and is_true(model.eval(admit,model_completion=True))]
        if not options:raise ValueError('unresolved individual donors',order,family)
        if family=='O':
            lead=model.eval(fixed(v['first_wide']),model_completion=True).as_long()
            options.sort(key=lambda z:abs(z-lead))
        for z in options[:4]:
            solver.add(cuts[z][1]);used.add(z)

def verify():
    for order in [27,*range(29,39)]:
        branches=[('O',1,True,False)]
        if order!=27:
            branches += [('H',1,False,False),('O',1,False,False)]
            if order%3:branches.append(('O',1,False,True))
            if order%3==2:branches += [('O',2,False,False),('O',2,True,False)]
        for branch in branches:
            result=check_branch(order,*branch)
            print(f'm={order} {branch}: {result}',flush=True)
if __name__=='__main__':verify()
