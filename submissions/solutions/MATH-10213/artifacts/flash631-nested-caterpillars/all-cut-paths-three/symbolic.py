"""Exact sufficient-geometry checks for equal centers and extreme opposite halves."""

from argparse import ArgumentParser
from itertools import combinations, product
from time import perf_counter

import z3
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


def o_risk(s,p,turn):
    c, M = 2*s-1,4*s-2
    bit=lambda i:p[i+1]-p[i]
    f,b=bit(0),bit(s-turn)
    u=p[c]+f+b+bit(c-1)
    U=p[M]+f+b+bit(c-1)
    K0=2*s-1+2*f
    K=z3.If(K0>U,K0,10*s-3+2*f)
    fails=[U>=4*s-1,u==1,u==2,z3.And(K0<=U,z3.Or(K<=u+8*s-2,K>=u+10*s-4))]
    for i in range(2,2*s-1):
        if i==s:continue
        L=p[i]+f+(b if i>s else 0)
        low=L+4*s-1-2*i
        high=L+8*s-2+i-int(i>s)
        fails.append(z3.And(z3.Or(low<=U,low==K),z3.Or(high<=u+8*s-2,high==K)))
    return z3.Or(*fails)


def neighbor(s,p,turn):
    M,h=4*s-2,2*s
    bit=lambda i:p[i+1]-p[i]
    b,f=bit(s-turn),bit(0)
    v=p[h]+2*f+b
    K=v+8*s-4
    R=v+10*s-5-(M-h-1-(p[M]-p[h+1]))-(1-bit(h+1))
    B=8*s-3+3*f
    fails=[v+6*s-2>=B,B>=K,K>=R]
    for i in range(2,2*s-1):
        if i==s:continue
        l=p[i]+2*f+(b if i>s else 0)
        hi=l+8*s-3+i-int(i>s)
        fails.append(z3.And(l+4*s-1-2*i>v+2*s-4,z3.Or(hi>=R,hi==K)))
    return z3.Or(*fails)


def neighbor_low(s,p,turn,b_low=False,k_low=True):
    c=2*s
    bit=lambda i:p[i+1]-p[i]
    f,g,theta,step=bit(0),bit(s-turn),bit(c-1),bit(c+1)
    u=p[c]+2*f+g
    first=u+2*s-3
    U=p[-1]+2*f+g+2*s-4+step
    R=U+6*s
    B=3*f+(4*s-2 if b_low else 8*s-3)
    H,F=u+6*s-3-theta,u+6*s-2
    K=u+(4*s-4 if k_low else 8*s-4)
    marks=(B,H,F,K)
    ends=[p[c+1+j]+2*f+g+2*s-4+step+4*s-2-2*j for j in range(1,2*s-2)]
    def blocked(x):
        return z.Or(x<=u,z.And(x>=first,x<=U,z.Or(step==0,x!=first+1)),x>=R)
    fails=[blocked(B),blocked(K),*[a==b for a,b in combinations(marks,2)],
           *[z.Or(B==e,K==e) for e in ends]]
    for i in range(2,2*s-1):
        if i==s:continue
        L=p[i]+2*f+(g if i>s else 0)
        lo,hi=L+4*s-1-2*i,L+8*s-3+i-int(i>s)
        fails.append(z.And(z.Or(blocked(lo),*[lo==m for m in (*marks,*ends)]),
                           z.Or(blocked(hi),*[hi==m for m in marks])))
    return z.Or(*fails)


def donor_risk(s,p,turn,d):
    c = 2*s-1
    f = p[1]
    g = p[s+1-turn]-p[s-turn]
    u = p[c]+f+g+1
    U = p[-1]-d+f+g+1
    K0, K1 = 2*s-1+2*f, 10*s-3+2*f
    K = z.If(U<K0, K0, K1)
    H, J = u+10*s-4, u+8*s-2
    failures = [d>s-3,u<d+3,U>=4*s-1,H-2*d<=J,
                z.And(U>=K0,z.Or(K1<=J,K1>=H,
                           z.And(H-K1<=2*d,(H-K1)%2==0)))]
    for i in range(2,c):
        if i == s:
            continue
        L = p[i]+f+(g if i>s else 0)
        lo = L+4*s-1-2*i
        hi = L+8*s-2+i-int(i>s)
        failures.append(z.And(z.Or(lo<=U,lo==K),z.Or(hi<=J,hi==K)))
    return z.Or(*failures)


def switched_neighbor(s,p,turn,central_low):
    c=2*s
    bit=lambda i:p[i+1]-p[i]
    f,g,h,t=bit(0),bit(s-turn),bit(c-1),bit(c+1)
    u=p[c]+2*f+g
    first=u+2*s-3
    U=p[-1]+2*f+g+2*s-4+t
    R=U+6*s
    B=3*f+4*s-2
    H=u+(4*s-1-h if central_low else 6*s-3-h)
    F=u+(4*s-3 if central_low else 6*s-2)
    K=u+4*s-4
    fixed=(B,H,F,K)
    late=[]
    for j in range(1,2*s-2):
        L=p[c+1+j]+2*f+g+2*s-4+t
        lo=L+4*s-2-2*j
        hi=L+4*s-1+j
        late.append((lo,hi,z.Or(*[lo==x for x in fixed])))
    def blocked(x):
        return z.Or(x<=u,z.And(x>=first,x<=U,z.Or(t==0,x!=first+1)),x>=R)
    fails=[*[blocked(x) for x in fixed],*[a==b for a,b in combinations(fixed,2)]]
    for _,hi,switched in late:
        fails.append(z.And(switched,z.Or(*[hi==x for x in fixed])))
    for i in range(2,2*s-1):
        if i==s:continue
        L=p[i]+2*f+(g if i>s else 0)
        lo,hi=L+4*s-1-2*i,L+8*s-3+i-int(i>s)
        bad_low=z.Or(blocked(lo),*[lo==x for x in fixed],
                     *[z.And(l==lo,z.Not(sw)) for l,_,sw in late])
        bad_high=z.Or(blocked(hi),*[hi==x for x in fixed],
                      *[z.And(k==hi,sw) for _,k,sw in late])
        fails.append(z.And(bad_low,bad_high))
    # The early lows are below the late high stream. Ensure the early highs
    # are above every late low, using the extremal rows of each monotone stream.
    fails.append(p[2]+2*f+8*s-1<=late[0][0])
    return z.Or(*fails)


def equal_query(s, seconds, extras):
    c = 2*s-1
    M = 2*c
    p = [z.Int(f"p{i}") for i in range(M+1)]
    rev = [p[-1]-p[M-i] for i in range(M+1)]
    sol = z.SolverFor("QF_LIA")
    sol.set(timeout=seconds*1000,threads=1)
    sol.add(p[0]==0,p[c+1]-p[c-1]==2,p[-1]>=2*s-7,p[-1]<=2*s+5)
    sol.add(*[p[i+1]>=p[i] for i in range(M)],*[p[i+1]<=p[i]+1 for i in range(M)])
    # The crossing run is oriented so it continues weakly farther to the left.
    for d in range(1,c):
        run_end = z.And(p[c+d]-p[c]==d,p[c+d+1]==p[c+d])
        sol.add(z.Implies(run_end,p[c]-p[c-d]==d))
        for turn in (0,1):
            sol.add(z.Implies(run_end,donor_risk(s,p,turn,d)))
    sol.add(p[-1]-p[c]<c)
    for q in (p,rev):
        comp = [i-t for i,t in enumerate(q)]
        for turn in (0,1):
            sol.add(z.Or(*[bang(s,lambda t:q[t],lambda t:q[t+1]-q[t],turn,i)
                           for i in range(2,2*s-2) if i!=s]),o_risk(s,comp,turn))
            if extras:
                sol.add(z.If(q[c+2]>q[c+1],neighbor(s,q,turn),neighbor(s,comp,turn)))
                sol.add(z.If(q[c+2]>q[c+1],neighbor_low(s,q,turn),neighbor_low(s,comp,turn)))
            if extras>=2 and not turn:
                for k in (0,1):
                    sol.add(z.If(q[c+2]>q[c+1],switched_neighbor(s,q,turn,k),switched_neighbor(s,comp,turn,k)))
    start = perf_counter()
    result = sol.check()
    if result != z.unsat:
        raise ValueError("finite equal proof did not close",s,str(result),sol.reason_unknown())
    return {"s":s,"result":str(result),"extras":extras,"seconds":round(perf_counter()-start,3)}


def extreme_query(errors,extra,seconds):
    s=z.Int('s'); c=2*s-1; N=2*c
    a=c-errors; b=errors+extra;total=a+b
    sol=z.SolverFor('QF_LIA');sol.set(threads=1,timeout=seconds*1000);sol.add(s>=12)
    table={};installed=set()
    def P(i):
        i=z.simplify(z.IntVal(i) if isinstance(i,int) else i)
        key=i.sexpr()
        if key not in table:
            n=len(table);v=z.Int(f'Q{n}');table[key]=(n,i,v)
            sol.add(v>=0,v<=i,v<=total,total-v<=N-i,
                    z.If(i<=c,z.And(i-v<=errors,v<=a),z.And(v>=a,v-a<=i-c,v-a<=b)))
        return table[key][2]
    sol.add(P(0)==0,P(N)==total,P(c)==a,P(c-1)==a,P(c+1)==a+1)
    def literal():
        while True:
            st=sol.check()
            if st!=z.sat:return str(st),None
            model=sol.model();val=lambda v:model.eval(v,model_completion=True).as_long()
            entries=sorted((val(i),val(v),j,i,v) for j,i,v in table.values())
            bad=0
            for (ix,x,j,I,V),(iy,y,k,J,W) in zip(entries,entries[1:]):
                if 0<=y-x<=iy-ix:continue
                pair=tuple(sorted((j,k)))
                if pair in installed:raise ValueError('constraint violated in solver model')
                installed.add(pair);bad+=1
                sol.add(z.If(I<=J,z.And(W>=V,W-V<=J-I),z.And(V>=W,V-W<=I-J)))
            if not bad:
                m=val(s);word=None
                if m<1000:
                    word=''.join('L'*(y-x)+'R'*(iy-ix-y+x) for (ix,x,*_),(iy,y,*__) in zip(entries,entries[1:]))
                return 'sat',(m,word)
    for name in ('O','Bang','direct'):
        for rev in range(2):
            def read(i):return i-total+P(N-i) if rev else P(i)
            def pre(i):
                if name=='O':return i-read(i)
                return read(i)
            def bit(i):return pre(i+1)-pre(i)
            specs=(product((0,),range(2),range(2)) if name=='direct' else product(range(2),(0,),(0,)))
            for turn,x,y in specs:
                tag=f'{name}{rev}{turn}{x}{y}';i,j,k=[z.Int(tag+h) for h in 'ijk']
                if name=='direct':
                    sol.add(i>=1,i<=2*s-2,j>=1,j<=2*s-3,k>=1,k<=2*s-3,direct_o(s,pre,bit,bool(x),bool(y),i,j,k))
                else:
                    sol.add(i>=2,i<=2*s-(3 if name=='Bang' else 2),i!=s)
                    rule=bang if name=='Bang' else shifted_o
                    sol.add(rule(s,pre,bit,turn,i))
        st,word=literal()
        if st=="unsat":
            return {"errors":errors,"extra":extra,"result":st,"last frame":name,
                    "checkpoints":len(table),"refinements":len(installed)}
    raise ValueError("extreme opposite proof did not close",errors,extra,st,name,word)



def main():
    import json
    cli=ArgumentParser()
    cli.add_argument("mode",choices=("equal","extreme"))
    cli.add_argument("--seconds",type=int,default=45)
    args=cli.parse_args()
    if args.mode=="equal":
        for s in range(10,17):
            print(json.dumps(equal_query(s,args.seconds,2 if s in (12,15) else 0)),flush=True)
    else:
        for errors,extra in product(range(1,5),range(3)):
            start=perf_counter()
            row=extreme_query(errors,extra,args.seconds)
            row["seconds"]=round(perf_counter()-start,3)
            print(json.dumps(row),flush=True)


if __name__=="__main__":
    main()
