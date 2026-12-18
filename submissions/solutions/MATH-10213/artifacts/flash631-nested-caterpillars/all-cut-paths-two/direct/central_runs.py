"""Simultaneous K choices with exact late prefix interpolation for a selected donor set."""
from itertools import combinations
from z3 import And, Or, Not, Int, SolverFor

def joint(m,a,d,reverse=False):
    term=min(d,max(0,a-2));need=d-term
    if need<0:raise ValueError(a,d)
    end=2*m-term
    domain=range(m+3,end)
    if len(domain)<need:return 'short'
    P=[Int('P'+str(i)) for i in range(2*m+1)]
    Q=[Int('Q'+str(i)) for i in range(2*m-d+1)]
    A=P[-1]; T=A+d+Q[-1];bonus=1-P[m-1]+P[m-2]
    s=SolverFor('QF_LIA');s.set(timeout=20000,threads=1)
    s.add(P[0]==0,Q[0]==0,T<=2*m)
    for arr in (P,Q):
        for x,y in zip(arr,arr[1:]):s.add(x<=y,y<=x+1)
    s.add(P[-1]-P[2*m-a]==a,P[2*m-a-1]==P[2*m-a])
    # Use the original, unturned O unit position.
    for oj in (m,):
        ob=1-P[oj+1]+P[oj]
        s.add(Or(*(And(T-P[i]<=i+ob,2*i+A-P[i]<=2*m+ob-1) for i in range(1,m))))
    if reverse:
        rev=lambda i:Q[-1]-Q[2*m-d-i]
        rb=1-rev(m+1)+rev(m)
        ra=T-A-1
        s.add(Or(*(And(T-rev(i)<=i+rb,2*i+ra-rev(i)<=2*m+rb-1) for i in range(1,m))))
    early=[i for i in range(1,2*m-1) if i!=m-2]
    dr={i:2*m-A-i+P[i]+int(i<=m-2)*bonus for i in early}
    sel={i:4*m-1-2*i-dr[i]>=2*m-2 for i in early}
    khit=Or(*(And(sel[i],dr[i]==i+5-int(i>m-2)) for i in early))
    def edge(z,t):
        out=[]
        for ep in (0,1):
            i,rem=divmod(2*z-t-4+ep,3)
            if not rem and i in dr and ep==int(i>m-2):out.append(dr[i]==2*z-2*i-3)
        return Or(*out)
    edges={(z,t):edge(z,t) for z in domain for t in domain}
    initial={};badK={}; upperlate={};triggerlate={}
    for z in domain:
        indiv=[];indK=[]
        for i in early:
            e=int(i>m-2)
            if 3*i+z<=2*m+1:indiv.append(And(sel[i],dr[i]==i+z+1-e))
            if z>8*m//5 and i<=z-2:
                indiv.append(And(dr[i]==2*z-2*i-3,4*m-2-T+P[i]-2*i+term+(1-e)*bonus+e<=0))
            if 3*i+8-e==2*z:indK.append(dr[i]==i+5-e)
        initial[z]=Or(*indiv);badK[z]=Or(*indK)
        for q in range(1,m+1):
            upperlate[z,q]=(3*q==2*m-3+z)
            hits=[]
            for e in (0,1):
                i,rem=divmod(2*m-7+2*z-3*q+e,3)
                if not rem and i in dr and e==int(i>m-2):hits.append(dr[i]==2*z-2*i-3)
            triggerlate[z,q]=Or(*hits)
    earlylate={q:Or(*(And(sel[i],3*q==2*m-4-i+int(i>m-2)+dr[i]) for i in early))
               for q in range(1,m+1)}
    terminal=tuple(range(end,2*m))
    for batch in combinations(domain,need):
        common=Or(*(initial[z] for z in batch),*(edges[z,t] for z in batch for t in batch))
        high_fault=Or(khit,*(badK[z] for z in batch))
        faults=[]
        for q in range(1,m+1):
            j=2*m-q
            if j in batch or j in terminal:continue
            before=[z for z in batch if z<j]
            right=Q[j+1-len(before)]
            for h,z in enumerate(before):right=right+Q[z-h+1]-Q[z-h]
            target=Or(earlylate[q],*(upperlate[z,q] for z in batch),*(triggerlate[z,q] for z in batch))
            faults.append(And(q==right,target))
        s.add(Or(common,And(high_fault,Or(*faults))))
    return str(s.check())


def high_side(m,a,d,s,tag,A,T,both):
    ss=min(d,max(0,a-2));r=d-ss
    U=min(8*m//5,2*m-ss-1)
    zs=range(m+3,2*m-ss if both else U+1)
    ordinary_size=U-m-2
    if not r:return "scalar"
    F=max(0,min((m-2)//3,(m-a-3)//2))
    if ordinary_size-F-2>=2*r-1:return "scalar"
    b=Int(tag+"b")
    P={i:Int(tag+'P'+str(i)) for i in range(2*m+1)}
    s.add(P[0]==0,P[2*m]==A,A+d<=2*m,0<=b,b<=1,P[m-1]-P[m-2]==1-b)
    for i in range(2*m):s.add(P[i]<=P[i+1],P[i+1]<=P[i]+1)
    s.add(P[2*m]-P[2*m-a]==a,P[2*m-a-1]==P[2*m-a])
    s.add(Or(*(And(T-P[p]<=p+1,2*p+A-P[p]<=2*m) for p in range(1,m))))
    def drop(i):return 2*m-A-i+P[i]+int(i<=m-2)*b
    def chosen(i):return 4*m-1-2*i-drop(i)>=2*m-2
    early=[i for i in range(1,2*m-1) if i!=m-2]
    collision=Or(*(And(chosen(i),drop(i)==i+5-int(i>m-2)) for i in early))
    if not both:s.add(Not(collision))
    dead={}
    def edge(z,t):
        events=[]
        for ep in (0,1):
            i,rem=divmod(2*z-t-4+ep,3)
            if not rem and i in early and ep==int(i>m-2):events.append(drop(i)==2*z-2*i-3)
        return Or(*events)
    for z in zs:
        events=[edge(z,z)]
        for i in early:
            ep=int(i>m-2)
            if z>U and i<=z-2:
                events.append(And(drop(i)==2*z-2*i-3,
                              4*m-2-T+P[i]-2*i+ss+(1-ep)*b+ep<=0))
            if (3*i+8-ep)==2*z:events.append(drop(i)==i+5-ep)
            if 3*i+z<=2*m+1:
                events.append(And(chosen(i),drop(i)==i+z+1-ep))
        dead[z]=Or(*events)
    for batch in combinations(zs,r):
        s.add(Or(collision,*[dead[z] for z in batch],*[edge(z,t) for z in batch for t in batch if z!=t]))
    return "done"

def verify_high(m,a,d,both):
    s=SolverFor('QF_LIA');s.set(threads=1,timeout=15000)
    A,B,T=Int("A"),Int("B"),Int("T")
    if both:
        s.add(T==A+B+1,T<=2*m)
        high_side(m,a,d,s,"x",A,T,True)
        high_side(m,a,d,s,"y",B,T,True)
    else:high_side(m,a,d,s,"x",A,A+d,False)
    return str(s.check())

def verify():
    counts=[]
    for m in range(13,30):
        count=0
        for a in range(1,m):
            for d in range(1,min(a+1,m-a)+1):
                count+=1
                nterm=min(d,max(0,a-2))
                r=d-nterm
                if m<=20:
                    res=joint(m,a,d,reverse=(m,a,d) in ((14,1,1),(14,2,1)))
                    if res!='unsat':raise ValueError('joint K choices',m,a,d,res)
                    continue
                if not r:continue
                if 2*m-2*((2*m-4)//3)-5<=11:raise ValueError('K directions',m)
                zmax=min(8*m//5,2*m-nterm-1)
                fixed=max(0,min((m-2)//3,(m-a-3)//2))
                if zmax-m-2-fixed-2<2*r-1:
                    res=verify_high(m,a,d,(m,a,d) in ((21,2,3),(23,2,3)))
                    if res!='unsat':raise ValueError('high donor count',m,a,d,res)
                if r==3:continue
                fixed=min(fixed,max(0,(2*m-4)//3-m//2))
                cost=min(r+1,sum(10*m+2-3*q<=8*m+4+zmax for q in range(13-nterm)))
                if 2*m<=37 or 10*m-34<=max(7*m+2,6*m+5+m//2) or zmax-m-2-fixed-1-cost<2*r-1:
                    raise ValueError('low donor count',m,a,d)
        counts.append(count)
        print(f"m={m}: {count} non-isolated run sizes verified",flush=True)
    if sum(counts[:8])!=614:raise ValueError('lower run-size domain')
if __name__=='__main__':verify()
