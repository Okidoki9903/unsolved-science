"""Five fixed-order checks using the original and shortened count words."""
from pathlib import Path
from runpy import run_path
from z3 import And, If, Implies, Int, IntVal, Not, Or, SolverFor, simplify, substitute, unsat

previous=run_path(str(Path(__file__).with_name('isolated.py')))
projection=previous['projection']
old_front=previous['old_front']
check_branch=previous['check_branch']

def localize(m):
    c=2*m;N=4*m+1
    P=[Int('L_'+str(i)) for i in range(N+1)]
    s=SolverFor('QF_LIA');s.set(threads=1,timeout=8000)
    s.add(P[0]==0,*[And(a<=b,b<=a+1) for a,b in zip(P,P[1:])])
    # Physical L counts are old R counts; the prescribed old center is LRL.
    s.add(P[c]==P[c-1],P[c+1]==P[c]+1,P[c+2]==P[c+1])
    T=P[-1];miss=[]
    for rev in (False,True):
        def pref(i):return P[-1]-P[N-i] if rev else P[i]
        def opp(i):return P[i] if rev else P[-1]-P[N-i]
        C=pref(c)
        delta=Int('delta'+str(rev))
        late=Or(*(And(2*r+opp(c)-opp(r)==c-1,delta==2*m-2-3*r) for r in range(m)))
        for r in range(m):s.add(Implies(2*r+opp(c)-opp(r)==c-1,delta==2*m-2-3*r))
        for unit in (m-2,m-3):
            b=pref(unit+1)-pref(unit)
            def select(i):return 2*i+C-pref(i)+(1-int(i>m-2))*b<=2*m+1
            def high(i):
                e=int(i>m-2)
                return i+pref(i)-C-(1-e)*b+5-e
            rail=Or(*(And(select(i),T-pref(i)+(1-int(i>m-2))*b+int(i>m-2)<=i+3)
                        for i in range(1,m+1) if i!=m-2))
            kh=Or(*(And(3*i<=2*m-4,i+pref(i)==C+b-5) for i in range(1,m-2)))
            kl=And(late,Or(*(And(select(i),high(i)==delta) for i in range(1,2*m-1) if i!=m-2)))
            s.add(Or(rail,And(kh,kl)))
            k=(2*m-1)//3
            live_r=Or(*(And(2*j+opp(c)-opp(j)==c-1,delta==2*m-2-3*j) for j in range(k-6,k+1)))
            local_kl=And(live_r,Or(*(And(select(j),high(j)==delta) for j in range(k-6,k+3) if j>=1 and j!=m-2)))
            local_k=Or(*(i+pref(i)==C+b-5 for i in range(k-5,k+1) if 3*i<=2*m-4))
            miss.append(Not(And(local_k,local_kl)))
        for unit in (m-1,m):
            b=pref(unit+1)-pref(unit)
            ordinary=Or(*(And(N-T-i+pref(i)<=i+b,i+pref(i)<=C+b-1) for i in range(1,m)))
            e=Or(*(And(2*i+C-pref(i)+b==2*m,3*i<=2*m-1) for i in range(1,m)))
            s.add(Or(ordinary,e))
            k=(2*m-1)//3
            local_e=Or(*(2*i+C-pref(i)+b==2*m for i in range(k-5,k+1) if 3*i<=2*m-1))
            miss.append(Not(local_e))
    s.add(Or(*miss))
    res=s.check()
    if res!=unsat:raise ValueError('missing original crossing',m,res)

def central(M):
    c=2*M;N=4*M+1;k=(2*M-1)//3
    m,C,ad,V=projection('O',1,False,True,finite_bridge=True)
    constraints=[*C,Int('old_left')==0,V['u']==V['H']+1,Int('head_delta')==3-M%3,Int('tail_delta')==3-M%3,*old_front(M,'O',1,False,V),Not(ad)]
    sub=[(m,IntVal(M)),(V['k'],IntVal(k)),(V['p'],IntVal(c-2))]
    # Both unit placements give a free E high. Try the units in sequence on the same old word.
    F=[Int('oldR_'+str(i)) for i in range(N+1)]
    s=SolverFor('QF_LIA');s.set(timeout=15000,threads=1)
    s.add(F[0]==0,*(And(a<=b,b<=a+1) for a,b in zip(F,F[1:])))
    for i,letter in enumerate((0,0,1,0,0),start=c-2):s.add(F[i+1]-F[i]==letter)
    for i in list(range(k-7,k+6))+list(range(M-5,M+2)):
        if M==22 and not k-2<=i<=M:continue
        s.add(F[i+2]-F[i]<=1,F[N-i]-F[N-i-2]<=1)
    for tt in (0,1):
        ss=sub+[(V['turn'],IntVal(tt))]
        data=[simplify(substitute(x,*ss)) for x in constraints]
        # Rebuild the physical prefixes from the *same* original R counts: deleted letter was old L.
        for i,x in V['prefixes']:
            if not isinstance(i,int):i=simplify(substitute(i,*ss)).as_long()
            data.append(x==F[i+int(i>c-2)])
        replacements=[(x,Int(str(x)+'_'+str(tt))) for _,x in V['prefixes']]
        s.add(*(substitute(x,*replacements) for x in data))
    outcome=s.check()
    if outcome!=unsat:raise ValueError('uncovered central graft',M,outcome)


def main():
    localize(18)
    print('m=18 paired original rail and crossing tests verified',flush=True)
    for m in (18,21,24,25,28):
        k=(2*m-1)//3
        if m%3==0:
            for orientation in (0,1):
                result=check_branch(m,'O',1,True,pmin=k-2,old_left=orientation)
                print(m,'O-right',orientation,result,flush=True)
        else:
            print(m,'H-left',check_branch(m,'H',1,False,pmin=k),flush=True)
            print(m,'O-left',check_branch(m,'O',1,False,pmin=m-2,pmax=m),flush=True)
            print(m,'O-right',check_branch(m,'O',1,True),flush=True)
            central(m)
            print(m,'paired central units verified',flush=True)

if __name__=='__main__':main()
