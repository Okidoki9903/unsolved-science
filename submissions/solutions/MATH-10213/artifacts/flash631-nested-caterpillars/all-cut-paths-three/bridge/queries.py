from pathlib import Path
from runpy import run_path
from functools import lru_cache
from itertools import product

HERE=Path(__file__).resolve().parent
from time import monotonic
import z3 as z
SRC=run_path(str(HERE.parent.parent/"two-end"/"arbitrary_three_symbolic.py"))
P=run_path(str(HERE/"prefixes.py"))
UP=10;K=2;OVER=UP+K+2

def restrict(sol,s,prefix,l,r,low,top):
    c=2*s-1;N=2*c;T=c+l[2]-l[0]-l[1]-(r[2]-r[0]-r[1])
    for rev,(L,R) in enumerate(((l,r),(r,l))):
        j,x,y,f=L;h,X,Y,F=R;p=s-j;k=y-j-x;a=s+k
        if Y>4:continue
        local=P['outcomes'](L,R,low,UP,K,low==top)
        if not local:sol.add(False);continue
        def raw(i):return i-T+prefix(N-i) if rev else prefix(i)
        anchors=[z.Int(f'b{rev}_{side}') for side in (0,1)]
        for side,var in enumerate(anchors):
            def front(i):return raw(p)-raw(p-i) if side else raw(i)
            seen=z.BoolVal(False)
            for d in range(2*x+1):
                double=front(d+2)-front(d)==2;before=d-front(d)
                sol.add(z.Implies(z.And(z.Not(seen),double),var==(x-before if side else before)))
                seen=z.Or(seen,double)
            sol.add(seen)
        ranks=[]
        for e in range(Y):
            pos=z.Int(f'exception{rev}_{e}');sol.add(pos>=c+1,pos<c+s+h-1,
                     raw(pos)==a+pos-c-e,raw(pos+1)==raw(pos))
            rank=pos-c-e;ranks.append(z.If(rank>=OVER,OVER,rank))
        def trie(options,i):
            if i==len(ranks):return z.BoolVal(True)
            grouped={}
            for seq in options:grouped.setdefault(seq[i],[]).append(seq)
            return z.Or(*(z.And(ranks[i]==val,trie(opts,i+1)) for val,opts in grouped.items()))
        sol.add(z.Or(*(z.And(anchors[0]==b,anchors[1]==B,trie(v,0)) for (b,B),v in local.items())))

def solve(l,r,low,top,seconds,families,limit,pivot_cut=None):
    start=monotonic();j,x,y,f=l;h,X,Y,F=r
    s=z.Int('s');c=2*s-1;N=2*c; a=s-j-x+y;T=c+(y-j-x)-(Y-h-X)
    sol=z.SolverFor('QF_LIA');sol.set(threads=1,timeout=seconds*1000);sol.add(s>=low,s<=top)
    nodes={};known=set()
    def tie(i,v,I,V):return z.If(i<=I,z.And(v<=V,V-v<=I-i),z.And(v>=V,v-V<=i-I))
    bases=[(0,0),(1,f),(s-j,s-j-x),(c-1,a),(c,a),(c+1,a+1),(N-s+h,T-X),(N-1,T-(1-F)),(N,T)]
    def P(t):
        t=z.simplify(z.IntVal(t) if isinstance(t,int) else t);key=t.sexpr()
        if key not in nodes:
            idx=len(nodes);v=z.Int('q'+str(idx));nodes[key]=idx,t,v
            sol.add(*[z.simplify(tie(t,v,i,val)) for i,val in bases])
        return nodes[key][2]
    def test():
        while monotonic()-start<limit:
            res=sol.check()
            if res!=z.sat:return str(res),None
            mod=sol.model();ev=lambda x:int(x) if isinstance(x,int) else mod.eval(x,model_completion=True).as_long()
            points=sorted((ev(i),ev(v),n,i,v) for n,i,v in nodes.values());bad=0
            for (ia,va,i,at,val),(ib,vb,k,bt,V) in zip(points,points[1:]):
                if 0<=vb-va<=ib-ia:continue
                p=tuple(sorted((i,k)))
                if p in known:raise ValueError('invalid model')
                known.add(p);sol.add(tie(at,val,bt,V));bad+=1
            if not bad:
                allvals=sorted(set([(ev(i),ev(v)) for i,v in bases]+[(a,b) for a,b,*_ in points]))
                word=''.join('L'*(v-q)+'R'*(i-j-v+q) for (j,q),(i,v) in zip(allvals,allvals[1:]))
                if len(word)!=4*ev(s)-2:raise ValueError('interpolation')
                return 'sat',word
        return 'budget',None
    for rev,lft in enumerate((l,r)):
        def raw(i):return i-T+P(N-i) if rev else P(i)
        d,xx,yy,ff=lft; delta=(y-j-x)-(Y-h-X);dt=-delta if rev else delta
        g=raw(s+1)-raw(s); e=1-raw(c+2)+raw(c+1);last=F if rev==0 else f
        sol.add(yy<=2*d+1-g,xx<=3-g+e+2*last-dt-2*d,dt<=ff+1-g)
        # The preceding reduction may select the genuinely blocked high in the
        # unturned Bang frame. A terminal right jump skips two rail values.
        surplus=3-g+e+2*last-dt-2*d-xx
        sol.add(z.Or(last==0,surplus==0,surplus>=3))
    if pivot_cut is not None:
        pivot_cut(sol,s,P,l,r,low,top)
    result,word=test()
    if result=='unsat' or not families:return result,'counts',None
    for name in families:
        for rev in (0,1):
            def raw(i):return i-T+P(N-i) if rev else P(i)
            def pre(i):
                if name=='O':return i-raw(i)
                if name=='neighbor':return z.If(raw(2*s+1)-raw(2*s)==1,raw(i),i-raw(i))
                return raw(i)
            def bit(i):return pre(i+1)-pre(i)
            for turn,b,k in (product(range(2),range(2),range(2)) if name=='neighbor' else
                             product((0,),range(2),range(2)) if name=='direct' else product(range(2),(0,),(0,))):
                tag=f'{name}{rev}{turn}{b}{k}';i,v,w=[z.Int(tag+ch) for ch in 'ijk']
                if name=='direct':
                    sol.add(i>=1,i<=2*s-2,v>=1,v<=2*s-3,w>=1,w<=2*s-3,SRC['direct_o'](s,pre,bit,bool(b),bool(k),i,v,w))
                else:
                    sol.add(i>=2,i<=2*s-(3 if name=='Bang' else 2),i!=s)
                    if name=='neighbor':
                        sol.add(v>=1,v<=2*s-3,w>=1,w<=2*s-3,SRC['neighbor'](s,pre,bit,turn,i,v,w,bool(b),bool(k)))
                    else:sol.add(SRC['shifted_o' if name=='O' else 'bang'](s,pre,bit,turn,i))
        result,word=test()
        if result in ('unsat','budget'):break
    return result,name,word
