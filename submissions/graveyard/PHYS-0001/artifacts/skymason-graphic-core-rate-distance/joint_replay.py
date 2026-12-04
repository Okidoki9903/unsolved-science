#!/usr/bin/env python3
"""Check joint residual CSS ranks, and extract exact graph logical witnesses."""
import argparse
from collections import Counter,deque
import hashlib,json,random
from pathlib import Path

def bits(v):
    while v:
        t=v&-v;yield t.bit_length()-1;v^=t

def mask(js):
    w=0
    for j in js:w^=1<<j
    return w

def red(w,p):
    while w and w.bit_length()-1 in p:w^=p[w.bit_length()-1]
    return w

def basis(rows):
    p={}
    for w in rows:
        v=red(w,p)
        if v:p[v.bit_length()-1]=v
    return p

def shortens(rows, complement):
    """Row-reduce only on the complement, carrying the full physical rows."""
    p={};local=[]
    for v in rows:
        while v&complement:
            j=(v&complement).bit_length()-1
            if j not in p:p[j]=v;break
            v^=p[j]
        else:
            if v:local.append(v)
    return basis(local)

def graph_logical(A,O,n,S):
    keep=mask(S);full=(1<<n)-1;outside=full^keep
    short=shortens(O,outside)
    q=len(S)-len(basis(r&keep for r in A))-len(short)
    assert len(short)==len(basis(O))-len(basis(r&outside for r in O))
    J=sorted(set(S)-set(short))
    jmask=mask(J)
    assert q==len(J)-len(basis(r&jmask for r in A))
    col={i:[] for i in J}
    for e,row in enumerate(A):
        for i in bits(row&jmask):col[i].append(e)
    assert max(map(len,col.values()),default=0)<=2
    sink=len(A); adj=[[] for _ in range(len(A)+1)];edges={}
    for i,xy in col.items():
        if not xy:edges[i]=(sink,sink)
        else:edges[i]=(xy[0],xy[-1] if len(xy)==2 else sink)
        a,b=edges[i];adj[a].append((b,i));adj[b].append((a,i))
    best=None
    for i,(s,t) in edges.items():
        if best is not None and len(best)==1:break
        dist={s:0};prev={};todo=deque([s])
        while todo and t not in dist:
            a=todo.popleft()
            if best is not None and dist[a]+2>=len(best):continue
            for b,j in adj[a]:
                if j==i or b in dist:continue
                dist[b]=dist[a]+1;prev[b]=(a,j);todo.append(b)
        if t in dist:
            cur=[i]
            while t!=s:t,j=prev[t];cur.append(j)
            if best is None or len(cur)<len(best):best=cur
    if best is not None:
        w=mask(best)
        assert not any((r&w).bit_count()%2 for r in A)
        assert red(w,basis(O))
    assert bool(best)==bool(q)
    return dict(support=len(S),restricted_check_rank=len(S)-q-len(short),
                shortened_stabilizer_rank=len(short),residual_dimension=q,
                witness=sorted(best) if best is not None else None)

def audit(A,Z,n,choice=0):
    assert all((a&z).bit_count()%2==0 for a in A for z in Z)
    def degrees(H):
        d=[0]*n
        for r in H:
            for j in bits(r):d[j]+=1
        return d
    dx,dz=degrees(A),degrees(Z); k=n-len(basis(A))-len(basis(Z))
    B=[j for j in range(n) if min(dx[j],dz[j])>=3];bs=set(B)
    L=[j for j in range(n) if j not in bs and dx[j]<=2 and (choice==0 or dz[j]>2 or (choice==2 and j%2==0))]
    ls=set(L);T=[j for j in range(n) if j not in bs and j not in ls]
    bx,bz=graph_logical(A,Z,n,L),graph_logical(Z,A,n,T)
    inc1=len(basis(r&mask(L+B) for r in A))-bx['restricted_check_rank']
    inc2=len(basis(r&mask(T+B) for r in Z))-bz['restricted_check_rank']
    assert inc1>=0 and inc2>=0 and bx['residual_dimension']+bz['residual_dimension']==k-len(B)+inc1+inc2
    return dict(n=n,k=k,degree_pairs={f'{a},{b}':v for (a,b),v in sorted(Counter(zip(dx,dz)).items())},
                high_high=len(B),delta_x=inc1,delta_z=inc2,L=bx,T=bz)

def mixed_audit():
    R=random.Random(89712); tallies=Counter()
    def blocks(e,t):
        perm=list(range(e));R.shuffle(perm);sizes=[3]*t+[2]*((e-3*t)//2)
        out=[];i=0
        for k in sizes:out.append(perm[i:i+k]);i+=k
        assert i==e
        return out
    U=[(0,1,2),(0,3,4),(1,3,5)]  # degree two on 0,1,3
    W=[(0,2,4),(1,2,5),(3,4,5)]  # dual; degree two on 2,4,5
    assert all(not (len(set(x)&set(y))%2) for x in U for y in W)
    def ev(P):return [(t[0],j) for t in P for j in t[1:]]
    rcp=[]
    for e in range(4,15):
      ts=[t for t in range(e//3+1) if (e-3*t)%2==0]
      for t0 in ts:
       for t1 in ts:
        for N in (3,5):
         P=list(range(6));R.shuffle(P);PQ=[P[i:i+2] for i in range(0,6,2)]
         P0,P1=blocks(e,t0),blocks(e,t1)
         A=[R.randrange(N) for _ in range(6)]; B=[R.randrange(N) for _ in range(e)]
         def tensor(left,right,chart):
             return [mask((chart(g,i,j)%N*6+i)*e+j for i in p for j in q)
                     for g in range(N) for p in left for q in right]
         X=tensor(U,ev(P0),lambda g,i,j:g)+tensor(PQ,P1,lambda g,i,j:g-A[i]-B[j])
         Z=tensor(PQ,P0,lambda g,i,j:g-A[i])+tensor(W,ev(P1),lambda g,i,j:g-B[j])
         out=audit(X,Z,6*e*N)
         assert out['high_high']==3*(t0+t1)*N
         tallies['controls']+=1
         if out['k']*20>=3*out['n']:tallies['rate_qualified']+=1
         if out['high_high']<out['k']:tallies['obstructed_short_sector']+=1
         if not t0 and not t1:tallies['pure_pairs']+=1
         rcp.append([e,t0,t1,N,out['k'],out['high_high'],out['delta_x'],out['delta_z'],
                     out['L']['residual_dimension'],out['T']['residual_dimension']])
    return dict(counts=dict(tallies),columns=['B_width','Q0_triples','Q1_triples','sheets','k',
                'both_high','delta_x','delta_z','r_x','r_z'],digest=hashlib.sha256(json.dumps(rcp).encode()).hexdigest())

def main():
    a=argparse.ArgumentParser(description=__doc__);a.add_argument('codes',type=Path);op=a.parse_args()
    controls=[]
    names={'348-58-11':'380626be2703570aee0924ffec580efa5eb68e0e1a8aab75448165d0a36c9409',
           '372-62-11':'f841dc2d5110a0174420766d929b9eaa5c4984d2175160e05a9be23837ae7458'}
    for name,sha in names.items():
        p=op.codes/f'{name}.json';raw=p.read_bytes();assert hashlib.sha256(raw).hexdigest()==sha
        d=json.loads(raw);a,z=[[mask(row) for row in d['checks'][t]] for t in 'XZ']
        result=audit(a,z,d['n']);assert result['k']==d['k'] and result['high_high']==0
        assert min(len(result[k]['witness']) for k in 'LT')==12
        controls.append(dict(code=name,**result))
    rnd=random.Random(72311)
    stats=Counter()
    for _ in range(1000):
        n=rnd.randint(3,10)
        a=[rnd.randrange(1,1<<n) for _ in range(rnd.randrange(n+1))]
        oz=[v for v in range(1,1<<n) if all((w&v).bit_count()%2==0 for w in a)]
        z=[rnd.choice(oz) for _ in range(rnd.randrange(n+1))] if oz else []
        for choice in range(3):
            x=audit(a,z,n,choice)
            stats['partitions']+=1;stats['with_high_high']+=bool(x['high_high'])
            stats['positive_rank_correction']+=bool(x['delta_x'] or x['delta_z'])
            stats['cycle_witnesses']+=sum(bool(x[t]['witness']) for t in 'LT')
    print(json.dumps(dict(controls=controls,synthetic=dict(stats),mixed_controls=mixed_audit()),indent=2))

if __name__=='__main__':main()
