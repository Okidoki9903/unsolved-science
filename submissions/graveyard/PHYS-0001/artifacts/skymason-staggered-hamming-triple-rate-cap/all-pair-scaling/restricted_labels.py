import sys,json,random
from collections import Counter
from itertools import product
from paired_corner import groups,check,EXCEPTION,partition,rank
from pathlib import Path
_here=Path(__file__).resolve().parent
for _support in (_here.parent/'phys_singleton_closure',_here.parent/'singleton-scaling'):
    if (_support/'replay.py').is_file():
        sys.path.insert(0,str(_support))
from replay import setup,wt_small

def classify(T,h):
    inv=lambda x:T[x].index(0)
    if h.count(0)>=2:return 'two_identities'
    if 0 in h:return 'one_identity'
    if any(u in (v,inv(v)) for i,u in enumerate(h) for v in h[:i]):return 'repeated_nonidentity'
    return 'distinct_nonidentity'

def main():
    rng=random.Random(4040800); counts=Counter(); qualifiers=Counter(); witness=0
    for name,T in groups():
        N=len(T)
        classes={}
        for h in product(range(N),repeat=3):
            c=classify(T,h)
            if c!='distinct_nonidentity':classes.setdefault(c,[]).append(h)
        for c,hs in classes.items():
            for trial in range(24):
                h=rng.choice(hs); A=[rng.randrange(N) for _ in range(6)]
                for (i,j),u in zip(EXCEPTION,h): A[j]=T[A[i]][u]
                e,t,u=((6,0,0),(6,0,2),(12,2,4),(24,0,4),(24,6,8),(36,8,10))[trial%6]
                a=list(range(e));b=a[:];rng.shuffle(a);rng.shuffle(b)
                Q,R=partition(a,t),partition(b,u)
                B=[rng.randrange(N) for _ in range(e)]
                if trial%6==0:Q=R;B=[0]*e
                k,hh,n,dx,dz=check(T,A,B,EXCEPTION,Q,R,None)
                counts[c]+=1
                if 20*k>=3*n:qualifiers[c]+=1
                if c=='two_identities' and k:
                    d,X,Z,RX,RZ,IB,M,MT=setup(T,A,B,EXCEPTION,[],[],Q,R)
                    assert d['k']==k and wt_small(T,A,B,EXCEPTION,[],[],X,Z,RX,RZ,IB,4)
                    witness+=1
                if c!='two_identities':
                    assert dx<=len(R)*N and dz<=len(Q)*N
                    if 20*k>=3*n:assert 10*hh<=n
    print(json.dumps(dict(controls=counts,target_rate=qualifiers,exact_witnesses=witness),sort_keys=True,indent=2))

if __name__=='__main__':main()
