# Judge independent check of branch1 (Z13 x 5). No code shared with branch.
import sys, itertools, random, re
from multiprocessing import Pool
P,B,N=13,5,65
def shift(q,t): return (q//P)*P+(q%P+t)%P
SUP=[]
for w in (1,2,3):
    for c in itertools.combinations(range(N),w): SUP.append(c)
def mask(c):
    m=0
    for j in c: m|=1<<j
    return m
SM=[mask(c) for c in SUP]
BM=[((1<<P)-1)<<(P*j) for j in range(B)]
def beven(v): return all(bin(v&b).count('1')%2==0 for b in BM)
def rank_add(piv,v):
    while v:
        b=v.bit_length()-1
        p=piv.get(b)
        if p is None: piv[b]=v; return True
        v^=p
    return False
def lowkernel(checks, cap=None):
    """all block-even vectors of weight<=6 orthogonal to every check (ints); returns F2 rank of span, count"""
    cols=[0]*N
    for i,c in enumerate(checks):
        for j in range(N):
            if c>>j&1: cols[j]|=1<<i
    tab={}
    for c,m in zip(SUP,SM):
        s=0
        for j in c: s^=cols[j]
        tab.setdefault(s,[]).append(m)
    piv={}; cnt=0; vecs=[]
    for s,L in tab.items():
        if s==0:
            for a in L:
                if beven(a):
                    cnt+=1; rank_add(piv,a); vecs.append(a)
        for a,b in itertools.combinations(L,2):
            v=a^b
            if beven(v):
                cnt+=1; vecs.append(v)
                rank_add(piv,v)
                if cap and len(piv)>=cap: return len(piv),cnt,vecs
    return len(piv),cnt,vecs
def orbit(word):
    return [mask([shift(q,t) for q in word]) for t in range(P)]
def test(word):
    r,cnt,vecs=lowkernel(orbit(word),cap=48)
    assert r%12==0,(word,r)
    out=[tuple(word),r//12]
    if r==36:
        # forced W = span(vecs) (shift-invariant set). X side: block-even low words orthogonal to W
        piv={}
        for v in vecs: rank_add(piv,v)
        r2,c2,_=lowkernel(list(piv.values()))
        assert r2%12==0
        out.append(r2//12)
    return out
if __name__=='__main__':
    mode=sys.argv[1]
    if mode=='viable':
        ws=[eval(re.search(r'\[.*?\]',l).group(0)) for l in open('b1/dim1.out') if l.startswith('DIM1VIABLE')]
    else:
        random.seed(int(sys.argv[2])); ws=[]
        for _ in range(int(sys.argv[3])):
            w=random.choice([2,3,4,4,5,5,6,6,6,6,6,6,6,6])
            ws.append(sorted(random.sample(range(N),w)))
    with Pool(5) as p: res=p.map(test,ws,chunksize=4)
    from collections import Counter
    print(mode,len(res),'rank hist',Counter(r[1] for r in res),'X-side hist (rank3 ones)',Counter(r[2] for r in res if len(r)>2))
    for r in res:
        if r[1]<4 and mode!='viable': print(r)
