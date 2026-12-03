import itertools, math, json
from collections import defaultdict,Counter

def rem(a,b):
    while a and a.bit_length()>=b.bit_length():
        a^=b<<(a.bit_length()-b.bit_length())
    return a

def div(a,b):
    out=0
    while a and a.bit_length()>=b.bit_length():
        h=a.bit_length()-b.bit_length()
        out^=1<<h;a^=b<<h
    assert not a
    return out

def gcd(a,b):
    while b:a,b=b,rem(a,b)
    return a

def signature(a,b,c,d,q):
    mod=1|(1<<q)
    g=math.gcd(a,b,c,d)
    if not g:return(1,mod,mod)
    delta=(1<<(a+d))^(1<<(b+c))^(1<<a)^(1<<b)^(1<<c)^(1<<d)
    p=(1<<g)|1
    return (1,gcd(p,mod),gcd(div(delta,p),mod))

def duplicate(a,b,c,d):
    return ((a,b)==(0,0) or (c,d)==(0,0) or (a,b)==(c,d)
            or (a,c)==(0,0) or (b,d)==(0,0) or (a,c)==(b,d))

def det_is_zero_mod(a,b,c,d,q):
    det=0
    for x in (a+d,b+c,a,b,c,d):
        det^=1<<(x%q)
    return not det

def pair_k(x,y):
    return 2*sum(gcd(a,b).bit_length()-1 for a in x for b in y)

def census(q):
    groups=defaultdict(list); low=dup=0
    for t in itertools.product(range(q),repeat=4):
        du=duplicate(*t)
        assert not du or det_is_zero_mod(*t,q)
        if du:
            dup+=1;continue
        s=signature(*t,q)
        a=sum(i.bit_length()-1 for i in s)
        if 20*6*a<3*18*q:
            low+=1;continue
        groups[s].append(t)
    buckets=[]
    hist=Counter()
    for A,B in itertools.product(groups,repeat=2):
        k=pair_k(A,B)
        if 20*k>=3*18*q:
            count=len(groups[A])*len(groups[B])
            hist[k]+=count
            buckets.append((A,B,k,count))
    return dict(q=q,normalized_factors=q**4,duplicate_factors=dup,low_nullity_filtered=low,
                remaining_factor_signatures=len(groups),pairs_by_k=dict(sorted(hist.items()))),groups,buckets

def shifts(t):
    a,b,c,d=t
    return ((0,0,0),(0,a,b),(0,c,d))

def rows_cols(A,B,q):
    X=[0]*(9*q);Z=[0]*(9*q)
    n=18*q
    U=[[0]*n for _ in range(2)]
    def add(j,xi,zi):
        for r in xi:X[r]|=1<<j;U[0][j]|=1<<r
        for r in zi:Z[r]|=1<<j;U[1][j]|=1<<r
    A,B=shifts(A),shifts(B)
    for i,j,g in itertools.product(range(3),range(3),range(q)):
        add((3*i+j)*q+g,
            [((3*u+j)*q)+(g+A[u][i])%q for u in range(3)],
            [((3*i+v)*q)+(g-B[v][j])%q for v in range(3)])
    for u,v,g in itertools.product(range(3),range(3),range(q)):
        add((9+3*u+v)*q+g,
            [((3*u+j)*q)+(g+B[v][j])%q for j in range(3)],
            [((3*i+v)*q)+(g-A[u][i])%q for i in range(3)])
    assert set(map(int.bit_count,X+Z))=={6}
    assert set(map(int.bit_count,U[0]+U[1]))=={3}
    assert all(not ((x&z).bit_count()%2) for x in X for z in Z)
    return X,Z,*U

def echelon(seq):
    p={}
    for x in seq:
        v=reduce(x,p)
        if v:p[v.bit_length()-1]=v
    return p

def reduce(x,p):
    while x:
        i=x.bit_length()-1
        if i not in p:break
        x^=p[i]
    return x

def light(cols,opp,c=3):
    tab={}
    for j,w in enumerate(cols):
        if w in tab:
            x=(1<<j)^tab[w]
            if reduce(x,opp):
                return x
        else:tab[w]=1<<j
    # Keep one syndrome representative per stabilizer coset. It suffices
    # to compare to the first, since pair differences with equal syndromes
    # are stabilizers or are themselves logicals.
    for k in range(2,c+1):
        tab={}
        for ix in itertools.combinations(range(len(cols)),k):
            s=m=0
            for i in ix:s^=cols[i];m^=1<<i
            if s in tab:
                x=m^tab[s]
                if reduce(x,opp):
                    return x
            else:tab[s]=m
    return 0

def replay_small(q):
    r,G,pairs=census(q)
    hist=Counter()
    ex={}
    for a,b,k,count in pairs:
        for A,B in itertools.product(G[a],G[b]):
            X,Z,U,V=rows_cols(A,B,q)
            x,z=echelon(X),echelon(Z)
            assert 18*q-len(x)-len(z)==k
            wz=light(U,z,2)
            wx=light(V,x,2)
            if wz:
                assert all(not ((h&wz).bit_count()%2) for h in X)
            if wx:
                assert all(not ((h&wx).bit_count()%2) for h in Z)
            d=min([w.bit_count() for w in (wz,wx) if w],default=0)
            hist[d]+=1
            if d not in ex:
                ex[d]=(A,B,k,[i for i in range(18*q) if wz>>i&1],[i for i in range(18*q) if wx>>i&1])
    return dict(q=q,d_upper_histogram=dict(sorted(hist.items())),examples=ex)

def verify_matchings():
    E=((1,0,0,1),(0,1,1,0),(1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1))
    def diff(x,y):return tuple(a-b for a,b in zip(x,y))
    def pairs(x):
        if not x:
            yield []
        else:
            for i in range(1,len(x)):
                for m in pairs(x[1:i]+x[i+1:]):
                    yield [(x[0],x[i])]+m
    dup=[(E[2],E[3]),(E[4],E[5]),(diff(E[2],E[4]),diff(E[3],E[5])),
         (E[2],E[4]),(E[3],E[5]),(diff(E[2],E[3]),diff(E[4],E[5]))]
    receipt=[]
    for m in pairs(list(range(6))):
        rows=[diff(E[i],E[j]) for i,j in m]
        span={tuple(sum(c[j]*rows[j][k] for j in range(3)) for k in range(4)):c
              for c in itertools.product(range(-2,3),repeat=3)}
        opts=[(d,i,tuple(span[tuple(d*x for x in v)] for v in ds))
              for d in (1,2) for i,ds in enumerate(dup)
              if all(tuple(d*x for x in v) in span for v in ds)]
        assert opts
        d,i,coeff=opts[0]
        receipt.append(dict(matching=m,multiplier=d,duplicate_pattern=i,coefficients=coeff))
    assert len(receipt)==15
    return receipt

def main():
    verified=[replay_small(q) for q in (2,4)]
    assert all(set(r["d_upper_histogram"])=={4} for r in verified)
    assert [sum(r["d_upper_histogram"].values()) for r in verified]==[36,1440]
    data=[]
    checks=0
    for q in range(2,33):
        record,G,buckets=census(q)
        counts=Counter()
        for A,B,k,_ in buckets:
            for a,b in itertools.product(G[A],G[B]):
                s=math.gcd(q,*a,*b)
                counts[q//s]+=1
                assert q//s in (2,4)
                aa,bb=tuple(x//s for x in a),tuple(x//s for x in b)
                assert pair_k(signature(*aa,q//s),signature(*bb,q//s))*s==k
        record["component_sheets_histogram"]=dict(sorted(counts.items()))
        rng=itertools.product(range(q),repeat=4)
        # Exact binary ranks on representative excluded cases, many using
        # repeated roots and some using negative opposite orientations.
        for idx,a in enumerate(rng):
            if idx>7:break
            b=(idx%q,(idx+1)%q,(idx+3)%q,(idx*2)%q)
            X,Z,_,_=rows_cols(a,b,q)
            assert 18*q-len(echelon(X))-len(echelon(Z))==pair_k(signature(*a,q),signature(*b,q))
            checks+=1
        data.append(record)
    cases=[]
    for q in (3,7,11):
        A=(0,0,1,2);B=(1,2,0,1)
        X,Z,U,V=rows_cols(A,B,q)
        x,z=echelon(X),echelon(Z)
        w=light(V,x,1)
        assert w.bit_count()==2 and all(not ((h&w).bit_count()%2) for h in Z)
        cases.append(dict(q=q,k=18*q-len(x)-len(z),logical=[i for i in range(18*q) if w>>i&1]))
    print(json.dumps(dict(matchings=verify_matchings(),census=data,finite_distance_replays=verified,
                          duplicate_row_controls=cases,additional_binary_rank_checks=checks),indent=2))
if __name__=='__main__':main()
