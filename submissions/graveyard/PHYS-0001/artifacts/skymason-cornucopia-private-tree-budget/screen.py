"""Cornucopia matrix reconstruction and simultaneous private-tree cut profiles."""
from collections import Counter
from itertools import product
from functools import cache
import json

PARAMS=[
 (7,[2,1,1,1,4,5],[5,3,0,5,2,3],130,6),
 (16,[1,5,10,12,12,8],[6,12,10,11,6,3],292,8),
 (25,[23,7,7,12,19,6],[9,7,11,17,10,7],454,10),
 (29,[2,22,20,22,18,6],[27,11,12,18,21,26],526,12),
 (49,[44,5,33,25,22,7],[42,38,32,46,45,29],886,14),
 (64,[19,54,25,4,7,51],[20,21,48,14,56,55],1156,16),
 (79,[6,49,55,18,40,7],[24,41,78,53,68,21],1426,18),
]
def bits(v):
 while v:
    p=v&-v;yield p.bit_length()-1;v^=p

def rank(rows):
 p={}
 for v in rows:
    while v:
       k=v.bit_length()-1
       if k not in p:p[k]=v;break
       v^=p[k]
 return len(p)

def shift(q,i,op,s,x,y,inverse=False):
  refl=(op==0 and i==1) or (op==1 and i==3)
  trans=(op==0 and i==0) or (op==1 and i==2)
  if refl:x=(2*x+2)%3
  if trans:x=(x+(-1 if inverse else 1))%3
  return x,(y+(-s if inverse else s))%q

def matrices(q,A,B):
    X=[];Z=[]
    P=3*q
    for c,x,y in product(range(3),range(3),range(q)):
        a=b=0
        for side,op0 in enumerate((A,B)):
            op1=(B,A)[side]
            for j in range(6):
                i=(j-c)%6
                r,s=shift(q,i,side,op0[i],x,y)
                a|=1<<((6*side+j)*P+q*r+s)
                i=(c-j)%6
                r,s=shift(q,i,1-side,op1[i],x,y,True)
                b|=1<<((6*side+j)*P+q*r+s)
        X.append(a);Z.append(b)
    return X,Z

def incidence(rows,n):
    out=[0]*n
    for i,w in enumerate(rows):
        for j in bits(w):out[j]|=1<<i
    return out

@cache
def profile(pattern):
    m=[99]*13; m[0]=0;m[12]=0
    v=0;before=0;size=0
    for i in range(1,(1<<12)-1):
        g=i^(i>>1)
        c=(g^before).bit_length()-1
        before=g
        v^=pattern[c]
        size+=1 if g>>c&1 else -1
        m[size]=min(m[size],v.bit_count())
    # Gray enumeration omits final nonempty mask 1000...0; include it.
    m[1]=min(m[1],pattern[-1].bit_count())
    assert m==m[::-1]
    # Cross-check each distinct local pattern by independent subset recurrence.
    check=[99]*13;synd=[0]*(1<<12)
    for v in range(1,(1<<12)-1):
        l=v&-v
        synd[v]=synd[v^l]^pattern[l.bit_length()-1]
        k=v.bit_count()
        check[k]=min(check[k],synd[v].bit_count())
    assert check[1:12]==m[1:12]
    return tuple(m[1:7])

def patterns(rows,opposite,n):
    cols=incidence(opposite,n)
    assert {p.bit_count() for p in cols}=={3}
    prof=Counter();overlap=Counter();rows_detail=[]
    for v in rows:
        pts=list(bits(v));assert len(pts)==12
        # Local opposite syndrome labels are canonical by first occurrence.
        ids={};loc=[]
        for j in pts:
            w=0
            for t in bits(cols[j]):
                if t not in ids:ids[t]=len(ids)
                w|=1<<ids[t]
            loc.append(w)
        hist=Counter(t for w in loc for t in bits(w))
        assert all(t%2==0 for t in hist.values())
        overlap.update(hist.values())
        p=profile(tuple(loc));prof[p]+=1
        real=Counter(t for j in pts for t in bits(cols[j]))
        rows_detail.append((p,real))
    return prof,overlap,rows_detail

def omission_bounds(left,right):
    strong=(3,4,5,4,5,4); weak=(3,4,5,4,3,2)
    assert all(p in (strong,weak) for p,_ in left+right)
    maxima=[]
    for side,opposite in ((left,right),(right,left)):
        charge2=[0]*len(opposite)
        for p,links in side:
            # Twice each path loss sum: when a cut minimum is >=3,
            # t omitted rows cost no more than t*max(0,1-(minimum-3)/2)
            # after charging the cut's positive surplus. A weak balanced
            # edge has deficit one accounted for separately.
            alpha2=[max(0,2-max(0,m-3)) for m in p]
            path2=2*sum(alpha2[:5])+alpha2[5]
            assert (p,path2) in [(strong,9),(weak,14)]
            for j,w in links.items():
                # Removing a 2s-site row loses parity along at most s
                # edge-disjoint paths; split the even terminal set by paths.
                charge2[j]+=(w//2)*path2+(4 if p==strong else 0)
        maxima.append(sorted(charge2,reverse=True)[:2])
    bound2=sum(map(sum,maxima))
    return bound2,maxima

if __name__=='__main__':
    output=[]
    for q,A,B,k,d in PARAMS:
        n=36*q
        x,z=matrices(q,A,B)
        rk=(rank(x),rank(z))
        assert rk==(9*q-2,)*2 and n-sum(rk)==k
        p0,h0,left=patterns(x,z,n);p1,h1,right=patterns(z,x,n)
        assert h0==h1
        r=sum(rk);budget=20*k//3-n
        rec={}
        if q>=16:
            loss2,maxima=omission_bounds(left,right)
            weak_total=sum(1 for p,_ in left+right if p==(3,4,5,4,3,2))
            adjusted=(2*(8*r-3*weak_total)-loss2+1)//2
            rec=dict(normal_tree_minimum_added=adjusted,
                     normal_tree_excluded=(adjusted>budget),
                     omitted_loss_times_two=loss2,largest_two_loss_times_two=maxima,
                     weak_canonical_row_count=weak_total)
        output.append(dict(n=n,k=k,reported_distance=d,ranks=rk,
                x_profiles=sorted(p0.items()),z_profiles=sorted(p1.items()),overlaps=h0,
                added_budget=budget,**rec))
    print(json.dumps(output,sort_keys=True,separators=(',',':')))
