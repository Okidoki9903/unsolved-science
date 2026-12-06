"""
# Fixed-generator check-weight obstruction for shallow Cornucopia conjugations

**Scope.** This is a finite exclusion for the two published Cornucopia instances with q=7 (252 data qubits, 130 logical qubits) and q=16 (576 data qubits, 292 logical qubits). We transform their listed X and Z generators by at most two layers of disjoint two-qubit CNOTs without ancillas. We allow arbitrary pairs within each layer. We do not replace generator rows with linear combinations. No claim about unrestricted conjugation, code distance, a scaling family, or circuit noise is made.

Reconstruction from [the primary paper](https://arxiv.org/html/2608.02773v2) gives 126 and 288 check rows, respectively, with weight 12 in every row and degree 3 in every column in each sector. Direct GF(2) rank and orthogonality reproduce the encoding dimensions.

## One layer

For an elementary coordinate map on a control i and target j, XOR X column i into X column j, and XOR Z column j into Z column i. This conjugation preserves both ranks and orthogonality. If the input syndrome overlaps are p_X and p_Z, the total incidence saving is 2(p_X+p_Z)-6. For disjoint endpoints, sums of savings are additive even when the same row meets multiple gates. At q=7 only 21 pairs can give positive savings, each +2. Total weight is therefore at least 1470 over 126 checks and some row still has weight at least 12. At q=16 every gate adds incidence, so some row again has weight at least 12.

## Two layers: general reduction

An identical pair and direction appearing in both layers cancels in place, since no other operation touches its two endpoints. If the direction is reversed on the same first-layer pair, the second gate has zero savings: in each sector the overlap is 3-p with source weight 6-2p.

For endpoints in distinct first-layer components, label each by the number of original columns in its new X and Z syndrome, respectively. The types are untouched (1,1), control (1,2), and target (2,1). At a new gate i to j the savings come from twice the overlap minus the X source column weight and twice the overlap minus the Z source column weight, respectively. Source column weights in the two sectors come from opposite endpoints.

## Two layers: q=16

Distinct original columns intersect in at most one syndrome bit in either sector. Two-column sums have weight at least 4, and a pair of sums with different original coordinates has intersection at most the product of the two input term counts. These give upper bounds by ordered endpoint type:
`[[-2,-1,0],[0,3,2],[-1,0,3]]`.
Every second-layer gate saves at most 3 after cancellation, so combined weight is at least 3456-3*288=2592, and some row has weight at least 9.

## Two layers: q=7

Original overlaps are at most 2. Two-column sums have even weight at most 6. With same-role endpoints in separate first-layer components, the saving is an even double/double contribution at most 6 plus an odd single/single contribution at most 1. A saving of 7 thus requires identical weight-six syndrome sums of distinct first-layer pairs in one sector and single/single overlap 2 in the other. The replay finds none. Any type involving an untouched endpoint saves at most 5, by bounding a single/single contribution by 1 or bounding the single/sum directed contributions by 3 and 2 respectively. The target-to-control cross-role orientation has two sum-source versus single-target contributions bounded by 2 each (an even saving at most 3). The control-to-target orientation can save 6 only if each source single syndrome is contained in the other endpoint's transformed sum in the relevant sector.

There are 637 unordered endpoint pairs with a disjoint two-gate witness for the control-to-target case. None has a witness where both of the incident first-layer gates have nonnegative savings. Therefore every actual second-layer gate saving 6 uses at least one endpoint whose first-layer gate loses at least 2. Give each endpoint half of its first-layer gate's savings. Since the second-layer gates are disjoint, distinct saving-6 gates consume distinct negative endpoint charges. The +1 over the baseline of 5 is canceled by a distinct charge at most -1. Positive first-layer savings total at most 42. Thus total savings across both layers are at most 42+5*126=672. The total check weight is at least 1512-672=840, so some row has weight at least 7.

The independent set-based audit starts with the 133 nonnegative first-layer pairs, tests all pairs of disjoint first-layer supports for neutral high-savings gates, and separately starts from opposite-syndrome pairs for the saving-7 test. The direct replay rechecks all 637 individual positive witnesses against explicit matrix updates. Deterministic full matrix controls check commutation and rank under sampled layers. None is being claimed as an exhaustive distance calculation.

## Coordination

The published Cornucopia paper supplies the seed, not this fixed-check bound. The project's Cornucopia private-tree splitting entry ([#4308](https://github.com/Okidoki9903/unsolved-science/pull/4308)) changes qubit count. The BB72 conjugation bound ([#4559](https://github.com/Okidoki9903/unsolved-science/pull/4559)) asks whether few gates can raise distance on a different code. Neither scope is identical to preserving this seed's dimension while lowering all listed check weights. Generic CNOT search is not new; see [Perlin et al.](https://arxiv.org/abs/2607.19574). See the two linked pull requests for their exact scope.

Replay: python3 replay.py. Output is four JSON values in order:
one layer, q=16 two layers, q=7 two layers, q=7 independent audit.
"""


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



def run_coordinate_layer():
    import json, sys, pathlib, random
    from collections import Counter
    from itertools import combinations
    def summary(q,A,B,k,d):
     X,Z=matrices(q,A,B)
     n=36*q
     C,D=incidence(X,n),incidence(Z,n)
     assert all(w.bit_count()==12 for w in X+Z)
     assert all(w.bit_count()==3 for w in C+D)
     assert all((x&z).bit_count()%2==0 for x in X for z in Z)
     assert n-rank(X)-rank(Z)==k
     touches=Counter(((C[i]&C[j]).bit_count(),(D[i]&D[j]).bit_count()) for i,j in combinations(range(n),2))
     max_save=max(2*(a+b)-6 for a,b in touches)
     # Each unordered pair can appear at most once in a disjoint layer.
     max_total_save=min(n//2*max(0,max_save),sum(c*max(0,2*(a+b)-6) for (a,b),c in touches.items()))
     min_total=12*(len(X)+len(Z))-max_total_save
     per_row_min=(min_total+len(X)+len(Z)-1)//(len(X)+len(Z))
     assert per_row_min>6
     rng=random.Random(1800+q)
     for _ in range(20):
      order=list(range(n));rng.shuffle(order)
      xx=X[:];zz=Z[:]; savings=0
      for i,j in zip(order[::2],order[1::2]):
       a,b=1<<i,1<<j
       savings+=2*((C[i]&C[j]).bit_count()+(D[i]&D[j]).bit_count())-6
       xx=[r^b if r&a else r for r in xx]
       zz=[r^a if r&b else r for r in zz]
      assert sum(w.bit_count() for w in xx+zz)==12*(len(X)+len(Z))-savings
      assert max(w.bit_count() for w in xx+zz)>=per_row_min
      assert n-rank(xx)-rank(zz)==k
      assert all((x&z).bit_count()%2==0 for x in xx for z in zz)
     return dict(q=q,n=n,k=k,check_count=len(X)+len(Z),overlap_hist=[[i,j,n] for (i,j),n in sorted(touches.items())],max_gate_savings=max_save,max_total_savings=max_total_save,max_row_lower_bound=per_row_min,total_weight_lower_bound=min_total,controls=20)
    print(json.dumps([summary(*p) for p in PARAMS[:2]],indent=2))


def run_second_layer_q16():
    """Analytic upper bound per disjoint second-layer CNOT for q=16."""
    import json, random, pathlib, sys
    from itertools import combinations, product
    q,A,B,k,_=PARAMS[1];n=36*q
    X,Z=matrices(q,A,B)
    C,D=(incidence(rows,n) for rows in (X,Z))
    for K in C,D:
     assert {v.bit_count() for v in K}=={3}
     assert max((a&b).bit_count() for a,b in combinations(K,2))==1
    # An untouched endpoint has syndrome size profile (1,1) measured
    # in original columns. The original control has (1,2) and target (2,1).
    classes=[(1,1),(1,2),(2,1)]
    weak=lambda m:3 if m==1 else 4
    def saving(m,l):
     return 2*min(m*l,3 if m==1 or l==1 else 6)-weak(m)
    caps=[[saving(x_i,x_j)+saving(z_j,z_i) for x_j,z_j in classes] for x_i,z_i in classes]
    assert caps==[[-2,-1,0],[0,3,2],[-1,0,3]]
    def apply(U,V,layer):
     for i,j in layer:
      a=1<<i;b=1<<j
      U=[r^b if r&a else r for r in U]
      V=[r^a if r&b else r for r in V]
     return U,V
    # Between layers cancel identical gates appearing in both: no other gate
    # touches their endpoints in either layer. For opposite directions on
    # the same first-layer edge, the second-layer saving is exactly zero:
    # overlap = 3-p, source weight = 6-2p in each sector.
    W0=sum(x.bit_count() for x in X+Z)
    bound=W0-n//2*3
    assert (W0,bound,(bound+len(X+Z)-1)//len(X+Z))==(3456,2592,9)
    rng=random.Random(1602)
    observed=[]
    for t in range(20):
     layers=[]
     for layer in range(2):
      order=list(range(n));rng.shuffle(order)
      layers.append(list(zip(order[::2],order[1::2])))
     if t==0:layers[1][:2]=[layers[0][0],layers[0][1][::-1]];layers[1]=layers[1][:2] # include coinciding directions
     xx,zz=apply(*apply(X,Z,layers[0]),layers[1])
     assert all((x&z).bit_count()%2==0 for x in xx for z in zz)
     assert n-rank(xx)-rank(zz)==k
     v=sum(w.bit_count() for w in xx+zz);assert v>=bound
     observed.append(v)
    print(json.dumps(dict(q=q,n=n,k=k,classes=classes,caps=caps,total_weight_lower_bound=bound,max_row_lower_bound=9,controls=len(observed),lowest_control=min(observed)),indent=2))


def run_second_layer_q7():
    """Exact high-savings compatibility relaxation for a second disjoint CNOT layer."""
    import json, pathlib, sys, random
    from collections import defaultdict
    from itertools import combinations
    q,A,B,k,_=PARAMS[0];n=36*q
    X,Z=matrices(q,A,B)
    C,D=(incidence(rows,n) for rows in (X,Z))
    N=range(n)
    assert all(v.bit_count()==3 for v in C+D)
    assert all(max((F[i]&F[j]).bit_count() for i,j in combinations(N,2))==2 for F in (C,D))
    f=dict()
    def record(i,j,save,first,tag):
      key=tuple(sorted((i,j)))
      f.setdefault(tag,{})
      f[tag].setdefault(key,(i,j,first,save))
    for tag,M,O in [('X',C,D),('Z',D,C)]:
     vector_pairs=defaultdict(list)
     for i,j in combinations(N,2):
      y=M[i]^M[j]
      if y.bit_count()==6: vector_pairs[y].append((i,j))
     for claims in vector_pairs.values():
      for (a,b),(c,d) in combinations(claims,2):
       assert len({a,b,c,d})==4 # distinct original columns within each sector
       for i,k0 in [(a,b),(b,a)]:
        for j,l0 in [(c,d),(d,c)]:
         if (O[i]&O[j]).bit_count()==2:
          first=[(k0,i),(l0,j)] if tag=='X' else [(i,k0),(j,l0)]
          record(i,j,7,first,tag)
    qx=[[i^j for j in C] for i in C]
    qz=[[i^j for j in D] for i in D]
    s0=lambda i,j:2*((C[i]&C[j]).bit_count()+(D[i]&D[j]).bit_count())-6
    for i in N:
     for j in N:
      if i==j:continue
      partners_i=[h for h in N if h!=i and h!=j and qz[i][h]&D[j]==D[j]]
      if not partners_i:continue
      for l in N:
       if l==i or l==j or qx[j][l]&C[i]!=C[i]:continue
       k0=next((h for h in partners_i if h!=l),None)
       if k0 is None:continue
       record(i,j,6,[(i,k0),(l,j)],'mixed')
       k1=next((h for h in partners_i if h!=l and s0(i,h)>=0),None)
       if k1 is not None and s0(l,j)>=0:
        record(i,j,6,[(i,k1),(l,j)],'neutral')
        break
    def apply(U,V,layer):
     for i,j in layer:
      a=1<<i;b=1<<j
      U=[r^b if r&a else r for r in U]
      V=[r^a if r&b else r for r in V]
     return U,V
    def weight(V):return sum(r.bit_count() for r in V)
    for witnesses in f.values():
     for i,j,first,s in witnesses.values():
      U,V=apply(X,Z,first)
      a,b=apply(U,V,[(i,j)])
      assert weight(U+V)-weight(a+b)==s
    g={}
    for t,w in f.items():
     for i,j in w:g[i,j]=max(1 if t in ("mixed","neutral") else 2,g.get((i,j),0))
    active=set(v for e in g for v in e)
    heavy=set(v for e,w in g.items() if w==2 for v in e)
    M=[]
    bonus=min(len(active)//2,len(g))+min(len(heavy)//2,sum(w==2 for w in g.values()))
    assert not heavy
    neutral=f.get('neutral',{})
    neutral_vertices={v for e in neutral for v in e}
    joint_bonus_upper=min(bonus,len(neutral),len(neutral_vertices)//2)
    bound=12*len(X+Z)-(42+5*(n//2)+joint_bonus_upper)
    r=random.Random(1815)
    obs=[]
    for _ in range(30):
     layers=[]
     for t in range(2):
      order=list(N);r.shuffle(order)
      layers.append(list(zip(order[::2],order[1::2])))
     U,V=apply(*apply(X,Z,layers[0]),layers[1])
     assert n-rank(U)-rank(V)==k
     assert all((x&z).bit_count()%2==0 for x in U for z in V)
     assert weight(U+V)>=bound
     obs.append(weight(U+V))
    print(json.dumps(dict(tags={tag:len(w) for tag,w in f.items()},edges=len(g),
      bonus_upper=bonus,heavy_vertices=len(heavy),neutral_vertices=len(neutral_vertices),joint_bonus_upper=joint_bonus_upper,active_vertices=len(active),
      total_lower=bound,check_count=len(X+Z),max_row_lower=(bound+len(X+Z)-1)//len(X+Z),
      matching=sorted(sorted(e) for e in M),tested_positive_witnesses=sum(map(len,f.values())),controls=len(obs)),indent=2))


def run_second_layer_q7_control():
    """Independent set-based cross-check of the two decisive q=7 exclusions."""
    from itertools import combinations,product
    import json,pathlib,sys
    q,A,B,k,_=PARAMS[0]; n=36*q;N=range(n)
    X,Z=matrices(q,A,B)
    C,D=[[frozenset(t for t,row in enumerate(rows) if (row>>i)&1) for i in N] for rows in (X,Z)]
    W={tuple(sorted((i,j))):len(C[i]&C[j])+len(D[i]&D[j]) for i,j in combinations(N,2)}
    P=[e for e,s in W.items() if s>=3]
    neutral=set()
    # Enumerate pairs of eligible FIRST-layer gates, not prospective second edges.
    for a,b in combinations(P,2):
     if len(set(a+b))!=4: continue
     for (i,h),(l,j) in product((a,a[::-1]),(b,b[::-1])):
      if C[i] <= C[l]^C[j] and D[j] <= D[i]^D[h]:neutral.add(tuple(sorted((i,j))))
      if C[l] <= C[i]^C[h] and D[h] <= D[l]^D[j]:neutral.add(tuple(sorted((h,l))))
    heavy=[]
    for M,O in (C,D),(D,C):
     # This time choose SECOND-layer endpoints, then intersect potential sums.
     can=[{M[i]^M[h] for h in N if not (M[i]&M[h])} for i in N]
     W7=[(i,j) for i,j in combinations(N,2) if len(O[i]&O[j])==2 and bool(can[i]&can[j])]
     # With unique original columns, common sums with different endpoints and
     # shared partner can only be the same pair, which is impossible when
     # that pair's opposite overlap is 2 and it's disallowed as a distinct first component.
     # Remove the pair {i,j} itself; the next check explicitly uses disjoint endpoints.
     kept=0
     for i,j in W7:
      left={M[i]^M[h]: h for h in N if h!=j and not (M[i]&M[h])}
      right={M[j]^M[l]: l for l in N if l!=i and not (M[j]&M[l])}
      if any(left[s]!=right[s] for s in left.keys() & right.keys()):kept+=1
     heavy.append(kept)
    assert not neutral and heavy==[0,0]
    print(json.dumps(dict(nonnegative_first_edges=len(P),positive_first_edges=sum(v>3 for v in W.values()),neutral_second_high_edges=len(neutral),same_role_saving_7_edges=heavy),indent=2))


if __name__ == "__main__":
    run_coordinate_layer()
    run_second_layer_q16()
    run_second_layer_q7()
    run_second_layer_q7_control()
