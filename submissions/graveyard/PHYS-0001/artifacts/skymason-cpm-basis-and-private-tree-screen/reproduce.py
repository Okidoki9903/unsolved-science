#!/usr/bin/env python3
from collections import Counter
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
from explore import vec,ids,echelon,enumerate_small
from cut_screen import bound
root=Path(__file__).resolve().parent
hashes={
 "176-48-10.json":"43e0a74840b2b79693db69f7281b8b5d26e8e208f5c82e90e066cf49ab03032c",
 "184-50-10.json":"52c9afca0c1642e1703cb25141d38d8c4cd633ee71486604b9350805b7f1671e",
 "196-28-10.json":"9b291d184389ee466889e92418bf86ea6d821694794c9757a98dbb568fd0bfca"}
inputs=[]
for f,h in hashes.items():
 payload=(root/f).read_bytes()
 assert sha256(payload).hexdigest()==h
 inputs.append(json.loads(payload))

def low_kernel(G,n):
 col=[0]*n
 for i,g in enumerate(G):
  for j in ids(g):col[j]|=1<<i
 p={};dup={};found=set()
 for w in range(4):
  for J in combinations(range(n),w):
   jmask=vec(J);s=0
   for j in J:s^=col[j]
   if s not in p:p[s]=jmask
   else:
    for m in [p[s],*dup.get(s,[])]:found.add(m^jmask)
    dup.setdefault(s,[]).append(jmask)
 return found

def shortened(parent,opp,U):
    mask=vec(U);W=parent.copy();r=0
    for j in U:
        i=next((i for i in range(r,len(W)) if (W[i]>>j)&1),None)
        if i is None:continue
        W[r],W[i]=W[i],W[r]
        for i in range(r+1,len(W)):
            if (W[i]>>j)&1:W[i]^=W[r]
        r+=1
    A=W[r:];B=[w&~mask for w in opp]
    ax,az=len(echelon(A)),len(echelon(B))
    assert all(not(x&mask) for x in A+B)
    assert all(not((x&z).bit_count()%2) for x in A for z in B)
    low_untouched=[w for w in parent if not (w&mask)]
    assert len(echelon(low_untouched))<ax
    return dict(measured_sites=U,touched=len(parent)-len(low_untouched),
                projected_rank=r,shortened_ranks=(ax,az),remaining_k=196-len(U)-ax-az,
                untouched_weight6_rank=len(echelon(low_untouched)),
                one_binary_basis_weight_histogram=dict(sorted(Counter(x.bit_count() for x in A).items())))
def main():
    summaries=[];bnds=[];sc=[]
    for d in inputs:
        n,k=d['n'],d['k']
        X,Z=[list(map(vec,d['checks'][s])) for s in ('X','Z')]
        rx,rz=len(echelon(X)),len(echelon(Z))
        assert rx+rz==n-k and all(not ((x&z).bit_count()%2) for x in X for z in Z)
        spectra={}
        for name,H,G in (('X',X,Z),('Z',Z,X)):
            lk=low_kernel(G,n)
            if n!=196:assert not lk
            else:assert lk==set(H)
            s=dict(low_kernel_histogram=dict(sorted(Counter(x.bit_count() for x in lk).items())))
            if n!=196:
                small=enumerate_small(H,n,10)
                s.update(stabilizer_histogram_through_10=dict(sorted(Counter(x.bit_count() for x in small).items())),
                         only_listed_rows_through_10=small==set(H))
            spectra[name]=s
        summaries.append(dict(n=n,k=k,ranks=(rx,rz),spectra=spectra))
        if n!=196:
            b=bound(d)
            assert b['cross_forced']>b['cross_capacity']
            bnds.append(b)
        else:
            for P,Q,U,tag in [(X,Z,[5,15,25,38,54,55,71,89,118,150],'X'),(Z,X,[1,34,114,128,129,146,156,160,170,184],'Z')]:
                b=shortened(P,Q,U)
                assert b['remaining_k']==28 and b['projected_rank']==9
                b['shortened_sector']=tag
                sc.append(b)
    print(json.dumps(dict(inputs_sha256=hashes,comparison=summaries,canonical_private_tree=bnds,
                          ten_site_same_axis_controls=sc),indent=2))
if __name__=='__main__': main()
