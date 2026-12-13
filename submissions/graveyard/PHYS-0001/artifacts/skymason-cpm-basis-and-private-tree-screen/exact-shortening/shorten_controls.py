#!/usr/bin/env python3
import json,hashlib
from pathlib import Path
from itertools import combinations
from reproduce import SHA,ids,mask,red,add
HERE=Path(__file__).resolve().parent
def basis(R):
 p={}
 for r in R:add(p,r)
 return p
def cols(R,n):
 C=[0]*n
 for i,x in enumerate(R):
  for q in ids(x):C[q]|=1<<i
 return C
def find_short(H,G,n,upto):
    C=cols(H,n)
    P=basis(G)
    def subset(m):
        for js in combinations(range(n),m):
            z=p=0
            for j in js:z^=C[j];p^=1<<j
            yield z,p
    # Add all half-size representatives in nondecreasing weight.
    for l in range(1,upto+1):
        a=l//2;b=l-a;table={}
        for k in range(a+1):
            for z,p in subset(k):
                if z in table and red(p^table[z],P):
                    return p^table[z]
                table.setdefault(z,p)
        for k in range(a+1,b+1):
            for z,p in subset(k):
                if z in table and red(p^table[z],P):
                    return p^table[z]
    return 0
def shorten(d,sector,U):
    remain=[j for j in range(d["n"]) if j not in U];index={q:i for i,q in enumerate(remain)}
    H,G=[list(map(mask,d["checks"][s])) for s in (sector,"Z" if sector=="X" else "X")]
    T=mask(U)
    touched=sum(bool(h&T) for h in H)
    assert touched==len(basis(h&T for h in H))
    H=[mask(index[j] for j in ids(r)) for r in H if not r&T]
    G=[mask(index[j] for j in ids(r) if j in index) for r in G]
    assert max(map(int.bit_count,H+G))<=6
    assert all(not ((h&g).bit_count()%2) for h in H for g in G)
    n=len(remain);ranks=(len(basis(H)),len(basis(G)))
    ws=[]
    for P,Q in ((H,G),(G,H)):
        u=find_short(P,Q,n,6);ws.append([remain[j] for j in ids(u)])
    return dict(shortened_sector=sector,removed=U,n=n,k=n-sum(ranks),ranks=ranks,
                max_check=max(map(int.bit_count,H+G)),logical_supports_detected_by_shortened_then_punctured=ws)

def main():
    raw=(HERE/"196-28-10.json").read_bytes()
    assert hashlib.sha256(raw).hexdigest()==SHA
    D=json.loads(raw);runs=json.loads((HERE/"receipt-11-all.json").read_text())
    print(json.dumps([shorten(D,s,v['success_support']) for s,v in runs['sectors'].items()],indent=2))
if __name__=='__main__':main()
