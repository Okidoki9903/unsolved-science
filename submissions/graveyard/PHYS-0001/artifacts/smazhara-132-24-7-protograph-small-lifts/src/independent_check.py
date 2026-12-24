# Independent exact CSS checker (written separately from the search code and from verify.py). Rows as python ints.
import json,sys,itertools
def load(p):
    d=json.load(open(p)); 
    f=lambda M:[sum(b<<i for i,b in enumerate(r)) for r in M]
    return d,f(d["H_X"]),f(d["H_Z"]),len(d["H_X"][0])
def rref(rows):
    piv={}  # pivot bit -> row
    for r in rows:
        for b,v in piv.items():
            if r>>b&1: r^=v
        if r:
            b=r.bit_length()-1
            for k in piv:
                if piv[k]>>b&1: piv[k]^=r
            piv[b]=r
    return piv
def inspan(piv,v):
    while v:
        b=v.bit_length()-1
        if b not in piv: return False
        v^=piv[b]
    return True
def min_logical(Hc,Hs,n,wmax):
    """min weight of v with Hc v=0, v not in rowspace(Hs), searching weight<=wmax exactly via MITM. returns (w,v) or None"""
    cols=[sum(((Hc[i]>>j)&1)<<i for i in range(len(Hc))) for j in range(n)]
    piv=rref(Hs)
    h=(wmax+1)//2
    table={}  # syndrome -> list of supports (as ints) of weight<=h
    for w in range(0,h+1):
        for c in itertools.combinations(range(n),w):
            s=0;m=0
            for j in c: s^=cols[j]; m|=1<<j
            table.setdefault(s,[]).append(m)
    best=None
    for s,L in table.items():
        if len(L)<2: continue
        for a,b in itertools.combinations(L,2):
            v=a^b
            w=bin(v).count("1")
            if w<=wmax and (best is None or w<best[0]) and not inspan(piv,v):
                best=(w,v)
    return best
for p in (sys.argv[1:] if __name__=='__main__' else []):
    d,HX,HZ,n=load(p)
    assert all(len(r)==n for r in d["H_X"]+d["H_Z"]) and all(x in(0,1) for r in d["H_X"]+d["H_Z"] for x in r)
    viol=sum(bin(a&b).count("1")&1 for a in HX for b in HZ)
    mw=max(bin(r).count("1") for r in HX+HZ)
    rx,rz=len(rref(HX)),len(rref(HZ)); k=n-rx-rz
    bz=min_logical(HX,HZ,n,6)  # Z-type logical: in ker HX not in span HZ
    bx=min_logical(HZ,HX,n,6)
    print(p.split("/")[-1],"n",n,"k",k,"rkX",rx,"rkZ",rz,"viol",viol,"maxw",mw,
          "min Zlog<=6:",bz and bz[0],"min Xlog<=6:",bx and bx[0], "=> d>=7" if (bz is None and bx is None) else "=> d=%d"%min(x[0] for x in (bz,bx) if x))
