import json,sys
def rows_to_ints(M): return [sum(1<<i for i,v in enumerate(r) if v) for r in M]
def echelon(vs):
    b={}
    for v in vs:
        while v:
            l=v.bit_length()-1
            if l in b: v^=b[l]
            else: b[l]=v;break
    return b
def red(b,v):
    while v:
        l=v.bit_length()-1
        if l in b: v^=b[l]
        else: return v
    return 0
def kernel(rows,n):
    # basis of {x: r.x=0 for all r}
    piv={}  # col -> row (reduced)
    R=[]
    for r in rows:
        for c,rr in piv.items():
            if r>>c&1: r^=rr
        if r:
            c=r.bit_length()-1
            for c2 in list(piv):
                if piv[c2]>>c&1: piv[c2]^=r
            piv[c]=r
    free=[c for c in range(n) if c not in piv]
    ker=[]
    for f in free:
        v=1<<f
        for c,rr in piv.items():
            if rr>>f&1: v|=1<<c
        ker.append(v)
    return ker
def par(x): return bin(x).count('1')&1
def logicals(HX,HZ,n):
    """returns (K, Lx, Lz) with Lz_i.Lx_j = delta_ij; Lx in ker HZ, Lz in ker HX"""
    def quot(Hk,Hs):
        b=dict(echelon(Hs)); out=[]
        for v in kernel(Hk,n):
            r=red(b,v)
            if r: b[r.bit_length()-1]=r; out.append(v)
        return out
    Lx=quot(HZ,HX); Lz=quot(HX,HZ); K=len(Lx); assert len(Lz)==K
    # make dual: gaussian elimination on M[i][j]=Lz_i.Lx_j acting on Lz rows
    Lz=list(Lz)
    M=[sum(par(Lz[i]&Lx[j])<<j for j in range(K)) for i in range(K)]
    for j in range(K):
        p=next(i for i in range(j,K) if M[i]>>j&1)
        M[j],M[p]=M[p],M[j]; Lz[j],Lz[p]=Lz[p],Lz[j]
        for i in range(K):
            if i!=j and M[i]>>j&1: M[i]^=M[j]; Lz[i]^=Lz[j]
    return K,Lx,Lz
def base_record(name,HX,HZ,n,KT=12):
    assert all(par(a&b)==0 for a in HX for b in HZ)
    assert all(bin(r).count('1')<=6 for r in HX+HZ)
    K,Lx,Lz=logicals(HX,HZ,n)
    hx=list(echelon(HX).values()); hz=list(echelon(HZ).values())
    assert len(hx)<=64 and len(hz)<=64 and K<=64
    L=["BASE %s %d %d %d"%(name,n,K,KT)]
    for j in range(n):
        sz=sum((hx[i]>>j&1)<<i for i in range(len(hx)))
        cz=sum((Lx[i]>>j&1)<<i for i in range(K))
        sx=sum((hz[i]>>j&1)<<i for i in range(len(hz)))
        cx=sum((Lz[i]>>j&1)<<i for i in range(K))
        L.append("%x %x %x %x"%(sz,cz,sx,cx))
    return K,"\n".join(L)+"\n"
if __name__=="__main__":
    d=json.load(open(sys.argv[1])); n=len(d["H_X"][0])
    HX=rows_to_ints(d["H_X"]); HZ=rows_to_ints(d["H_Z"])
    drop=int(sys.argv[2]) if len(sys.argv)>2 else 0; KT=int(sys.argv[3]) if len(sys.argv)>3 else 12
    if drop:
        import random; random.seed(int(sys.argv[4]) if len(sys.argv)>4 else 1)
        hx=list(echelon(HX).values()); hz=list(echelon(HZ).values())
        # need weight<=6 independent gens: choose from original rows greedily
        def indep(H):
            b={};o=[]
            for r in random.sample(H,len(H)):
                x=red(b,r)
                if x: b[x.bit_length()-1]=x;o.append(r)
            return o
        HX=indep(HX)[drop:]; HZ=indep(HZ)[drop:]
    K,txt=base_record("test",HX,HZ,n,KT); sys.stdout.write(txt)
