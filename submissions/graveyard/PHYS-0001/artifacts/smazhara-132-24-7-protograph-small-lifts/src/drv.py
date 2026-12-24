import ctypes, numpy as np, os, json, sys, time, itertools
from multiprocessing import Pool

HERE=os.path.dirname(os.path.abspath(__file__))
def load_base(path=os.path.join(HERE,'proto132.json')):
    p=json.load(open(path))
    BX=[[1 if e else 0 for e in r] for r in p['PX']];BZ=[[1 if e else 0 for e in r] for r in p['PZ']]
    return BX,BZ
def build(BX,BZ,L):
    MX,MZ,Q=len(BX),len(BZ),len(BX[0])
    xe=[(i,c) for i in range(MX) for c in range(Q) if BX[i][c]]
    ze=[(j,c) for j in range(MZ) for c in range(Q) if BZ[j][c]]
    # spanning forest on nodes: X i -> i, Z j -> MX+j, qubit c -> MX+MZ+c
    par=list(range(MX+MZ+Q))
    def f(a):
        while par[a]!=a: par[a]=par[par[a]];a=par[a]
        return a
    edges=[('x',k,i,MX+MZ+c) for k,(i,c) in enumerate(xe)]+[('z',k,MX+j,MX+MZ+c) for k,(j,c) in enumerate(ze)]
    fixed=set()
    for t,k,a,b in edges:
        ra,rb=f(a),f(b)
        if ra!=rb: par[ra]=rb; fixed.add((t,k))
    ncomp=len({f(a) for a in range(MX+MZ+Q)})
    free=[(t,k) for t,k,_,_ in edges if (t,k) not in fixed]
    xidx={e:k for k,e in enumerate(xe)}; zidx={e:k for k,e in enumerate(ze)}
    cons=[]
    for i in range(MX):
        for j in range(MZ):
            C=[c for c in range(Q) if BX[i][c] and BZ[j][c]]
            if len(C)%2: raise ValueError('odd overlap')
            if C: cons.append([(('x',xidx[(i,c)]),('z',zidx[(j,c)])) for c in C])
    # greedy order
    order=[];assigned=set(fixed);rem=set(free)
    def cvars(k): return {v for pr in cons[k] for v in pr}
    while rem:
        best=None
        for v in rem:
            sc=[]
            for k in range(len(cons)):
                cv=cvars(k)
                if v in cv: sc.append(len(cv-assigned)-1)
            key=(min(sc) if sc else 99, -sum(1 for s in sc if s==0), sorted(sc))
            if best is None or key<best[0]: best=(key,v)
        order.append(best[1]);assigned.add(best[1]);rem.discard(best[1])
    vid={v:t for t,v in enumerate(order)}
    g=lambda v: vid.get(v,-1)
    desc=[L,Q,MX,MZ,len(order),len(xe)]
    for k,(i,c) in enumerate(xe): desc+=[i,c,g(('x',k))]
    desc.append(len(ze))
    for k,(j,c) in enumerate(ze): desc+=[j,c,g(('z',k))]
    desc.append(len(cons))
    for cn in cons:
        desc.append(len(cn))
        for a,b in cn: desc+=[g(a),g(b)]
    at=[[] for _ in order]; pre=[]
    for k,cn in enumerate(cons):
        ts=[g(v) for pr in cn for v in pr]
        t=max(ts)
        if t>=0: at[t].append(k)
        else: pre.append(k)   # fully fixed constraint: all zeros, automatically satisfied
    for a in at: desc+= [len(a)]+a
    info=dict(cons=[[(g(a),g(b)) for a,b in cn] for cn in cons],at=at,L=L,Q=Q,MX=MX,MZ=MZ,xe=xe,ze=ze,order=order,ncomp=ncomp,NV=len(order))
    return desc,info
def rows(info,vals):
    L=info['L'];vid={v:t for t,v in enumerate(info['order'])}
    hx=[0]*(info['MX']*L);hz=[0]*(info['MZ']*L)
    for k,(i,c) in enumerate(info['xe']):
        a=vals[vid[('x',k)]] if ('x',k) in vid else 0
        for s in range(L): hx[i*L+s]|=1<<(c*L+(a+s)%L)
    for k,(j,c) in enumerate(info['ze']):
        a=vals[vid[('z',k)]] if ('z',k) in vid else 0
        for s in range(L): hz[j*L+s]|=1<<(c*L+(a+s)%L)
    return hx,hz
_lib=None
def lib():
    global _lib
    if _lib is None:
        _lib=ctypes.CDLL(os.path.join(HERE,'liblift.so')); _lib.run.restype=ctypes.c_long
    return _lib
def run(desc,prefix,keepmin=6,cap=20000,count_only=0):
    NV=desc[4]
    d=(ctypes.c_int*len(desc))(*desc); p=(ctypes.c_int*max(1,len(prefix)))(*prefix)
    out=(ctypes.c_int*(cap*(NV+1)))(); hist=(ctypes.c_long*100)()
    r=lib().run(d,p,len(prefix),keepmin,out,ctypes.c_long(cap),hist,count_only)
    if count_only: return r
    res=[list(out[i*(NV+1):(i+1)*(NV+1)]) for i in range(r)]
    return {i:hist[i] for i in range(100) if hist[i]},res
def task(a):
    desc,prefix,keepmin,count=a
    return prefix,run(desc,prefix,keepmin,count_only=count)
def search(BX,BZ,L,npre=2,keepmin=6,count=0,procs=5):
    desc,info=build(BX,BZ,L)
    pres=list(itertools.product(range(L),repeat=min(npre,info['NV'])))
    tot={};keep=[];c=0
    with Pool(procs) as pool:
        for prefix,r in pool.imap_unordered(task,[(desc,list(p),keepmin,count) for p in pres]):
            if count: c+=r
            else:
                for k,v in r[0].items(): tot[k]=tot.get(k,0)+v
                keep+=r[1]
    return (c if count else (tot,keep)),info
if __name__=='__main__':
    BX,BZ=load_base(); L=int(sys.argv[1]); mode=sys.argv[2]
    t=time.time()
    if mode=='count':
        c,info=search(BX,BZ,L,count=1); print('L',L,'NV',info['NV'],'ncomp',info['ncomp'],'leaves',c,time.time()-t)
    else:
        (tot,keep),info=search(BX,BZ,L,npre=int(sys.argv[3]) if len(sys.argv)>3 else 2)
        print('L',L,'hist',tot,'kept',len(keep),time.time()-t)
        json.dump({'L':L,'hist':tot,'keep':keep,'info':{k:v for k,v in info.items()}},open(f'res_L{L}.json','w'))

def prefixes(info,target=300):
    L=info['L'];cons=info['cons'];at=info['at']
    def ok(vals,k):
        cnt={}
        for a,b in cons[k]:
            d=((vals[a] if a>=0 else 0)-(vals[b] if b>=0 else 0))%L; cnt[d]=cnt.get(d,0)^1
        return not any(cnt.values())
    cur=[()];t=0
    while len(cur)<target and t<info['NV']:
        nxt=[]
        for p in cur:
            for v in range(L):
                q=p+(v,)
                if all(ok(q,k) for k in at[t]): nxt.append(q)
        cur=nxt;t+=1
    return cur
