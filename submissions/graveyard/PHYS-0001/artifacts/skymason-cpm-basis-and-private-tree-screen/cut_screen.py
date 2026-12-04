import json,itertools
from explore import vec,echelon
def cuts(H,G):
    g=list(map(vec,G))
    out=[]
    for row in H:
        entries=[]
        for k in range(1,5):
            for S in itertools.combinations(row,k):
                w=vec(S)
                sigma=vec(i for i,h in enumerate(g) if (h&w).bit_count()%2)
                entries.append((sigma,sigma.bit_count(),k>=3))
        out.append(entries)
    return out
def stats(cutsets,nG,rH):
    min_base=10**6;max_drop=0;least_omits=None
    gap_count=0;global_pen=[]
    for pair in itertools.combinations(range(nG),2):
        omit=vec(pair);bs=[];ds=[]
        for cuts_of_one in cutsets:
            b=999;m=999
            for s,c,f in cuts_of_one:
                v=c-(s&omit).bit_count()
                m=min(m,v)
                if f:b=min(b,v)
            bs.append(b)
            ds.append(max(0,b-2*m))
        base=sum(sorted(bs)[:rH])
        if base<min_base:min_base=base;least_omits=pair
        max_drop=max(max_drop,max(ds))
        if not global_pen:global_pen=[0]*len(ds)
        for i,d in enumerate(sorted(ds,reverse=True)):global_pen[i]=max(global_pen[i],d)
    return dict(min_one_edge_baseline=min_base,worst_omission_pair=least_omits,
                max_single_extra_penalty=max_drop,componentwise_penalty_upper=global_pen)
def bound(d):
    X,Z=d['checks']['X'],d['checks']['Z']
    rx,rz=[len(echelon(list(map(vec,H)))) for H in (X,Z)]
    s=rx+rz
    x,z=stats(cuts(X,Z),len(Z),rx),stats(cuts(Z,X),len(X),rz)
    e=20*d['k']//3-d['n']; extra=e-s
    pen=sorted(x['componentwise_penalty_upper']+z['componentwise_penalty_upper'],reverse=True)
    cross=x['min_one_edge_baseline']+z['min_one_edge_baseline']-sum(pen[:extra])
    cap=4*e-2*s
    return dict(n=d['n'],k=d['k'],ranks=(rx,rz),max_aux=e,cross_forced=cross,cross_capacity=cap,X=x,Z=z)
if __name__=='__main__':
 for f in ['176-48','184-50']:
    d=json.load(open(f+'-10.json'))
    r=bound(d);print(f,{k:v for k,v in r.items() if k not in 'XZ'},r['X']['min_one_edge_baseline'],r['Z']['min_one_edge_baseline'],flush=True)
