from prepare import template
from pathlib import Path
import json

def check(name):
    d,G,rows,col,par=template(name)
    t=json.loads(Path(__file__).with_name(f'{name}.layers.json').read_text())
    assert len(t)==len(G) and set(t)==set(range(6))
    assert all(len({t[i] for i in r})==6 for r in rows)
    assert all(t[i]!=t[j] for i,j in col)
    assert all(sum(t[i]<t[j] for i,j in q)%2==0 for q in par)
    n=d['n'];P=n//12;nx=len(d['checks']['X'])
    layers=[[] for _ in range(6)]
    for (s,u,j,offset),layer in zip(G,t):
        for g in range(P):
            q=j*P+(g+offset)%P
            anc=n+s*nx+u*P+g
            layers[layer].append((anc,q) if s==0 else (q,anc))
    for gates in layers:
        assert len({q for gate in gates for q in gate})==2*len(gates)
    flat=[g for l in layers for g in l]
    for s,mode in enumerate(('X','Z')):
        for j,row in enumerate(d['checks'][mode]):
            anc=n+s*nx+j
            p=1<<anc
            for a,b in reversed(flat):
                if s==0 and (p>>a)&1:p^=1<<b
                if s==1 and (p>>b)&1:p^=1<<a
            assert p == (1<<anc)|sum(1<<q for q in row)
    return dict(code=d['name'],n_data=n,total_qubits=n+2*nx,check_count=2*nx,
                entangling_layers=len(layers),gates_per_layer=list(map(len,layers)),
                ideal_check_observables_verified=2*nx,degree_lower_bound=6)

if __name__=='__main__':
    print(json.dumps([check(n) for n in ('348-58-11','372-62-11')],indent=2))
