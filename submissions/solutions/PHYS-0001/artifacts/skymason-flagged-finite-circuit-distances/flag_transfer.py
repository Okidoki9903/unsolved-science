"""Exact zero-flag fault costs of single-generator X-check extraction, including every Pauli."""
from argparse import ArgumentParser
from collections import deque
from itertools import product
from hashlib import sha256
import json


def error_tensor(terms):
    x=z=0
    for q,kind in terms:
        if kind in ("X","Y"):
            x |= 1<<q
        if kind in ("Z","Y"):
            z |= 1<<q
    return x,z


def single_images(order):
    data=sorted(g for g in set(order) if g[0]=="D")
    flags=sorted(g for g in set(order) if g[0]=="F")
    w=len(data)
    wires=[*data,*flags,"S"]
    index={key:i for i,key in enumerate(wires)}
    s=index["S"]
    mask=(1<<w)-1
    images={}
    def add(step,terms,label):
        x,z=error_tensor(terms)
        for target in order[step:]:
            t=index[target]
            if x>>s&1:
                x ^= 1<<t
            if z>>t&1:
                z ^= 1<<s
        xdata=x&mask
        if xdata>>(w-1):
            xdata ^= mask
        zdata=z&mask
        f=(x>>w)&((1<<len(flags))-1)
        out=xdata | (zdata<<(w-1)) | (f<<(2*w-1))
        if out and out not in images:
            images[out]=label
    # Single-qubit idle faults, reset faults and endpoint readout errors. Including
    # all single-site Paulis also after active gates is redundant but harmless.
    for point in range(len(order)+1):
        for q,who in enumerate(wires):
            for p in "XYZ":
                add(point,[(q,p)],f"after {point} interaction(s): {p}({who})")
    for i,who in enumerate(order,1):
        t=index[who]
        for p,q in product("IXYZ",repeat=2):
            if p!=q or p!="I":
                add(i,[(s,p),(t,q)],f"fault after gate {i} S->{who}: {p}(S) {q}({who})")
    return w,len(flags),images


def solve(order):
    w,f,images=single_images(order)
    size=1<<(2*w-1+f)
    front=deque([0])
    steps=[None]*size
    move=[None]*size
    steps[0]=0
    while front:
        cur=front.popleft()
        for vector in images:
            end=cur^vector
            if steps[end] is None:
                steps[end]=steps[cur]+1
                move[end]=vector
                front.append(end)
    assert None not in steps
    mask=(1<<w)-1
    hidden=size>>f
    full_bad=[]
    x_bad=[]
    z_bad=[]
    sector_bad=[]
    histogram={}
    for out in range(hidden):
        x=out&((1<<(w-1))-1)
        z=(out>>(w-1))&mask
        xweight=min(x.bit_count(),(x^mask).bit_count())
        zweight=z.bit_count()
        full=min((x|z).bit_count(),((x^mask)|z).bit_count())
        k=steps[out]
        for bad,val in ((x_bad,xweight),(z_bad,zweight),(sector_bad,max(xweight,zweight)),(full_bad,full)):
            if val>k:
                bad.append((k,val,out))
        histogram.setdefault(k,[]).append((xweight,zweight,full))
    def first(bad):
        if not bad:
            return None
        k,val,out=min(bad)
        original=out
        trace=[]
        while out:
            v=move[out]
            trace.append(images[v])
            out ^= v
        return dict(fault_count=k,effective_weight=val,canonical_x=original&((1<<(w-1))-1),
                    z=(original>>(w-1))&mask,faults=trace)
    return dict(order=order,single_fault_images=len(images),all_states=size,zero_flag_states=hidden,
                distance_table_sha256=sha256(bytes(steps)).hexdigest(),
                sector_violations=len(sector_bad),X_violations=len(x_bad),Z_violations=len(z_bad),
                full_pauli_violations=len(full_bad),minimum_sector_counterexample=first(sector_bad),
                minimum_full_counterexample=first(full_bad),
                worst_hidden_by_cost={k:[max(x[i] for x in records) for i in range(3)]
                                      for k,records in sorted(histogram.items())})


def optimal_order(weight):
    if not 1 <= weight <= 6:
        raise ValueError("Supported check weights are one through six")
    data=[f"D{i}" for i in range(1,weight+1)]
    if weight <= 3:
        return data
    if weight <= 5:
        return [data[0],"F1",*data[1:-1],"F1",data[-1]]
    return ["D1","F1","D2","F2","D3","D4","F1","D5","F2","D6"]


def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("--all-weights",action="store_true")
    parser.add_argument("--one-flag",action="store_true")
    parser.add_argument("--three-flag",action="store_true")
    args=parser.parse_args()
    orders=[optimal_order(6)]
    if args.one_flag:
        orders += [["D1","F1","D2","D3","D4","D5","F1","D6"]]
    if args.three_flag:
        base=optimal_order(6)
        orders += [base[:4]+["F3"]+base[4:6]+["F3"]+base[6:]]
    if args.all_weights:
        orders += [optimal_order(w) for w in range(1,6)]
    print(json.dumps([solve(order) for order in orders],indent=2))


if __name__=="__main__":
    main()
