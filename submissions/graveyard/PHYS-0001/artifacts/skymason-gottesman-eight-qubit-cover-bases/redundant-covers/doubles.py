"""Complete binary-cover census on unordered six-check, weight-six spanning presentations."""
from collections import Counter
from functools import cache
from itertools import combinations, product
from pathlib import Path
import json
from presentations import LETTERS, SEED, coefficient_table, local_checks

HERE=Path(__file__).resolve().parent


def pivots(words):
    piv = {}
    for w in words:
        w = reduce_word(w,piv)
        if w:
            piv[w.bit_length()] = w
    return piv


def reduce_word(w,piv):
    while w and w.bit_length() in piv:
        w ^= piv[w.bit_length()]
    return w


def kernel(equations,n):
    piv = pivots(equations)
    free = [i for i in range(n) if i+1 not in piv]
    basis = []
    for i in free:
        x = 1<<i
        for j,e in sorted(piv.items()):
            if (e&x).bit_count()%2:
                x ^= 1<<(j-1)
        basis.append(x)
    return basis


def incidence_tree(rows):
    m,n=len(rows),len(rows[0])
    parent=list(range(n+m))
    def root(x):
        while parent[x]!=x:
            x,parent[x]=parent[x],parent[parent[x]]
        return x
    ind={}; b=0
    for i,row in enumerate(rows):
        for j,p in enumerate(row):
            if not p:
                continue
            a,v=root(i+n),root(j)
            if a!=v:
                parent[a]=v
                ind[i,j]=-1
            else:
                ind[i,j]=b
                b+=1
    assert len(set(root(v) for v in range(n+m)))==1
    return ind,b


def anticommuting_sites(a,b):
    return [q for q,(u,v) in enumerate(zip(a,b)) if u and v and u!=v]


def trace(rows, word):
    return [anticommuting_sites(row,word) for row in rows]


def triples():
    rows=[[LETTERS.index(c) for c in row] for row in SEED]
    result=[]
    for sites in combinations(range(8),3):
        for values in product((1,2,3),repeat=3):
            w=[0]*8
            for j,v in zip(sites,values):
                w[j]=v
            if all(len(a)%2==0 for a in trace(rows,w)):
                result.append(w)
    assert len(result)==56
    return result


def source_cycles(hits,coord):
    edges=[]
    for i,endpoints in enumerate(hits):
        if endpoints:
            a,b=endpoints
            edges.append((a,b,coord[i,a]^coord[i,b]))
    if len(edges)==2:
        return []
    a,b,t=edges[0]
    pot={a:0,b:t}
    for u,v,t in edges[1:]:
        if (u in pot) != (v in pot):
            if u not in pot:
                u,v=v,u
            pot[v]=pot[u]^t
            break
    assert len(pot)==3
    return [pot[u]^pot[v]^t for u,v,t in edges]


@cache
def parity_truth(n):
    count=1<<n
    zero=(1<<count)-1
    coord=[sum(((v>>j)&1)<<v for v in range(count)) for j in range(n)]
    return [zero ^ flips for flips in coefficient_table(coord)]


def doubles(rows, traces):
    ind,b=incidence_tree(rows)
    masks={key:(1<<v if v>=0 else 0) for key,v in ind.items()}
    eq=[]
    for i,j in combinations(range(len(rows)),2):
        word=0
        for q in anticommuting_sites(rows[i],rows[j]):
            word ^= masks[i,q]^masks[j,q]
        eq.append(word)
    basis=kernel(eq,b)
    n=len(basis)
    coord={key:sum(((w&v).bit_count()%2)<<s for s,w in enumerate(basis)) for key,v in masks.items()}
    truth=parity_truth(n)
    # bit 0 is the disconnected cover
    remaining=truth[0]^1
    for hit in traces:
        lifts=truth[0]
        for form in source_cycles(hit,coord):
            lifts &= truth[form]
        remaining &= ~lifts
        if not remaining:
            break
    return n,basis,ind,remaining


def physical(rows,ind,volt,p=2):
    out=[]
    for i,row in enumerate(rows):
        for sheet in range(p):
            w=[0]*(len(row)*p)
            for j,letter in enumerate(row):
                if letter:
                    e=ind[i,j]
                    shift=0 if e<0 else volt[e]
                    w[p*j+(sheet+shift)%p]=letter
            out.append(w)
    return out


def encode(row):
    n=len(row)
    return sum(((v&1)<<j) | ((v>>1)<<(j+n)) for j,v in enumerate(row))


def logical_parameters(rows,cap=5):
    n=len(rows[0])
    checks=list(map(encode,rows))
    mask=(1<<n)-1
    def pairing(x,y):
        return (((x&mask)&(y>>n))^((y&mask)&(x>>n))).bit_count()%2
    assert all(not pairing(a,b) for a,b in combinations(checks,2))
    pivot=pivots(checks)
    items=[]
    for q in range(n):
        items.append([])
        for pauli in (1,2,3):
            word=((pauli&1)<<q)|((pauli>>1)<<(q+n))
            items[-1].append((sum(pairing(word,x)<<j for j,x in enumerate(checks)),word))
    # At the smallest logical weight, two half-words are disjoint.
    layers=[{0:[(0,0)]}]
    for weight in range(1,cap+1):
        a,b=weight//2,(weight+1)//2
        if b==len(layers):
            groups={}
            for sites in combinations(range(n),b):
                support=sum(1<<q for q in sites)
                for assignment in product(*(items[q] for q in sites)):
                    syn=word=0
                    for syndrome,value in assignment:
                        syn^=syndrome
                        word^=value
                    groups.setdefault(syn,[]).append((support,word))
            layers.append(groups)
        for syn,first in layers[a].items():
            second=layers[b].get(syn,())
            for sa,wa in first:
                for sb,wb in second:
                    if not (sa&sb) and reduce_word(wa^wb,pivot):
                        word=wa^wb
                        letters=''.join(LETTERS[((word>>q)&1)+2*((word>>(q+n))&1)] for q in range(n))
                        return n-len(pivot),weight,letters
    return n-len(pivot),None,None


def run():
    family=json.loads((HERE/'presentations.json').read_text())
    candidates=local_checks()
    witnesses=triples()
    traced={c:[anticommuting_sites(row,w) for w in witnesses] for c,row in candidates.items()}
    weighted=Counter(); repr_hist=Counter(); broad=Counter(); by_dim=Counter()
    details=[]; examples={}
    for rep,count in family['orbits']:
        rows=[candidates[c] for c in rep]
        traces=list(zip(*(traced[c] for c in rep)))
        n,basis,ind,good=doubles(rows,traces)
        d3=(1<<n)-1-good.bit_count()
        by_dim[str(n)]+=count
        weighted['3']+=d3*count
        repr_hist['3']+=d3
        table=coefficient_table(basis)
        cases=Counter()
        while good:
            bit=good&-good
            index=bit.bit_length()-1
            good^=bit
            v=table[index]
            physical_rows=physical(rows,ind,[(v>>j)&1 for j in range(23)])
            k,d,w=logical_parameters(physical_rows)
            assert d is None or d>=4
            key=str(d) if d is not None else '>5'
            weighted[key]+=count
            repr_hist[key]+=1
            cases[k,key]+=1
            if (k,key) not in examples:
                examples[k,key]=dict(rep=rep,voltage=v,k=k,d=d,logical=w,
                                     rows=[''.join(LETTERS[i] for i in row) for row in physical_rows])
        if cases:
            details.append(dict(rep=rep,orbit=count,kernel=n,counts={f'{k},{d}':s for (k,d),s in sorted(cases.items())}))
            for (k,d),s in cases.items():
                broad[k,d]+=s*count
    return dict(orbits=family['orbit_count'],presentations=family['spanning_count'],local_equivalence_group=family['group_order'],
                histogram_labelled_presentations_and_voltages=weighted,histogram_representative_voltages=repr_hist,
                presentation_count_by_voltage_dimension=by_dim,orbits_admitting_d4_or_better=len(details),
                presentations_admitting_d4_or_better=sum(f['orbit'] for f in details),
                weighted_k_d_above_three={f'{k},{d}':v for (k,d),v in sorted(broad.items())},
                exceptional_orbits=details,examples=list(examples.values()))


if __name__=='__main__':
    data=run()
    (HERE/'doubles.json').write_text(json.dumps(data,indent=2)+'\n')
    print({k:v for k,v in data.items() if k not in ('examples','exceptional_orbits')},flush=True)
