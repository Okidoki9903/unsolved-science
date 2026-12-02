"""A certificate excluding local Clifford equivalence to a CSS stabilizer."""
from pathlib import Path
import json,sys
from certificate import ALPHABET,layer_pivots,remainder


def orthogonal_kernel(vectors,n):
    piv=layer_pivots(vectors)
    result=[]
    for j in range(n):
        if j in piv:continue
        v=1<<j
        for target,w in sorted(piv.items()):
            if (v&w).bit_count()%2:v^=1<<target
        result.append(v)
    return result


def css_test(rows):
    n=len(rows[0]);words=[]
    for row in rows:
        words.append(sum(ALPHABET.index(ch)<<(2*q) for q,ch in enumerate(row)))
    independent=[];piv={}
    for s,v in zip(rows,words):
        resid=remainder(v,piv)
        if resid:
            piv[resid.bit_length()-1]=resid
            independent.append(s)
    r=len(independent); equations=[]
    for q in range(n):
        x=sum((ALPHABET.index(s[q])&1)<<i for i,s in enumerate(independent))
        z=sum((ALPHABET.index(s[q])>>1)<<i for i,s in enumerate(independent))
        assert x and z and x!=z
        annih=orthogonal_kernel((x,z),r)
        assert len(annih)==r-2
        for v in (x,z):
            for b in annih:
                equations.append(sum(v<<(r*j) for j in range(r) if (b>>j)&1))
    endomorphisms=orthogonal_kernel(equations,r*r)
    identity=sum(1<<(j*r+j) for j in range(r))
    assert not any((e&identity).bit_count()%2 for e in equations)
    result=dict(n=n,rank=r,unknowns=r*r,equations=len(equations),constraint_rank=r*r-len(endomorphisms),
                common_local_line_endomorphism_dimension=len(endomorphisms))
    if len(endomorphisms)==1:
        assert endomorphisms==[identity]
        result['local_clifford_css_possible']=False
    elif len(endomorphisms)<=14:
        algebra=[0]
        for v in endomorphisms:algebra += [x^v for x in algebra]
        mask=(1<<r)-1
        def apply(T,v):
            return sum(((((T>>(j*r))&mask)&v).bit_count()%2)<<j for j in range(r))
        accepted=[]
        for T in algebra:
            if T in (0,identity):continue
            if any(apply(T,apply(T,1<<j))!=apply(T,1<<j) for j in range(r)):continue
            for q in range(n):
                x=sum((ALPHABET.index(s[q])&1)<<i for i,s in enumerate(independent))
                z=sum((ALPHABET.index(s[q])>>1)<<i for i,s in enumerate(independent))
                if len({0,apply(T,x),apply(T,z),apply(T,x^z)})!=2:break
            else:accepted.append(str(T))
        result['local_clifford_css_possible']=bool(accepted)
        result['admissible_splittings']=len(accepted)
    return result


if __name__=='__main__':
    doc=json.loads(Path(sys.argv[1]).read_text())
    print(json.dumps([css_test(entry['rows']) for entry in doc['examples']],indent=2))
