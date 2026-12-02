"""Exact cyclic check family and its reproducible integer and finite certificates."""
from collections import Counter
from functools import reduce
from itertools import combinations
from pathlib import Path
import json,sys
from certificate import ALPHABET,physical_certificate,layer_pivots,remainder
from lc_css_test import css_test

BASE=('XYYXZIIZ','ZXIZXIZZ','YZXIZZIY','XZIYXYIX','ZYZIYIYY','YXIIYXXX')
SHIFTS=((0,0,0,0,0,None,None,0),
        (0,1,None,1,0,None,0,2),
        (0,2,0,None,1,0,None,2),
        (0,-1,None,-1,2,1,None,2),
        (0,-1,0,None,-2,None,-4,-2),
        (0,-1,None,None,0,-1,-3,-1))
# (base qubit, integer sheet, letter), independently checked in the full convolution.
LOGICAL=((0,0,'X'),(2,0,'Y'),(2,1,'X'),(3,1,'Y'),(6,-3,'Z'))


def expanded(m):
    result=[]
    for role,row in enumerate(BASE):
        for t in range(m):
            w=['I']*(8*m)
            for q,s in enumerate(row):
                if s!='I':w[q*m+(t+SHIFTS[role][q])%m]=s
            result.append(''.join(w))
    return result


def integer_check():
    entries={};qubits=8
    for i,r in enumerate(BASE):
        assert all((r[q]=='I')==(s is None) for q,s in enumerate(SHIFTS[i]))
        for j in range(i):
            diffs=Counter(SHIFTS[i][q]-SHIFTS[j][q] for q in range(qubits)
                          if r[q]!='I' and BASE[j][q]!='I' and r[q]!=BASE[j][q])
            assert all(k%2==0 for k in diffs.values())
            entries[f'{j},{i}']=dict(sorted(diffs.items()))
    wrap=0
    for r in SHIFTS:
        vals=[x for x in r if x is not None]
        wrap=max(wrap,max(vals)-min(vals))
    for i,r in enumerate(BASE):
        support=Counter(t-SHIFTS[i][q] for q,t,s in LOGICAL if r[q]!='I' and r[q]!=s)
        assert all(v%2==0 for v in support.values())
    proj=[0]*qubits
    for q,t,s in LOGICAL:proj[q]^=ALPHABET.index(s)
    collapsed=sum(x<<(2*j) for j,x in enumerate(proj))
    checkwords=[sum(ALPHABET.index(s)<<(2*j) for j,s in enumerate(r)) for r in BASE]
    assert remainder(collapsed,layer_pivots(checkwords))!=0
    # A cotree edge with unit voltage and a zero-labeled spanning tree prove connectedness for all m.
    parent=list(range(14))
    def root(k):
        while parent[k]!=k:k=parent[k]
        return k
    for i,row in enumerate(SHIFTS):
        for q,s in enumerate(row):
            if s==0:parent[root(8+i)]=root(q)
    assert len({root(j) for j in range(14)})==1 and any(1 in row for row in SHIFTS)
    return dict(check_span=wrap,pair_difference_multiplicities=entries,
                finite_support_logical=LOGICAL,projected_logical=''.join(ALPHABET[x] for x in proj))


def polynomial_gcd(a,b):
    while b:
        while a and a.bit_length()>=b.bit_length():
            a^=b<<(a.bit_length()-b.bit_length())
        a,b=b,a
    return a


def strip_x(poly):
    return poly//(poly&-poly) if poly else poly


def rank_certificate():
    # These are binary coefficient monomials, represented by their exponents.
    # Normalize each row by its lowest exponent, a Laurent unit.
    matrix=[]
    for row,shifts in zip(BASE,SHIFTS):
        offset=min(s for s in shifts if s is not None)
        matrix.append([shifts[q]-offset if (ALPHABET.index(row[q])>>component)&1 else None
                       for component in (0,1) for q in range(8)])
    def determinant(cols):
        partial={0:1}
        for row in matrix:
            updated={}
            for mask,poly in partial.items():
                for j,c in enumerate(cols):
                    if mask>>j&1 or row[c] is None:continue
                    key=mask|(1<<j)
                    updated[key]=updated.get(key,0)^(poly<<row[c])
            partial=updated
        return partial.get((1<<6)-1,0)
    g=0;witnesses=[]
    for cols in combinations(range(16),6):
        poly=determinant(cols)
        if not poly:continue
        h=polynomial_gcd(g,strip_x(poly))
        if h!=g:
            witnesses.append(dict(columns=cols,determinant_exponents=[j for j in range(poly.bit_length()) if poly>>j&1]))
            g=h
        if g==3:break
    assert g==3
    # All maximal minors vanish at x=1, since the original six rows have rank five.
    assert len(layer_pivots(int(''.join(format(ALPHABET.index(s),'02b') for s in row),2) for row in BASE))==5
    return dict(binary_polynomial_gcd_exponents=[0,1],minors=witnesses,local_row_rank_at_one=5)


def analyze():
    info=integer_check()
    minors=rank_certificate()
    checks={}
    for m in range(1,4*info['check_span']+2):
        cert=physical_certificate(expanded(m),m,5)
        assert cert['k']==2*m+1
        if m>=5:assert cert['distance']==5 and cert['errors_through_weight_two']==cert['distinct_syndromes_through_weight_two']
        checks[m]=dict(n=8*m,k=cert['k'],d=cert['distance'],errors_through_weight_two=cert['errors_through_weight_two'],
                       distinct_low_weight_syndromes=cert['distinct_syndromes_through_weight_two'])
    assert checks[1]['d']==3 and checks[2]['d']==3 and checks[3]['d']==3 and checks[4]['d']==4
    return dict(base_rows=BASE,shifts=SHIFTS,integer_certificate=info,rank_certificate=minors,finite_certificates=checks,
                local_clifford_css_test_at_m_equals_5=css_test(expanded(5)))


def indexed_witness(m):
    rows=expanded(m)
    sparse=[[[q,c] for q,c in enumerate(row) if c!='I'] for row in rows]
    symplectic=[dict(x=[q for q,c in enumerate(row) if c in 'XY'],
                     z=[q for q,c in enumerate(row) if c in 'ZY']) for row in rows]
    return dict(sheets=m,n=8*m,indexing='zero-based, site = m * base_qubit + sheet',
                stabilizer_generators=sparse,symplectic_generators=symplectic,physical_rows=rows,logical=[[q*m+(t%m),s] for q,t,s in LOGICAL],
                certificate=physical_certificate(rows,m,5),local_clifford_css_test=css_test(rows))


if __name__=='__main__':
    if len(sys.argv)==3 and sys.argv[1]=='instance':
        print(json.dumps(indexed_witness(int(sys.argv[2])),indent=1))
    else:
        print(json.dumps(analyze(),indent=1))
