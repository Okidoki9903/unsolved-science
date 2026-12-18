"""Verify a saved symplectic instance and an indexed logical, without its generator."""
import json, sys
from pathlib import Path
from certificate import ALPHABET,layer_pivots,remainder,physical_certificate
from lc_css_test import css_test


def verify(filename):
    piece=json.loads(Path(filename).read_text())
    n=piece['n']; p=piece['sheets']; rows=[]
    for i,g in enumerate(piece['symplectic_generators']):
        x=set(g['x']);z=set(g['z'])
        assert len(x)==len(g['x']) and len(z)==len(g['z']) and x.union(z)<=set(range(n))
        row=''.join(ALPHABET[(j in x)+2*(j in z)] for j in range(n))
        assert row==piece['physical_rows'][i]
        assert [[j,s] for j,s in enumerate(row) if s!='I']==piece['stabilizer_generators'][i]
        rows.append(row)
    assert len(rows)==len(piece['physical_rows'])==len(piece['stabilizer_generators'])
    checks=[sum(ALPHABET.index(s)<<(2*j) for j,s in enumerate(row)) for row in rows]
    logical=[0]*n
    for q,pauli in piece['logical']:logical[q]^=ALPHABET.index(pauli)
    word=sum(v<<(2*j) for j,v in enumerate(logical))
    assert all(sum(int(v and ch!='I' and ALPHABET[v]!=ch) for v,ch in zip(logical,row))%2==0 for row in rows)
    assert remainder(word,layer_pivots(checks))!=0
    result=physical_certificate(rows,p,5)
    assert result==piece['certificate'] and sum(bool(v) for v in logical)==result['distance']
    assert css_test(rows)==piece['local_clifford_css_test']
    return result


if __name__=='__main__':
    print(json.dumps(verify(sys.argv[1]),indent=2))
