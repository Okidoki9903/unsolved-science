"""Verify simplex upper and dual lower bounds from the raw publication with integer arithmetic."""
import argparse
from decimal import Decimal
import hashlib
import json
from pathlib import Path
import re
import subprocess

HERE=Path(__file__).parent
COMPOSITES={'MP2','B97-3c','HF-3c','PBEh-3c','B3LYP/SVP','r2SCAN-3c','GFN2-xTB','PM6-D3H4X','PM7'}
DOUBLE_HYBRIDS={'B2PLYP','B2GP-PLYP','PWPB95','mPW2PLYP','PBE0-DH','revDOD-PBEP86','revDSD-BLYP','revDSD-PBEP86','revDSD-PBEPBE'}


def check(pdf,converter):
    data=json.loads((HERE/'results.json').read_text())
    assert hashlib.sha256(pdf.read_bytes()).hexdigest()==data['source_sha256']
    text=subprocess.check_output([converter,'-raw',str(pdf),'-'],text=True).replace('\f','\n')
    table=text.split('Table S12: Reference reactions energies')[1].split('Table S13: Statistical evaluation')[0]
    errors={i:{} for i in range(1,62)}
    for block in re.split('^reaction$',table,flags=re.M)[1:]:
        headings,body=block.split('\n1 -40.05',1)
        names=[line[1:].replace(' ','') for line in headings.splitlines() if line.startswith('∆')][1:]
        for line in ('1 -40.05'+body).splitlines():
            if re.match(r'^\d+ -?\d+\.\d+ ',line):
                idx,ref,*values=line.split()
                assert len(names)==len(values)
                for name,v in zip(names,values):
                    r=errors[int(idx)]
                    assert name not in r
                    val=100*Decimal(v.rstrip('*'))
                    assert val==int(val)
                    r[name]=int(val)
    assert all(set(r)==set(data['methods']) for r in errors.values())
    scale=data['weight_scale']
    for case in data['oracle']:
        pool=set(data['methods'])
        if case['pool']=='D3/D4 double hybrids':
            pool={name+'-'+d for name in DOUBLE_HYBRIDS for d in ('D3','D4')}
        elif case['pool']=='all primary DFAs':
            pool-=COMPOSITES
        assert len(pool)==case['methods']
        rx=case['reactions']
        assert rx==(list(range(1,62)) if case['panel']=='all' else data['cohorts']['3d_reactions'])
        weights=case['weights']
        assert set(weights)<=pool and sum(weights.values())==scale and min(weights.values())>=0
        outcome=case['certificate']
        v=outcome['dual']
        assert len(v)==len(rx) and all(abs(x)<=scale for x in v)
        lower=min(sum(z*errors[i][m] for z,i in zip(v,rx)) for m in pool)
        upper=sum(abs(sum(w*errors[i][m] for m,w in weights.items())) for i in rx)
        den=scale*len(rx)*100
        assert (lower,upper,den)==(outcome['lower_numerator'],outcome['upper_numerator'],outcome['denominator'])
        assert 0 <= upper-lower <= den//1000000
    for row in data['transfer']:
        w=row['weights']
        assert set(row['test']).isdisjoint(row['train']) and sum(w.values())==scale and min(w.values())>=0
        vals=[sum(x*errors[i][m] for m,x in w.items())/(100*scale) for i in row['test']]
        assert all(abs(v-a)<1e-12 for v,a in zip(vals,row['errors']))
        assert abs(sum(map(abs,vals))/len(vals)-row['mae'])<1e-12
    print('Verified 6 bounds and 8 transfer evaluations against 5,917 raw table cells.')

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('pdf',type=Path)
    parser.add_argument('--pdftotext',default='pdftotext')
    args=parser.parse_args()
    check(args.pdf,args.pdftotext)
