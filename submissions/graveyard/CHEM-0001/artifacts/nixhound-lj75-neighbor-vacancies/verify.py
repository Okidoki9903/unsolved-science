"""Independent integer interval evaluation and pair-distance matching."""
import argparse
from collections import Counter
import csv
from decimal import Decimal as D, localcontext
import itertools
import json
import math
from pathlib import Path
import subprocess
import sys
import tempfile

SCALE = 10**30
N = 75
CUTOFF = D('-397.492331')
RADIUS = D('0.000006')


def integer_check(coords):
    rows = [list(map(D, row)) for row in coords]
    assert len(rows) == N and all(len(row)==3 for row in rows)
    unit = 10**max(-a.as_tuple().exponent for row in rows for a in row)
    x = [[int(a*unit) for a in row] for row in rows]
    low = high = 0
    grad_lo = [[0]*3 for _ in rows]
    grad_hi = [[0]*3 for _ in rows]
    smallest = None
    scale6 = unit**6
    for i,j in itertools.combinations(range(N),2):
        delta = [a-b for a,b in zip(x[i],x[j])]
        d2 = sum(t*t for t in delta)
        assert d2 > 0
        smallest = d2 if smallest is None else min(d2, smallest)
        den = d2**3
        pair_num = 4*scale6*(scale6-den)*SCALE
        pair_den = den**2
        low += pair_num//pair_den
        high += -((-pair_num)//pair_den)
        prefactor = 24*unit*scale6*(den-2*scale6)*SCALE
        for k,t in enumerate(delta):
            num, denom = prefactor*t, d2*pair_den
            lo, hi = num//denom, -((-num)//denom)
            grad_lo[i][k] += lo
            grad_hi[i][k] += hi
            grad_lo[j][k] -= hi
            grad_hi[j][k] -= lo
    max_grad = D(max(abs(t) for table in (grad_lo,grad_hi) for row in table for t in row))/SCALE
    lo, hi = D(low)/SCALE, D(high)/SCALE
    result = dict(energy_interval=[str(lo),str(hi)], max_abs_gradient_upper=str(max_grad),
                  minimum_pair_distance_approximate=math.sqrt(smallest)/unit)
    # Pair Hessian >= -12 I at r >= 1.05. See README for the derivation.
    if D(smallest) >= (unit*(D('1.05')+2*RADIUS))**2:
        bound = lo - 15*max_grad*RADIUS - 6*N*RADIUS**2
        result.update(ball_radius=str(RADIUS), ball_energy_lower_bound=str(bound),
                      ball_entirely_above_catalog_cutoff=bound>CUTOFF)
    return result


def distance_matrix(coords):
    return [[math.dist(p,q) for q in coords] for p in coords]


def match(a,b,tol=2e-5):
    """Find an atom bijection preserving all 2775 distances within tol, including reflections."""
    n = len(a)
    anchors = [0]
    # Choose separated landmarks. The full pairwise test verifies the resulting bijection.
    for _ in range(3):
        anchors.append(max(range(n),key=lambda j:min(a[j][i] for i in anchors)))
    def search(mapping):
        if len(mapping) < len(anchors):
            idx = anchors[len(mapping)]
            for j in range(n):
                if j not in mapping and all(abs(a[idx][i]-b[j][k])<tol for i,k in zip(anchors,mapping)):
                    found = search(mapping+[j])
                    if found is not None:
                        return found
            return None
        perm = []
        for i in range(n):
            candidates = [j for j in range(n) if all(abs(a[i][u]-b[j][v])<tol for u,v in zip(anchors,mapping))]
            if len(candidates)!=1:
                return None
            perm.append(candidates[0])
        if len(set(perm))!=n:
            return None
        error = max(abs(a[i][j]-b[perm[i]][perm[j]]) for i,j in itertools.combinations(range(n),2))
        return error if error <= tol else None
    return search([])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--inputs', type=Path, required=True, help='directory of CCD coordinate files')
    parser.add_argument('--out',type=Path,required=True,help='directory produced by search.py')
    parser.add_argument('--catalog',type=Path,help='optional path to the catalog checkout')
    args = parser.parse_args()
    records = json.loads((args.out/'structures.json').read_text(),parse_float=str)
    for label in ('75','75i'):
        coords = [s.split() for s in (args.inputs/f'{label}.txt').read_text().splitlines() if s.strip()]
        records['archived_'+label] = {'coordinates':coords}
    matrices = {k:distance_matrix([list(map(float,row)) for row in v['coordinates']]) for k,v in records.items()}
    checks = {}
    for k,v in records.items():
        check = integer_check(v['coordinates'])
        e = D(check['energy_interval'][0])
        if 'energy' in v:
            assert abs(e - D(v['energy'])) < D('1e-10')
        for label in ('75','75i'):
            name = 'reference_'+label
            if abs(e-D(records[name]['energy'])) < D('0.000001'):
                error = match(matrices[k],matrices[name])
                if error is not None:
                    check['matched_reference'] = label
                    check['max_distance_error_under_atom_bijection'] = error
        checks[k] = check
    assert [checks[k].get('matched_reference') for k in ('LJ76_vacancy','LJ77_vacancy','LJ74_adatom')] == ['75','75','75i']
    counts = Counter()
    with (args.out/'trials.csv').open() as f:
        for row in csv.DictReader(f):
            for label in ('75','75i'):
                if abs(D(row['energy'])-D(records['reference_'+label]['energy'])) < D('1e-5'):
                    counts[row['family']+':'+label] += 1
    result = {'threshold':str(CUTOFF),'checks':checks,'trial_reference_energy_matches_at_1e-5':dict(counts)}
    if args.catalog is not None:
        payload = {'summary':'Neighboring-size cluster search, LJ75 coordinates, known decahedral result.',
                   'coordinates':[[float(v) for v in row] for row in records['LJ76_vacancy']['coordinates']],
                   'sigma':1,'epsilon':1,'record_threshold':float(CUTOFF)}
        with tempfile.TemporaryDirectory() as tmp:
            inp = Path(tmp)/'cluster.json'
            inp.write_text(json.dumps(payload))
            cmd = [sys.executable,str(args.catalog.resolve()/'verifiers/runner.py'),'--problem-id','CHEM-0001',
                   '--submission-dir',str(inp),'--backend','local']
            proc = subprocess.run(cmd,text=True,capture_output=True)
            if proc.returncode not in (0,1) or not proc.stdout:
                raise RuntimeError(proc.stderr or proc.stdout)
            result['catalog_runner'] = json.loads(proc.stdout)
            assert result['catalog_runner']['verification']['record_threshold']==float(CUTOFF)
            assert result['catalog_runner']['verification']['metric_value']==round(float(records['LJ76_vacancy']['energy']),8)
    (args.out/'verification.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({k:v['energy_interval'][0] for k,v in checks.items()},indent=2))


if __name__ == '__main__':
    with localcontext() as context:
        context.prec = 100
        main()
