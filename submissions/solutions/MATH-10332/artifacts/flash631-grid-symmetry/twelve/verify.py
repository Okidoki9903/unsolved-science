"""Replay the 12-cell comparisons and rational branch certificates."""

from copy import deepcopy
from fractions import Fraction as F
import json
from pathlib import Path
from random import Random

from fit import replay
from symmetric_proof import LAGS, ROOT, products, verify_tree
from weighted_branch import verify as verify_weighted

HERE = Path(__file__).resolve().parent


def require(ok, message):
    if not ok:
        raise ValueError(message)


def quadratic(M,x):
    return sum(a*b*v for a,row in zip(x,M) for b,v in zip(x,row))


def literal_controls():
    rng = Random(12006)
    comparisons, polynomial_tests = 0,0
    for _ in range(120):
        half = [rng.randint(0,200) for _ in range(5)]
        half.append(600-sum(half))
        if not 0 <= half[-1] <= 200:
            continue
        if half[0]<100:
            half = [200-v for v in half]
        a = half+half[::-1]
        spins = [F(v,100)-1 for v in half]
        h = [F(1),*spins[:5]]
        _,direct = replay(a,200)
        for d,M in enumerate(LAGS):
            require(quadratic(M,h) == F(direct[d],10000) == F(direct[-d],10000), 'signed lag polynomial mismatch')
            comparisons += 1
        terms = [F(1)]
        for i,e in enumerate(spins):
            terms += [e-(0 if i==0 else -1),1-e]
        oracle = [a*b for j,a in enumerate(terms) for b in terms[j+1:]]
        for M,value in zip(products(ROOT),oracle):
            require(quadratic(M,h) == value and value>=0,'box multiplier mismatch')
            polynomial_tests += 1
    return comparisons,polynomial_tests


def negative_controls(tight, candidate, scale):
    failed = 0
    dirty = deepcopy(tight)
    dirty['target'] = '1/2'
    sloppy = deepcopy(tight)
    sloppy['tree']['step'] = ROOT[sloppy['tree']['index']][0]
    rejected = list(candidate)
    rejected[0] += 1
    for decide in (lambda:verify_tree(dirty),lambda:verify_tree(sloppy),lambda:replay(rejected,scale)):
        try:
            decide()
        except ValueError:
            failed += 1
        else:
            raise ValueError('tampered object passed')
    partial = deepcopy(tight)
    partial['tree']['right'] = {'status':'UNKNOWN'}
    require(not verify_tree(partial)['globalSymmetric'],'missing half of the cover counted as global')
    return failed+1


if __name__ == '__main__':
    fits = [json.loads(row) for row in (HERE/'fits.jsonl').read_bytes().splitlines()]
    require(len(fits)==2 and not fits[0]['symmetric'] and fits[1]['symmetric'],'fit scope')
    points = [row['champions'][0]['profile'] for row in fits]
    scores = []
    for fit,p in zip(fits,points):
        upper,lags = replay(p,fit['scale'])
        require(upper == F(fit['champions'][0]['peak']),'archived peak differs')
        require((p == p[::-1]) == fit['symmetric'],'archived witness reflection mismatch')
        scores.append(dict(symmetric=fit['symmetric'],peak=str(upper),decimal=float(upper),
                           exactMaximizers=[d for d,v in lags.items() if v==max(lags.values())]))
    lower = []
    for name in ('symmetric-certificate.json','symmetric-tight.json'):
        cert = json.loads((HERE/name).read_bytes())
        stats = verify_tree(cert)
        require(stats['globalSymmetric'],'open symmetric boxes')
        lower.append(stats)
    best = max(F(row['target']) for row in lower)
    arbitrary,symmetric = [F(p['peak']) for p in scores]
    require(arbitrary < best <= symmetric,'no certified separator between the upper bounds')
    weighted = verify_weighted(json.loads((HERE/'weighted-certificate.json').read_bytes()),arbitrary)
    lags,products_count = literal_controls()
    print(json.dumps(dict(upperWitnesses=scores,symmetricCovers=lower,symmetricBracket=[str(best),str(symmetric)],
                          strictAsymmetryGap=str(best-arbitrary),oddNormSquaredLower=str(12*(best-arbitrary)),
                          unrestrictedLocalization=weighted,
                          literalLagComparisons=lags,literalProductComparisons=products_count,
                          rejectedCorruptions=negative_controls(cert,points[0],fits[0]['scale'])),separators=(',',':')))
