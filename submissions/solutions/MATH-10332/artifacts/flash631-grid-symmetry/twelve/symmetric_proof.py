"""Exact RLT-SDP certificates for a lower bound on symmetric 12-cell profiles."""

from argparse import ArgumentParser
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
import json
import os
from pathlib import Path
from time import process_time

for name in ('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','NUMEXPR_NUM_THREADS','OMP_NUM_THREADS'):
    os.environ[name] = '1'

N, WIDTH = 6, 12
BOX, UNIT = 10**6, 10**12
TARGET = F(38221415,10**8)
ROOT = ((0,BOX),)+((-BOX,BOX),)*(N-1)
HERE = Path(__file__).resolve().parent


def require(ok, message):
    if not ok:
        raise ValueError(message)


T = (1,0,0,0,0,0)
E = tuple(tuple(int(i == j) for j in range(N)) for i in range(1,N))+((0,-1,-1,-1,-1,-1),)
FULL = E+E[::-1]


def pair(u,v):
    return tuple(tuple(F(u[i]*v[j]+u[j]*v[i],2) for j in range(N)) for i in range(N))


def matrix_sum(*terms):
    return tuple(tuple(sum(w*m[i][j] for w,m in terms) for j in range(N)) for i in range(N))


T2 = pair(T,T)
LAGS = tuple(matrix_sum((WIDTH-d,T2),*((-1,pair(a,b)) for a,b in zip(FULL,FULL[d:]))) for d in range(WIDTH))
PADDING = matrix_sum((-N,T2),*((1,pair(x,x)) for x in E))


@lru_cache(maxsize=None)
def products(box):
    forms = [T]
    for e,(lo,hi) in zip(E,box):
        forms.append(tuple(v-F(lo,BOX)*a for v,a in zip(e,T)))
        forms.append(tuple(F(hi,BOX)*a-v for v,a in zip(e,T)))
    return tuple(pair(forms[i],forms[j]) for i,j in combinations(range(len(forms)),2))


def positive(m):
    m = [list(row) for row in m]
    for k in range(N):
        pivot = m[k][k]
        require(pivot > 0,'nonpositive rational pivot')
        for i in range(k+1,N):
            for j in range(i,N):
                m[i][j] -= m[k][i]*m[k][j]/pivot


def check_leaf(box,cert,target=TARGET):
    w = cert['lags']
    multipliers = cert['products']
    pad = cert['padding']
    forms = products(box)
    require(len(w) == WIDTH and sum(w)>0 and type(pad) is int and pad>=0, 'malformed lag weights')
    require(all(type(x) is int and x>=0 for x in w), 'negative lag weight')
    require(len({j for j,_ in multipliers}) == len(multipliers) and
            all(type(j) is int and 0 <= j < len(forms) and type(x) is int and x>0 for j,x in multipliers),
            'invalid product multipliers')
    m = matrix_sum((-4*N*target,T2),(F(pad,UNIT),PADDING),
                   *((F(x,sum(w)),a) for x,a in zip(w,LAGS) if x),
                   *((-F(x,UNIT),forms[j]) for j,x in multipliers))
    positive(m)


def fit(box,target):
    import numpy as np
    from cvxopt import matrix, solvers

    forms = products(box)
    # The conic slack is Σw_d Q_d−Σr_ij G_i G_j−h T².
    ma = [np.ravel(-np.array(a,dtype=float),order='F') for a in LAGS]
    ma += [np.ravel(np.array(a,dtype=float),order='F') for a in forms]
    ma += [np.ravel(np.array(T2,dtype=float),order='F')]
    count = len(ma)
    all_positive = -np.eye(count)[:-1]
    obj = np.r_[np.zeros(count-1),-1.]
    normalize = np.r_[np.ones(WIDTH),np.zeros(count-WIDTH)]
    solvers.options.update(show_progress=False,maxiters=80,abstol=3e-9,reltol=3e-9,feastol=3e-9)
    s = solvers.sdp(matrix(obj),Gl=matrix(all_positive),hl=matrix(0.,(count-1,1)),
                     Gs=[matrix(np.column_stack(ma))],hs=[matrix(0.,(N,N))],
                     A=matrix(normalize.reshape(1,-1)),b=matrix([1.]))
    if s['x'] is None:
        return None,None,None
    x = np.asarray(s['x']).ravel()
    observed = float(x[-1]/(4*N))
    weights = [max(0,round(float(y)*UNIT)) for y in x[:-1]]
    cert = dict(lags=weights[:WIDTH],products=[(i,y) for i,y in enumerate(weights[WIDTH:]) if y])
    for margin in (10,100,1000,10000,100000):
        cert['padding'] = margin
        try:
            check_leaf(box,cert,target)
            return observed,cert,None
        except ValueError:
            continue
    z = None if s['zs'] is None else np.asarray(s['zs'][0])
    return observed,None,z


def choose_split(box,moment):
    if moment is None or moment[0,0] <= 0:
        j = max(range(N),key=lambda j:box[j][1]-box[j][0])
        return j,sum(box[j])//2
    import numpy as np
    A = np.array(E)
    means = (A@moment[:,0])/moment[0,0]
    variances = np.diag(A@moment@A.T)/moment[0,0]-means**2
    j = max(range(N),key=lambda i: min(variances[i], ((box[i][1]-box[i][0])/BOX)**2/4))
    lo,hi = box[j]
    proposal = round(means[j]*BOX)
    middle = max((3*lo+hi)//4,min(proposal,(lo+3*hi)//4))
    return j,middle


def generate(limit,depth_limit,target):
    visited = 0
    start = process_time()

    def visit(box,depth):
        nonlocal visited
        if visited >= limit or process_time()-start > 55:
            return dict(status='UNKNOWN', reason='budget')
        visited += 1
        try:
            approx,cert,moment = fit(box,target)
        except (ArithmeticError,ValueError) as error:
            approx,cert,moment = None,None,None
            print(f'fit exception at depth {depth}: {error}',flush=True)
        print('node',visited,'depth',depth,'bound',approx,'exact',cert is not None,flush=True)
        if cert:
            return dict(status='CERTIFIED',data=cert)
        j, middle = choose_split(box,moment)
        if depth >= depth_limit or not box[j][0] < middle < box[j][1]:
            return dict(status='UNKNOWN', reason='depth limit', floatBound=approx)
        left = box[:j]+((box[j][0],middle),)+box[j+1:]
        right = box[:j]+((middle,box[j][1]),)+box[j+1:]
        return dict(status='SPLIT',index=j,step=middle,floatBound=approx,
                    left=visit(left,depth+1),right=visit(right,depth+1))

    tree = visit(ROOT,0)
    return dict(target=str(target),nodes=visited,seconds=round(process_time()-start,4),tree=tree)


def verify_tree(data):
    target = F(data['target'])
    require(0 < target <= 1, 'invalid numerical lower level')
    counts = dict(CERTIFIED=0,UNKNOWN=0,SPLIT=0)

    def walk(tree,box):
        status = tree['status']
        counts[status] += 1
        if status == 'CERTIFIED':
            check_leaf(box,tree['data'],target)
        elif status == 'SPLIT':
            j,middle = tree['index'],tree['step']
            require(type(j) is int and 0 <= j < N and type(middle) is int and
                    box[j][0] < middle < box[j][1], 'bad subdivision')
            walk(tree['left'],box[:j]+((box[j][0],middle),)+box[j+1:])
            walk(tree['right'],box[:j]+((middle,box[j][1]),)+box[j+1:])
    walk(data['tree'],ROOT)
    if counts['UNKNOWN'] == 0:
        require(counts['CERTIFIED'] == counts['SPLIT']+1 and
                counts['CERTIFIED']+counts['SPLIT'] == data['nodes'], 'complete tree inventory mismatch')
    return dict(**counts,target=str(target),globalSymmetric=counts['UNKNOWN']==0)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--generate',action='store_true')
    parser.add_argument('--nodes',type=int,default=40)
    parser.add_argument('--depth',type=int,default=12)
    parser.add_argument('--target',type=F,default=TARGET)
    parser.add_argument('--file',type=Path,default=HERE/'symmetric-certificate.json')
    args = parser.parse_args()
    if args.generate:
        result = generate(args.nodes,args.depth,args.target)
        args.file.write_text(json.dumps(result,separators=(',',':'))+'\n',encoding='utf-8')
    else:
        result = json.loads(args.file.read_bytes())
    print(json.dumps(verify_tree(result),separators=(',',':')))
