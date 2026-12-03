"""Replay the quantitative 12-cell basin certificate using exact rationals."""

from fractions import Fraction as F
from itertools import product
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
STATIONARY = HERE.parent / 'twelve-stationary'
sys.path.insert(0, str(STATIONARY))
from stationary import ACTIVE, FULL, SIGNED, actual_heights, affine_gradient, dot, full_kkt, full_point
from verify_branch import I, grid_decimal, literal_lags, require, solve, verify


DIM = 11
UNIT = [[int(i==j) for j in range(DIM)] for i in range(DIM)]
ROOT = STATIONARY / 'branch-root.json'


def action_rows():
    """Lag-gap coefficients, followed by coefficients of the positive rim slacks."""
    rows = [[F(0) for _ in range(DIM)] for _ in range(9)]
    for i,d in enumerate(ACTIVE[1:]):
        rows[i][SIGNED.index(d)] = F(1)
        rows[i][SIGNED.index(1)] = F(-1)
    for i,d in enumerate((2,3,4),4):
        for j,w in ((d,1),(-d,-1),(d-1,-1),(1-d,1)):
            rows[i][SIGNED.index(j)] = F(w,4)
    rows[7][9] = rows[8][10] = F(1)
    require(all(sum(row[:9])==0 for row in rows),'slope changes the total lag weight')
    return rows


def multiply(A,B):
    return [[dot(row,col) for col in zip(*B)] for row in A]


def combine(weights,family):
    return [[dot(weights,entries) for entries in zip(*rows)] for rows in zip(*family)]


def congruence(A,T):
    return multiply(list(zip(*T)),multiply(A,T))


def enclosed_matrix(A):
    """Round interval entries and find an exact scalar spectral error bound."""
    den = 10**24
    center = [[F(round((a.lo+a.hi)*den/2),den) for a in row] for row in A]
    require(center==list(map(list,zip(*center))), 'asymmetric quadratic midpoint')
    error = [[max(abs(a.lo-b),abs(a.hi-b)) for a,b in zip(row,m)] for row,m in zip(A,center)]
    return center,max(map(sum,error))


def positive_pivots(A):
    """Exact Schur complements in the supplied coordinate order."""
    pivots = []
    for j in range(DIM):
        value = A[j][j]
        require(value>0,'a cubic corner has a nonpositive Schur pivot')
        pivots.append(value)
        for i in range(j+1,DIM):
            for k in range(i,DIM):
                A[i][k] -= A[j][i]*A[j][k]/value
    return pivots


def setup(record,transform):
    center = [F(v,record['scale']) for v in record['center']]
    radius = F(1,record['radiusDenominator'])
    z = [I(v-radius,v+radius) for v in center]
    x = full_point(z[:6])
    lag,rim = full_kkt(z)
    weights = [lag[d] for d in SIGNED]+rim
    gradients = [affine_gradient(FULL[d],x) for d in SIGNED]+[
        [I(a+b) for a,b in zip(UNIT[0],UNIT[5])],
        [I(a-b) for a,b in zip(UNIT[0],UNIT[5])]]
    halves = [[[F(x,2) for x in row] for row in FULL[d][2]] for d in SIGNED]
    halves += [[[F(0) for _ in range(DIM)] for _ in range(DIM)] for _ in range(2)]
    back = list(zip(*(solve(transform,col)[0] for col in UNIT)))
    require(multiply(transform,back)==UNIT,'bad exact coordinate inverse')
    actions = action_rows()
    action_gradients = multiply(multiply(actions,gradients),back)
    base = congruence(combine(weights,halves),back)
    cubic = [congruence(combine(row,halves),back) for row in actions]
    require(all(all(a==0 for a in row) for block in cubic[4:] for row in block),
            'an allegedly affine action has a quadratic part')
    return weights,actions,action_gradients,base,cubic[:4],max(sum(map(abs,row)) for row in back)


def check_region(data,name,model,transform,den):
    weights,actions,action_gradients,base,cubics,inverse_bound = model
    slopes = [[F(v,den) for v in row] for row in data['slopes']]
    weight_slopes = multiply(list(zip(*actions)),slopes)
    if name == 'cube':
        widths = [F(data['radius'],den)]*DIM
        slope_rows = multiply(slopes,transform)
        weight_rows = multiply(weight_slopes,transform)
    else:
        widths = [F(v,den) for v in data['halfwidths']]
        slope_rows = slopes
        weight_rows = weight_slopes
    require(all(v>0 for v in widths),'nonpositive halfwidth')
    def bound(row):
        return dot(list(map(abs,row)),widths)
    # Rim coefficients enter with the opposite sign, which does not affect this bound.
    min_weight = min(value.lo-bound(row) for value,row in zip(weights,weight_rows))
    require(min_weight>0,'a multiplier may be nonpositive in the region')
    radii = list(map(bound,slope_rows[:4]))
    correction = multiply(list(zip(*action_gradients)),slopes)
    A = [[base[i][j]+(correction[i][j]+correction[j][i])/2 for j in range(DIM)] for i in range(DIM)]
    midpoint,error = enclosed_matrix(A)
    curvature = F(1,1000)
    minimum = None
    for corner in product(*[(-a,a) for a in radii]):
        change = combine(corner,cubics)
        test = [[midpoint[i][j]+change[i][j]-(error+curvature)*UNIT[i][j]
                 for j in range(DIM)] for i in range(DIM)]
        pivot = min(positive_pivots(test))
        minimum = pivot if minimum is None else min(minimum,pivot)
    return {'halfwidths': [str(v) for v in widths],
            'minMultiplier': grid_decimal(min_weight,12),
            'matrixErrorUpper': grid_decimal(error,21,True),
            'curvatureInTiltedCoordinates':str(curvature),
            'unscaledCurvatureInSupNormLower':grid_decimal(curvature/(24*inverse_bound**2),12),
            'cornerCount':16,'minimumSchurPivot':grid_decimal(minimum,12)}


def read_data():
    record = json.loads(ROOT.read_bytes())
    data = json.loads((HERE/'basin.json').read_bytes())
    den = data['denominator']
    transform = [[F(v,den) for v in row] for row in data['transform']]
    return record,data,den,transform


def covers_axis_box(box, record, data, den, transform, *, complement=False, reflection=False):
    """Accept a whole box of eleven independent profile coordinates or return None.

    Intervals must use exact endpoints in e0,...,e4,y0,...,y5 order. Reflecting
    changes the sign of the odd coordinates. Complementing changes every sign.
    First replay check_region on the same record and data.
    """
    require(len(box)==DIM and all(type(v) in (int,F) for pair in box for v in pair),
            'box needs eleven intervals with exact endpoints')
    require(all(lo<=hi for lo,hi in box),'box endpoints out of order')
    radius = F(1,record['radiusDenominator'])
    center = [F(v,record['scale']) for v in record['center'][:6]]
    root = full_point([I(v-radius,v+radius) for v in center])
    displacement = []
    for i,((lo,hi),r) in enumerate(zip(box,root)):
        if complement ^ (reflection and i>=5):
            lo,hi = -hi,-lo
        displacement.append(I(lo,hi)-r)
    def covers(intervals, widths):
        return all(-w<=v.lo and v.hi<=w for w,v in zip(widths,intervals))
    cube = F(data['proposals']['cube']['radius'],den)
    if covers(displacement,[cube]*DIM):
        return 'cube'
    widths = [F(v,den) for v in data['proposals']['tilted']['halfwidths']]
    if covers([dot(row,displacement) for row in transform],widths):
        return 'tilted'
    return None


def controls(record,data,den,transform):
    center = full_point([F(v,record['scale']) for v in record['center'][:6]])
    tiny = F(1,10**6)
    cube = [(v-tiny,v+tiny) for v in center]
    require(covers_axis_box(cube,record,data,den,transform)=='cube','oriented cube control')
    comp = [(-hi,-lo) for lo,hi in cube]
    require(covers_axis_box(comp,record,data,den,transform,complement=True)=='cube',
            'complemented cube control')
    reflected = cube[:5]+[(-hi,-lo) for lo,hi in cube[5:]]
    require(covers_axis_box(reflected,record,data,den,transform,reflection=True)=='cube',
            'reflected cube control')
    # Move in the last column of the inverse linear transform to hit only
    # the eleventh tilted coordinate, near its boundary.
    col,_ = solve(transform,UNIT[-1])
    def instance(displacement):
        point = [x+displacement*v for x,v in zip(center,col)]
        return [(v-tiny,v+tiny) for v in point]
    require(covers_axis_box(instance(F(199,100)),record,data,den,transform)=='tilted',
            'long tangent direction control')
    require(covers_axis_box(instance(F(201,100)),record,data,den,transform) is None,
            'outside tangent direction control')
    return 5


def expansion_controls(record,data,den,transform,model):
    center = [F(v,record['scale']) for v in record['center']]
    x = full_point(center[:6])
    initial_lags = literal_lags(actual_heights(x))
    lag,rim = full_kkt(center)
    _,actions,action_gradients,base,cubics,_ = model
    count = 0
    for name,data in data['proposals'].items():
        slopes = [[F(v,den) for v in row] for row in data['slopes']]
        for k in range(4):
            h = [F((3*j+k)%7-3,100000) for j in range(DIM)]
            h[0] = abs(h[5])+F(1,100000)
            fresh = literal_lags(actual_heights([a+b for a,b in zip(x,h)]))
            z = [dot(row,h) for row in transform]
            m = [dot(row,z) for row in slopes]
            shifts = [dot(col,m) for col in zip(*actions)]
            slacks = (h[0]+h[5],h[0]-h[5])
            value = sum((lag[d]+adjust)*24*(fresh[d]-initial_lags[d])
                        for d,adjust in zip(SIGNED,shifts[:9]))
            value -= dot([r-adjust for r,adjust in zip(rim,shifts[9:])],slacks)
            linear = sum(lag[d]*dot(affine_gradient(FULL[d],x),h) for d in SIGNED)-dot(rim,slacks)
            expanded = dot(z,[dot(row,z) for row in base])
            expanded += dot(m,[dot(row,z) for row in action_gradients])
            expanded += dot(m[:4],[dot(z,[dot(row,z) for row in H]) for H in cubics])
            require(expanded.lo<=value-linear<=expanded.hi,f'{name}: expansion mismatch')
            count += 1
    return count


def main():
    record,data,den,transform = read_data()
    local = verify(record)
    model = setup(record,transform)
    results = {name:check_region(proposal,name,model,transform,den)
               for name,proposal in data['proposals'].items()}
    bad = dict(data['proposals']['cube'],radius=den)
    try:
        check_region(bad,'cube',model,transform,den)
    except ValueError as exc:
        require('multiplier' in str(exc),'unexpected oversized-cube rejection')
    else:
        raise ValueError('oversized cube spuriously passed')
    print(json.dumps({'rootInterval':local['rootInterval'],'regions':results,
                      'containmentControls':controls(record,data,den,transform),
                      'expansionControls':expansion_controls(record,data,den,transform,model),
                      'oversizedCubesRejected':1},separators=(',',':')))


if __name__ == '__main__':
    main()
