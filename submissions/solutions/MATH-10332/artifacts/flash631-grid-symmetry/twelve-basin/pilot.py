"""One-thread numerical proposal for the quantitative certificate."""

import json
import os
from pathlib import Path
import sys

for variable in ('OPENBLAS_NUM_THREADS', 'OMP_NUM_THREADS', 'MKL_NUM_THREADS', 'NUMEXPR_NUM_THREADS'):
    os.environ[variable] = '1'

import numpy as np
from scipy.optimize import minimize

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'twelve-stationary'))
from stationary import ACTIVE, FULL, SIGNED, affine_gradient, full_kkt, full_point
from verify_basin import action_rows


def model():
    record = json.loads((HERE.parent / 'twelve-stationary' / 'branch-root.json').read_bytes())
    root = [float(v / record['scale']) for v in record['center']]
    x = full_point(root[:6])
    lam, rho = full_kkt(root)
    weights = np.array([lam[d] for d in SIGNED] + rho)
    rim = np.eye(11)[0] + np.array([[1],[-1]]) * np.eye(11)[5]
    gradients = np.vstack([[affine_gradient(FULL[d],x) for d in SIGNED],rim])
    halves = np.array([np.array(FULL[d][2])/2 for d in SIGNED]+[np.zeros((11,11))]*2)
    action = np.array(action_rows(),dtype=float)
    norm = action @ gradients
    transform = np.round(np.vstack([norm,np.eye(11)[9:]]) * 10**6) / 10**6
    back = np.linalg.inv(transform)
    base = back.T @ np.einsum('i,ijk->jk',weights,halves) @ back
    cubics = np.array([back.T @ block @ back for block in np.einsum('ai,ijk->ajk',action[:4],halves)])
    return transform, back, base, cubics, weights, action, norm


def slopes_for(base, safe, cross):
    correction = safe * np.eye(9)
    if cross:
        correction -= base[:9,:9]
    return np.column_stack([correction,-2*base[:9,9:] if cross else np.zeros((9,2))])


def limits(transform, back, base, cubics, weights, action, norm, slopes, decay):
    actual = norm @ back
    quad = base + (actual.T @ slopes + slopes.T @ actual)/2
    if np.linalg.eigvalsh(quad)[0] <= 0:
        return None
    eig, V = np.linalg.eigh(quad)
    P = V @ np.diag(1/np.sqrt(eig)) @ V.T
    cubic_size = np.array([np.max(np.abs(np.linalg.eigvalsh(P @ H @ P))) for H in cubics])
    # Use direct linear-form ceilings for positivity and the normalized spectral triangle bound.
    weight_slopes = action.T @ slopes
    budget = np.vstack([np.abs(weight_slopes) / weights[:,None],(cubic_size @ np.abs(slopes[:4]))[None,:]])
    scale = 1.0 - decay
    cube_r = scale / np.max(np.sum(np.vstack([np.abs(weight_slopes @ transform) / weights[:,None], (cubic_size @ np.abs(slopes[:4] @ transform))[None,:]]),axis=1))
    init = np.array([1 / max(np.max(budget[:,i]),1) for i in range(11)])/12
    answer = minimize(lambda z:-np.sum(z),np.log(init),method='SLSQP',
                      constraints={'type':'ineq','fun':lambda z: scale-budget@np.exp(z)},
                      bounds=[(-30,-.5)]*11, options={'maxiter':80,'ftol':1e-10})
    widths = np.exp(answer.x)
    return cube_r, widths, np.sum(answer.x), eig[0], budget


def main():
    transform, back, base, cubics, weights, action, norm = model()
    options = []
    for cross in (True,False):
        for safe in (0.25,0.5,1,2,3,4,6,8,10,12,16,24,32,48,64,96,128):
            slopes = slopes_for(base,safe,cross)
            stats = limits(transform,back,base,cubics,weights,action,norm,slopes,.2)
            if stats is None:
                continue
            cube,widths,vol,eig,_ = stats
            options.append((cube,vol,cross,safe,widths,slopes))
            print(cross,safe,round(cube,9), round(vol,4),round(eig,5), np.round(widths,6).tolist())
    print('cube',max(options,key=lambda r:r[0])[:5]); print('tilted',max(options,key=lambda r:r[1])[:5])
    den = 10**6
    integer = lambda raw: np.round(raw * den).astype(int).tolist()
    proposals = {'cube': {'radius': 299, 'slopes': integer(slopes_for(base,1,True))},
                 'tilted': {'halfwidths': [900,1080,1140,1200,30000,87600,81600,39600,33600,2000000,2000000],
                            'slopes': integer(slopes_for(base,4,False))}}
    data = {'denominator':den,'transform':integer(transform),'proposals':proposals}
    (HERE / 'basin.json').write_text(json.dumps(data, separators=(',',':'))+'\n',encoding='utf-8')


if __name__ == '__main__':
    main()
