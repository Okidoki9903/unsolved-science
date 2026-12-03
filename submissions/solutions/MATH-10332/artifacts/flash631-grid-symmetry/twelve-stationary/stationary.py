"""Exact polynomial model of the asymmetric 12-cell active branch."""

FULL_DIM = 11
FACE = (1,2,3,4,9,10)
ACTIVE = (1,2,3,4,-5)
SIGNED = (-5,-4,-3,-2,-1,1,2,3,4)


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


def spin_forms():
    e = [[int(j==i) for j in range(FULL_DIM)] for i in range(5)]+[[-1]*5+[0]*6]
    y = [[int(j==i+5) for j in range(FULL_DIM)] for i in range(6)]
    forward = [[a+b for a,b in zip(E,Y)] for E,Y in zip(e,y)]
    back = [[a-b for a,b in zip(E,Y)] for E,Y in zip(e,y)]
    return forward+back[::-1]


def coefficients(shift):
    s = spin_forms()
    H = [[0]*FULL_DIM for _ in range(FULL_DIM)]
    b = [0]*FULL_DIM
    c = 12-abs(shift)
    for i,a in enumerate(s):
        j = i+shift
        if not 0 <= j < 12:
            continue
        z = s[j]
        for k in range(FULL_DIM):
            b[k] += a[k]-z[k]
            for l in range(FULL_DIM):
                H[k][l] -= a[k]*z[l]+a[l]*z[k]
    return c,b,H


FULL = {d:coefficients(d) for d in range(-11,12)}


def restricted(d):
    c,b,H = FULL[d]
    if H[0][0]%2:
        raise ValueError('nonintegral constant')
    return c-b[0]+H[0][0]//2, [b[i]-H[i][0] for i in FACE], [[H[i][j] for j in FACE] for i in FACE]


G = [restricted(d) for d in ACTIVE]


def affine_gradient(g,x):
    _, b,H = g
    return [a+dot(row,x) for a,row in zip(b,H)]


def quadratic(g,x):
    c,b,H = g
    return c+dot(b,x)+dot(x,[dot(row,x) for row in H])/2


def system(z):
    x,t,w = z[:6],z[6],z[7:]
    gradients = [affine_gradient(g,x) for g in G]
    return [quadratic(g,x)-t for g in G]+[dot(w,row) for row in zip(*gradients)]+[sum(w)-1]


def hessian(w):
    return [[sum(t*g[2][i][j] for t,g in zip(w,G)) for j in range(6)] for i in range(6)]


def jacobian(z):
    x,w = z[:6],z[7:]
    grads = [affine_gradient(g,x) for g in G]
    return ([g+[-1]+[0]*5 for g in grads]+
            [h+[0]+list(r) for h,r in zip(hessian(w),zip(*grads))]+[[0]*7+[1]*5])


def full_point(x):
    return [-1,*x[:4],0,0,0,0,*x[4:]]


def full_kkt(z,first_difference=0):
    x,w = full_point(z[:6]),z[7:]
    grads = [affine_gradient(FULL[d],x) for d in ACTIVE]
    for k,d in enumerate(ACTIVE[:4]):
        other = affine_gradient(FULL[-d],x)
        grads[k] = [(a+b)/2 for a,b in zip(grads[k],other)]
    base = [dot(w,components) for components in zip(*grads)]
    differences = [first_difference,(base[7]-base[6])/2,(base[8]-base[7])/2,-base[8]/2]
    signed = {}
    for d,total,val in zip(ACTIVE[:4],w,differences):
        signed[d],signed[-d] = (total+val)/2,(total-val)/2
    signed[-5] = w[-1]
    edge = base[5]+2*sum(differences)
    return signed, [(base[0]+edge)/2,(base[0]-edge)/2]


def actual_heights(x):
    return [(1+dot(s,x))/2 for s in spin_forms()]


if __name__ == '__main__':
    import os
    for variable in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','NUMEXPR_NUM_THREADS'):
        os.environ[variable] = '1'
    import numpy as np
    from scipy.optimize import root

    x = np.array([-.24269611,-.05642389,.10313086,.38281177,-.05975557,.14187908])
    A = np.asarray([affine_gradient(g,x)+[1] for g in G]).T
    multipliers = np.linalg.lstsq(A,[0]*6+[1],rcond=None)[0]
    fit = root(system,np.r_[x,.382214139910348*24,multipliers],jac=jacobian,tol=1e-11)
    np.set_printoptions(precision=16)
    print(fit.success, np.max(np.abs(system(fit.x))), fit.x)
    lam, edges = full_kkt(fit.x)
    print(lam, edges)
    grads = np.array(jacobian(fit.x)[:5])[:,:6]
    _,_,V = np.linalg.svd((grads[1:]-grads[:1]))
    transform = V[-2:,:].T
    print('tangent Hessian', np.linalg.eigvalsh(transform.T@np.array(hessian(fit.x[7:]))@transform))
