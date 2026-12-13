"""Exact quartic bound for the centered second moment of an overlap profile."""
import json
from fractions import Fraction as F
from math import lcm


def lower(cap, spatial=512, centroids=256):
    # W=min(cap,2-|t|). Include both kinks in the spatial subdivision.
    L=lcm(spatial,cap.denominator)
    upper=int(L*cap)
    points=sorted(set(range(-2*L,2*L+1,L//spatial))|{upper-2*L,2*L-upper})
    weight=[min(upper,2*L-abs(t)) for t in points]
    coefficients=[0]*len(points)
    for i in range(len(points)-1):
        length=points[i+1]-points[i]
        # 6*L^2 times the integral of W times each local linear basis function.
        coefficients[i]+=length*(2*weight[i]+weight[i+1])
        coefficients[i+1]+=length*(weight[i]+2*weight[i+1])
    J=centroids
    fixed=[J*(100*t**4-469*t*t*L*L+486*L**4) for t in points]
    linear=[630*t*L**3-200*t**3*L for t in points]
    denominator=600*J*L**6
    c=F(391,200)
    minima=[]
    for j in range(J+1):
        # [q_h]_+ at h=j/J, times the exact integrating coefficients.
        area=sum(w*max(0,a+j*b) for a,b,w in zip(fixed,linear,coefficients))
        minima.append(F(14,5)+c*F(j,J)**2-F(area,denominator))
    spatial_error=F(619,400*spatial**2)*(4*cap-cap**2)
    centroid_error=c/(4*J**2)
    return min(minima)-spatial_error-centroid_error


if __name__=='__main__':
    radius=F(31,25)
    slope=2*(radius**5/5-F(469,300)*radius**3+F(486,100)*radius)
    if radius>2-F('0.3815') or slope<=F(29,4):
        raise ArithmeticError('central interval or tradeoff coefficient')
    rows=[]
    for U,delta in [('0.38086','0.0278'),('0.380927','0.0263'),('0.3815','0')]:
        d=lower(F(U))
        if d<=6*F(delta)**2:
            raise ArithmeticError(f'claimed bound failed at cap {U}')
        rows.append({'cap':U,'sixESquaredLower':str(d),'absoluteEGreaterThan':delta})
    print(json.dumps({'caps':rows,'tradeoffSlopeLower':str(slope)}))
