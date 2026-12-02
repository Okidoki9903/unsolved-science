"""Construct a rational-distance set dense on the unit circle and containing its center

For each rational t let P(t)=((1−t²)/(1+t²),2t/(1+t²)) and identify the plane with C. P(t) is a rational unit vector. Take S={P(t)²:t∈Q} together with 0. If u,v are rational unit vectors then |u²−v²|²=4 Im(u conjugate(v))². Indeed u²−v²=uv(u conjugate(v)−v conjugate(u)) and |uv|=1. Its square root is rational; distances to the center are 1. Rational t are dense on the real line and real stereographic parameters cover the circle except one point. Continuity and surjectivity of squaring on the circle give density there.

The construction supplies an infinite nonlinear family, but its closure is the circle plus its center, so it gives no dense set in the entire plane. The checker computes exact coordinates and verifies the absolute chord formula on every pair in a bounded parameter set.

Lean proves the rational parameterization lies on the unit circle and verifies the chord identity on every pair of rational unit vectors.

Run with Python 3.10 or later.
"""

from fractions import Fraction as Q
from itertools import combinations
def square(z):
    x,y=z;return x*x-y*y,2*x*y
def squared_distance(z,w):
    return sum((a-b)**2 for a,b in zip(z,w))
def unit(t):
    s=1+t*t;return (1-t*t)/s,2*t/s
P={unit(Q(a,b)) for b in range(1,10) for a in range(-10,11)}
for u,v in combinations(P,2):
    x,y=u;r,s=v;chord=2*abs(y*r-x*s)
    assert squared_distance(square(u),square(v))==chord**2
assert all(squared_distance(square(x),(0,0))==1 for x in P)
print(len(P),"rational parameter points; every squared-image chord checked.")
