"""Determine the critical-point ratio exactly for affine translates of all two-term degree-d polynomials

Take f(z)=A(z−u)^d+B(z−u)+C with d≥2 and A,B nonzero complex numbers. At the test point u the derivative is B. For any critical c the equation d A(c−u)^(d−1)=−B implies c≠u and f(c)−f(u)=(1−1/d)B(c−u). Conversely the d−1 roots of this derivative equation give all critical points. The ratio |f(c)−f(u)|/(|B||c−u|) equals (d−1)/d independently of the point selected. Thus these examples satisfy the card's constant 1 inequality, and no universal constant for fixed degree can be smaller than (d−1)/d.

The test uses rational choices of c−u and nonzero A, and forces B from the derivative condition. It checks every claimed equality in exact arithmetic through degree 30. The result treats a structured family at its center, leaving arbitrary polynomial/point pairs to Smale's problem.

Lean verifies the exact centered critical secant identity over the complex numbers in every degree d≥2.

Run with Python 3.10 or later.
"""

from fractions import Fraction as Q
for d in range(2,31):
    for A in (-7,2,13):
        for h in (Q(-3,2),Q(1,5),Q(7,4)):
            B=-d*A*h**(d-1)
            assert d*A*h**(d-1)+B==0
            delta=A*h**d+B*h
            assert delta/(B*h)==Q(d-1,d)
print("All centered binomial critical ratios through degree 30 match (d−1)/d.")
