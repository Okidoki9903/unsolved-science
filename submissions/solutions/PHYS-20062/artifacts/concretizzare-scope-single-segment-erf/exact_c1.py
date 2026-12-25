"""Check the two obstructions by exact polynomial expansion over rationals."""

from collections import Counter
from fractions import Fraction


class Polynomial:
    def __init__(self, value=0):
        self.terms = value if isinstance(value, Counter) else Counter({(): value})

    def __add__(self, other):
        result = self.terms.copy()
        result.update(as_polynomial(other).terms)
        return Polynomial(result)

    __radd__ = __add__

    def __neg__(self):
        return Polynomial(Counter({m: -c for m, c in self.terms.items()}))

    def __sub__(self, other):
        return self + (-as_polynomial(other))

    def __rsub__(self, other):
        return as_polynomial(other) + (-self)

    def __mul__(self, other):
        result = Counter()
        for left, a in self.terms.items():
            for right, b in as_polynomial(other).terms.items():
                result[tuple(sorted(left + right))] += a * b
        return Polynomial(result)

    __rmul__ = __mul__

    def __pow__(self, degree):
        result = Polynomial(1)
        for _ in range(degree):
            result *= self
        return result

    def time_coefficient(self, degree):
        return Polynomial(Counter({
            tuple(symbol for symbol in monomial if symbol != "t"): coefficient
            for monomial, coefficient in self.terms.items()
            if monomial.count("t") == degree
        }))

    def derivative(self):
        return sum(
            degree * self.time_coefficient(degree) * t ** (degree - 1)
            for degree in range(1, 4)
        )

    def integral(self):
        return sum(
            Fraction(1, degree + 1) * self.time_coefficient(degree)
            for degree in range(7)
        )


def as_polynomial(value):
    return value if isinstance(value, Polynomial) else Polynomial(value)


def variables(names):
    return tuple(Polynomial(Counter({(name,): 1})) for name in names.split())


def check(actual, expected):
    assert not any((as_polynomial(actual) - expected).terms.values())


def omega(a, b, c, d):
    return a * b.derivative() - b * a.derivative() - c * d.derivative() + d * c.derivative()


t, s, r, a1, a2, b1, b2, c1, c2, d1, d2, u, v, x, y, lam = variables(
    "t s r a1 a2 b1 b2 c1 c2 d1 d2 u v x y lam"
)

# These conditions apply to both final frames and imply b1=b2=0.
initial = omega(s + a1*t, b1*t + b2*t**2, c1*t, d1*t)
check(initial.time_coefficient(0), s*b1)
check(initial.time_coefficient(1), 2*s*b2)

# Final lift r i: the three coefficient equations reduce the cubic
# to a=s(1-t)^3 and b=r t^3, where s and r are nonzero.
a = s + a1*t + a2*t**2 - (s + a1 + a2)*t**3
b = r*t**3
c = c1*t + c2*t**2 - (c1 + c2)*t**3
d = d1*t + d2*t**2 - (d1 + d2)*t**3
det = c1*d2 - c2*d1
horizontal = omega(a, b, c, d)
for degree, coefficient in enumerate((0, 0, 3*s*r-det, 2*(a1*r+det), a2*r-det)):
    check(horizontal.time_coefficient(degree), coefficient)
check(horizontal.time_coefficient(5), 0)

a = s*(1-t)**3
c = 3*t*(1-t)*(u*(1-t)+x*t)
d = 3*t*(1-t)*(v*(1-t)+y*t)
n = s**2 + r**2
square_sum = u**2 + v**2 + x**2 + y**2
mixed = u*x + v*y
p = 5*s*u - 2*r*v + 2*s*x - 5*r*y
q = 2*r*u + 5*s*v + 5*r*x + 2*s*y
h = 3*(u*y-v*x) - s*r
e = 10*n - 6*square_sum - 9*mixed + 70
check(omega(a, b, c, d), -3*t**2*(1-t)**2*h)
check(70 * (a*a+b*b-c*c-d*d).integral(), e - 70)
check(35 * (2*(b*c+a*d)).integral(), q)
check(35 * (2*(b*d-a*c)).integral(), -p)
lp = -4*r*u + 5*s*v + 6*s*y
lq = 4*r*v + 5*s*u + 6*s*x
g = lam*s*r - 1
sos = (11*s)**2 + (3*s)**2 + (11*r)**2 + (3*r)**2
check(sos - 15*lam*s*r*e - 20*lam*n*h + 3*lam*lp*p
      - 3*lam*lq*q + 10*(105 + 13*n)*g, -1050)
print("C1: exact reduction, integrals, and integer infeasibility certificate checked.")

# Final lift r j: b=0 and the three coefficient equations force d=0.
a = s + a1*t + a2*t**2 - (s + a1 + a2)*t**3
c = c1*t + c2*t**2 + (r - c1 - c2)*t**3
d = d1*t + d2*t**2 - (d1 + d2)*t**3
horizontal = omega(a, Polynomial(), c, d)
for degree, coefficient in enumerate((0, 0, -det, 2*(r*d1+det), r*d2-det)):
    check(horizontal.time_coefficient(degree), coefficient)
check(horizontal.time_coefficient(5), 0)
print("C2: the rotation-minimizing conditions force b=d=0, hence 2(bc+ad)=0.")
