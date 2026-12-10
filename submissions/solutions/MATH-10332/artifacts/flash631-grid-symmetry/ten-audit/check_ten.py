"""Independent exact audit of the unrestricted ten-cell fractional minimum."""

import sympy as sp
from flint import arb, arb_mat, ctx, fmpq


def literal(spins, lag):
    """20 times the normalized ten-cell overlap, for either signed lag."""
    return sum((1 + x) * (1 - spins[i + lag])
               for i, x in enumerate(spins) if 0 <= i + lag < 10)


def ball(q):
    q = sp.Rational(q)
    return arb(fmpq(int(q.p), int(q.q)))


def evaluate(poly, value):
    out = arb(0)
    for coeff in poly.all_coeffs():
        out = out * value + ball(coeff)
    return out


def candidate():
    a, b, t, u = sp.symbols("a b t u")
    half = [-1, a, b, t, 1 - a - b - t]
    spins = half + half[::-1]
    lag = [literal(spins, d) for d in range(1, 5)]
    gb = sp.groebner([v - lag[0] for v in lag[1:]], a, b, t, order="lex", domain=sp.QQ)
    # The triangular basis is independently derived from the three active equalities.
    pa, pb, pt = [v.as_expr() for v in gb.polys]
    assert sp.expand(pa - a).free_symbols == {t}
    assert sp.expand(pb - b).free_symbols == {t}
    P = sp.Poly(pt, t).clear_denoms(convert=True)[1].primitive()[1]
    expected = [130, -52, -3978, 10010, -9551, -4924, 20464, -7466, 503]
    assert P.all_coeffs() == expected and P.is_irreducible
    A, B = sp.Poly(a - pa, t), sp.Poly(b - pb, t)
    for diff in [p - lag[0] for p in lag[1:]]:
        assert sp.Poly(diff.subs({a: A.as_expr(), b: B.as_expr()}), t).rem(P).is_zero
    nearby = (sp.Rational(3267, 10000), sp.Rational(3268, 10000))
    assert P.count_roots(*nearby) == 1
    left, right = P.refine_root(*nearby, eps=sp.Rational(1, 10**64))
    root = ball(left).union(ball(right))
    h = [arb(-1), evaluate(A, root), evaluate(B, root), root]
    h.append(-sum(h))
    assert all(-1 < x < 1 for x in h[1:])
    actual = [literal(h + h[::-1], k) / 20 for k in range(-9, 10)]
    peak = actual[10]
    assert all(actual[k + 9].overlaps(peak) for k in range(-4, 5) if k)
    assert all(actual[k + 9] < peak for k in range(-9, 10) if not 1 <= abs(k) <= 4)

    # A direct defining polynomial for the minimum, independently of profile coordinates.
    value = sp.Poly(gb.reduce(lag[0] / 20)[1], t)
    resultant = sp.Poly(sp.resultant(P.as_expr(), u - value.as_expr(), t), u)
    minimum_poly = resultant.clear_denoms(convert=True)[1].primitive()[1]
    lo, hi = sp.Rational(3824271167074995, 10**16), sp.Rational(3824271167074997, 10**16)
    assert minimum_poly.degree() == 8 and minimum_poly.is_irreducible
    assert minimum_poly.count_roots(lo, hi) == 1 and ball(lo) < peak < ball(hi)
    print("primitive polynomial for F5:", minimum_poly.as_expr())
    print("half-spins:", [str(x) for x in h])
    print("peak:", peak)
    return h[:4], peak


def from_rational_matrix(M):
    return arb_mat([[ball(M[i, j]) for j in range(M.cols)] for i in range(M.rows)])


def gram_blocks():
    x = list(sp.symbols("x:4"))
    y = list(sp.symbols("y:5"))
    even = x + [-sum(x)]
    left = [a + b for a, b in zip(even, y)]
    right = [a - b for a, b in zip(even, y)]
    spins = left + right[::-1]
    E, O = [], []
    for d in range(1, 5):
        plus, minus = literal(spins, d), literal(spins, -d)
        assert sp.expand(plus - minus - 4 * sum(y[:d])) == 0
        avg = sp.expand((plus + minus) / 2)
        e = sp.hessian(avg, x) / 2
        o = sp.hessian(avg, y) / 2
        q_even = (sp.Matrix(x).T * e * sp.Matrix(x))[0]
        q_odd = (sp.Matrix(y).T * o * sp.Matrix(y))[0]
        assert sp.expand(avg - (10 - d) - q_even - q_odd) == 0
        prefix = sp.Matrix([int(i < d) for i in range(5)])
        E.append(from_rational_matrix(e))
        O.append(from_rational_matrix(o + sp.Rational(2, d) * prefix * prefix.T))
    return E, O


def combine(weights, matrices):
    m = matrices[0].nrows()
    return sum((w * a for w, a in zip(weights, matrices)), arb_mat(m, m))


def positive_gap(matrix, name):
    # All eigenvalues are real by symmetry. Positive polynomial coefficients
    # exclude a nonnegative real root of det(tI + matrix - I/8).
    size = matrix.nrows()
    shifted = arb_mat([[matrix[i, j] - (arb(1) / 8 if i == j else 0)
                        for j in range(size)] for i in range(size)])
    polynomial = (-shifted).charpoly()
    assert len(polynomial.coeffs()) == size + 1 and all(c > 0 for c in polynomial.coeffs())
    print(name, "minimum eigenvalue > 1/8")


def lower(h, peak):
    E, O = gram_blocks()
    hx = arb_mat([[x] for x in h])
    deriv = [e * hx for e in E]
    system = arb_mat([[g[i, 0] for g in deriv] for i in (1, 2, 3)] + [[1, 1, 1, 1]])
    assert not system.det().contains(0)
    sol = system.solve(arb_mat([[0], [0], [0], [1]]))
    weights = [sol[d, 0] for d in range(4)]
    assert all(w > 0 for w in weights)
    G = combine(weights, E)
    tau = (G * hx)[0, 0]  # h[0]=-1, hence (G+tau*e0*e0^T)h=0 exactly.
    assert tau > 0
    positive_gap(arb_mat([[G[i, j] for j in (1, 2, 3)] for i in (1, 2, 3)]), "even complement")
    positive_gap(combine(weights, O), "all odd directions")
    lower_value = (sum((9 - i) * w for i, w in enumerate(weights)) - tau) / 20
    assert lower_value.overlaps(peak)
    print("lag weights:", [str(w) for w in weights])
    print("endpoint multiplier:", tau)
    print("unrestricted lower:", lower_value)


def main():
    if not __debug__:
        raise SystemExit("Run without -O so every check is active.")
    ctx.threads = 1
    ctx.prec = 230
    half, peak = candidate()
    lower(half, peak)
    print("PASS")


if __name__ == "__main__":
    main()
