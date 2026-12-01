"""Rank-one SIR-PH models of Avram-Adenane-Halanay (Symmetry 2022), FA / IA / SM variants.

Conventions (column vector i of n disease states, as in the paper's SAIRS example):
  V = Diag(delta + Lam) - A,   B = alpha b (alpha prob. column, b row),
  a = 1^T(-A)  (exit rates to R),  Rv = b V^{-1} alpha,  i0 = V^{-1} alpha,
  sd = (Lam+gr)/(Lam+gr+gs),  R0 = sd*Rv.
Works with Fractions (exact) or floats, depending on the inputs.
"""



def matvec(M, x):
    return [sum(M[k][j] * x[j] for j in range(len(x))) for k in range(len(M))]


def dot(u, x):
    return sum(p * q for p, q in zip(u, x, strict=True))


def solve(M, y):
    """Gaussian elimination (exact with Fractions)."""
    n = len(M)
    A = [[*M[k], y[k]] for k in range(n)]
    for c in range(n):
        p = next(k for k in range(c, n) if A[k][c] != 0)
        A[c], A[p] = A[p], A[c]
        for k in range(n):
            if k != c and A[k][c] != 0:
                f = A[k][c] / A[c][c]
                A[k] = [x - f * z for x, z in zip(A[k], A[c], strict=True)]
    return [A[k][n] / A[k][k] for k in range(n)]


def det(M):
    n = len(M)
    A = [list(r) for r in M]
    d = 1
    for c in range(n):
        p = next((k for k in range(c, n) if A[k][c] != 0), None)
        if p is None:
            return 0 * d
        if p != c:
            A[c], A[p] = A[p], A[c]
            d = -d
        d = d * A[c][c]
        for k in range(c + 1, n):
            f = A[k][c] / A[c][c]
            A[k] = [x - f * z for x, z in zip(A[k], A[c], strict=True)]
    return d


class Model:
    def __init__(self, A, alpha, b, delta, Lam, gr, gs):
        self.n = n = len(A)
        self.A, self.alpha, self.b, self.delta = A, alpha, b, delta
        self.Lam, self.gr, self.gs = Lam, gr, gs
        self.V = [[(delta[k] + Lam if k == j else 0) - A[k][j] for j in range(n)] for k in range(n)]
        self.a = [-sum(A[k][j] for k in range(n)) for j in range(n)]
        self.B = [[alpha[k] * b[j] for j in range(n)] for k in range(n)]
        self.i0 = solve(self.V, alpha)
        self.Rv = dot(b, self.i0)
        self.v0 = Lam + gr + gs
        self.sd = (Lam + gr) / self.v0
        self.R0 = self.sd * self.Rv

    # ---------- FA ----------
    def fa_coef(self):
        """(b - Rv gr/(gr+Lam) a) i0 : the quantity the paper could not prove positive."""
        return dot(self.b, self.i0) - self.Rv * self.gr / (self.gr + self.Lam) * dot(self.a, self.i0)

    def fa_ee(self):
        s = 1 / self.Rv
        lam = self.Lam * (self.Rv - 1 / self.sd) / self.fa_coef()
        i = [lam * x for x in self.i0]
        r = (dot(self.a, i) + self.gs * s) / (self.gr + self.Lam)
        return s, i, r

    def fa_jac(self, s, i, r):
        n, B, V, b, a = self.n, self.B, self.V, self.b, self.a
        Bi = matvec(B, i)
        J = [[0] * (n + 2) for _ in range(n + 2)]
        J[0][0] = -dot(b, i) - (self.Lam + self.gs)
        for j in range(n):
            J[0][1 + j] = -s * b[j]
        J[0][n + 1] = self.gr
        for k in range(n):
            J[1 + k][0] = Bi[k]
            for j in range(n):
                J[1 + k][1 + j] = s * B[k][j] - V[k][j]
        J[n + 1][0] = self.gs
        for j in range(n):
            J[n + 1][1 + j] = a[j]
        J[n + 1][n + 1] = -(self.gr + self.Lam)
        return J

    def fa_check(self, s, i, r):
        """Residuals of the FA fixed-point equations (must be exactly 0)."""
        n = self.n
        res = [self.Lam - s * dot(self.b, i) - (self.Lam + self.gs) * s + self.gr * r]
        Mi = matvec([[s * self.B[k][j] - self.V[k][j] for j in range(n)] for k in range(n)], i)
        res += Mi
        res.append(dot(self.a, i) + self.gs * s - (self.gr + self.Lam) * r)
        return res

    # ---------- IA ----------
    def ia_quadratic(self):
        """Q(l) = c2 l^2 + c1 l + c0 ; endemic IA points <-> roots l in (0, (Lam+gr)/d)
        (i = l i0, s = 1/Rv, r = (gs/Rv + l a.i0)/(Lam+gr - l d) > 0)."""
        R, L, gr, gs = self.Rv, self.Lam, self.gr, self.gs
        beta, d, al = dot(self.b, self.i0), dot(self.delta, self.i0), dot(self.a, self.i0)
        K = R * L - L - gs
        # Q = (K - (beta-d) l)(L+gr - l d) + gr(gs + R l al)
        c2 = (beta - d) * d
        c1 = -K * d - (beta - d) * (L + gr) + gr * R * al
        c0 = K * (L + gr) + gr * gs
        return c2, c1, c0, d, al, beta

    def ia_point(self, lam):
        s = 1 / self.Rv
        i = [lam * x for x in self.i0]
        d = dot(self.delta, i)
        r = (self.gs * s + dot(self.a, i)) / (self.Lam + self.gr - d)
        return s, i, r

    def ia_check(self, s, i, r):
        n = self.n
        di = dot(self.delta, i)
        res = [self.Lam - (self.Lam + self.gs) * s + self.gr * r - s * dot(self.b, i) + s * di]
        res += matvec([[s * self.B[k][j] - self.V[k][j] for j in range(n)] for k in range(n)], i)
        res.append(self.gs * s + dot(self.a, i) - (self.gr + self.Lam) * r + r * di)
        return res

    def ia_jac(self, s, i, r):
        n, B, V, b, a, de = self.n, self.B, self.V, self.b, self.a, self.delta
        di = dot(de, i)
        Bi = matvec(B, i)
        J = [[0] * (n + 2) for _ in range(n + 2)]
        J[0][0] = -(self.Lam + self.gs) - dot(b, i) + di
        for j in range(n):
            J[0][1 + j] = -s * (b[j] - de[j])
        J[0][n + 1] = self.gr
        for k in range(n):
            J[1 + k][0] = Bi[k]
            for j in range(n):
                J[1 + k][1 + j] = s * B[k][j] - V[k][j]
        J[n + 1][0] = self.gs
        for j in range(n):
            J[n + 1][1 + j] = a[j] + r * de[j]
        J[n + 1][n + 1] = -(self.gr + self.Lam) + di
        return J


def sairs(bi, be, ei, er, g, de, Lam, gr, gs):
    """The paper's SAIRS example (sairsp): state (e, i)."""
    ge = ei + er
    A = [[-ge, 0], [ei, -g]]
    return Model(A, [1, 0], [be, bi], [0, de], Lam, gr, gs)
