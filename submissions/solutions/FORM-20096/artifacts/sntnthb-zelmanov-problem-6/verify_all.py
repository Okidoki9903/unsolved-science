#!/usr/bin/env python3
"""
Independent stdlib-only verification of the disproof of Zelmanov (2007)
Problem 6 in characteristic 2 (equivalently, proof of Petrogradsky 2024
Conjecture 6(2), arXiv:2410.08832).

Main theorem verified:
  Let K be any commutative ring (in particular any field) of characteristic 2,
  T = K[t_0, t_1, ... | t_i^2 = 0], and
    v_1 = d_1 + t_0 d_2 + t_0 t_1 d_3 + ...,
    v_2 = d_2 + t_1 d_3 + t_1 t_2 d_4 + ...
  in Der_K(T). Let A = Assoc<v_1, v_2> <= End_K(T).
  Then x = (v_1 v_2)^2 + v_2^2 in A is NOT nilpotent:
    coeff_0(x^{F_{3k}}(t_{3k+4})) = t_{3k+1} != 0   for all k >= 1,
  where F_0 = F_1 = 1, F_{n+2} = F_{n+1} + F_n.
  Hence x^n != 0 for all n >= 0, so A is NOT a nil algebra.
"""

from functools import reduce


# ---------------------------------------------------------------------------
# Part 1: Exact arithmetic on T_N = F_2[t_0, ..., t_{N-1} | t_i^2 = 0]
# A polynomial is a Python int bitmask: bit m is the coefficient of monomial m.
# ---------------------------------------------------------------------------

def poly_mul(a: int, b: int) -> int:
    """Exact multiplication in F_2[t_0, t_1, ... | t_i^2 = 0]."""
    res = 0
    x = a
    while x:
        lsb_x = x & -x
        m1 = lsb_x.bit_length() - 1
        y = b
        while y:
            lsb_y = y & -y
            m2 = lsb_y.bit_length() - 1
            if (m1 & m2) == 0:
                res ^= 1 << (m1 | m2)
            y ^= lsb_y
        x ^= lsb_x
    return res


def mul_var(i: int, f: int) -> int:
    """Multiply by t_i in T."""
    res = 0
    bit = 1 << i
    x = f
    while x:
        lsb = x & -x
        m = lsb.bit_length() - 1
        if (m & bit) == 0:
            res ^= 1 << (m | bit)
        x ^= lsb
    return res


def deriv(i: int, f: int) -> int:
    """Partial derivative d_i in T."""
    res = 0
    bit = 1 << i
    x = f
    while x:
        lsb = x & -x
        m = lsb.bit_length() - 1
        if (m & bit) != 0:
            res ^= 1 << (m ^ bit)
        x ^= lsb
    return res


def v_op(n: int, f: int, max_var: int) -> int:
    """
    Exact PSZ derivation v_n = d_n + t_{n-1} d_{n+1} + t_{n-1} t_n d_{n+2} + ...
    for n >= 1, acting on polynomials in variables < max_var.
    """
    assert n >= 1
    res = 0
    x = f
    while x:
        lsb = x & -x
        m = lsb.bit_length() - 1
        for i in range(n, max_var):
            if (m >> i) & 1:
                m_d = m ^ (1 << i)
                # prefix mask for t_{n-1} ... t_{i-2}
                if i == n:
                    prefix = 0
                else:
                    prefix = ((1 << (i - n)) - 1) << (n - 1)
                if (m_d & prefix) == 0:
                    res ^= 1 << (m_d | prefix)
        x ^= lsb
    return res


def coeff0(f: int) -> int:
    """Set t_0 = 0 (keep only monomials with bit 0 equal to 0)."""
    res = 0
    x = f
    while x:
        lsb = x & -x
        m = lsb.bit_length() - 1
        if (m & 1) == 0:
            res ^= lsb
        x ^= lsb
    return res


def apply_x(f: int, max_var: int) -> int:
    """Apply x = (v_1 v_2)^2 + v_2^2."""
    v2f = v_op(2, f, max_var)
    v2_2f = v_op(2, v2f, max_var)
    v1v2f = v_op(1, v2f, max_var)
    v1v2_2f = v_op(1, v_op(2, v1v2f, max_var), max_var)
    return v1v2_2f ^ v2_2f


def apply_X(f: int, max_var: int) -> int:
    """Apply X = (d_1 v_2)^2 + v_2^2."""
    v2f = v_op(2, f, max_var)
    v2_2f = v_op(2, v2f, max_var)
    d1v2f = deriv(1, v2f)
    d1v2_2f = deriv(1, v_op(2, d1v2f, max_var))
    return d1v2_2f ^ v2_2f


def fib(n: int) -> int:
    a, b = 1, 1
    for _ in range(n):
        a, b = b, a + b
    return a


def verify_leibniz_and_projection() -> None:
    print("[1/5] Verifying Leibniz rule for v_1, v_2 on T_5 and coeff_0 projection...")
    # Exhaustive check of Leibniz rule on all pairs of monomials in T_5
    N = 5
    for n in (1, 2):
        for m1 in range(1 << N):
            p1 = 1 << m1
            for m2 in range(1 << N):
                p2 = 1 << m2
                lhs = v_op(n, poly_mul(p1, p2), N)
                rhs = poly_mul(v_op(n, p1, N), p2) ^ poly_mul(p1, v_op(n, p2, N))
                assert lhs == rhs, f"Leibniz failed for v_{n} on {m1}, {m2}"

    # Verify coeff_0(x^k(g)) == X^k(coeff_0(g)) on all monomials of T_6 for k <= 8
    N2 = 6
    for m in range(1 << N2):
        g = 1 << m
        cur_x = g
        cur_X = coeff0(g)
        for step in range(9):
            assert coeff0(cur_x) == cur_X, f"Projection failed at m={m}, step={step}"
            cur_x = apply_x(cur_x, N2)
            cur_X = apply_X(cur_X, N2)

    # Verify the two-rule formula for X on T^{(1)} = T^{(2)} + t_1 T^{(2)}
    N3 = 7
    for m in range(1 << (N3 - 2)):
        f = 1 << (m << 2)  # polynomial in t_2, ..., t_{N3-1}
        # Rule 1: X(f) = t_2 v_5(f) + t_1 v_4(f)
        lhs1 = apply_X(f, N3)
        rhs1 = mul_var(2, v_op(5, f, N3)) ^ mul_var(1, v_op(4, f, N3))
        assert lhs1 == rhs1, f"Two-rule formula 1 failed at m={m}"
        # Rule 2: X(t_1 f) = v_3(d_2 f)
        lhs2 = apply_X(mul_var(1, f), N3)
        rhs2 = v_op(3, deriv(2, f), N3)
        assert lhs2 == rhs2, f"Two-rule formula 2 failed at m={m}"
    print("      PASS")


def verify_direct_powers() -> None:
    print("[2/5] Verifying direct powers x^{F_{3k}}(t_{3k+4}) for k = 1, 2, 3...")
    for k in (1, 2, 3):
        exp = fib(3 * k)
        N = 3 * k + 5
        var_in = 1 << (1 << (3 * k + 4))
        var_out = 1 << (1 << (3 * k + 1))

        # Apply x directly (including t_0!)
        cur_x = var_in
        for _ in range(exp):
            cur_x = apply_x(cur_x, N)
        assert cur_x != 0, f"x^{exp}(t_{3*k+4}) vanished!"
        assert coeff0(cur_x) == var_out, f"coeff_0(x^{exp}(t_{3*k+4})) != t_{3*k+1}"

        # Also check X directly
        cur_X = var_in
        for _ in range(exp):
            cur_X = apply_X(cur_X, N)
        assert cur_X == var_out, f"X^{exp}(t_{3*k+4}) != t_{3*k+1}"
        print(f"      k={k}: F_{3*k}={exp}, coeff_0(x^{exp}(t_{3*k+4})) = t_{3*k+1} != 0  [OK]")
    print("      PASS")


# ---------------------------------------------------------------------------
# Part 2: Exact symbolic evaluator mirroring ZelmanovProblem6.lean
# 6 tail operators: id, d_r, v_{r+1}, d_r v_{r+1}, v_{r+2}, v_{r+1}^2
# 7 local bits: 0..6 (128 monomials per tail slot)
# ---------------------------------------------------------------------------

ALL128 = (1 << 128) - 1


def zero_bit_mask(b: int) -> int:
    m = 0
    for k in range(128):
        if ((k >> b) & 1) == 0:
            m |= 1 << k
    return m


ZERO_MASKS = [zero_bit_mask(b) for b in range(7)]


class SymExpr:
    __slots__ = ("c_id", "c_d", "c_v", "c_dv", "c_w", "c_vv")

    def __init__(self, c_id=0, c_d=0, c_v=0, c_dv=0, c_w=0, c_vv=0):
        self.c_id = c_id
        self.c_d = c_d
        self.c_v = c_v
        self.c_dv = c_dv
        self.c_w = c_w
        self.c_vv = c_vv

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, SymExpr):
            return False
        return (
            self.c_id == other.c_id
            and self.c_d == other.c_d
            and self.c_v == other.c_v
            and self.c_dv == other.c_dv
            and self.c_w == other.c_w
            and self.c_vv == other.c_vv
        )

    def __repr__(self) -> str:
        return f"SymExpr({self.c_id:#x}, {self.c_d:#x}, {self.c_v:#x}, {self.c_dv:#x}, {self.c_w:#x}, {self.c_vv:#x})"


def sym_zero() -> SymExpr:
    return SymExpr()


def sym_add(a: SymExpr, b: SymExpr) -> SymExpr:
    return SymExpr(
        a.c_id ^ b.c_id,
        a.c_d ^ b.c_d,
        a.c_v ^ b.c_v,
        a.c_dv ^ b.c_dv,
        a.c_w ^ b.c_w,
        a.c_vv ^ b.c_vv,
    )


def mask_mul_bit(b: int, c: int) -> int:
    return (c & ZERO_MASKS[b]) << (1 << b)


def sym_mul_bit(b: int, e: SymExpr) -> SymExpr:
    return SymExpr(
        mask_mul_bit(b, e.c_id),
        mask_mul_bit(b, e.c_d),
        mask_mul_bit(b, e.c_v),
        mask_mul_bit(b, e.c_dv),
        mask_mul_bit(b, e.c_w),
        mask_mul_bit(b, e.c_vv),
    )


def mask_d_bit(b: int, c: int) -> int:
    return (c >> (1 << b)) & ZERO_MASKS[b]


def sym_d_bit(b: int, e: SymExpr) -> SymExpr:
    return SymExpr(
        mask_d_bit(b, e.c_id),
        mask_d_bit(b, e.c_d),
        mask_d_bit(b, e.c_v),
        mask_d_bit(b, e.c_dv),
        mask_d_bit(b, e.c_w),
        mask_d_bit(b, e.c_vv),
    )


def sym_D(e: SymExpr) -> SymExpr:
    assert e.c_w == 0 and e.c_vv == 0, "sym_D precondition violated"
    return SymExpr(0, e.c_id, 0, e.c_v, 0, 0)


def sym_V(e: SymExpr) -> SymExpr:
    assert e.c_dv == 0 and e.c_w == 0 and e.c_vv == 0, "sym_V precondition violated"
    return SymExpr(0, 0, e.c_id, e.c_d, 0, e.c_v)


def sym_v7_ok(e: SymExpr) -> bool:
    return e.c_dv == 0 and e.c_w == 0 and e.c_vv == 0


def sym_split0(e: SymExpr):
    m0 = ZERO_MASKS[0]
    h0 = SymExpr(e.c_id & m0, e.c_d & m0, e.c_v & m0, e.c_dv & m0, e.c_w & m0, e.c_vv & m0)
    h1 = sym_d_bit(0, e)
    return h0, h1


# Base case symbolic operators (r = 7, bits 0..5 = t_1..t_6, bit 6 unused)
def base_no_bit6(e: SymExpr) -> bool:
    m6 = ZERO_MASKS[6]
    return all((c & m6) == c for c in (e.c_id, e.c_d, e.c_v, e.c_dv, e.c_w, e.c_vv))


def sym_v7(e: SymExpr) -> SymExpr:
    assert sym_v7_ok(e)
    return sym_add(sym_D(e), sym_mul_bit(5, sym_V(e)))


def sym_v6(e: SymExpr) -> SymExpr:
    return sym_add(sym_d_bit(5, e), sym_mul_bit(4, sym_v7(e)))


def sym_v5(e: SymExpr) -> SymExpr:
    return sym_add(sym_d_bit(4, e), sym_mul_bit(3, sym_v6(e)))


def sym_v4(e: SymExpr) -> SymExpr:
    return sym_add(sym_d_bit(3, e), sym_mul_bit(2, sym_v5(e)))


def sym_v3(e: SymExpr) -> SymExpr:
    return sym_add(sym_d_bit(2, e), sym_mul_bit(1, sym_v4(e)))


def base_X(e: SymExpr) -> SymExpr:
    assert base_no_bit6(e), "base_X bit 6 not zero"
    h0, h1 = sym_split0(e)
    assert sym_v7_ok(h0), "base_X h0 precondition failed"
    d2h1 = sym_d_bit(1, h1)
    assert sym_v7_ok(d2h1), "base_X d2h1 precondition failed"
    return sym_add(
        sym_add(sym_mul_bit(1, sym_v5(h0)), sym_mul_bit(0, sym_v4(h0))),
        sym_v3(d2h1),
    )


def base_X_pow(n: int, e: SymExpr) -> SymExpr:
    cur = e
    for _ in range(n):
        cur = base_X(cur)
    return cur


def sym_mon(m: int) -> SymExpr:
    return SymExpr(c_id=1 << m)


# ---------------------------------------------------------------------------
# Part 3: Inductive-step symbolic operators (7-bit encoding:
#   bit 0 = z_k = t_{m-2} t_{m-1}, bit 1 = t_m, bit 2 = t_{m+1}, bit 3 = t_{m+2},
#   bit 4 = t_{m+3}, bit 5 = t_{m+4}, bit 6 = t_{m+5}, tail r = m + 6)
# ---------------------------------------------------------------------------

def ind_mask_extract_blk(blk: int, c: int) -> int:
    res = 0
    for k in range(128):
        if (k & 15) == blk and ((c >> k) & 1):
            res |= 1 << (k ^ blk)
    return res


def ind_extract_blk(blk: int, e: SymExpr) -> SymExpr:
    return SymExpr(
        ind_mask_extract_blk(blk, e.c_id),
        ind_mask_extract_blk(blk, e.c_d),
        ind_mask_extract_blk(blk, e.c_v),
        ind_mask_extract_blk(blk, e.c_dv),
        ind_mask_extract_blk(blk, e.c_w),
        ind_mask_extract_blk(blk, e.c_vv),
    )


def ind_mul_blk(blk: int, e: SymExpr) -> SymExpr:
    res = e
    for b in range(4):
        if (blk >> b) & 1:
            res = sym_mul_bit(b, res)
    return res


def ind_v6(e: SymExpr) -> SymExpr:
    assert sym_v7_ok(e)
    return sym_add(sym_D(e), sym_mul_bit(6, sym_V(e)))


def ind_v5(e: SymExpr) -> SymExpr:
    return sym_add(sym_d_bit(6, e), sym_mul_bit(5, ind_v6(e)))


def ind_v4(e: SymExpr) -> SymExpr:
    return sym_add(sym_d_bit(5, e), sym_mul_bit(4, ind_v5(e)))


def ind_v3(e: SymExpr) -> SymExpr:
    return sym_add(sym_d_bit(4, e), sym_mul_bit(3, ind_v4(e)))


def ind_Ak(e: SymExpr) -> SymExpr:
    """Symbolic action of A_k using the 6 exact rules of IndProp(k)."""
    allowed = {0, 6, 12, 14, 5, 13}
    for blk in range(16):
        if blk not in allowed:
            assert ind_extract_blk(blk, e) == sym_zero(), f"A_k hit forbidden block {blk}"
    e0 = ind_extract_blk(0, e)
    e6 = ind_extract_blk(6, e)
    e12 = ind_extract_blk(12, e)
    e14 = ind_extract_blk(14, e)
    # 6 exact rules of IndProp(k) for A_k (blocks 5, 13 map to 0):
    #   a0 (blk 0):  f                   -> t_m v_{m+3}(f) + z t_m t_{m+1} v_{m+4}(f)
    #   a1 (blk 6):  t_m t_{m+1} f       -> z t_m t_{m+1} v_{m+3}(f)
    #   a2 (blk 12): t_{m+1} t_{m+2} f   -> z f + z t_{m+1} t_{m+2} d_{m+3}(f) + t_m t_{m+1} t_{m+2} d_{m+3}(f)
    #   a3 (blk 14): t_m t_{m+1} t_{m+2} f -> z t_m f + z t_m t_{m+1} t_{m+2} d_{m+3}(f)
    #   a4 (blk 5):  z t_{m+1} f         -> 0
    #   a5 (blk 13): z t_{m+1} t_{m+2} f -> 0
    d_e12 = sym_d_bit(4, e12)
    d_e14 = sym_d_bit(4, e14)
    terms = [
        sym_add(ind_mul_blk(2, ind_v3(e0)), ind_mul_blk(7, ind_v4(e0))),
        ind_mul_blk(7, ind_v3(e6)),
        sym_add(ind_mul_blk(1, e12), sym_add(ind_mul_blk(13, d_e12), ind_mul_blk(14, d_e12))),
        sym_add(ind_mul_blk(3, e14), ind_mul_blk(15, d_e14)),
    ]
    return reduce(sym_add, terms)


def ind_Bk(e: SymExpr) -> SymExpr:
    """Symbolic action of B_k using the 11 exact rules of IndProp(k)."""
    allowed = {0, 2, 6, 10, 14, 1, 3, 5, 7, 13, 15}
    for blk in range(16):
        if blk not in allowed:
            assert ind_extract_blk(blk, e) == sym_zero(), f"B_k hit forbidden block {blk}"
    e0 = ind_extract_blk(0, e)
    e6 = ind_extract_blk(6, e)
    e14 = ind_extract_blk(14, e)
    e3 = ind_extract_blk(3, e)
    e7 = ind_extract_blk(7, e)
    e15 = ind_extract_blk(15, e)
    # 11 exact rules of IndProp(k) for B_k (blocks 2, 10, 1, 5, 13 map to 0):
    #   b0  (blk 0):  f                       -> t_{m+1} v_{m+4}(f)
    #   b1  (blk 2):  t_m f                   -> 0
    #   b2  (blk 6):  t_m t_{m+1} f           -> t_{m+1} v_{m+3}(f)
    #   b3  (blk 10): t_m t_{m+2} f           -> 0
    #   b4  (blk 14): t_m t_{m+1} t_{m+2} f   -> f + t_{m+1} t_{m+2} d_{m+3}(f)
    #   b5  (blk 1):  z f                     -> 0
    #   b6  (blk 3):  z t_m f                 -> t_m v_{m+3}(f) + z t_m t_{m+1} v_{m+4}(f)
    #   b7  (blk 5):  z t_{m+1} f             -> 0
    #   b8  (blk 7):  z t_m t_{m+1} f         -> z t_{m+1} v_{m+3}(f) + t_m t_{m+1} v_{m+3}(f)
    #   b9  (blk 13): z t_{m+1} t_{m+2} f     -> 0
    #   b10 (blk 15): z t_m t_{m+1} t_{m+2} f -> z f + z t_{m+1} t_{m+2} d_{m+3}(f) + t_m t_{m+1} t_{m+2} d_{m+3}(f)
    d_e14 = sym_d_bit(4, e14)
    v3_e7 = ind_v3(e7)
    d_e15 = sym_d_bit(4, e15)
    terms = [
        ind_mul_blk(4, ind_v4(e0)),
        ind_mul_blk(4, ind_v3(e6)),
        sym_add(e14, ind_mul_blk(12, d_e14)),
        sym_add(ind_mul_blk(2, ind_v3(e3)), ind_mul_blk(7, ind_v4(e3))),
        sym_add(ind_mul_blk(5, v3_e7), ind_mul_blk(6, v3_e7)),
        sym_add(ind_mul_blk(1, e15), sym_add(ind_mul_blk(13, d_e15), ind_mul_blk(14, d_e15))),
    ]
    return reduce(sym_add, terms)


def verify_base_and_step() -> None:
    print("[3/5] Verifying all 17 base-case rules (k = 1, m = 4)...")
    # Base encoding: bit 0=t_1, bit 1=t_2, bit 2=t_3, bit 3=t_4, bit 4=t_5, bit 5=t_6, r=7
    def blk_to_base(blk: int) -> int:
        m = 0
        if blk & 1:
            m |= (1 << 1) | (1 << 2)  # z_1 = t_2 t_3
        if blk & 2:
            m |= 1 << 3  # t_4
        if blk & 4:
            m |= 1 << 4  # t_5
        if blk & 8:
            m |= 1 << 5  # t_6
        return m

    def base_mul_blk(blk: int, e: SymExpr) -> SymExpr:
        res = e
        if blk & 1:
            res = sym_mul_bit(1, sym_mul_bit(2, res))
        if blk & 2:
            res = sym_mul_bit(3, res)
        if blk & 4:
            res = sym_mul_bit(4, res)
        if blk & 8:
            res = sym_mul_bit(5, res)
        return res

    e_f = sym_mon(0)
    d7 = sym_D(e_f)
    v7 = sym_v7(e_f)
    v8 = sym_V(e_f)

    # 6 A_1 = X^3 rules
    a1_expected = {
        0:  sym_add(base_mul_blk(2, v7), base_mul_blk(7, v8)),
        6:  base_mul_blk(7, v7),
        12: sym_add(base_mul_blk(1, e_f), sym_add(base_mul_blk(13, d7), base_mul_blk(14, d7))),
        14: sym_add(base_mul_blk(3, e_f), base_mul_blk(15, d7)),
        5:  sym_zero(),
        13: sym_zero(),
    }
    for blk, rhs in a1_expected.items():
        lhs = base_X_pow(3, sym_mon(blk_to_base(blk)))
        assert lhs == rhs, f"Base A_1 failed at block {blk}: {lhs} != {rhs}"

    # 11 B_1 = X^5 rules
    b1_expected = {
        0:  base_mul_blk(4, v8),
        2:  sym_zero(),
        6:  base_mul_blk(4, v7),
        10: sym_zero(),
        14: sym_add(e_f, base_mul_blk(12, d7)),
        1:  sym_zero(),
        3:  sym_add(base_mul_blk(2, v7), base_mul_blk(7, v8)),
        5:  sym_zero(),
        7:  sym_add(base_mul_blk(5, v7), base_mul_blk(6, v7)),
        13: sym_zero(),
        15: sym_add(base_mul_blk(1, e_f), sym_add(base_mul_blk(13, d7), base_mul_blk(14, d7))),
    }
    for blk, rhs in b1_expected.items():
        lhs = base_X_pow(5, sym_mon(blk_to_base(blk)))
        assert lhs == rhs, f"Base B_1 failed at block {blk}: {lhs} != {rhs}"
    print("      All 6 A_1 rules and 11 B_1 rules verified! PASS")

    print("[4/5] Verifying all 17 inductive-step rules (IndProp(k) => IndProp(k+1))...")
    # Next level k+1: m' = m + 3, z_{k+1} = t_{m+1} t_{m+2} (bits 2,3),
    # t_{m+3} = bit 4, t_{m+4} = bit 5, t_{m+5} = bit 6, d_{m+6} = sym_D, v_{m+6} = ind_v6, v_{m+7} = sym_V.
    def blk_to_next(blk: int) -> int:
        m = 0
        if blk & 1:
            m |= (1 << 2) | (1 << 3)  # z_{k+1} = t_{m+1} t_{m+2}
        if blk & 2:
            m |= 1 << 4  # t_{m+3}
        if blk & 4:
            m |= 1 << 5  # t_{m+4}
        if blk & 8:
            m |= 1 << 6  # t_{m+5}
        return m

    def next_mul_blk(blk: int, e: SymExpr) -> SymExpr:
        res = e
        if blk & 1:
            res = sym_mul_bit(2, sym_mul_bit(3, res))
        if blk & 2:
            res = sym_mul_bit(4, res)
        if blk & 4:
            res = sym_mul_bit(5, res)
        if blk & 8:
            res = sym_mul_bit(6, res)
        return res

    def Ak1(e: SymExpr) -> SymExpr:
        # F_{3k+3} = F_{3k+1} + F_{3k+1} + F_{3k} => A_{k+1} = B_k o B_k o A_k
        return ind_Bk(ind_Bk(ind_Ak(e)))

    def Bk1(e: SymExpr) -> SymExpr:
        # F_{3k+4} = F_{3k+1} + F_{3k+1} + F_{3k} + F_{3k+1} + F_{3k} => B_{k+1} = B_k o B_k o A_k o B_k o A_k
        return ind_Bk(ind_Bk(ind_Ak(ind_Bk(ind_Ak(e)))))

    d_next = sym_D(e_f)
    v_next = ind_v6(e_f)
    v_next1 = sym_V(e_f)

    ak1_expected = {
        0:  sym_add(next_mul_blk(2, v_next), next_mul_blk(7, v_next1)),
        6:  next_mul_blk(7, v_next),
        12: sym_add(next_mul_blk(1, e_f), sym_add(next_mul_blk(13, d_next), next_mul_blk(14, d_next))),
        14: sym_add(next_mul_blk(3, e_f), next_mul_blk(15, d_next)),
        5:  sym_zero(),
        13: sym_zero(),
    }
    for blk, rhs in ak1_expected.items():
        lhs = Ak1(sym_mon(blk_to_next(blk)))
        assert lhs == rhs, f"Step A_{{k+1}} failed at block {blk}: {lhs} != {rhs}"

    bk1_expected = {
        0:  next_mul_blk(4, v_next1),
        2:  sym_zero(),
        6:  next_mul_blk(4, v_next),
        10: sym_zero(),
        14: sym_add(e_f, next_mul_blk(12, d_next)),
        1:  sym_zero(),
        3:  sym_add(next_mul_blk(2, v_next), next_mul_blk(7, v_next1)),
        5:  sym_zero(),
        7:  sym_add(next_mul_blk(5, v_next), next_mul_blk(6, v_next)),
        13: sym_zero(),
        15: sym_add(next_mul_blk(1, e_f), sym_add(next_mul_blk(13, d_next), next_mul_blk(14, d_next))),
    }
    for blk, rhs in bk1_expected.items():
        lhs = Bk1(sym_mon(blk_to_next(blk)))
        assert lhs == rhs, f"Step B_{{k+1}} failed at block {blk}: {lhs} != {rhs}"
    print("      All 6 A_{k+1} rules and 11 B_{k+1} rules verified! PASS")


def verify_fibonacci_growth() -> None:
    print("[5/5] Verifying Fibonacci identities F_{3(k+1)} = F_{3k} + 2 F_{3k+1}, F_{3k+4} = 2 F_{3k} + 3 F_{3k+1}, F_{3k} >= k...")
    for k in range(1, 25):
        assert fib(3 * (k + 1)) == fib(3 * k) + 2 * fib(3 * k + 1)
        assert fib(3 * (k + 1) + 1) == 2 * fib(3 * k) + 3 * fib(3 * k + 1)
        assert fib(3 * k) >= k
    print("      PASS")


def main() -> None:
    verify_leibniz_and_projection()
    verify_direct_powers()
    verify_base_and_step()
    verify_fibonacci_growth()
    print("\nALL VERIFICATIONS PASSED.")


if __name__ == "__main__":
    main()
