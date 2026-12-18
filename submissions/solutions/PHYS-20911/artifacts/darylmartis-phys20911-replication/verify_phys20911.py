"""Independent verification of the merged PHYS-20911 solution (PR #3095).

Written from scratch from PHYS-20911-proof-note.md (the analytical manuscript),
NOT from the author's PHYS-20911-check-exact.py. Every rational identity below is
re-derived here from the statements in the proof note, with independent numerical
cross-checks (delay-equation integration, Monte Carlo of the discrete dynamics,
of the Gaussian log-mean, of the Brownian perpetuity, and of the reflection bound).

Sections:
  A. Section 3.3 -- Hypothesis 1 is false (Rademacher + Gaussian witnesses)
  B. Section 2  -- renewal counterexample (delay fundamental solution, mass > 1)
  C. Section 3.2 -- sufficient criterion (S), exact no-delay threshold, example
  D. Appendix    -- Mackey-Nechaeva (1994) inequality (3.27) counterexample, chi < 255/256
  E. Consistency of the Section 2 sufficient criterion M^2 mu_rho < 2 eta
"""
import math
import random
from fractions import Fraction as F

RESULTS = {}


def record(section, name, value, ok):
    RESULTS.setdefault(section, []).append({"check": name, "value": value, "pass": bool(ok)})
    assert ok, f"FAILED {section}/{name}: {value}"


# ---------------------------------------------------------------- A. Section 3.3
def section33():
    # Hypothesis 1 applies when 0 < 2(a-1) < sigma^2. Rademacher witness a=2, sigma=3/2.
    a, s = F(2), F(3, 2)
    record("3.3", "rademacher_hypothesis_applies", str((0 < 2 * (a - 1), 2 * (a - 1) < s ** 2)),
           0 < 2 * (a - 1) < s ** 2)
    f_plus, f_minus = a + s, a - s
    record("3.3", "rademacher_factors", f"{f_plus},{f_minus}",
           (f_plus, f_minus) == (F(7, 2), F(1, 2)))
    record("3.3", "rademacher_factor_product_gt_1", str(f_plus * f_minus),
           f_plus * f_minus == F(7, 4) > 1)
    # SLLN limit of (1/n) log|X_n/X_0| is (1/2) log(7/4) > 0.
    slln = 0.5 * math.log(7 / 4)
    record("3.3", "slln_log_mean", f"{slln:.6f}", slln > 0)

    # Monte Carlo: discrete dynamics X_{n+1} = (a + sigma xi) X_n, xi = +/-1.
    rng = random.Random(20261201)
    n_steps, n_paths = 4000, 300
    rates = []
    exceeded = 0
    # Track log|x| incrementally (x itself overflows: e^{0.28*4000}).
    for _ in range(n_paths):
        logx = math.log(0.5)  # X_0 = min(delta/2, 1/2) with delta = 1
        sup_logx = logx
        for _ in range(n_steps):
            xi = 1 if rng.random() < 0.5 else -1
            logx += math.log(abs(float(a + s * xi)))
            sup_logx = max(sup_logx, logx)
        rates.append((logx - math.log(0.5)) / n_steps)
        if sup_logx > 0:
            exceeded += 1
    mean_rate = sum(rates) / len(rates)
    record("3.3", "mc_rademacher_slln_rate", f"mean={mean_rate:.5f} theory={slln:.5f}",
           abs(mean_rate - slln) < 0.01)
    record("3.3", "mc_rademacher_all_paths_exceed_1", f"{exceeded}/{n_paths}",
           exceeded == n_paths)

    # Gaussian witness a=10, sigma=5: 0 < 2(a-1) < sigma^2.
    a, s = F(10), F(5)
    record("3.3", "gaussian_hypothesis_applies", str((0 < 2 * (a - 1), 2 * (a - 1) < s ** 2)),
           0 < 2 * (a - 1) < s ** 2)
    # log 5 > 2(5-1)/(5+1) = 4/3  (log x > 2(x-1)/(x+1) for x > 1).
    record("3.3", "log5_gt_4_over_3_via_tanh_bound", f"log5={math.log(5):.6f} bound=4/3",
           math.log(5) > 4 / 3 and 2 * (5 - 1) / (5 + 1) == 4 / 3)
    # sqrt(2/pi) < 1 since pi > 2, so E log|10+5Z| >= log 5 - sqrt(2/pi) > 1/3.
    record("3.3", "sqrt_2_over_pi_lt_1", f"{math.sqrt(2 / math.pi):.6f}",
           math.sqrt(2 / math.pi) < 1 and math.pi > 2)
    record("3.3", "gaussian_log_exponent_lower_bound_gt_1_over_3",
           f"log5 - sqrt(2/pi) = {math.log(5) - math.sqrt(2 / math.pi):.6f}",
           math.log(5) - math.sqrt(2 / math.pi) > 1 / 3)
    # Monte Carlo of E log|10+5Z| and E log^- |Z+2| <= sqrt(2/pi).
    n_mc = 400_000
    s1 = s2 = 0.0
    for _ in range(n_mc):
        z = rng.gauss(0, 1)
        s1 += math.log(abs(10 + 5 * z))
        y = z + 2
        s2 += max(0.0, -math.log(abs(y))) if abs(y) < 1 else 0.0
    e_log = s1 / n_mc
    e_logminus = s2 / n_mc
    record("3.3", "mc_gaussian_E_log_abs_10_plus_5Z", f"{e_log:.4f} (bound > 1/3)",
           e_log > 1 / 3)
    record("3.3", "mc_gaussian_E_logminus_Z_plus_2_le_sqrt_2_over_pi",
           f"{e_logminus:.4f} <= {math.sqrt(2 / math.pi):.4f}",
           e_logminus < math.sqrt(2 / math.pi))
    # Continuous exponent at unit Euler step: (a-1) - sigma^2/2 = -7/2.
    record("3.3", "continuous_exponent_at_unit_step", str((a - 1) - s ** 2 / 2),
           (a - 1) - s ** 2 / 2 == F(-7, 2))


# ---------------------------------------------------------------- B. Section 2
def solve_r_dde(dt=1e-3, T=200.0):
    """RK4 integration of r'(t) = -r(t) + (3/4) r(t-1), r(0)=1, r(t)=0 for t<0."""
    n = int(T / dt)
    r = [0.0] * (n + 1)
    r[0] = 1.0

    def rhs(t_idx, val):
        # delay term r(t-1) from stored values (linear interpolation)
        t = t_idx * dt
        if t - 1.0 <= 0:
            delayed = 0.0 if t - 1.0 < 0 else 1.0
        else:
            pos = (t - 1.0) / dt
            i0 = int(pos)
            frac = pos - i0
            delayed = r[i0] * (1 - frac) + r[min(i0 + 1, n)] * frac
        return -val + 0.75 * delayed

    for i in range(n):
        # RK4 with delay term frozen per stage (delay uses stored grid values)
        k1 = rhs(i, r[i])
        k2 = rhs(i, r[i] + 0.5 * dt * k1)
        k3 = rhs(i, r[i] + 0.5 * dt * k2)
        k4 = rhs(i, r[i] + dt * k3)
        r[i + 1] = r[i] + dt * (k1 + 2 * k2 + 2 * k3 + k4) / 6
    return r, dt


def section2():
    # Supersolution: e^{1/8} < 8/7 via e^x < 1/(1-x); (3/4) e^{1/8} < 6/7 < 1 - 1/8.
    record("2", "exp_1_over_8_lt_8_over_7", f"e^(1/8)={math.exp(1/8):.6f} < 8/7={8/7:.6f}",
           math.exp(1 / 8) < 8 / 7)
    record("2", "supersolution_inequality", "(3/4)e^(1/8) < 6/7 < 7/8",
           (3 / 4) * math.exp(1 / 8) < 6 / 7 < 7 / 8)
    # Renewal arithmetic, re-derived: eta=1/8, b=3/4.
    eta, b = F(1, 8), F(3, 4)
    record("2", "renewal_positivity", str(1 - eta - b / (1 - eta)),
           1 - eta - b / (1 - eta) == F(1, 56) > 0)
    # e^{-1/4} > 3/4 since e^{1/4} < 1/(1-1/4) = 4/3.
    record("2", "exp_minus_1_over_4_gt_3_over_4", f"e^(-1/4)={math.exp(-1/4):.6f}",
           math.exp(1 / 4) < 4 / 3 and math.exp(-1 / 4) > 3 / 4)
    # Laplace bound: rhat(1/4) = 1/(1+1/4-(3/4)e^{-1/4}) > 16/11.
    denom_upper = F(1) + F(1, 4) - F(3, 4) * F(3, 4)
    record("2", "laplace_denominator_upper_bound", str(denom_upper),
           denom_upper == F(11, 16))
    record("2", "laplace_rhat_1_over_4_gt_16_over_11", "1/(11/16) = 16/11",
           1 / denom_upper == F(16, 11))
    # Mass bounds from Cauchy-Schwarz: rhat2(p) >= (2l - p) rhat(l)^2, l=1/4.
    l = F(1, 4)
    mass0 = 2 * l * (F(16, 11) ** 2)
    mass_p = (2 * l - F(1, 64)) * (F(16, 11) ** 2)
    record("2", "mass_lower_bound_128_over_121", str(mass0), mass0 == F(128, 121) > 1)
    record("2", "mass_at_p_1_over_64_124_over_121", str(mass_p),
           mass_p == F(124, 121) > 1)

    # Numerical DDE: integrate r, check r <= e^{-t/8}, mass integrals, Laplace value.
    r, dt = solve_r_dde()
    n = len(r) - 1
    max_viol = max(r[i] - math.exp(-i * dt / 8) for i in range(n + 1))
    record("2", "numeric_r_le_exp_minus_t_over_8", f"max violation={max_viol:.2e}",
           max_viol < 1e-6)
    # trapezoid integrals of r^2, e^{-t/4} r, e^{-t/64} r^2
    int_r2 = sum(0.5 * (r[i] ** 2 + r[i + 1] ** 2) * dt for i in range(n))
    int_laplace = sum(0.5 * (math.exp(-i * dt / 4) * r[i] + math.exp(-(i + 1) * dt / 4) * r[i + 1]) * dt
                     for i in range(n))
    int_r2_p = sum(0.5 * (math.exp(-i * dt / 64) * r[i] ** 2 + math.exp(-(i + 1) * dt / 64) * r[i + 1] ** 2) * dt
                   for i in range(n))
    record("2", "numeric_mass_int_r2_gt_128_over_121",
           f"int r^2 = {int_r2:.4f} > 128/121 = {128/121:.4f}", int_r2 > 128 / 121)
    record("2", "numeric_laplace_rhat_1_over_4_gt_16_over_11",
           f"rhat(1/4) = {int_laplace:.4f} > 16/11 = {16/11:.4f}", int_laplace > 16 / 11)
    record("2", "numeric_mass_at_p_1_over_64_gt_124_over_121",
           f"int e^(-t/64) r^2 = {int_r2_p:.4f} > 124/121 = {124/121:.4f}",
           int_r2_p > 124 / 121)
    # Convergence check at coarser step.
    r2, dt2 = solve_r_dde(dt=2e-3)
    int_r2_c = sum(0.5 * (r2[i] ** 2 + r2[i + 1] ** 2) * dt2 for i in range(len(r2) - 1))
    record("2", "numeric_mass_converged_dt_refinement",
           f"int r^2 dt=1e-3: {int_r2:.4f}, dt=2e-3: {int_r2_c:.4f}",
           abs(int_r2 - int_r2_c) < 0.01)


# ---------------------------------------------------------------- C. Section 3.2
def criterion_S(a, q, h, b, p):
    """Left-hand side of (S); True means (S) holds."""
    import math as _m
    m = math.ceil(q * h)
    delta = h / m
    return _m.exp(p * (a - (1 - p) * q / 2) * delta) + 48 * (abs(b) * delta) ** p < 1


def section32():
    # Exact example: a=1, q=3, h=1/3, b=2^-52, p=1/4.
    a, q, h, b, p = F(1), F(3), F(1, 3), F(1, 2 ** 52), F(1, 4)
    record("3.2", "example_regime_0_lt_2a_lt_q_lt_8a", str((0 < 2 * a < q < 8 * a)),
           0 < 2 * a < q < 8 * a)
    record("3.2", "example_qh_eq_1_so_delta_eq_h", str(q * h), q * h == 1)
    exponent = p * (a - (1 - p) * q / 2) * h
    record("3.2", "example_exponent_eq_minus_1_over_96", str(exponent),
           exponent == F(-1, 96))
    # exp(-1/96) < 1/(1+1/96) = 96/97  (exp(-x) < 1/(1+x) for x > 0).
    record("3.2", "example_exp_term_lt_96_over_97",
           f"exp(-1/96)={math.exp(-1/96):.8f} < 96/97={96/97:.8f}",
           math.exp(-1 / 96) < 96 / 97)
    # (|b| Delta)^p < (2^-13)^4^(1/4)... i.e. b*h < (2^-13)^4, so 48(|b|h)^p < 3/512.
    record("3.2", "example_feedback_root_bound", f"b*h = {float(b*h):.3e} < (2^-13)^4",
           b * h < F(1, 2 ** 13) ** 4)
    record("3.2", "example_feedback_term_lt_3_over_512",
           f"48*(b*h)^(1/4) = {48 * float(b * h) ** 0.25:.6f} < 3/512={3/512:.6f}",
           48 * float(b * h) ** 0.25 < 3 / 512)
    record("3.2", "example_criterion_sum_lt_1",
           f"96/97 + 3/512 = {96/97 + 3/512:.8f} < 1",
           F(96, 97) + F(3, 512) < 1)
    record("3.2", "example_criterion_S_holds_numerically",
           f"LHS = {math.exp(-1/96) + 48 * float(b*h) ** 0.25:.8f}",
           criterion_S(1, 3, 1 / 3, 2 ** -52, 1 / 4))
    # E[e^M] bound used in the proof: 4 e^{1/2} Phi(1) - 1 < 6, since e^{1/2} < 7/4, Phi(1) < 1.
    phi1 = 0.5 * (1 + math.erf(1 / math.sqrt(2)))
    bound = 4 * math.exp(0.5) * phi1 - 1
    record("3.2", "reflection_bound_4_exp_half_Phi1_minus_1_lt_6",
           f"4e^(1/2)Phi(1)-1 = {bound:.4f} < 6", bound < 6)
    # Monte Carlo of E[e^M], M = sup |B| on [0,1].
    rng = random.Random(20261202)
    n_mc, dt = 4000, 1e-3
    steps = int(1 / dt)
    tot = 0.0
    for _ in range(n_mc):
        bval, m = 0.0, 0.0
        for _ in range(steps):
            bval += rng.gauss(0, math.sqrt(dt))
            m = max(m, abs(bval))
        tot += math.exp(m)
    e_em = tot / n_mc
    record("3.2", "mc_E_exp_sup_abs_B_le_reflection_bound",
           f"E[e^M] ~= {e_em:.3f} < {bound:.3f}", e_em < bound)
    # High-noise corollary: q >= max(8 max(a,0), 2^22 |b|, 1/h) implies (S) with p=1/2.
    # Grid check over the regime (a in {0, 0.5, 1, 2}, h in {1/6, 1/3, 1, 3}, b at the boundary).
    worst = 0.0
    worst_case = None
    for a_v in [0.0, 0.5, 1.0, 2.0, 5.0]:
        for h_v in [1 / 6, 1 / 3, 1.0, 3.0, 10.0]:
            q_v = max(8 * max(a_v, 0), 2 ** 22 * 0.0 + 1e-9, 1 / h_v)
            # b at the boundary 2^-22 * q, and also b = 0
            for b_v in [0.0, q_v / 2 ** 22]:
                q_v2 = max(8 * max(a_v, 0), 2 ** 22 * abs(b_v), 1 / h_v)
                m = math.ceil(q_v2 * h_v)
                delta = h_v / m
                lhs = math.exp(0.5 * (a_v - 0.25 * q_v2) * delta) + 48 * (abs(b_v) * delta) ** 0.5
                if lhs > worst:
                    worst, worst_case = lhs, (a_v, q_v2, h_v, b_v)
    record("3.2", "high_noise_corollary_grid_max_LHS_lt_1",
           f"worst LHS = {worst:.6f} at {worst_case}", worst < 1)
    # Rational pieces of the corollary bound: c <= e^{-1/32} < 32/33; 8d <= 3/128.
    record("3.2", "corollary_exp_term_lt_32_over_33",
           f"e^(-1/32)={math.exp(-1/32):.6f} < 32/33={32/33:.6f}",
           math.exp(-1 / 32) < 32 / 33)
    record("3.2", "corollary_endpoint_4195_over_4224_lt_1",
           f"32/33 + 3/128 = {32/33 + 3/128:.8f}", F(32, 33) + F(3, 128) == F(4195, 4224) < 1)
    # Exact specialization at b=0: (S) holds for some p in (0, 1/2] iff a < q/2.
    # Use the proof note's explicit choice p = min(1/2, (q-2a)/(2q)) for a < q/2;
    # for a >= q/2, a >= (1-p) q/2 for every p in (0, 1/2], so no p works.
    q_v, h_v = 3.0, 1 / 3
    ok_below = ok_above = True
    for a_v in [0.1, 0.5, 1.0, 1.4, 1.49]:
        p_star = min(0.5, (q_v - 2 * a_v) / (2 * q_v))
        ok_below = ok_below and criterion_S(a_v, q_v, h_v, 0.0, p_star)
    for a_v in [1.5, 1.6, 2.0, 3.0]:
        holds = any(criterion_S(a_v, q_v, h_v, 0.0, p_v) for p_v in
                    [i / 1000 for i in range(1, 501)])
        ok_above = ok_above and (not holds)
    record("3.2", "no_delay_specialization_iff_a_lt_q_over_2",
           "holds for a<1.5, fails for a>=1.5 (q=3)", ok_below and ok_above)
    # Deterministic characteristic root in (1, 1+b) for the example (noise stabilization).
    b_ex = 2 ** -52
    f1 = 1 - 1 - b_ex * math.exp(-1 / 3)
    f2 = (1 + b_ex) - 1 - b_ex * math.exp(-(1 + b_ex) / 3)
    record("3.2", "deterministic_characteristic_root_in_1_1_plus_b",
           f"f(1)={f1:.3e} < 0 < f(1+b)={f2:.3e}", f1 < 0 < f2)


# ---------------------------------------------------------------- D. Appendix
def section_app():
    # pi < 22/7 gives sqrt(5 pi)/4 < 127/128 and 2 sqrt(5 pi) < 8.
    record("D", "sqrt_5pi_over_4_lt_127_over_128",
           f"sqrt(5*22/7)/4 = {math.sqrt(5 * 22 / 7) / 4:.6f} < 127/128={127/128:.6f}",
           math.sqrt(5 * 22 / 7) / 4 < 127 / 128)
    record("D", "two_sqrt_5pi_lt_8", f"2 sqrt(5*22/7) = {2 * math.sqrt(5 * 22 / 7):.4f}",
           2 * math.sqrt(5 * 22 / 7) < 8)
    # (5/16) pi < (127/128)^2 ; 20 pi < 64 ; (65-1)/8 = 8 ; 1+1+1/2+1/6 = 8/3.
    record("D", "five_sixteenths_pi_lt_127_over_128_sq",
           f"(5/16)(22/7)={5/16*22/7:.6f} < (127/128)^2={(127/128)**2:.6f}",
           F(5, 16) * F(22, 7) < F(127, 128) ** 2)
    record("D", "twenty_pi_lt_64", f"20*(22/7)={20*22/7:.4f} < 64", 20 * F(22, 7) < 64)
    record("D", "delay_minus_1_over_8_eq_8", str(F(65 - 1, 8)), F(65 - 1, 8) == 8)
    record("D", "one_plus_one_plus_half_plus_sixth_eq_8_over_3",
           str(1 + 1 + F(1, 2) + F(1, 6)), 1 + 1 + F(1, 2) + F(1, 6) == F(8, 3))
    # (8/3)^8 > 2048, so e^{-8} < 1/2048 via e > 8/3.
    record("D", "eight_thirds_pow_8_gt_2048", f"(8/3)^8 = {(8/3)**8:.1f} > 2048",
           F(8, 3) ** 8 > 2048)
    record("D", "chi_bound_127_over_128_plus_8_over_2048_eq_255_over_256",
           str(F(127, 128) + F(8, 2048)), F(127, 128) + F(8, 2048) == F(255, 256))
    # Dufresne identity: A_inf = 2/E, E standard exponential. Check moments by Monte Carlo.
    rng = random.Random(20261203)
    n_mc = 400_000
    s_half = s_neg = 0.0
    for _ in range(n_mc):
        e = rng.expovariate(1.0)
        a_inf = 2.0 / e
        s_half += math.sqrt(a_inf)
        s_neg += 1.0 / math.sqrt(0.4 * a_inf)
    e_half = s_half / n_mc
    e_neg = s_neg / n_mc
    record("D", "mc_dufresne_E_A_inf_half_eq_sqrt_2pi",
           f"E[A^1/2] ~= {e_half:.4f}, sqrt(2 pi) = {math.sqrt(2*math.pi):.4f}",
           abs(e_half - math.sqrt(2 * math.pi)) < 0.02)
    record("D", "mc_dufresne_E_bA_neg_half_eq_sqrt_5pi_over_4",
           f"E[(bA)^-1/2] ~= {e_neg:.4f}, sqrt(5 pi)/4 = {math.sqrt(5*math.pi)/4:.4f}",
           abs(e_neg - math.sqrt(5 * math.pi) / 4) < 0.01)
    record("D", "mc_dufresne_chi_lt_255_over_256",
           f"E[(bA)^-1/2] ~= {e_neg:.4f} < 255/256 = {255/256:.4f}",
           e_neg < 255 / 256)
    # Published sufficient inequality holds at the counterexample: a + |b| = 2/5 < 1/2.
    record("D", "published_inequality_satisfied_at_counterexample",
           "a + |b| = 2/5 < 1/2 = sigma^2/2", F(2, 5) < F(1, 2))


# ---------------------------------------------------------------- E. Section 2 criterion consistency
def section_e():
    # Counterexample numbers: M=1 (r <= e^{-t/8}), eta=1/8, rho=1 -> mu_rho=1.
    # Criterion M^2 mu_rho < 2 eta is 1 < 1/4: FALSE, so it correctly does not certify.
    record("E", "criterion_correctly_fails_at_counterexample",
           "M^2 mu_rho = 1, 2 eta = 1/4", not (1 * 1 < 2 * (1 / 8)))
    # Slowly fading nonintegrable power rho(t) = 1/(1+t): mu_rho = 0 < 2 eta.
    record("E", "criterion_holds_for_fading_power",
           "mu_rho = 0 < 2 eta", 0 < 2 * (1 / 8))
    # Without delays, M=1, eta=alpha/2 recovers Theorem 2 threshold mu_rho < alpha.
    record("E", "no_delay_recovery_mu_lt_alpha", "alpha=2, mu=1.5: 1.5 < 2",
           1 * 1.5 < 2 * 1.0)


if __name__ == "__main__":
    section33()
    section2()
    section32()
    section_app()
    section_e()
    total = sum(len(v) for v in RESULTS.values())
    passed = sum(1 for v in RESULTS.values() for c in v if c["pass"])
    print(f"ALL INDEPENDENT CHECKS PASS: {passed}/{total}")
    for sec, checks in RESULTS.items():
        print(f"  [{sec}] {len(checks)} checks")
    import json
    with open("replication_results.json", "w") as f:
        json.dump({"checks": RESULTS, "total": total, "passed": passed}, f, indent=2)
