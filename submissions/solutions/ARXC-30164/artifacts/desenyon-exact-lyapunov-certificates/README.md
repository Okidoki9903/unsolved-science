# Exact global Lyapunov certificates, including log-polynomial V (ARXC-30164)

Problem: ARXC-30164, from Alfarano, Charton and Hayat, *Global Lyapunov functions: a long-standing open problem
in mathematics, with symbolic transformers* (arXiv:2410.08304). The general problem, finding a global
Lyapunov function for an arbitrary system, is **not** solved here. This contribution makes the
verification side exact, extends it to non-polynomial V, and adds new certified instances.

## What is in this folder

| File | Role |
|---|---|
| `lyapunov_cert.py` | **Exact checker.** Pure Python using only `fractions.Fraction`, with no floating point and no dependencies. It proves global Lyapunov stability, or global asymptotic stability (GAS), for `V = P + Σ c_i ln(1+s_i)` from rational SOS Gram certificates. PSD is checked by exact LDLᵀ. |
| `find_certs.py` | Numerical *search* for certificates: cvxpy/Clarabel SDP, Newton-polytope basis, rounding, then exact projection onto the coefficient constraints. Only the exact checker decides. |
| `synth_logpoly.py` | **Convex synthesis** of log-polynomial Lyapunov functions. With the s_i fixed, dV/dt = N/M has N linear in (coefficients of P, c_i), so all conditions form one SDP. |
| `test_lyapunov_cert.py` | Re-verifies all 14 certificates and runs 9 tamper/negative tests: forged Gram entries, an indefinite Gram that still matches the polynomial identity, claiming GAS with δ=0, an unstable f, c<0, ε=0, V(0)≠0. |
| `certs/` | Exact certificates for the 8 examples printed in arXiv:2410.08304 (Fig. 2, App. F.2, F.3, Table 14). |
| `certs_new/` | Exact certificates for 6 systems that do not appear in the paper (5 synthesized log-polynomial V, 1 polynomial V). |
| `chain3_growth.py` | Exact-formula numbers for the dead end below. |

Reproduce:

```
python3 test_lyapunov_cert.py                     # needs nothing but Python 3
python3 lyapunov_cert.py certs/fig2_B_AKP.json    # one certificate, full report
pip install numpy scipy cvxpy && python3 find_certs.py paper_examples.json out/ && python3 synth_logpoly.py new_systems.json out2/
```

## What a certificate proves

Each payload gives f, V and four SOS identities `q = zᵀGz` with rational G ⪰ 0:
P ≥ 0, s_i ≥ 0, `P + Σs_i − ε Σ x_j^{2r_j} ≥ 0` (ε>0), and `−N − δ Σ x_j^{2r'_j} ≥ 0`, where
`M = Π(1+s_i)`, `N = M ∇P·f + Σ c_i (M/(1+s_i)) ∇s_i·f`, so `dV/dt = N/M` with `M ≥ 1`.

These identities give the following:
- V(0)=0 and V>0 for x≠0. Every term is ≥ 0, and `P+Σs_i > 0` off the origin.
- V is radially unbounded: `V ≥ min(1,min c_i)·ln(1 + ε Σ x_j^{2r_j}/(m+1))` (using `P ≥ ln(1+P)`).
- `dV/dt ≤ 0` everywhere, which gives global Lyapunov stability. If δ>0, then `dV/dt < 0` for x≠0, which gives **GAS**.

## Results

### A. The paper's own examples, upgraded from numerical or local checks to exact global proofs

The paper checks polynomial V with a floating-point SOS solver, and non-polynomial V numerically
(shgo) or locally (dReal in a ball). Every example printed in the paper is correct. Exact results:

| Example | Exact verdict |
|---|---|
| Fig. 2 system A, V2 (also App. F.3) | GAS |
| App. F.3 system A, V1 | GAS |
| Fig. 2 system B (Ahmadi–Krstić–Parrilo), V = ln(1+5x0²)+x1² | **GAS, exact global proof** (the paper's check for this V was numerical) |
| App. F.2, V = 10x0²+2x0x1²+3x1⁴+6x1² | Lyapunov stable only |
| Table 14 #1, #2, #3 | GAS |
| Table 14 #4, V = 4x0²−2x0x1²+6x1⁴+4x1²+x2² | Lyapunov stable only |

**Note on F.2 and Table 14 #4.** Both systems have a whole line of equilibria, {x1 = 0} and {x1 = x2 = 0}
respectively, since f vanishes there identically. So the origin is stable but *not* asymptotically
stable, and no strict Lyapunov function exists. The V given in the paper satisfies its Definition 2.2
(non-strict), and that is exactly what the checker certifies. The checker refuses a GAS claim for them.

### B. New systems: certified GAS with log-polynomial V, synthesized convexly

All certificates are exact (`certs_new/`). The V below are the rounded SDP outputs; the common factor 1/100 is dropped here.

| System | Certified V | Polynomial Lyapunov function? |
|---|---|---|
| AKP2: x0'=−x0+x0x1, x1'=−x1 | x1² + ln(1+x0²) | **none** (Ahmadi–Krstić–Parrilo, IEEE CDC 2011; self-contained proof via the Lemma below) |
| AKP_quad: x0'=−x0+x0x1², x1'=−x1 | x1² + ln(1+x0²) (dV/dt numerator = −2x0²−2x1² exactly) | **none** (Lemma, transient exp(0.43K²)) |
| AKP_twogain: x0'=−x0+x0x1+x0x2, x1'=−x1, x2'=−x2 | x1²+x2² + ln(1+x0²) | **none** (contains AKP2 on the invariant plane x2=0) |
| AKP_mutual: x0'=−x0+x0x2, x1'=−x1+x1x2, x2'=−x2 | x2² + ln(1+x0²) + ln(1+x1²) | **none** (contains AKP2 on the invariant plane x1=0) |
| AKP_cubicdamp: x0'=−x0+x0x1, x1'=−x1−x1³ | x1² + ln(1+x0²) | exists: V = x0²+x1²+x0²x1²/10, also certified. The cubic damping bounds ∫x1 dt ≤ π/2, so the transient is bounded. |

**Lemma (growth obstruction).** Let x(t) be a trajectory with |x(T)| ≥ G and let V satisfy dV/dt ≤ 0.
(i) If V is a radially unbounded polynomial, then m(r)=min_{|x|=r}V is semialgebraic and tends to ∞, so
m(r) ≥ κr^α − C for some κ, α > 0 (growth dichotomy for one-variable semialgebraic functions). Hence
κG^α − C ≤ V(x(0)).
(ii) If V = P+Σc_i ln(1+s_i) with P, s_i ≥ 0 and c_i > 0 is radially unbounded, then V ≤ max(1, max c_i)(P+Σs_i). So q = P+Σs_i is
a radially unbounded polynomial, and V ≥ min(1, min c_i) ln(1+q/(m+1)) ≥ κ ln G − C.

- **AKP_quad.** From x(0)=(1,K), x1=Ke^{−t} and ln x0(1) = −1+K²(1−e^{−2})/2 ≥ 0.43K²−1. Part (i) gives
  κ e^{α(0.43K²−1)} − C ≤ V(1,K) ≤ poly(K), which fails for large K. So no polynomial Lyapunov function exists, strict or not.
- **AKP2** works the same way with ln x0(1) = −1+K(1−e^{−1}).

## Dead end (submitted separately): one level of logarithms cannot certify the AKP chain

The chain is x0'=x0(x1−1), x1'=x1(x2−1), x2'=−x2. It is GAS: x2→0, then x1→0, then ∫(x1−1)→−∞, and
the linearization is −I. Synthesis fails for it, and the reason can be proved.

From x(0)=(1,1,K): x2 = Ke^{−t}, x1 = exp(−t+K(1−e^{−t})), and
ln x0(2) = ∫₀²(x1−1) ≥ ∫₁² x1 − 2 ≥ e^{0.632K−2} − 2. Part (ii) of the Lemma gives
κ(e^{0.632K−2}−2) − C ≤ V(1,1,K) ≤ poly(K) + Σc_i ln(1+poly(K)) = poly(K), which is impossible for large K.

So **no radially unbounded V = P + Σ c_i ln(1+s_i) (P, s_i ≥ 0 polynomials, c_i > 0) is a Lyapunov function for
the 3-chain**, and the same holds for every longer AKP chain. A V for it must lie outside this class.
An exponential-type V from global linearization does work (follow-up PR: `y0 = x0 exp(x1 (e^{x2}-1)/x2)`, `dV/dt = -2V`). The 3-chain is a concrete open target for transformer- or SOS-based discovery.
Exact-formula numbers (`chain3_growth.py`): ln x0(2) = 567 at K=10 and 1.6·10⁶ at K=20, while ln|x(0)| ≈ 3.

## Limitations

- These are exact certificates for specific systems, not a general algorithm. The paper's general problem stays open.
- The growth-dichotomy step in the Lemma is a standard real-algebraic-geometry fact, cited rather than formalized.
- The "no polynomial Lyapunov function" claims rest on that Lemma, or on AKP 2011 plus restriction to an invariant plane.
- Nothing was run on the paper's test sets. Only the explicitly printed examples were used.
