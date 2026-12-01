# Heavy-ball on F_{μ,L}: exact Lyapunov / cycle / non-existence certificates (ARXM-30151, Open problem 2)

Source: Goujaud, Taylor and Dieuleveut, *Open Problem: Two Riddles in Heavy-Ball Dynamics* (arXiv:2502.19916).
**Open problem 2** asks: *do there exist parameters for which HB provably admits neither a Lyapunov function nor a
cycle, and if so, what happens there?* The paper describes the region only through a floating-point figure (Fig. 2).
Open problem 1 is settled (arXiv:2610.25104; Lean proof merged in PR #594).

HB_{γ,β}: `x_{t+1} = x_t − γ f'(x_t) + β (x_t − x_{t−1})`, with f in F_{μ,L}, L = 1, μ = 1/100.

**This does not settle Open problem 2.** It contributes three things:
1. Exact certificate tools for all four statements: Lyapunov exists, cycle exists, no Lyapunov, no cycle up to length K.
2. An exactly certified version of the paper's map at κ = 0.01.
3. One explicit parameter point with exact proofs of *both* non-existence statements, within the stated families.

## Certificates (all checked with `fractions.Fraction` only: no floating point, no numpy at check time)

| File | Certifies | Exact object |
|---|---|---|
| `hb_lyapunov.py` | **Lyapunov exists.** The paper's form V_t = l1(f_t−f*) + l2(f_{t−1}−f*) + q(x_{t−1}, g_{t−1}, x_t, g_t) satisfies V_{t+1} ≤ ρV_t and f_{t+1}−f* ≤ V_{t+1} on all of F_{μ,L}, in every dimension. | Rational l, P and multipliers on the F_{μ,L} interpolation inequalities. The residual forms are NSD, checked by exact LDLᵀ on their spans. |
| `hb_cycles.py` | **Cycle exists (1D).** | Rational K-periodic orbit. The forced gradients have sorted slopes in [μ, L]. |
| `hb_cycles_nd.py` | **Cycle exists (any dimension).** | Rational PSD Gram matrix W = VVᵀ of the iterates plus function values satisfying all K(K−1) interpolation inequalities. |
| `hb_farkas.py` | **No Lyapunov function of the paper's form exists, for any ρ ≤ 1.** | Farkas-type dual (Y_A, Y_B ⪰ 0, w). Covers all ρ ≤ 1 because, for β ≠ 0, a ρ < 1 certificate converts into a ρ = 1 one. |
| `hb_nocycle_nd.py` | **No K-cycle exists, in any dimension.** | Dual of the Gram SDP: λ_ij ≥ 0 with zero net flow and Σλ_ij Q_ij − τC ⪰ 0 with τ > 0. |
| `hb_nocycle.py` | No 1D K-cycle exists. Subsumed by the any-dimension version; kept for small K. | LP Farkas certificate for every ordering. |

`test_interp.py` checks the interpolation inequality used by every module against the direct
Taylor–Hendrickx–Glineur formula on random rational data. It also checks tightness on f = μx²/2 and f = Lx²/2.
*An earlier draft had the sign of the −2(μ/L)⟨g_j−g_i, x_j−x_i⟩ term flipped. All results below were recomputed after the fix.*

Controls:
- **(γ, β) = (1, 0)**, gradient descent: Lyapunov certified, and no Farkas certificate.
- **(3, 9/10):** exact 3-cycle, and the any-dimension no-cycle certificate fails exactly at K = 3.
- **(49/125, 24/25):** the no-cycle certificates hold for K ≤ 11 and fail at K = 12, where an exact 12-cycle in R³ exists.

## Result 1: exactly certified map, κ = 0.01, β = i/50, γ = j/50 · 2(1+β), i, j = 1..49 (2,401 points)

| Class | Points |
|---|---|
| Lyapunov, linear convergence (ρ = 9999/10000), exact | **1,713** |
| Cycle, exact | **679**: 672 1D rotation-type, 4 1D exhaustive-ordering, 3 any-dimension (Gram rank 3, K = 11–13) |
| Unresolved | **9** |

`python3 verify_map.py map50.json 1/100` re-verifies all 2,392 certificates. Result: 0 failures.

The Lyapunov and cycle regions meet along a sharp curve. The 9 unresolved cells all lie on that curve, roughly one
per row. At this resolution, the blank area of the paper's Fig. 2 is resolved except along the boundary itself.
Three boundary cells needed cycles found only by the any-dimension search: their Gram matrices have rank 3, and
the 1D searches found no cycle there.

## Result 2: a point with neither, under exact proof within the stated families

At **(γ, β) = (324/125, 11/25)**, κ = 0.01 (an unresolved boundary cell):

- **No Lyapunov function of the paper's form exists, for any ρ ≤ 1.**
  `python3 verify_farkas.py farkas_324_125_11_25.json`
- **No heavy-ball cycle of length K = 2, …, 24 exists, in any dimension.**
  `python3 verify_nocycle_nd.py nocycle_nd_324_125_11_25.json` (K ≤ 48: see `nocycle_nd_324_125_11_25_K48.json` if present)

The dual margins τ_K stay of order 10⁻⁴ for K = 19–24. They give no sign of a cycle appearing at a larger K, but
they don't exclude one. So this is a concrete candidate for the first question of Open problem 2. A full answer
would need either a proof for all K (for example a uniform-in-K dual certificate) or a cycle at larger K. The
second question, what HB *does* there, is untouched.

## Result 3: the same picture at κ = 0.1

The same pipeline (`run_map.py 1/10 50 map50_k01.json`, then `resolve_none.py 24 1/10 map50_k01.json`) at μ/L = 1/10:

| Class | Points |
|---|---|
| Lyapunov (exact) | **1,751** |
| Cycle (exact) | **640** (635 1D rotation, 4 1D exhaustive, 1 Gram) |
| Unresolved | **10**, all on the Lyapunov/cycle boundary |

All 2,391 certificates re-verify (`python3 verify_map.py map50_k01.json 1/10`). Exact Farkas certificates show that
no Lyapunov function of the paper's form exists at 8 of the 10 unresolved points.

At **(γ, β) = (1628/625, 12/25), κ = 0.1**:
- **No Lyapunov function of the paper's form (any ρ ≤ 1):** `python3 verify_farkas.py farkas_k01_1628_625_12_25.json`.
- **No cycle of length 2..24 in any dimension:** `python3 verify_nocycle_nd.py nocycle_nd_k01_1628_625_12_25.json`.

So the "neither (within the stated families)" phenomenon of Result 2 is not specific to κ = 0.01.

## Reproduce

```
python3 test_interp.py                          # interpolation inequality regression
python3 verify_map.py map50.json 1/100          # all map certificates (pure Python)
python3 verify_farkas.py farkas_324_125_11_25.json
python3 verify_nocycle_nd.py nocycle_nd_324_125_11_25.json
pip install numpy scipy cvxpy                   # only for the searches:
python3 run_map.py 1/100 50 map50.json && python3 resolve_none.py 24
```

## Limitations

- Two κ values (0.01, 0.1) and one grid resolution are covered.
- The "no Lyapunov" statement is for the paper's family, certified by the standard interpolation-based S-procedure.
  It is not a statement about all Lyapunov functions.
- "No cycle" is proved only up to the stated length K.
- Gram rank 3 is what the SDP returned. The minimal dimension of those cycles may be 2.
