# Heavy-ball on F_{μ,L}: exact Lyapunov / cycle / non-existence certificates (ARXM-30151, Open problem 2)

Source: Goujaud, Taylor and Dieuleveut, *Open Problem: Two Riddles in Heavy-Ball Dynamics* (arXiv:2502.19916).
**Open problem 2** asks: *do there exist parameters for which HB provably admits neither a Lyapunov function nor a
cycle, and if so, what happens there?* The paper describes the region only through a floating-point figure (Fig. 2).
Open problem 1 is settled (arXiv:2610.25104; Lean proof merged in PR #594).

HB_{γ,β}: `x_{t+1} = x_t − γ f'(x_t) + β (x_t − x_{t−1})`, with f in F_{μ,L}, L = 1, μ = 1/100.

**Main finding.** The blank region of the paper's Fig. 2 is, on our grids, an artifact of the paper's *one-step*
Lyapunov family. A history-h Lyapunov function (V_t depends on f, x, g at times t−h..t; h = 1 is the paper's family)
exactly certifies **linear convergence** at the boundary points where the one-step family provably fails.

Concretely, at (γ, β) = (324/125, 11/25), κ = 0.01, three things hold:
- **No one-step Lyapunov function.** An exact Farkas certificate shows that no Lyapunov function of the paper's form
  exists, for any ρ ≤ 1.
- **Linear convergence.** An exact **history-2 Lyapunov certificate** proves that HB converges linearly on all of
  F_{μ,L}, in every dimension (V_{t+1} ≤ 0.999·V_t and f(x_{t+1}) − f* ≤ V_{t+1}).
- **No cycle of any length.** Linear convergence excludes cycles of every length, which subsumes the separate exact
  exclusion of cycles of length ≤ 48.

So, reading "Lyapunov function" as the paper's one-step family, Question 1 of Open problem 2 has answer **yes** at
this point, and Question 2 ("what happens then?") has answer **HB converges linearly**, certified by a longer-history
Lyapunov function. Reading "Lyapunov function" in general, this point is not a "neither" point at all.

Five grids (49×49 each) are now exactly classified, apart from one cell:
- **κ = 0.2:** all 2,401 points. 1,808 converge linearly (16 need history 2–6) and 593 cycle.
- **κ = 0.1:** all 2,401 points. 1,761 converge linearly (10 of them need history 2–4) and 640 cycle.
- **κ = 0.05:** all 2,401 points. 1,740 converge linearly (9 need history 2–4) and 661 cycle.
- **κ = 0.005:** all 2,401 points. 1,719 converge linearly (8 need history 2–5) and 682 cycle.
- **κ = 0.01:** 2,400 of 2,401 points. 1,721 converge linearly (8 need history 2–4) and 679 cycle.

The remaining cell, (196/625, 24/25), sits numerically on the boundary. History-h Lyapunov margins stay at about −7·10⁻⁶ for h = 6, 8, 10 at ρ = 0.999999. Any-dimension cycle margins approach 0 near K = 30–31 (−1.4·10⁻⁶) and grow again for larger K (`last_point_h.py`, `last_point_h.out`). Neither side certifies. **This does not settle Open
problem 2 in general:** it covers five κ values (0.005, 0.01, 0.05, 0.1, 0.2) on one grid resolution, and the boundary curve itself is not covered.

## Certificates (all checked with `fractions.Fraction` only: no floating point, no numpy at check time)

| File | Certifies | Exact object |
|---|---|---|
| `hb_lyapunov.py` | **Lyapunov exists.** The paper's form V_t = l1(f_t−f*) + l2(f_{t−1}−f*) + q(x_{t−1}, g_{t−1}, x_t, g_t) satisfies V_{t+1} ≤ ρV_t and f_{t+1}−f* ≤ V_{t+1} on all of F_{μ,L}, in every dimension. | Rational l, P and multipliers on the F_{μ,L} interpolation inequalities. The residual forms are NSD, checked by exact LDLᵀ on their spans. |
| `hb_cycles.py` | **Cycle exists (1D).** | Rational K-periodic orbit. The forced gradients have sorted slopes in [μ, L]. |
| `hb_cycles_nd.py` | **Cycle exists (any dimension).** | Rational PSD Gram matrix W = VVᵀ of the iterates plus function values satisfying all K(K−1) interpolation inequalities. |
| `hb_farkas.py` | **No Lyapunov function of the paper's form exists, for any ρ ≤ 1.** | Farkas-type dual (Y_A, Y_B ⪰ 0, w). Covers all ρ ≤ 1 because, for β ≠ 0, a ρ < 1 certificate converts into a ρ = 1 one. |
| `hb_nocycle_nd.py` | **No K-cycle exists, in any dimension.** | Dual of the Gram SDP: λ_ij ≥ 0 with zero net flow and Σλ_ij Q_ij − τC ⪰ 0 with τ > 0. |
| `hb_lyap_h.py` | **History-h Lyapunov function exists** (h = 1 is the paper's family): V_t = Σ_{i≤h} l_i(f_{t−i}−f*) + q(x_{t−h..t}, g_{t−h..t}). Proves linear convergence on all of F_{μ,L}, any dimension, and hence excludes cycles of every length. | Same S-procedure over interpolation inequalities among {*, t−h, …, t+1}, residuals NSD on their spans by exact LDLᵀ. `test_interp_h.py` regression-tests the inequality for h = 1, 2, 3. |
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

## Result 4: history-h Lyapunov functions resolve the boundary

`certify_h_all.py`, `certify_h_rest.py`; each certificate is re-checked by `verify_map.py` or `verify_lyap_h.py`.

| Grid | Boundary cells left by one-step Lyapunov + cycles | Certified by history 2 / 3 / 4 | Left |
|---|---|---|---|
| κ = 0.01 | 9 | 3 / 2 / 3 | 1, (196/625, 24/25) |
| κ = 0.1 | 10 | 6 / 3 / 1 | 0 |
| κ = 0.05 | 9 | 7 / 1 / 1 | 0 |
| κ = 0.2 | 16 | 8 / 4 / 3 (+1 with h = 6) | 0 |
| κ = 0.005 | 8 (after 1 more Gram cycle) | 3 / 3 / 1 (+1 with h = 5) | 0 |

Every certified cell converges linearly, with ρ = 9999/10000 for V. In particular this covers the two "neither (paper's
family)" points of Results 2 and 3:
- (324/125, 11/25) at κ = 0.01: `lyap_h2_324_125_11_25.json`, `python3 verify_lyap_h.py lyap_h2_324_125_11_25.json`.
- (1628/625, 12/25) at κ = 0.1: certificate inside `map50_k01.json`.

*Numerical consistency check* (PEP, `hb_pep.py`): at (324/125, 11/25) the worst-case f(x_N) − f* from x_{−1} = x_0 is
1.06, 1.03, 0.90, 0.64, 0.47, 0.32, 0.22 for N = 5, 10, 20, 40, 60, 80, 100. That is about 0.98 per step, consistent
with linear convergence.

### Finer grid: κ = 0.01 at 99 × 99 (9,801 points)

`./full_pipeline_ng.sh 1/100 k001_ng100 100` gives 6,970 one-step Lyapunov points, 36 history-h Lyapunov points
(h = 2..6), and 2,793 exact cycles. **9,799 of 9,801 points are exactly classified** (`python3 verify_map.py
map50_k001_ng100.json.gz 1/100`, 0 failures). The two unresolved cells are numerically on the boundary:
- (196/625, 24/25), the same cell as on the coarse grid;
- (1127/500, 61/100), whose best any-dimension cycle margin is −3.7·10⁻⁷.

At four times the resolution, every blank cell of the paper's family again resolves to linear convergence or a
cycle, except cells lying on the boundary curve itself.

## Result 6: continuum (region) certificates

`hb_region.py` checks that **one** history-h Lyapunov certificate is valid for **every** (γ, β) in a box.
- *Fixed parts.* The linear (function-value) conditions do not depend on (γ, β), so they are checked once, exactly.
- *Varying parts.* The residual forms are polynomial matrices in (γ − γ_c, β − β_c), computed exactly. The affine
  part is checked to be NSD with margin δ at the 4 box corners, by exact LDLᵀ; by convexity it is then NSD on the
  whole box. δ bounds the degree-≥2 terms through exact Frobenius norms.
- *Frame.* For condition (B) a parameter-free frame is used (drop g_{t−h}), which is valid since β ≠ 0 on the box.
- *Search.* The certificate is found by a robust SDP imposed at all four corners at once.

**Theorem (exact certificate `box_324_125_11_25.json`, `python3 verify_region.py box_324_125_11_25.json`).** For
μ/L = 1/100, heavy-ball converges linearly, with V_{t+1} ≤ (9999/10000)·V_t for one fixed history-2 V, for every
(γ, β) in the box [324/125 − 1/256, 324/125 + 1/256] × [11/25 − 1/256, 11/25 + 1/256]. The box contains the point
(324/125, 11/25), where the paper's one-step Lyapunov family provably fails (Farkas). So the set of parameters where
HB converges but the one-step family does not certify it has nonempty interior around that point. This is a
statement about a continuum, not only about grid points.

**Boundary band, continuum version** (`tile_boundary.py`, `boxes_k001_ng100.json`,
`python3 verify_boxes.py boxes_k001_ng100.json`). For each of the 36 cells of the 99 × 99 κ = 0.01 grid that only
history-h certificates reach, the largest robust box was certified. **33 of the 36 are covered by exactly verified
boxes**, with half-widths 1/4096 to 1/128 (h = 2, 3) and a total area of about 1.3·10⁻³. All 33 re-verify with 0
failures. Each box is an open set of parameters on which heavy-ball provably converges linearly with one fixed
history-h V. These open sets lie along the boundary region that the one-step family leaves blank.

## Result 7: exact region classification of the parameter triangle (κ = 0.01)

The results above certify grid **points**. `hb_cells.py` certifies whole **cells**.

*Coordinates.* Write γ = 2t(1 + β). Then the stability triangle of HB on quadratics,
{0 < β < 1, 0 < γ < 2(1 + β)}, becomes the unit square in (t, β). Its (γ, β)-area is 3.
- A rectangle [t₀, t₁] × [b₀, b₁] maps to a convex trapezoid with the 4 vertices (2t(1 + b), b).
- The trapezoid's (γ, β)-area is exactly (t₁ − t₀)(b₁ − b₀)(2 + b₀ + b₁).

*Cycle cells.* For a fixed 1D cycle X, the forced gradients are g = M(β)X/γ. Multiplying the 1D interpolation
constraints μd ≤ Δg ≤ Ld by γ makes them **linear in (γ, β)**, and the sorted order of the x's does not depend on
the parameters. So the set of (γ, β) at which X is a cycle is a convex polygon. If X is a cycle at the 4 trapezoid
vertices, it is a cycle on the whole cell: heavy-ball does not converge anywhere in the cell.

*Convergence cells.* One history-h Lyapunov certificate is valid on the whole trapezoid, by the test of Result 6:
- the affine part is checked by exact LDLᵀ at the 4 trapezoid vertices (convexity);
- the degree-≥2 part is bounded by exact Frobenius norms over a box that contains the trapezoid.

The certificates use h = 1 or 2 and ρ = 9999/10000. Their multipliers are stored with small denominators: they are
rounded, and the linear equalities are then restored exactly by re-solving a few pivot unknowns (`compact_cert`).

*Run.* `run_cells.py` covers the 49 × 49 grid cells of `map50.json` with an adaptive quadtree up to depth 3, and
`refine_cells.py` adds 2 more levels on the unresolved cells. The covered square is
[1/100, 99/100]² in (t, β), which is 96.04% of the triangle.

**Theorem (exact, `cells_k001_ng50.json.gz`, `python3 verify_cells.py cells_k001_ng50.json.gz`).**
For μ/L = 1/100, the covered square is tiled by 19,205 pairwise disjoint certified cells plus an open remainder.
As exact fractions of the triangle's (γ, β)-area:

| | fraction of triangle | exact (γ, β)-area |
|---|---|---|
| heavy-ball converges linearly (one fixed history-h V per cell, 16,113 cells) | **63.39%** | 7789405569/4096000000 |
| heavy-ball has a cycle, so it does not converge (one fixed 1D cycle per cell, 3,092 cells) | **32.12%** | 123340009/128000000 |
| unresolved | 0.53% | 65109343/4096000000 |
| outside the covered square (the edges t → 0, t → 1, β → 0, β → 1) | 3.96% | |

The verifier checks the following, all in pure Python with exact rationals:
- every cell certificate;
- that the cells are pairwise disjoint and lie inside the covered square;
- every area.

It rejects a swapped cycle, a zeroed multiplier and a duplicated (overlapping) cell. Re-verification takes about
3 minutes.

The unresolved 0.53% has two parts:
- the band along the convergence/cycle boundary curve, where each side's margin goes to 0;
- a thin strip at small step size (t ≤ 0.03, β ≥ 0.84), where convergence is slow and the higher-order bound
  nearly cancels the SDP margin.

Refining from depth 3 to depth 5 reduced the unresolved area from 1.39% to 0.53% of the triangle.

**Second condition number (κ = 0.1; `cells_k01_ng50.json.gz`, `python3 verify_cells.py cells_k01_ng50.json.gz`).**
This is the same pipeline on `map50_k01.json.gz` (μ/L = 1/10, quadtree depth 5): 9,946 certified cells, with
0 exact re-verification failures and a disjoint tiling.

| κ = 0.1 | fraction of triangle | exact (γ, β)-area |
|---|---|---|
| converges linearly (6,893 cells) | **65.04%** | 3995911817/2048000000 |
| cycles, no convergence (3,053 cells) | **30.44%** | 3740595333/4096000000 |
| unresolved (boundary band) | 0.56% | 68976233/4096000000 |
| edges not covered | 3.96% | |

So, on 95.5% (κ = 0.01) and 95.5% (κ = 0.1) of the stability triangle, every parameter pair is certified to either converge linearly
or cycle, and this holds on open regions, not only at sampled points. No region where neither happens has been
found. This is the region-level version of the dichotomy conjecture below. It is not a proof of that conjecture:
the boundary band and the edges are not covered.

## Conjecture suggested by the data (not proved)

**Dichotomy conjecture.** For heavy-ball on F_{μ,L}, every parameter pair (γ, β) off the convergence/cycle boundary
does exactly one of two things:
- converges linearly, certified by a Lyapunov function with finite history h; or
- admits a cycle, in 1D or in higher dimension.

Evidence: across the five 49 × 49 grids (κ = 0.005, 0.01, 0.05, 0.1, 0.2) and the 99 × 99 grid at κ = 0.01, which
together contain 21,806 points, every point is exactly certified one way or the other. The exceptions are three cells
(two of them distinct, plus one shared by two grids) that sit numerically on the boundary, with margins of 10⁻⁷ to
10⁻⁵ on both sides.

If the conjecture holds, Open problem 2 has this answer:
- "neither Lyapunov nor cycle" happens only on the boundary itself, once Lyapunov functions with longer history are
  allowed;
- the paper's blank region comes from restricting to history 1.

A counterexample would be a point that is strictly inside the blank region, where no finite-history Lyapunov function
exists and no cycle of any length exists.

## Reproduce

```
python3 test_interp.py                          # interpolation inequality regression
python3 verify_map.py map50.json 1/100          # all map certificates (pure Python)
python3 verify_farkas.py farkas_324_125_11_25.json
python3 verify_nocycle_nd.py nocycle_nd_324_125_11_25.json
python3 verify_cells.py cells_k001_ng50.json.gz  # region classification (~3 min)
python3 verify_cells.py cells_k01_ng50.json.gz   # same at kappa = 0.1
pip install numpy scipy cvxpy                   # only for the searches:
python3 run_map.py 1/100 50 map50.json && python3 resolve_none.py 24
```

## Limitations

- Five κ values (0.005, 0.01, 0.05, 0.1, 0.2) and one grid resolution are covered (`full_pipeline.sh MU TAG` reproduces any κ).
- The "no Lyapunov" statement is for the paper's one-step family (longer histories do succeed there, see Result 4), certified by the standard interpolation-based S-procedure.
  It is not a statement about all Lyapunov functions.
- "No cycle" is proved only up to the stated length K.
- Gram rank 3 is what the SDP returned. The minimal dimension of those cycles may be 2.
