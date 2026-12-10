# FORM-20750: the Sylvester boosting gap at t = n^(1/(l+1)), and Conjecture 2 at every order n = 2^k, k >= 449

**Type: reduction (partial, strengthening of known refutations). Not a solution.** Both conjectures of the source
were already refuted before this submission; see "Prior art". FORM-21191 is the same paper under a second ID.

## Verbatim question

J. Nie, M. K. Warmuth, S. V. N. Vishwanathan, X. Zhang, *Open Problem: Lower bounds for Boosting with Hadamard
Matrices*, COLT 2013, JMLR W&CP 30, http://proceedings.mlr.press/v30/Nie13.pdf.

Section 2, page 2: "Let n = 2^k and H be the n × n Hadamard matrix. Define Ĥ to be H with first row removed. We use
game matrix U = [Ĥ; −Ĥ] and let val_D(U) denote val([U; −U]). Notice that by definition 1,
val_D(U) = − min_{w∈S^n} ‖Uw‖_∞ ≤ 0."

Page 3: "**Conjecture 1** There are fixed fractions c, c′ ∈ (0, 1) and n0 such that the gap of Ĥ is lower bounded as
follows: ∀n ≥ n0 and log n ≤ t ≤ c n: val_D(Ĥ) − max_{Ĥ_t} val_D(Ĥ_t) ≥ c′ √(log n / t)."

Page 3: "**Conjecture 2** For any (n−1)×n dimensional ±1 valued matrix U satisfying val_D(U) = 0, the following
inequality holds for 1 ≤ t ≤ n: max_{Ĥ_t} val_D(Ĥ_t) ≤ max_{U_t} val_D(U_t), where Ĥ_t is any t column sub-matrix of Ĥ
and U_t is any t column sub-matrix of U."

## What Lean proves (`SylvesterGap.lean`, for the Sylvester matrix)

1. `maxValD_hhat_ge`: for 1 ≤ M ≤ k ≤ (l+1)M, the best t = 2^M columns of Ĥ (n = 2^k) have value at least -2^l/√t.
2. `conjecture1_fails_at_scale`: for every l ≥ 1, all constants c, c' > 0 and every n0 there is n = 2^k ≥ n0 with
   t^(l+1) = n, log n ≤ t ≤ c n, and gap < c' √(log n / t). So the conjectured rate fails for the Sylvester matrix at
   every scale t = n^(1/2), n^(1/3), n^(1/4), ... Corollary `not_conjecture1`.
3. `conjecture2_gap`: for every k ≥ 449, at n = 2^k and t = 2^⌈k/2⌉, some (n-1)×n sign matrix U with val_D(U) = 0 has
   max val_D(U_t) ≤ -3/√t, while max val_D(Ĥ_t) ≥ -2/√t.
4. `not_conjecture2`: Conjecture 2 fails at n = 2^k for **every** k ≥ 449.

## Proof idea

For Ĥ: the columns are characters of F_2^k. With q = 2^M, use the q columns (multiset) that send a row to
x ↦ Tr(u_0 x + Σ_{i=1..l} u_i x^(2^i+1)) on GF(q). Squaring the character sum and using Frobenius invariance of the
trace reduces it to counting roots of one polynomial of degree at most 4^l, so every nonzero row has |sum| ≤ 2^l √q.
This is the standard small-bias / Gold-function argument; no Weil bound is used.

For U: choose an (n-1)×n sign matrix at random. Split t coordinates into 64 equal blocks. In each block the signed sum
reaches half its l2 norm with probability at least 1/10 (second and fourth moments). Independence and Cauchy-Schwarz
give |Σ w_j ε_j| ≥ 4‖w‖_1/√t with probability at least 10^-64. A union bound over a grid of signed weights gives a
matrix with ‖Uw‖_∞ ≥ 3/√t for all signed t-sparse w with ‖w‖_1 = 1. Flipping column signs along a kernel vector
(which exists because n-1 < n) makes val_D(U) = 0 and keeps the property.

## Correspondence with the source

| Source | Lean |
| --- | --- |
| H, n = 2^k | `sylvester k`, entry (-1)^(common one bits). `sylvester_hadamard` proves row orthogonality, `sylvester_first_row` the all-ones first row |
| Ĥ, first row removed | `hhat k : Matrix (Fin (2^k-1)) (Fin (2^k)) ℝ` |
| S^t | `simplex` |
| val(U_t) = max_w min_r [U_t w]_r, eq. (1) | `val` (supremum over the simplex of the infimum over rows) |
| val_D(U) = val([U; -U]) | `valD`, with `Matrix.fromRows U (-U)` |
| val_D(Ĥ) = 0 | proved: `valD_hhat` |
| max over t column sub-matrices | `maxValD`, over `Finset`s of exactly t columns |
| Conjecture 1 | `Conjecture1`, quantifiers in the source's order, natural log |
| Conjecture 2 at n = 2^k | `Conjecture2 k` |

Suprema are real `iSup`s; boundedness and nonemptiness are proved where used (`valD_bdd`, `nonempty_simplex`), so no
junk values enter. There are no hypothesis bundles: the main theorems assume only the numeric ranges shown. A binary
log gives a larger right side in Conjecture 1 and the result still holds after adjusting c', which is arbitrary; the
condition "log n ≤ t" then also holds for large n, but that variant is not the one formalized.

## Prior art

- Conjecture 1: refuted by A. Grønlund, K. G. Larsen, A. Mathiasen, *Optimal Minimal Margin Maximization with
  Boosting*, arXiv:1901.10789 (ICML 2019). Their upper bound is a gap O(√(log(n/T)/T)), for every matrix. It gives
  o(√(log n/T)) only when T = n^(1-o(1)) (their Section 1.2), so it does not cover t = n^(1/2) and below.
- Conjecture 2: refuted for the Sylvester matrix at (n, t) = (16, 6), with a Lean proof, by Q. Wu, 27 November 2026,
  https://github.com/KenWuqianghao/kenwu-lab/pull/24, doi:10.5281/zenodo.24613532. Its "Limits" section says "We give
  one pair (n,t)=(16,6). We do not know if Conjecture 2 fails for other pairs." That paper was found during our
  literature search, before the Lean work here started. No code from it is used.
- The ingredients are standard: small-bias sets from Gold/BCH functions, Paley-Zygmund and Rademacher tail lower
  bounds (Montgomery-Smith 1990; Klein-Young 1999 for random matrices). Combining Klein-Young or Grønlund-Larsen-
  Mathiasen's random lower bound with a small-bias set already suggests item 4 asymptotically; we found nobody who
  states it, and the explicit range k ≥ 449 and the formal proof are ours.

Searches (30 November 2026): OpenAlex works citing W146899193 (one: arXiv:1901.10789); OpenAlex title/abstract
searches "boosting Hadamard matrices minimal margin lower bound", "boosting margin lower bound epsilon-biased sets
Hadamard", "epsilon-biased set bent function boosting game value Hadamard columns"; web searches for the title with
"conjecture refuted", "epsilon-biased", "asymptotic", "(x, x^3) BCH"; GitHub issues and PRs of this repository for
FORM-20750 and FORM-21191 (only issue 23, which lists them as duplicates). Semantic Scholar returned HTTP 429, and
Google Scholar and the first author's thesis were not searched, so an earlier statement could have been missed.

## Scope and what stays open

- Only the Sylvester reading of "the n × n Hadamard matrix". Nothing is proved for other Hadamard matrices, so the
  reading "for some Hadamard matrix of order n" of Conjecture 2 stays open here.
- Conjecture 2 is refuted at one t per order. Orders 2^k with 5 ≤ k ≤ 448 are not treated. The threshold 449 comes from
  crude constants (10^-64) and is not claimed to be sharp.
- The exact growth of the Sylvester gap between t = log n and t = n is not determined.

## Checks

`python tools/lean_check.py <this folder>/SylvesterGap.lean` passes. Before the Lean work the character-sum bound was
tested numerically: all u for q^(l+1) ≤ 5000 and 1500 random u otherwise, for q = 4..64 and l = 1, 2; it was attained
with equality in several cases. The 1/10 block probability was tested on 400 random weight vectors (minimum 0.1875).
