# Chromatic numbers of space-times: the Busemann case α = 1, and a formal proof for α = 2

Claim type: **reduction**. The new part answers one endpoint (α = 1) of one question in a paper with
several questions. The paper's First open problem was already settled by Davies (2023). That part is
a formalisation of known work.

Lean file: `SpaceTime.lean` (namespace `SpaceTime`).

## 1. The questions, verbatim

O. Kosheleva, V. Kreinovich, *On chromatic numbers of space-times: open problems*. Read in the
authors' report UTEP-CS-08-42, <https://www.cs.utep.edu/vladik/2008/tr08-42.pdf> (4 pages), not in
the journal version (Geombinatorics 19 (2009) 14–17). Formulas transcribed to plain text.

Page 1: "τ(A,B) = √((a0−b0)² − (a1−b1)² − … − (an−bn)²) which is defined when (a0−b0)² − (a1−b1)² − …
− (an−bn)² ≥ 0", and "ρ(A,B) = √((a1−b1)² + … + (an−bn)² − (a0−b0)²)" in the opposite case. Pages 1–2:

> χ_τ(R^{1,n}), the smallest number of colors in a coloring of R^{1,n} in which no two points A and B
> with τ(A,B) = 1 have the same color;
> χ_ρ(R^{1,n}), the smallest number of colors in a coloring of R^{1,n} in which no two points A and B
> with ρ(A,B) = 1 have the same color;
> χ_τρ(R^{1,n}), the smallest number of colors in a coloring of R^{1,n} in which no two points A and B
> with τ(A,B) = 1 or ρ(A,B) = 1 have the same color.

Page 2:

> **First open problem.** What is the value of χ_τ(R^{1,1})? Is it finite?

Page 3:

> **Case of Busemann space-time metrics.** What if instead of the Minkowski definitions of τ(A,B) and
> ρ(A,B), we take a real number α ≥ 1 and consider more general *Busemann metrics* (Busemann 1967,
> Kreinovich 1998)
> τ_α(A,B) = ((a0−b0)^α − (a1−b1)^α − … − (an−bn)^α)^{1/α}
> (defined when (a0−b0)^α − (a1−b1)^α − … − (an−bn)^α ≥ 0) and
> ρ_α(A,B) = ((a1−b1)^α + … + (an−bn)^α − (a0−b0)^α)^{1/α}
> (defined when (a0−b0)^α − (a1−b1)^α − … − (an−bn)^α ≤ 0)?

Pages 3–4: "**Case of general pseudo-Euclidean spaces.** What if we consider a general pseudo-Euclidean
space R^{m,n} …" with D(A,B) = Σ_{i≤m}(a_i−b_i)² − Σ_{j>m}(a_j−b_j)², τ = √D where D ≥ 0 and
ρ = √(−D) where D ≤ 0.

## 2. What is proved

| case | theorem | statement | status |
|---|---|---|---|
| α = 1, n = 1 | `busemann_one_plane` | χ_τ = χ_ρ = χ_τρ = **4** | no earlier result found |
| α = 1, all n | `busemann_one_all` | 2^{n+1} ≤ χ_τ, and χ_τ, χ_ρ, χ_τρ ≤ 2^{2^n}, so all three are **finite** | no earlier result found |
| α = 1, n ≥ 1 | `busemann_one_rho` | 4 ≤ χ_ρ | no earlier result found |
| all real α ≥ 1, m, n ≥ 1 | `busemann_general` | χ_τ ≥ 3, χ_ρ ≥ 3, and countably many colours suffice for τρ | α = 2 is in the source and folklore |
| α = 2, all m, n ≥ 1 | `minkowski` | no finite number of colours suffices for τ, ρ or τρ, and ℕ suffices. So each value is ℵ₀ | **known** (Graham 1980, Davies 2023) |
| α = 1 without absolute values | `literal_one` | exactly 2 colours | trivial |

So the answer to "What if …?" depends on α. The value is infinite at α = 2 and finite at α = 1.

## 3. Proof

**Upper bound, α = 1** (`upper_bound`). For a difference vector Δ there is a sign vector e with
ℓ_e(Δ) = Δ₀ + Σ ±Δ_j = ±(|Δ₀| − Σ|Δ_j|) (`exists_lin`). Colour A by the parities of ⌊ℓ_e(A)⌋ over
all 2ⁿ sign vectors e. If Δ has form ±1, then ℓ_e changes by exactly ±1 for some e, and that parity
flips.

**Lower bound, n = 1, in words.** Use null coordinates u = x₀ + x₁, v = x₀ − x₁. Two points are at
temporal distance 1 if Δu and Δv have the same sign and min(|Δu|,|Δv|) = 1. For each integer j look at the
four points (0,j), (1,j), (2,j+1), (3,j+1). With finitely many colours, two indices j < j′ give the
same four colours. Any two of the four positions are joined by an edge inside one pattern or between
the two patterns, so the four colours are distinct.

**Lower bound, all n** (`lower_bound`). Induction on n. Along the null direction (1,0,…,0,1) take the
limit of the colours along an ultrafilter. The limit is a proper colouring of R^{1,n−1}, for every
choice of the starting heights (`limit_coloring`). Take two such limits, one unit of height apart,
with the second one translated far away and with a second ultrafilter limit over the translation. A
point of the first family and a point of the second are then joined at the same limit index. So the
two proper colourings of R^{1,n−1} have disjoint ranges, and the number of colours at least doubles.

**α = 2** (`graham`, `minkowski_plane_not_colorable`). Graham's argument by induction on the number of
colours, with van der Waerden replaced by Mathlib's Hales–Jewett theorem (which bounds the common
difference). Then the change of coordinates to a hyperbola uv = 1, as in Davies. Countably many
colours suffice because the forbidden set misses a neighbourhood of 0. That remark is also on
MathOverflow (question 201790), which states χ = ℵ₀ with reference to Davies.

## 4. Definition by definition

* `Pt m n` is R^{m,n}: functions on `Fin m ⊕ Fin n`, time coordinates on the left. R^{1,n} is `Pt 1 n`.
* `form α x = Σ |x_i|^α − Σ |x_j|^α` (real powers). At α = 2 it is the pseudo-Euclidean D (`form_two`).
* `tau α m n`: A ≠ B, `0 ≤ form α (A−B)` ("defined when") and `(form α (A−B))^{1/α} = 1`. For α = 2 the
  root is the square root (`tau_two_adj`).
* `rho α m n`: the same with `−form`. `tauRho = tau ⊔ rho`, i.e. τ = 1 or ρ = 1.
* Smallest number of colours: Mathlib's `SimpleGraph.chromaticNumber : ℕ∞`. The value `⊤` together with
  a colouring by ℕ is ℵ₀.
* **Absolute values.** The source prints (a_i−b_i)^α without bars. For non-integer α those powers are
  undefined for negative differences, and for α = 2 the bars change nothing, so `form` uses bars. With
  no bars at α = 1 the formula is one linear functional, and the answer is 2 (`literal_one`).
* The theorems have no hypotheses except α ≥ 1 and m, n ≥ 1, so nothing can be vacuous.

## 5. Prior art

* R. Graham, *On partitions of Eⁿ*, JCTA 28 (1980) 89–97, cited through Davies. Not read.
* J. Davies, *Chromatic number of spacetime*, arXiv:2308.16885 (Acta Arith. 218 (2025) 65–76) states
  that it proves χ(R^{p,q}) = ∞ for all p, q ≥ 1 and that this resolves the problem of Kosheleva and
  Kreinovich. Only α = 2 is treated.
* M. Björklund, A. Fish, arXiv:2512.07106, and S. Goswami, C. Liu, arXiv:2609.06782, state density
  versions of the α = 2 result. The first also has a theorem on Laurent polynomials over fields. No
  statement about Busemann metrics was found in either.
* V. Kovač, arXiv:2309.09973, reports measurable versions for quadratic forms (Bardestani and
  Mallahi-Karai), again α = 2. J. Davies, arXiv:2610.12301, concerns Euclidean distances.

Searches (30 November 2026): web search for the title, for "Busemann" with "chromatic number", and for
curves x^p − y^p = 1 in colourings of the plane. Paper search for the same phrases. arXiv API for
"pseudo-Euclidean" with "chromatic", and for "Kosheleva and Kreinovich" with "chromatic" (only Davies).
Semantic Scholar's list of papers citing the source (only Davies; arXiv:2512.07106 also cites it). No result found for any α ≠ 2. In
this repository, `git grep` on origin/main found no submission on this topic. OpenAlex was not
available (quota), and later issues of Geombinatorics could not be searched in full text.

## 6. Scope and what stays open

* Not claimed: anything new about α = 2.
* Open: whether the numbers are finite for any α other than 1 and 2 (here only 3 ≤ χ ≤ ℵ₀), and the
  exact values at α = 1 for n ≥ 2 (for τ, between 8 and 16 when n = 2).
* α = 1 is the easy endpoint. The forbidden set is piecewise linear there, and the argument does not
  extend to α > 1.

## 7. Checks

`python tools/lean_check.py` on `SpaceTime.lean`: pass, 86 declarations, axioms propext,
Classical.choice, Quot.sound only. Independent tests: a SAT solver finds no 3-colouring for τ at α = 1
in null coordinates (u, v) on the 6 × 6 integer grid, nor on the corresponding grids of step 1/2
(12 × 12) and 1/3 (18 × 18). The upper-bound colouring was checked on 114263 random rational edges
for n = 1, 2, 3.
