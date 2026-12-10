# FORM-20759: the inverse of Zhao's oligopoly matrix reduced to h x h, with a larger closed-form class

**Type: reduction (partial solution, Lean-checked). Not a solution.** The main tool is the Sherman-Morrison-Woodbury
formula, which the paper itself uses for its Lemma 1.

## Verbatim question

J. Zhao, *An open problem on inverse matrices from industrial organization, and a partial solution*, Linear Algebra
and its Applications 437 (2012) 294-306, https://doi.org/10.1016/j.laa.2012.02.019 (open archive).

End of Section 2: "Now, our open problem is to find the analytical expressions for the inverse of B in (1). Since an
answer will include the analytical expression for the inverse of a general symmetric matrix (i.e., h = h1 = n with
n(n + 1)/2 constants), there might be no solution to the open problem. However, as implied in Sections 4 and 5, there
remain large classes of partial solutions, to be discovered, that are both non-trivial and useful in future
applications."

Section 6: "... their properties form a long list of open problems: the analytical expressions of their inverses, their
eigenvalues and eigenvectors, their rank correction properties, and how these properties are determined by the
partitions. The author hopes that readers will be motivated ... in particular, to obtain more partial solutions or
calculate more nontrivial sets of the inverses based on ... a particular set of parameters ..."

The matrix: for a partition S_1,...,S_h of {1,...,n}, B has diagonal entries a_k > 0; the off-diagonal entries of the
diagonal block of S_i all equal -b_i (b_i > 0); the entries of block (i,j), i ≠ j, all equal -c_ij = -c_ji < 0.

## What Lean proves (`CoalitionCoreInverse.lean`)

Write p(k) for the coalition of k, d_k = a_k + b_p(k), s_i = Σ_{k in S_i} 1/d_k, C for the h×h matrix with diagonal b
and off-diagonal c, and G = I - C diag(s).

1. `det_B`: det B = (Π d_k) det G. `isUnit_B_iff`: B is invertible iff det G ≠ 0.
2. `inv_B`: for every partition and all parameters with d_k ≠ 0 and det G ≠ 0,
   (B^-1)_kl = δ_kl/d_k + (adj(G) C)_{p(k)p(l)} / (det(G) d_k d_l).
   Only h×h determinants are needed.
3. `det_B_sub_smul`: for x different from every d_k, det(B - xI) = Π(d_k - x) · det(I - C diag(Σ 1/(d_k - x))), so the
   remaining eigenvalues are the roots of an h×h secular equation.
4. `inv_B_product`: a fully closed form when c_ij = γ u_i u_j, with arbitrary partition, a, b, u, γ. With
   g_i = 1 - (b_i - γ u_i²)s_i and α = γ Σ u_i² s_i/g_i, if all g_i ≠ 0 and α ≠ 1, then
   (B^-1)_kl = δ_kl/d_k + ([p(k)=p(l)] (b_i - γu_i²)/g_i + γ u_i u_j/(g_i g_j (1-α)))/(d_k d_l), i = p(k), j = p(l).
5. `zhao_theorem1`: Zhao's Theorem 1, formula (17), is the case a ≡ a, b ≡ b, u ≡ 1, γ = c of item 4.

## Correspondence with the paper

| Paper | Lean |
| --- | --- |
| partition into h coalitions | any map `p : n → h` (contiguity of blocks is a relabelling; empty coalitions allowed) |
| B of (1) | `B p a b c` over any field; signs and symmetry of c are not assumed |
| no b_i for a singleton coalition (footnote 2) | `B_congr_singleton`: the value of b_i there does not enter B |
| a_k, b_i > 0 | give d_k ≠ 0: `d_ne_zero` |
| β_i, α, θ_i of (15) | `zβ`, `zα`, `zθ` |
| Theorem 1 conditions α ≠ 1, a + b + (c-b)n_i ≠ 0 | hypotheses of `zhao_theorem1`, plus a + b, b, c ≠ 0 (positive in the paper) |

`nonvacuous` proves that all hypotheses of items 2 and 4 hold at once at a concrete instance with positive parameters.

## Prior art and searches

- Woodbury/Sherman-Morrison is classical, and B = diag(d) - Z C Z^T is immediate. The novelty is modest: the general
  formula for (1), the product-form class and the formal proof.
- The paper's own partial solution is Theorem 1 (three constants a, b, c). Howe and Zhao, *Merger Incentives and Inverse
  Matrices from Bertrand Competition* (2004 working paper, of which we saw only a search excerpt of the abstract), is its source.
- OpenAlex works citing W2025842805: one (Wang and Zhao, Math. Social Sci. 120 (2022)); ScienceDirect also lists Zhao,
  Handbook of Game Theory and Industrial Organization I (2018). We read only abstracts or excerpts of these two. The
  excerpt of the former says that it uses "the previously unavailable inverse matrices reported in Zhao (2012, 2018)".
  They may contain further special cases, so no first-ness is claimed for item 4.
- Searches (30 November 2026): the title; "inverse matrices multiproduct oligopoly coalition structure closed form
  inverse Woodbury"; OpenAlex "inverse of block constant matrix coalition structure oligopoly Sherman Morrison
  Woodbury"; issues and PRs of this repository for FORM-20759 (none).

## Scope and what stays open

When h = n the core G is n×n and item 2 is no more than Cramer's rule, which already is an explicit formula for the
inverse of a general symmetric matrix. The question does not say what counts as an "analytical expression", so this
submission does not claim to settle it. It removes the within-coalition part for every partition and solves the
product-form class. Eigenvectors are not treated.

## Checks

`python tools/lean_check.py <this folder>/CoalitionCoreInverse.lean` passes. `check.py` (standard library, exact
rationals) tested 1500 random instances with n ≤ 6: the determinant identity held on all, the general inverse on the
1492 nonsingular ones, singularity agreed on the other 8, and the shifted determinant and product-form formulas held
wherever their hypotheses applied.
