# ARXP-30076: Problem 3.17 (a) and (b), per-DOF uncertainty floor, in Lean 4

Source: arXiv:2607.07851v1, Problem "Symplectic Schur-Horn problem for within-DOF uncertainties" (prob:schurhorn).

## Question (quoted from the TeX source)

> Characterize, for fixed symplectic spectrum nu_1 >= ... >= nu_n > 0, the attainable set
> U(nu) = {(u_1(Sigma),...,u_n(Sigma)) : Sigma in the Sp(2n,R)-orbit with spectrum nu} in R_{>0}^n,
> where u_j(Sigma) = sqrt(det Sigma_jj). In particular, we need to explore
> (a) is min_j u_j >= nu_n on the whole orbit (so that no DOF can be squeezed below the
> smallest symplectic eigenvalue)?
> (b) in the equipartitioned case nu_j == nu, is u_j >= nu for every j (the per-DOF form of the
> conjecture in [CarcassiAidalaBook])?

## Answer

Yes to (a) and (b), and the bound is attained. Part (c) is not addressed.

## What the Lean file proves (Solution.lean, Lean 4.36.0, Mathlib v4.36.0)

Notation: `Om n` is the standard symplectic form, `IsSymp S` means `S * Om n * Sᵀ = Om n`, `Dm ν` is
diag(nu_1,nu_1,...,nu_n,nu_n), `blk Sg j` is the within-DOF 2x2 block. The orbit of D is given as
`Sg = S * Dm ν * Sᵀ` with S symplectic and `Sg.PosDef`.

* `det_blk_ge`: for `ν : Fin (n+1) → ℝ` antitone and positive, `ν (Fin.last n) ^ 2 ≤ det (blk Sg j)` for every j.
* `u_ge_nu_min` (part a): `ν (Fin.last n) ≤ Real.sqrt (det (blk Sg j))` for every j, so min_j u_j >= nu_n.
* `u_ge_nu_equipartitioned` (part b): with `ν j = ν₀` for all j, `ν₀ ≤ Real.sqrt (det (blk Sg j))`.
* `sharp`: at Sg = D (S = 1), `Real.sqrt (det (blk (Dm ν) j)) = ν j`, so the bound is attained.

Proof idea (all formalized): the real quadratic-form inequality `x·Σx + y·Σy - 2m x·Ωy >= 0` for m = nu_n
(`key`; it uses nu_j >= m and S Ω Sᵀ = Ω, through the blockwise identity
`ν(a0²+a1²+b0²+b1²) - 2m(a0 b1 - a1 b0) >= m((a0-b1)²+(a1+b0)²)`), evaluated at x = (c, -b) and y = (0, m)
on the (q_j, p_j) coordinates, gives `c (a c - b² - m²) >= 0`, where a, b, c are the entries of the block;
c > 0 by positive definiteness. This is the real form of the uncertainty relation Σ + i m Ω >= 0
(Simon-Mukunda-Dutta 1994), compressed to one degree of freedom.

## Fidelity and limits

* The hypothesis `Antitone ν` is the paper's nu_1 >= ... >= nu_n, and the floor is `ν (Fin.last n)`, i.e. nu_n.
* The orbit is encoded as {S D Sᵀ : S symplectic}; this equals the orbit under Σ ↦ S'ΣS'ᵀ because Sp(2n,R) is a group.
* Williamson's theorem is not needed as an input: the symplectic spectrum is read off the orbit point's defining equation.
* Part (c) (majorization-type description of U(nu)) is not addressed and not claimed.
* The inequality is a known consequence of the standard uncertainty relation, and parts (a) and (b) already follow in print from the Bhatia-Jain interlacing theorem for symplectic eigenvalues (J. Math. Phys. 56, 112201, 2015; arXiv:1803.04647), which is credited as the prior resolution; the Lean formalization and the per-DOF compression are the contribution.
* Checked by the Lean kernel and the repository's axiom audit; one separate reader compared the Lean statement with the paper and found it faithful for (a) and (b).
