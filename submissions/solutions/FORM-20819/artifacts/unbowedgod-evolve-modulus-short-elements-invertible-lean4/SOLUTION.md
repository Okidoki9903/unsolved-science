# Every nonzero element of norm at most 2 is invertible at EVOLVE's modulus

## Target

J.J. Alizadeh, *Post-Quantum Electronic Voting from Lattices: Constructions, Performance, and Open Problems*
(the source of FORM-20819), open problem "Modulus choice". EVOLVE (del Pino, Lyubashevsky, Neven, Seiler, CCS 2017)
works in R_q = Z_q[X]/(X^256 + 1) with q = 2^31 − 2^7 − 2^5 + 1 and needs challenges and differences of challenges
to be units. Its Lemma 2.8 gives this for q ≡ 17 (mod 32), that is 8 factors. But q ≡ 33 (mod 64), X^256 + 1 has
16 factors, and the Lyubashevsky–Seiler bound becomes q^(1/16)/4 ≈ 0.96 < 1, which covers no nonzero element.
PQKryvos lists the same prime as admissible. The survey calls this

> a discrepancy to be resolved. This does not show that invertibility fails for EVOLVE's modulus, only that the
> cited lemma does not cover it; it has to be argued differently.

## Result

Invertibility holds, deterministically, and the bound is sharp.

1. Every nonzero f with ‖f‖∞ ≤ 2 is a unit of R_q (`isUnit_of_abs_le_two`).
2. Hence all challenges of EVOLVE (ternary, 60 nonzero coefficients) and all differences of two distinct challenges
   are units (`challenge_differences`; `isUnit_sub` for any two distinct ternary polynomials, which also covers the
   challenge set S_{∞,1} ∩ S_{1,60} of PQKryvos at this prime).
3. Some nonzero f with ‖f‖∞ = 3 is not a unit (`three_fails`), so 2 cannot be replaced by 3.

So the conclusion of Lemma 2.8 is true for the modulus EVOLVE uses, although its hypothesis is false there, and no
probabilistic argument or change of modulus is needed for this step.

## Proof

*Reduction to dimension 16.* If f is not a unit it shares a root α with X^256 + 1 in an algebraic closure. Then
ρ = α^16 is a root of X^16 + 1, and those lie in Z_q because 32 | q − 1. Write f(α) = Σ_{i<16} α^i f_i(ρ), where f_i
collects the coefficients of index ≡ i (mod 16). The polynomial Σ f_i(ρ) X^i has degree < 16 and coefficients in
Z_q, so it also vanishes at the 16 distinct conjugates α ω^k with ω = α^(q−1) of order 16. Hence all f_i(ρ) = 0.

*All roots at once.* The substitutions x → x^3 and x → x^15 permute coefficients up to sign, so they preserve the box
[−2, 2]^16 and move one root of X^16 + 1 to all 16. It remains to treat r = 1550823027.

*Finite core* (`short`). The lattice {d ∈ Z^16 : Σ d_j r^j ≡ 0 (mod q)} has determinant q. The claim is that its only
point in [−2, 2]^16 is 0. A Gaussian count predicts about 71 points (2 or 3 orbits of the 32 signed rotations), so
this is a property of the particular prime and not a consequence of a norm bound. It is proved by enumerating an
LLL-reduced basis. For a node with integer vector p = Σ t_k W_k, the identity ⟨d, p⟩ = q E with E = Σ a_k t_k² is
exact, and ⟨d, p⟩ ≤ 2‖p‖₁ for every d in the box, so the node is cut when 2‖p‖₁ < qE. About 16 000 nodes remain. The
search is run by the Lean kernel (`decide +kernel`, no `native_decide`) with vectors packed into natural numbers;
`sound` proves the packed search correct.

*Independent check.* A meet-in-the-middle computation over all 5^16 vectors (two tables of 5^8) finds only 0. The
same program at bound 3 finds 15 265 solutions, against 15 475 expected.

## Scope

- Settles the invertibility question for EVOLVE's modulus in the survey's "Modulus choice" problem. The survey's
  other open problems (verifiable threshold tallying, coercion resistance, everlasting privacy, benchmarking) and
  its request for a systematic treatment of splitting versus invertibility for general moduli are not addressed.
- Security of EVOLVE or PQKryvos as a whole is not claimed. Only the algebraic hypothesis is proved.
- The statement is for N = 256 and this prime. Other PQKryvos parameter sets are not covered.
- Not implied by Lyubashevsky–Seiler: applied to the 16-coefficient slices, their l2 bound
  (norm < q^(1/16) ≈ 3.83) covers only part of the box, where slices reach norm 8.
- Novelty was checked by literature search (November 2026). The follow-up T-EVOLVE implementation moves to a prime
  q ≡ 17 (mod 32). Its paper (ePrint 2026/2500) could not be downloaded; only its abstract page and the public code
  README were read. The relevant parts of the survey, EVOLVE and PQKryvos
  (Section 4.2) were read in full text; the Lyubashevsky–Seiler article was not, and its bound is quoted as in the survey
  and in PQKryvos.

## Lean

`EvolveModulus.lean`, Lean 4.36.0 with Mathlib v4.36.0.
Check with `python tools/lean_check.py <path>/EvolveModulus.lean`.
