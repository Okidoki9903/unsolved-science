# FORM-20482: two incompatible definitions, degenerate witnesses, and the tightened existence problem

## What the entry points to

T. Kojima, *Hadamard-type Matrices on Finite Fields and Some Open Problems*, IEICE Technical Report 119(198),
29–34 (2019). The catalog statement contains no definition and no problem. The report itself is not openly
available and **we could not read it**; this audit therefore does not claim to answer any of its questions. It uses
the author's openly readable papers on the same objects:

* [K19] Kojima, IEICE Trans. Fundamentals E102-A (2019) 1651: "every component is one of the integers on GF(p)\{0}".
* [KK25a] Kodama, Kojima, IEICE Trans. E108-A (2025) 450: Definition 1 takes entries in {0, 1, ..., p−1} and requires
  H Hᵀ ≡ nI mod p; Section 7: "The necessary and sufficient conditions for the existence of H-type matrices of even
  order is still unknown."
* [KK25b] Kodama, Kojima, *On Hadamard-type Matrices of Even Orders over Finite Fields* (2025): existence for even n
  with p ∤ n, by block diagonal matrices.
* [B26] Bastos, Beltrá, Cardell, Requena, arXiv:2607.13324, Corollary 7: with zero entries allowed, existence iff n is
  even or a quadratic residue.

## Loophole (Lean-witnessed)

With zero entries allowed, existence and generation are met by degenerate matrices: the **zero matrix** if p | n
(`null_matrix_isHType`), the **scalar matrix** √n·I if n is a square (`scalar_isHType`), and a **block diagonal**
matrix with 2×2 blocks for every even n (`block_isHType`). None of these is a Hadamard matrix in spirit, and none is
allowed by the 2019 definition. A submission could "solve" the entry with any of them.

The published record also contains an incorrect statement caused by this ambiguity. [KK25b], Remark 4: "when n = 6,
there are no H-type matrices on GF(3)". The all-ones 6×6 matrix is one (its rows are mutually orthogonal and have
norm 6 ≡ 0 modulo 3), and it has no zero entry (`order_six_gf3`).

## The tightened problem and its answer

Require **all entries in K \ {0}** and H Hᵀ = nI.

**Theorem** (`nowhereZero_iff`, `nowhereZero_iff_zmod`). Let K be a finite field of odd characteristic and n ≥ 1.
There is an n × n matrix over K without zero entries and with H Hᵀ = nI if and only if n is even or n is a square in K.

*Proof.* If n is odd and n ≠ 0 in K, then det(H)² = nⁿ makes n a square. Conversely:
(i) n = 0 in K: the all-ones matrix.
(ii) n = t² ≠ 0: H = t(I − (2/S) v vᵀ) with S = Σ vᵢ². Take v = (1, ..., 1) if n ≠ 2. If n = 2 in K take
v = (s, 1, ..., 1) with s ≠ 0, s² ≠ ±1; then S = 1 + s², and the diagonal entries are ±t(1 − s²)/(1 + s²) ≠ 0.
Such an s exists because 2 is a square in K (so K is not GF(3) or GF(5)).
(iii) n = 2m even and not a square: write n = a² + b². Then a, b ≠ 0, m ≠ 0 and m ≠ 2 (else n = 4 is a square), and
H = [[aR, bR], [bR, −aR]] with R = I − (2/m)J works. ∎

## Proposed fix

State the definition (entries in GF(p)\{0}, H Hᵀ = nI). Record existence as settled by the theorem above. Keep open, with
machine-checkable criteria, the questions of [KK25a, Sect. 6.4] and of Kojima and Kodama (2025, doi 10.1587/transfun.2025TAP0022): (a) the number of
such matrices up to permutations and scalings of rows and columns; (b) for a proper subgroup G of GF(p)*, the set of n
for which a G-valued H-type matrix exists. For G = {±1} these are the p-modular Hadamard matrices
(introduced by Marrero and Butson; for p = 5 see Lee and Szöllősi, arXiv:1307.1981). Submit explicit matrices, or a proof.

## Status

This is filed as a spec audit, not as a solution, because the text of the 2019 report could not be checked. If someone
with access confirms that existence of H-type matrices over GF(p)\{0} is one of its open problems, the theorem answers
that problem completely. We found no earlier statement of the nowhere-zero theorem (searches on 2026-11-30); the proof
is elementary.

Check: `python tools/lean_check.py submissions/solutions/FORM-20482/artifacts/unbowedgod-spec-audit-hadamard-type-lean4/HadamardType.lean`
(Lean 4.36.0, Mathlib v4.36.0; axioms propext, Classical.choice, Quot.sound only).
