# FORM-20562: the source states that it solves the problem in its title

Claim type: **spec_audit**. No new mathematics is claimed.

## Source

Chen Mei-xiang, Chen Qing-hua, Li Qiao-xin, Yang Zhong-peng, *On the Open Problem Related to Rank
Equalities for the Sum of Finitely Many Idempotent Matrices and Its Applications*, The Scientific
World Journal 2014, 702413, <https://doi.org/10.1155/2014/702413>. Read in full in the Europe PMC
XML of PMC4121197.

Abstract, verbatim (formulas in plain text):

> Tian and Styan have shown many rank equalities for the sum of two and three idempotent matrices and
> pointed out that rank equalities for the sum P_1 + ⋯ + P_k with P_1, …, P_k be idempotent (k > 3)
> are still open. In this paper, by using block Gaussian elimination, we obtained rank equalities for
> the sum of finitely many idempotent matrices and then solved the open problem mentioned above.
> Extensions to scalar-potent matrices and some related matrices are also included.

Introduction, verbatim: "These results generalize (3) and solve the open problem proposed by Tian and
Styan (see, e.g., [2])."

The text contains no other question, conjecture or list of open problems.

## Check of the claimed solution

Theorem 6, equation (9): for idempotent P_1, …, P_k ∈ C^{n×n},
r(P_1 + ⋯ + P_k) = r(W(P_1, …, P_k)) − Σ_{i≥2} r(P_i), where W is the nk × nk block matrix (8): corner
½P_1, first row and first column P_2, …, P_k, and below that P_iP_j off the diagonal and 0 on it.

`Theorem6.lean` proves this: `RankIdempotent.theorem6 (N t) (P : Fin (t+1) → Matrix (Fin N) (Fin N) ℂ)`
with `k = t + 1`, hypothesis `∀ i, P i * P i = P i`, and no other assumption. `W`, `row`, `col` and
`corner` are the blocks of (8). `rank_W` is the same statement over any field with 2 ≠ 0. The proof
is a short block elimination and differs from the printed one. So the printed Theorem 6 is correct.

The trace forms in (9) (r(P) = tr P for idempotent P), and Theorems 8 and 10, were read but not
formalized.

## The defect

The entry's status is "open" and its statement is only "peer-reviewed open frontier", so the title is
the only description of the problem, and the title's problem is the one the paper answers. Tian and
Styan's remark asks for "rank equalities" without naming one, so it gives no sharper target either:
Lemma 4 of the same paper is already a rank equality for arbitrary matrices.

Tian and Styan 2006 (J. Comput. Appl. Math. 191, 77–97, p. 95) was not read. It is quoted here only
through the 2014 paper.

## Searches (30 November 2026)

OpenAlex lists three works citing the 2014 paper (2015, 2019, 2024), checked by title only; none is
presented by its title as reopening the question. No submission for FORM-20562 was present in
`submissions/`, and no open pull request named it by title.
