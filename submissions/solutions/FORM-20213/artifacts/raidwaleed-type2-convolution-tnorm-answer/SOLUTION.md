# FORM-20213: Lean 4 formalization of the published negative answer to the Hernández–Cubillo–Torres-Blanc question on convolution t-norms for type-2 fuzzy sets

**This is a formalization of a published result, not a new one.** All mathematical credit
belongs to Xinxing Wu and Guanrong Chen.

[WC] X. Wu and G. Chen, *Answering an open problem on t-norms for type-2 fuzzy sets*,
Information Sciences 522 (2020), 124–133, https://doi.org/10.1016/j.ins.2020.03.001;
arXiv:1907.12394v2, https://arxiv.org/abs/1907.12394. We read arXiv v2 in full, but not the
published version. Numbers and pages below are those of arXiv v2.

## Problem

Notation, from [WC, pp. 2–4]:
- `I = [0,1]`, `M = Map(I, I)`, and `L` is the set of normal (`sup f = 1`) and convex
  (`f(y) ≥ f(x) ∧ f(z)` for `x ≤ y ≤ z`) functions in `M`.
- `(f ⊓ g)(x) = sup{f(y) ∧ g(z) : y ∧ z = x}`, and `f ⊑ g` iff `f ⊓ g = f`.

For a binary operation `⋆`, a t-norm `△` and a t-conorm `▽` on `I` (Definition 3):
- `(f ⋏ g)(x) = sup{f(y) ⋆ g(z) : y △ z = x}`,
- `(f ⋎ g)(x) = sup{f(y) ⋆ g(z) : y ▽ z = x}`.

A *t-norm on L* (resp. *t-conorm on L*) is an operation `L² → L` satisfying the basic axioms
(O1)–(O4) (resp. (O1), (O2), (O3'), (O4)) of Definition 2. A `t_r`-norm (resp. `t_r`-conorm)
satisfies in addition (O5)–(O7) (resp. (O5'), (O6), (O7)).

**Question 4** [WC, p. 3], posed by Hernández, Cubillo and Torres-Blanc (IEEE Trans. Fuzzy Syst.
23 (2015) 1155–1163):

> Apart from the t-norms, does there exist other binary operation '⋆' on I such that '⋏' and '⋎'
> are, respectively, a t_r-norm and a t_r-conorm on **L**?

## Answer: no (published)

[WC, p. 9]:
- **Theorem 21.** Let △ be a continuous t-norm on I and ⋆ be a binary operation on I. If ⋏ is
  a t-norm on **L**, then ⋆ is a t-norm.
- **Theorem 22.** Let ▽ be a continuous t-conorm on I and ⋆ be a binary operation on I. If ⋎ is
  a t-conorm on **L**, then ⋆ is a t-norm.
- **Remark 23.** Together these give a negative answer to Question 4.

## What `WuChenTypeTwoTNorm.lean` proves (namespace `FORM20213`)

Definitions: `IsTNorm`, `IsTConorm` (Definition 1); `IsContinuousOp`; `chi` (χ_B); `IsNormal`;
`IsConvex` (Definition 5); `L`, `J`, `K`; `conv`, `wedge` (⋏), `vee` (⋎) (Definition 3);
`meet` (⊓, Definition 7); `SqLe` (⊑, Definition 8); `IsTNormOnL`, `IsTConormOnL`, `IsTrNorm`,
`IsTrConorm` (Definition 2); `Question4`.

- `IsTNorm.eq_one_iff` (Lemma 12), `wedge_apply_one` (Lemma 13, `(f ⋏ g)(1) = f(1) ⋆ g(1)`),
  `V_sqLe` (Lemma 19).
- `star_comm_of_wedge`, `star_assoc_of_wedge` (Proposition 14, necessity directions),
  `star_one_of_wedge`, `star_mono_of_wedge`.
- **`theorem21`**: Theorem 21 exactly as stated, including the continuity hypothesis.
- **`theorem22`**: Theorem 22 exactly as stated, including the continuity hypothesis.
- `isTNorm_of_isTNormOnL`, `isTNorm_of_isTConormOnL`: the same two conclusions for every t-norm
  `△` and t-conorm `▽`, continuous or not. `isTNorm_of_wedge` and `isTNorm_of_vee` assume only
  the axioms each proof uses, without closure of `L`.
- **`remark23`**: if `⋏` is a t-norm (or a `t_r`-norm) on `L`, or `⋎` is a t-conorm (or a
  `t_r`-conorm) on `L`, then `⋆` is a t-norm.
- **`question4_negative : IsTNorm △ → IsTConorm ▽ → ¬ Question4 △ ▽`**: the answer to Question 4
  is no. `question4_negative_continuous` restates it under the paper's continuity assumptions,
  and `question4_negative'` also quantifies over `△` and `▽`.
- Sanity checks: `isTNorm_min`, `isTConorm_max`, `isContinuousOp_min`, `isContinuousOp_max` and
  `question4_negative_min_max` (the case `△ = ∧`, `▽ = ∨`).

The only axioms used are `propext`, `Classical.choice` and `Quot.sound`.

## How the proofs compare with the paper's

The statements are the paper's. The proofs of commutativity, associativity and monotonicity
follow [WC]: evaluate at `1` and use `𝒱_x(t) = (x − 1)t + 1`. Several steps are ours:
- `f ⊑ g ⇒ f(1) ≤ g(1)` and Lemma 19 come straight from Definition 8, not from Theorem 10.
- `u ⋆ 1 = u` comes from (O3) for `𝒱_u` at `1`, instead of Lemmas 16–17 and the intermediate
  value theorem.
- The paper gives no proof of Theorem 22, so ours is our own. It evaluates at `0`, uses
  `𝒰_x(t) = x + (1 − x)t`, and needs `𝒰_{x₂} ⊑ 𝒰_{x₁}` for `x₁ ≤ x₂`.

None of these steps uses continuity of `△` or `▽`.

## Not formalized

- Theorem 24 (p. 9). Its directions starting from "⋆ is a t-norm" come from [17, Prop. 14],
  which [WC] cites and does not prove. In particular, the file does not show that some `⋆`
  makes `⋏` a t-norm on `L`. Theorems 21–22 are implications and are stated as in the paper,
  but their hypotheses are not shown here to be satisfiable.
- Section 4 (Lemmas 25–29, Theorems 30–31): the analogous question for `△`.
- Proposition 9 and Theorem 10 (results of Walker et al.), which are not needed.

## Reading choices

1. `I` is the subtype `Set.Icc (0:ℝ) 1`, and `M = I → I`. Suprema are `sSup` in the complete
   lattice `I`. The relevant sets are nonempty, so this is the real supremum.
2. "Increasing" in (T3) means non-decreasing, in each argument.
3. A "t-norm on L" is an operation on `M` that maps `L × L` into `L` and satisfies (O1)–(O4)
   for elements of `L`. The `t_r` versions add (O5)–(O7). (O5) and (O5') are required for all
   `a ≤ b` in `I`.
4. A continuous t-norm or t-conorm is one continuous as a map `I × I → I`.
5. Question 4 is read with `△` and `▽` given. `question4_negative'` covers the reading where they
   are also existentially quantified.

## Limits

Checked with Lean 4.33.1 and Mathlib v4.33.1, not the site's 4.36.0. The proofs use `le_sSup`
and `sSup_le`, basic `min`/`max` lemmas, `Subtype.ext`, `simp only` with the file's own lemmas,
`ring` and `nlinarith`. The Lean file compiles with no errors or warnings.
