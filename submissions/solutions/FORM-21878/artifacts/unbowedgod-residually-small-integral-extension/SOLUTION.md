# FORM-21878: the question that "Three open questions on residually small rings" leaves open

**Type: reduction.** The catalogued paper answers the three questions in its title, so the ID as a whole is not claimed. This settles the fourth question of the same list, which that paper does not treat.

## Which question

Source of the entry: R. Kumar and A. Gaur, *Three open questions on residually small rings*, Rocky Mountain J. Math. 50 (2020), 177-180, DOI 10.1216/rmj.2020.50.177. Its abstract reads in full:

> Recently in 2018, four open questions were raised by Oman and Salminen (2018). We answer three of them in this article.

The three are Open Questions 4.1, 4.3 and 4.4 of G. Oman and A. Salminen, *Residually small commutative rings*, J. Commut. Algebra 10 (2018), 187-211, DOI 10.1216/JCA-2018-10-2-187. The remaining one, Open Question 4.2 in the published numbering, is stated in Section 4 (p. 16) of the manuscript on the first author's page (https://faculty.uccs.edu/goman/wp-content/uploads/sites/15/2021/02/JCA-submission-final-version.pdf):

> **Open Question 2.** Suppose that D1 ⊆ D2 is an integral extension of domains and that D1 is residually small and uncountable. Must D2 be residually small? Is this question even decidable in ZFC?

The three questions answered by Kumar and Gaur are **prior art** and nothing here claims them. This file answers the fourth.

Definition (Oman and Salminen, abstract): an infinite commutative ring R with identity is *residually small* if for every r in R \ {0} there is an ideal I_r with r not in I_r and |R/I_r| < |R|.

## Answer

**No, in ZFC.** There is an integral extension of domains D1 ⊆ D2 with D1 residually small of cardinality 2^ℵ0 and D2 not residually small. Moreover the question is settled cardinal by cardinal: for uncountable κ, the answer restricted to |D1| = κ is "yes" if and only if κ has uncountable cofinality and c^ℵ0 < κ for all c < κ. In particular it is "no" at ℵ1 and at 2^ℵ0, "yes" at (2^ℵ0)^+, and at ℵ2 it is equivalent to CH. So the question as asked is decidable (false), while its restriction to |D1| = ℵ2 is equivalent to CH.

Lean statements (`ResiduallySmall.lean`):

```lean
def ResiduallySmall (R : Type u) [CommRing R] : Prop :=
  Infinite R ∧ ∀ r : R, r ≠ 0 → ∃ I : Ideal R, r ∉ I ∧ #(R ⧸ I) < #R

theorem openQuestion2_false :
    ¬ ∀ (D₂ : Type) [CommRing D₂] [IsDomain D₂] (D₁ : Subring D₂),
      D₁.subtype.IsIntegral → Uncountable D₁ → ResiduallySmall D₁ → ResiduallySmall D₂

def Question2At (κ : Cardinal.{u}) : Prop :=
  ∀ (D₂ : Type u) [CommRing D₂] [IsDomain D₂] (D₁ : Subring D₂),
    D₁.subtype.IsIntegral → #D₁ = κ → ResiduallySmall D₁ → ResiduallySmall D₂

theorem question2At_iff {κ : Cardinal.{u}} (hκ : ℵ₀ < κ) :
    Question2At κ ↔ ℵ₀ < κ.ord.cof ∧ ∀ c < κ, c ^ (ℵ₀ : Cardinal.{u}) < κ

theorem question2At_aleph_two_iff_CH :
    Question2At (ℵ_ 2 : Cardinal.{u}) ↔ (𝔠 : Cardinal.{u}) = ℵ₁
```

## Definitions, matched to the paper

| Paper | Lean |
|---|---|
| ring: commutative, identity 1 ≠ 0 | `CommRing`; nontriviality follows from `Infinite` |
| residually small | `ResiduallySmall`, clause for clause |
| domain | `IsDomain` |
| D1 ⊆ D2 | `D₁ : Subring D₂` |
| integral extension | `D₁.subtype.IsIntegral` (each element of D2 is a root of a monic polynomial over D1) |
| uncountable | `Uncountable D₁`, or `#D₁ = κ` with `ℵ₀ < κ` |
| cofinality of κ | `κ.ord.cof` |

No hypothesis is bundled in a structure and no axiom is added. `exists_residuallySmall_domain` shows that residually small domains of every uncountable cardinality exist (so `Question2At` is never vacuous), and `not_residuallySmall_field` that the notion is not trivially true.

## Proof

Let κ be uncountable with κ ≤ ∏ λ_n for some cardinals λ_n < κ (n in ω). Choose a set E of κ branches of the tree ∏ λ_n; fewer than κ nodes lie on each level k, and distinct branches x, y are separated at every level k ≥ N(x, y), for some N(x, y) ≥ 1. Take algebraically independent Y_x (x in E) and d over F_2 and, inside F_2(Y_x : x in E)[d], put

- D2 = F_2[ d, Y_x, d/(Y_x − Y_y) ],
- D1 = F_2[ d, Y_x, (d/(Y_x − Y_y))^N(x,y) ] ⊆ D2.

1. *Integral.* Each generator of D2 has a positive power in D1.
2. *D2 is not residually small.* |D2| = κ. If |D2/J| < κ, two generators Y_x ≠ Y_y agree modulo J, so d = (d/(Y_x − Y_y))·(Y_x − Y_y) lies in J. Every large ideal contains d.
3. *D1 is residually small.* Fix k. A generator (d/(Y_x − Y_y))^N(x,y) has d-degree N(x, y). So in d-degrees j ≤ k, every coefficient of an element of D1 is a fraction whose denominator is a product of differences Y_x − Y_y with x, y already distinct at level k. Such a denominator is nonzero after the collapse Y_x ↦ c_(x|k), where the c_s are independent variables indexed by the nodes s of level k. Let I_k be the ideal of D1 of elements whose coefficients of degree at most k all collapse to 0. Then D1/I_k embeds in a (k+1)-fold power of a set built from fewer than κ variables, so |D1/I_k| < κ. If f ≠ 0, pick a nonzero coefficient f_j; for all large k ≥ j the branches occurring in f_j are distinct at level k, so f_j does not collapse to 0 and f is not in I_k.

For the converse in `question2At_iff`, Lean proves the argument of Oman and Salminen's Propositions 10 and 11 (a countable intersection of large ideals missing the powers of an element is still large, so it lies in a large prime; lying over; an algebraic extension of an infinite domain does not raise the cardinality). `prod_lt_iff` proves that "countable products of cardinals below κ stay below κ" is the same as the two hypotheses of their Proposition 11.

`residuallySmall_of_finite` is a complement: a *finite* extension of domains R ⊆ S with R residually small always has S residually small, with no Noetherian assumption. It concerns Open Question 4.3 restricted to domains. Kumar and Gaur answer 4.3 as stated (a counterexample in which D2 is not a domain). Their Remark 2.4 keeps Oman and Salminen's Noetherian result for domains. It is included only as a contrast to the integral case.

## Consistency with known results

- Oman and Salminen's Proposition 9 gives a positive answer when D2 is Noetherian: so the D2 above is not Noetherian.
- Their Proposition 10 gives a positive answer when D1 is strongly residually small (the ideals can be taken prime). In the D1 above a large prime P contains some Y_x − Y_y, hence d^N(x,y), hence d. So D1 is not strongly residually small.
- Their Propositions 10 and 11 give the positive answer at κ of uncountable cofinality with c^ℵ0 < κ for all c < κ. `question2At_iff` shows that these sufficient conditions on κ are also necessary.

## Prior-art search

Queries on 2026-11-30: OpenAlex (title searches and the lists of works citing the two Oman-Salminen papers and the Kumar-Gaur paper), Semantic Scholar citation lists for the same three DOIs, the arXiv API (`all:"residually small"`, with `cat:math.AC`, and `au:Oman_G`), web searches for the open question, for "strongly residually small", and for later papers by Kumar and Gaur, the first author's 2026 list of publications, and R. Kumar and A. Gaur, *A note on residually small rings and modules*, Palest. J. Math. 11 (2022), 149-151 (read: it treats idealizations only). Oman and Salminen's companion paper in Comm. Algebra 46 (2018) was read for integral extensions: it does not treat them. No answer to Open Question 2 was found. Citation indexes are incomplete for this topic, so an answer in a thesis or an unindexed note cannot be excluded.

The text of Kumar and Gaur's paper was read once through a scraping service. A direct download from the same host met a bot challenge, and no further request was made to it. The Oman-Salminen paper was read in the author's manuscript, whose question numbers 1-4 correspond to 4.1-4.4 in the citation by Kumar and Gaur. The published version itself was not compared.

## Scope

Answered here: Open Question 2 (4.2) of Oman and Salminen in full, including its decidability clause. Not claimed: Open Questions 4.1, 4.3 and 4.4, which Kumar and Gaur state that they answer. The statement "the restriction to ℵ2 is independent of ZFC" is not formalized: Lean proves the equivalence with CH, and the independence of CH is the theorem of Gödel and Cohen.
