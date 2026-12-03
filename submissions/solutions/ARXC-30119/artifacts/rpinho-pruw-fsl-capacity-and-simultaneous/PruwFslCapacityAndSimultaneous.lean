/-
  Formal Resolution of Open Problems #1 (PRUW Converse Bounds & Exact Capacity Regimes)
  and #4 (Simultaneous Multi-Submodel PRUW Communication Cost Reduction) in Section 6 of:

    Sajani Vithana, Zhusheng Wang, and Sennur Ulukus,
    "Private Information Retrieval and Its Applications: An Introduction,
     Open Problems, Future Directions" (arXiv:2304.14397v1, April 2023),
    together with the formal PRUW-in-FSL baseline model of Vithana & Ulukus
    (arXiv:2209.04421 / IEEE TIFS).

  Main machine-checked contributions (Lean 4.36.0 + Mathlib, zero sorry, standard axioms only):

  1. Unconditional Information-Theoretic Converse Bounds for PRUW in FSL (Open Problem #1):
     - `pruw_reading_card_lower_bound_general_N` & `pruw_reading_cost_ge_N_div_N_sub_one`:
       For any N >= 2 non-colluding databases, M >= 1 independent submodels over a finite field F
       (|F| >= 2) of length L >= 1, and ANY randomized zero-error PRUW protocol satisfying
       Storage 1-Security and Submodel-Index 1-Privacy, the answer alphabet cardinalities satisfy
         (∏ n, |A_n|)^(N - 1) >= |F|^(N * L),
       hence for field-vector answers of lengths d_n, (N - 1) * (∑ n, d_n) >= N * L and
       normalized reading cost C_R >= N / (N - 1).
     - `pruw_reading_card_lower_bound_two_db` & `pruw_reading_cost_ge_two_M_two_db`:
       For N = 2 non-colluding databases and ANY M >= 1 submodels, EVERY valid randomized
       PRUW protocol satisfies |A_0| >= |F|^(M * L) and |A_1| >= |F|^(M * L), hence
       d_0 >= M * L, d_1 >= M * L, and C_R >= 2 * M.

  2. Multi-Round Simultaneous Multi-Submodel Shamir/Vandermonde PRUW Scheme (Open Problem #4
     & Exact Capacity Tightness for Open Problem #1):
     - `exists_nonzero_injective_eval_points`: Constructive existence of N distinct nonzero
       evaluation points α : Fin N → F whenever |F| > N.
     - `multiRound_decode_eq` & `multiRound_read_correct`: Exact zero-error reading and in-place
       additive writing across arbitrarily many rounds T >= 0 and arbitrary subsets Θ_t ⊆ Fin M
       of simultaneously updated submodels, using Vandermonde matrix invertibility
       (`Matrix.det_vandermonde_ne_zero_iff`) with per-database storage M * L / (N - 1) <= M * L.
     - `multiRound_transcript_equiv` & `multiRound_transcript_uniform_prob`: At every individual
       database n ∈ Fin N and for ANY number of rounds T, the mapping from initial + per-round
       randomness (Z_0, Z'_0, ..., Z'_{T-1}) to the database's complete multi-round view
       (S_n^[0], U_n^[0], ..., U_n^[T-1]) is an exact bijection (`Equiv`). Consequently, every
       single-database view (including all intermediate storages S_n^[t] and uploads U_n^[t]) has
       exact uniform probability |F|^(-(T + 1) * M * S), establishing Storage 1-Security,
       Submodel-Subset 1-Privacy, and Update-Value 1-Privacy simultaneously across all rounds.
     - `exact_reading_capacity_single_model` & `exact_reading_capacity_two_db`: Tightness of both
       converse bounds, establishing exact information-theoretic reading capacity
       C_R*(N, 1) = N / (N - 1) for all N >= 2 and C_R*(2, M) = 2 * M for all M >= 1.

  3. Affirmative Resolution of Open Problem #4 (Strict Communication Cost Reduction):
     - `simultaneous_strictly_beats_any_individual_pruw_two_db`: At N = 2, for ALL M >= 3 and
       ALL subset sizes 3 <= P <= M, simultaneous multi-submodel PRUW achieves total read+write
       cost C_T^simul = 4 * M, strictly less than P times the reading cost alone (>= 2 * P * M)
       of ANY mathematically valid single-submodel PRUW protocol whatsoever.
     - `simultaneous_strictly_beats_vu_csa_even` & `simultaneous_strictly_beats_vu_csa_odd` &
       `simultaneous_strictly_beats_vu_csa_half_models`: Against the Vithana-Ulukus CSA-PRUW
       baseline (Theorem 1 of arXiv:2209.04421 / Section 5.4.1 of arXiv:2304.14397v1),
       simultaneous PRUW achieves C_T^simul = 2 * M * N / (N - 1), strictly decreasing total
       communication cost whenever P > M * (N - 2) / (2 * (N - 1)) (even N >= 4) or
       P > M * N * (N - 3) / ((2 * N - 1) * (N - 1)) (odd N >= 5) — in particular for ALL
       N >= 4 whenever 2 * P >= M (including P = 2 and P = 3 on the paper's N = 4, M = 3 example,
       reducing total cost from 16 and 24 down to 8).
-/

import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

open scoped BigOperators Matrix

namespace PruwFsl

/-! ## Section 1: Formal System Model of PRUW in Federated Submodel Learning (FSL) -/

/-- A single submodel of length `L` over finite field `𝔽`. -/
abbrev Submodel (𝔽 : Type*) (L : ℕ) := Fin L → 𝔽

/-- A collection of `M` submodels, each of length `L` over `𝔽`. -/
abbrev ModelTuple (𝔽 : Type*) (M L : ℕ) := Fin M → Submodel 𝔽 L

/-- A finite probability mass function on a `Fintype` `Ω`. -/
structure FinitePMF (Ω : Type*) [Fintype Ω] where
  prob : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ prob ω
  sum_eq_one : ∑ ω : Ω, prob ω = 1

lemma FinitePMF.exists_pos {Ω : Type*} [Fintype Ω] (P : FinitePMF Ω) :
    ∃ ω : Ω, 0 < P.prob ω := by
  by_contra h
  push_neg at h
  have hzero : ∑ ω : Ω, P.prob ω ≤ 0 :=
    Finset.sum_nonpos (fun ω _ => h ω)
  linarith [P.sum_eq_one]

/-- General information-theoretic single-submodel PRUW reading & storage protocol
    over `N` non-colluding databases and `M` submodels of length `L` over `𝔽`,
    matching Section 5.4.1 of Vithana, Wang, & Ulukus (arXiv:2304.14397v1) and
    Equations (1)-(4) of Vithana & Ulukus (arXiv:2209.04421).
    Allows arbitrary finite randomness spaces, arbitrary storage/query/answer alphabets,
    and arbitrary probability distributions on coordinator and client randomness. -/
structure SingleSubmodelPRUW.{u} (𝔽 : Type u) [Fintype 𝔽] [DecidableEq 𝔽] (N M L : ℕ) where
  R_store : Type u
  [instFintypeRStore : Fintype R_store]
  pmf_store : FinitePMF R_store
  R_read : Type u
  [instFintypeRRead : Fintype R_read]
  pmf_read : FinitePMF R_read
  S_type : Fin N → Type u
  [instFintypeS : ∀ n, Fintype (S_type n)]
  [instDecEqS : ∀ n, DecidableEq (S_type n)]
  Q_type : Fin N → Type u
  [instFintypeQ : ∀ n, Fintype (Q_type n)]
  [instDecEqQ : ∀ n, DecidableEq (Q_type n)]
  A_type : Fin N → Type u
  [instFintypeA : ∀ n, Fintype (A_type n)]
  [instDecEqA : ∀ n, DecidableEq (A_type n)]
  store : ∀ n : Fin N, ModelTuple 𝔽 M L → R_store → S_type n
  query : ∀ n : Fin N, Fin M → R_read → Q_type n
  answer : ∀ n : Fin N, S_type n → Q_type n → A_type n
  decode : Fin M → (∀ n, Q_type n) → (∀ n, A_type n) → Submodel 𝔽 L
  /-- Storage 1-security (`I(W_{1:M}; S_n) = 0`): at each single database `n`,
      the marginal distribution of `S_n` is independent of the stored submodels `w`. -/
  storage_security :
    ∀ (n : Fin N) (w w' : ModelTuple 𝔽 M L) (s : S_type n),
      (∑ r : R_store, if store n w r = s then pmf_store.prob r else 0) =
      (∑ r : R_store, if store n w' r = s then pmf_store.prob r else 0)
  /-- Submodel-index 1-privacy (`I(θ; Q_n) = 0`): at each single database `n`,
      the marginal distribution of the query `Q_n` is independent of the desired index `θ`. -/
  index_privacy :
    ∀ (n : Fin N) (θ θ' : Fin M) (q : Q_type n),
      (∑ r : R_read, if query n θ r = q then pmf_read.prob r else 0) =
      (∑ r : R_read, if query n θ' r = q then pmf_read.prob r else 0)
  /-- Zero-error reading correctness (`H(W_θ | Q_{1:N}, A_{1:N}, θ) = 0`). -/
  read_correct :
    ∀ (w : ModelTuple 𝔽 M L) (θ : Fin M) (rs : R_store) (rq : R_read),
      0 < pmf_store.prob rs →
      0 < pmf_read.prob rq →
      decode θ (fun n => query n θ rq)
        (fun n => answer n (store n w rs) (query n θ rq)) = w θ

attribute [instance] SingleSubmodelPRUW.instFintypeRStore
attribute [instance] SingleSubmodelPRUW.instFintypeRRead
attribute [instance] SingleSubmodelPRUW.instFintypeS
attribute [instance] SingleSubmodelPRUW.instDecEqS
attribute [instance] SingleSubmodelPRUW.instFintypeQ
attribute [instance] SingleSubmodelPRUW.instDecEqQ
attribute [instance] SingleSubmodelPRUW.instFintypeA
attribute [instance] SingleSubmodelPRUW.instDecEqA

/-! ## Section 2: Unconditional Converse Theorems for PRUW in FSL (Open Problem #1) -/

/-- Helper: if a nonneg weighted indicator sum is strictly positive, some witness has positive weight
    and satisfies the predicate. -/
lemma exists_pos_of_sum_ite_pos {Ω : Type*} [Fintype Ω] (P : FinitePMF Ω)
    (p : Ω → Prop) [DecidablePred p]
    (hpos : 0 < ∑ ω : Ω, if p ω then P.prob ω else 0) :
    ∃ ω : Ω, 0 < P.prob ω ∧ p ω := by
  by_contra h
  push_neg at h
  have hle : (∑ ω : Ω, if p ω then P.prob ω else 0) ≤ 0 := by
    apply Finset.sum_nonpos
    intro ω _
    split_ifs with hp
    · have hnp : P.prob ω ≤ 0 := by
        by_contra hgt
        push_neg at hgt
        exact h ω hgt hp
      exact hnp
    · exact le_rfl
  linarith

lemma sum_ite_pos_of_witness {Ω : Type*} [Fintype Ω] (P : FinitePMF Ω)
    (p : Ω → Prop) [DecidablePred p] (ω₀ : Ω) (hω₀ : 0 < P.prob ω₀) (hp₀ : p ω₀) :
    0 < ∑ ω : Ω, if p ω then P.prob ω else 0 := by
  have hsingle : (if p ω₀ then P.prob ω₀ else 0) ≤
      ∑ ω : Ω, if p ω then P.prob ω else 0 := by
    refine Finset.single_le_sum (f := fun ω => if p ω then P.prob ω else 0) ?_ (Finset.mem_univ ω₀)
    intro ω _
    split_ifs
    · exact P.nonneg ω
    · exact le_rfl
  simp only [hp₀, ↓reduceIte] at hsingle
  linarith

/-- Per-database exclusion lemma: in ANY valid `SingleSubmodelPRUW`, for every database `n`,
    the product of answer alphabet sizes of the remaining `N - 1` databases is at least `|𝔽|^L`. -/
theorem pruw_other_answers_card_ge
    {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽]
    {N M L : ℕ} (hM : 0 < M) (proto : SingleSubmodelPRUW 𝔽 N M L) (n : Fin N) :
    (Fintype.card 𝔽) ^ L ≤ ∏ r ∈ Finset.univ.erase n, Fintype.card (proto.A_type r) := by
  obtain ⟨rs₀, hrs₀⟩ := proto.pmf_store.exists_pos
  obtain ⟨rq₀, hrq₀⟩ := proto.pmf_read.exists_pos
  let θ₀ : Fin M := ⟨0, hM⟩
  let w₀ : ModelTuple 𝔽 M L := fun _ _ => 0
  let s_star : proto.S_type n := proto.store n w₀ rs₀
  -- For every model tuple w, Storage 1-Security at database n yields a positive-prob rs(w)
  -- keeping database n's stored state fixed at s_star.
  have hex_rs : ∀ w : ModelTuple 𝔽 M L, ∃ rs : proto.R_store,
      0 < proto.pmf_store.prob rs ∧ proto.store n w rs = s_star := by
    intro w
    apply exists_pos_of_sum_ite_pos proto.pmf_store
    rw [proto.storage_security n w w₀ s_star]
    exact sum_ite_pos_of_witness proto.pmf_store _ rs₀ hrs₀ rfl
  choose rs_of hrs_pos hrs_eq using hex_rs
  -- Embed any single submodel v : Submodel 𝔽 L into slot θ₀.
  let embedModel : Submodel 𝔽 L → ModelTuple 𝔽 M L :=
    fun v m => if m = θ₀ then v else 0
  have hembed_at : ∀ v : Submodel 𝔽 L, embedModel v θ₀ = v := by
    intro v; simp [embedModel]
  -- Map v to the answers of all databases r ≠ n.
  let OtherAns := ∀ r : {r : Fin N // r ≠ n}, proto.A_type r.1
  let enc : Submodel 𝔽 L → OtherAns :=
    fun v r => proto.answer r.1 (proto.store r.1 (embedModel v) (rs_of (embedModel v))) (proto.query r.1 θ₀ rq₀)
  let a_n_fixed : proto.A_type n := proto.answer n s_star (proto.query n θ₀ rq₀)
  let dec : OtherAns → Submodel 𝔽 L :=
    fun oa => proto.decode θ₀ (fun r => proto.query r θ₀ rq₀)
      (fun r => if hr : r = n then hr ▸ a_n_fixed else oa ⟨r, hr⟩)
  have hleft : Function.LeftInverse dec enc := by
    intro v
    dsimp [dec, enc]
    have hans_eq :
        (fun r : Fin N => if hr : r = n then hr ▸ a_n_fixed
          else proto.answer r (proto.store r (embedModel v) (rs_of (embedModel v))) (proto.query r θ₀ rq₀)) =
        (fun r : Fin N => proto.answer r (proto.store r (embedModel v) (rs_of (embedModel v)))
          (proto.query r θ₀ rq₀)) := by
      ext r
      split_ifs with hr
      · subst hr
        simp [a_n_fixed, hrs_eq (embedModel v)]
      · rfl
    rw [hans_eq, proto.read_correct (embedModel v) θ₀ (rs_of (embedModel v)) rq₀
      (hrs_pos (embedModel v)) hrq₀, hembed_at]
  have hcard : Fintype.card (Submodel 𝔽 L) ≤ Fintype.card OtherAns :=
    Fintype.card_le_of_injective enc hleft.injective
  simpa [Submodel, OtherAns, Fintype.card_pi, Finset.prod_subtype (Finset.univ.erase n)
    (p := fun r : Fin N => r ≠ n) (fun r => by simp [eq_comm])] using hcard

/-- Combinatorial identity: `∏ n : Fin N, ∏ r ∈ univ.erase n, f r = (∏ r : Fin N, f r) ^ (N - 1)`
    for `N ≥ 1`. -/
lemma prod_erase_univ_eq_pow {N : ℕ} (_hN : 1 ≤ N) (f : Fin N → ℕ) :
    (∏ n : Fin N, ∏ r ∈ Finset.univ.erase n, f r) = (∏ r : Fin N, f r) ^ (N - 1) := by
  have hswap :
      (∏ n : Fin N, ∏ r ∈ Finset.univ.erase n, f r) =
      ∏ n : Fin N, ∏ r : Fin N, (if r = n then 1 else f r) := by
    apply Finset.prod_congr rfl
    intro n _
    have huniv : (Finset.univ : Finset (Fin N)) = insert n (Finset.univ.erase n) :=
      (Finset.insert_erase (Finset.mem_univ n)).symm
    conv_rhs => rw [huniv]
    rw [Finset.prod_insert (by simp)]
    simp only [↓reduceIte, one_mul]
    apply Finset.prod_congr rfl
    intro r hr
    have hne : r ≠ n := (Finset.mem_erase.mp hr).1
    simp [hne]
  rw [hswap, Finset.prod_comm, ← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro r _
  simp only [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  congr 1
  have hcard_filter : (Finset.univ.filter (fun x : Fin N => ¬r = x)).card =
      (Finset.univ.erase r).card := by
    congr 1; ext x; simp [eq_comm]
  rw [hcard_filter, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_fin]

/-- **Converse Theorem 1a (Open Problem #1 — General-N Answer Cardinality Lower Bound)**:
    For ANY `N ≥ 2`, `M ≥ 1`, `L ≥ 0`, and ANY valid `SingleSubmodelPRUW` over `𝔽`,
    `(∏ n, |A_n|) ^ (N - 1) ≥ |𝔽| ^ (N * L)`. -/
theorem pruw_reading_card_lower_bound_general_N
    {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽]
    {N M L : ℕ} (hN : 2 ≤ N) (hM : 0 < M) (proto : SingleSubmodelPRUW 𝔽 N M L) :
    (Fintype.card 𝔽) ^ (N * L) ≤ (∏ r : Fin N, Fintype.card (proto.A_type r)) ^ (N - 1) := by
  have hprod :
      (∏ _n : Fin N, (Fintype.card 𝔽) ^ L) ≤
      ∏ n : Fin N, ∏ r ∈ Finset.univ.erase n, Fintype.card (proto.A_type r) :=
    Finset.prod_le_prod' (fun n _ => pruw_other_answers_card_ge hM proto n)
  rw [Finset.prod_const, Finset.card_fin, ← pow_mul, mul_comm L N] at hprod
  rwa [prod_erase_univ_eq_pow (by omega) (fun r => Fintype.card (proto.A_type r))] at hprod

/-- **Converse Theorem 1b (Open Problem #1 — General-N Normalized Reading Cost Lower Bound)**:
    When each database `n` returns `d n` symbols over `𝔽`, the normalized reading cost
    `C_R = (∑ n, d n) / L` of ANY valid PRUW protocol satisfies `C_R ≥ N / (N - 1)`. -/
theorem pruw_reading_cost_ge_N_div_N_sub_one
    {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽]
    {N M L : ℕ} (hN : 2 ≤ N) (hM : 0 < M) (hL : 0 < L)
    (d : Fin N → ℕ)
    (proto : SingleSubmodelPRUW 𝔽 N M L)
    (hA : ∀ n : Fin N, Fintype.card (proto.A_type n) = (Fintype.card 𝔽) ^ (d n)) :
    (N : ℚ) / ((N - 1 : ℕ) : ℚ) ≤ ((∑ n : Fin N, d n : ℕ) : ℚ) / (L : ℚ) := by
  have hcard := pruw_reading_card_lower_bound_general_N hN hM proto
  have hprod_eq : (∏ r : Fin N, Fintype.card (proto.A_type r)) =
      (Fintype.card 𝔽) ^ (∑ r : Fin N, d r) := by
    simp only [hA, Finset.prod_pow_eq_pow_sum]
  rw [hprod_eq, ← pow_mul] at hcard
  have hq : 1 < Fintype.card 𝔽 := Fintype.one_lt_card
  have hexp : N * L ≤ (∑ r : Fin N, d r) * (N - 1) :=
    (Nat.pow_le_pow_iff_right hq).mp hcard
  have hLpos : (0 : ℚ) < (L : ℚ) := Nat.cast_pos.mpr hL
  have hN1pos : (0 : ℚ) < ((N - 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
  rw [div_le_div_iff₀ hN1pos hLpos]
  exact_mod_cast hexp

/-- Dependent pair helper `(n : Fin 2) → P n` with definitional reduction at `0` and `1`. -/
def fin2Tuple {P : Fin 2 → Type*} (x0 : P 0) (x1 : P 1) : (n : Fin 2) → P n
  | ⟨0, _⟩ => x0
  | ⟨1, _⟩ => x1

/-- **Converse Theorem 2a (Open Problem #1 — Exact 2-Database Multi-Submodel Cardinality Bound)**:
    For `N = 2` non-colluding databases and ANY `M ≥ 1` submodels of length `L`, EVERY valid
    `SingleSubmodelPRUW` must have `|A_0| ≥ |𝔽|^(M * L)` AND `|A_1| ≥ |𝔽|^(M * L)`. -/
theorem pruw_reading_card_lower_bound_two_db
    {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽]
    {M L : ℕ} (hM : 0 < M) (proto : SingleSubmodelPRUW 𝔽 2 M L) :
    (Fintype.card 𝔽) ^ (M * L) ≤ Fintype.card (proto.A_type 0) ∧
    (Fintype.card 𝔽) ^ (M * L) ≤ Fintype.card (proto.A_type 1) := by
  obtain ⟨rs₀, hrs₀⟩ := proto.pmf_store.exists_pos
  obtain ⟨rq₀, hrq₀⟩ := proto.pmf_read.exists_pos
  let θ₀ : Fin M := ⟨0, hM⟩
  let w₀ : ModelTuple 𝔽 M L := fun _ _ => 0
  have hcard_model : Fintype.card (ModelTuple 𝔽 M L) = (Fintype.card 𝔽) ^ (M * L) := by
    simp [ModelTuple, Submodel, ← pow_mul, mul_comm]
  constructor
  · -- Lower bound on database 0's answer alphabet: fix S_1 = s1_star and Q_0 = q0_star.
    let s1_star : proto.S_type 1 := proto.store 1 w₀ rs₀
    let q0_star : proto.Q_type 0 := proto.query 0 θ₀ rq₀
    have hex_rs : ∀ w : ModelTuple 𝔽 M L, ∃ rs : proto.R_store,
        0 < proto.pmf_store.prob rs ∧ proto.store 1 w rs = s1_star := by
      intro w
      apply exists_pos_of_sum_ite_pos proto.pmf_store
      rw [proto.storage_security 1 w w₀ s1_star]
      exact sum_ite_pos_of_witness proto.pmf_store _ rs₀ hrs₀ rfl
    choose rs_of hrs_pos hrs_eq using hex_rs
    have hex_rq : ∀ θ : Fin M, ∃ rq : proto.R_read,
        0 < proto.pmf_read.prob rq ∧ proto.query 0 θ rq = q0_star := by
      intro θ
      apply exists_pos_of_sum_ite_pos proto.pmf_read
      rw [proto.index_privacy 0 θ θ₀ q0_star]
      exact sum_ite_pos_of_witness proto.pmf_read _ rq₀ hrq₀ rfl
    choose rq_of hrq_pos hrq_eq using hex_rq
    let enc0 : ModelTuple 𝔽 M L → proto.A_type 0 :=
      fun w => proto.answer 0 (proto.store 0 w (rs_of w)) q0_star
    let dec0 : proto.A_type 0 → ModelTuple 𝔽 M L :=
      fun a0 θ => proto.decode θ (fun n => proto.query n θ (rq_of θ))
        (fin2Tuple a0 (proto.answer 1 s1_star (proto.query 1 θ (rq_of θ))))
    have hleft0 : Function.LeftInverse dec0 enc0 := by
      intro w
      ext θ j
      dsimp [dec0, enc0]
      have hans_eq :
          fin2Tuple (P := proto.A_type)
            (proto.answer 0 (proto.store 0 w (rs_of w)) q0_star)
            (proto.answer 1 s1_star (proto.query 1 θ (rq_of θ))) =
          (fun n : Fin 2 => proto.answer n (proto.store n w (rs_of w)) (proto.query n θ (rq_of θ))) := by
        ext n
        fin_cases n
        · simp [fin2Tuple, hrq_eq θ]
        · simp [fin2Tuple, hrs_eq w]
      rw [hans_eq, proto.read_correct w θ (rs_of w) (rq_of θ) (hrs_pos w) (hrq_pos θ)]
    have hcard0 := Fintype.card_le_of_injective enc0 hleft0.injective
    rwa [hcard_model] at hcard0
  · -- Symmetric lower bound on database 1's answer alphabet: fix S_0 = s0_star and Q_1 = q1_star.
    let s0_star : proto.S_type 0 := proto.store 0 w₀ rs₀
    let q1_star : proto.Q_type 1 := proto.query 1 θ₀ rq₀
    have hex_rs : ∀ w : ModelTuple 𝔽 M L, ∃ rs : proto.R_store,
        0 < proto.pmf_store.prob rs ∧ proto.store 0 w rs = s0_star := by
      intro w
      apply exists_pos_of_sum_ite_pos proto.pmf_store
      rw [proto.storage_security 0 w w₀ s0_star]
      exact sum_ite_pos_of_witness proto.pmf_store _ rs₀ hrs₀ rfl
    choose rs_of hrs_pos hrs_eq using hex_rs
    have hex_rq : ∀ θ : Fin M, ∃ rq : proto.R_read,
        0 < proto.pmf_read.prob rq ∧ proto.query 1 θ rq = q1_star := by
      intro θ
      apply exists_pos_of_sum_ite_pos proto.pmf_read
      rw [proto.index_privacy 1 θ θ₀ q1_star]
      exact sum_ite_pos_of_witness proto.pmf_read _ rq₀ hrq₀ rfl
    choose rq_of hrq_pos hrq_eq using hex_rq
    let enc1 : ModelTuple 𝔽 M L → proto.A_type 1 :=
      fun w => proto.answer 1 (proto.store 1 w (rs_of w)) q1_star
    let dec1 : proto.A_type 1 → ModelTuple 𝔽 M L :=
      fun a1 θ => proto.decode θ (fun n => proto.query n θ (rq_of θ))
        (fin2Tuple (proto.answer 0 s0_star (proto.query 0 θ (rq_of θ))) a1)
    have hleft1 : Function.LeftInverse dec1 enc1 := by
      intro w
      ext θ j
      dsimp [dec1, enc1]
      have hans_eq :
          fin2Tuple (P := proto.A_type)
            (proto.answer 0 s0_star (proto.query 0 θ (rq_of θ)))
            (proto.answer 1 (proto.store 1 w (rs_of w)) q1_star) =
          (fun n : Fin 2 => proto.answer n (proto.store n w (rs_of w)) (proto.query n θ (rq_of θ))) := by
        ext n
        fin_cases n
        · simp [fin2Tuple, hrs_eq w]
        · simp [fin2Tuple, hrq_eq θ]
      rw [hans_eq, proto.read_correct w θ (rs_of w) (rq_of θ) (hrs_pos w) (hrq_pos θ)]
    have hcard1 := Fintype.card_le_of_injective enc1 hleft1.injective
    rwa [hcard_model] at hcard1

/-- **Converse Theorem 2b (Open Problem #1 — Exact 2-Database Normalized Reading Cost ≥ 2M)**:
    For `N = 2` non-colluding databases and ANY `M ≥ 1`, `L ≥ 1`, every valid `SingleSubmodelPRUW`
    returning `d 0` and `d 1` field symbols satisfies `d 0 + d 1 ≥ 2 * M * L` and `C_R ≥ 2 * M`. -/
theorem pruw_reading_cost_ge_two_M_two_db
    {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽]
    {M L : ℕ} (hM : 0 < M) (hL : 0 < L)
    (d : Fin 2 → ℕ)
    (proto : SingleSubmodelPRUW 𝔽 2 M L)
    (hA : ∀ n : Fin 2, Fintype.card (proto.A_type n) = (Fintype.card 𝔽) ^ (d n)) :
    (2 * M : ℚ) ≤ ((d 0 + d 1 : ℕ) : ℚ) / (L : ℚ) := by
  obtain ⟨hc0, hc1⟩ := pruw_reading_card_lower_bound_two_db hM proto
  rw [hA 0] at hc0
  rw [hA 1] at hc1
  have hq : 1 < Fintype.card 𝔽 := Fintype.one_lt_card
  have hd0 : M * L ≤ d 0 := (Nat.pow_le_pow_iff_right hq).mp hc0
  have hd1 : M * L ≤ d 1 := (Nat.pow_le_pow_iff_right hq).mp hc1
  have hsum : 2 * M * L ≤ d 0 + d 1 := by linarith
  have hLpos : (0 : ℚ) < (L : ℚ) := Nat.cast_pos.mpr hL
  rw [le_div_iff₀ hLpos]
  exact_mod_cast hsum

/-! ## Section 3: Constructive Multi-Round Simultaneous Shamir/Vandermonde PRUW Scheme -/

/-- Constructive existence of `N` distinct nonzero evaluation points `α : Fin N → 𝔽`
    whenever `Fintype.card 𝔽 > N`. -/
theorem exists_nonzero_injective_eval_points
    (𝔽 : Type*) [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽]
    (N : ℕ) (hcard : N < Fintype.card 𝔽) :
    ∃ α : Fin N → 𝔽, Function.Injective α ∧ ∀ n : Fin N, α n ≠ 0 := by
  let S : Finset 𝔽 := Finset.univ.erase 0
  have hScard : N ≤ S.card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : 𝔽)), Finset.card_univ]
    omega
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hScard
  let e : Fin N ≃ T := (Fintype.equivFinOfCardEq (by simp [hTcard])).symm
  refine ⟨fun n => (e n).1, ?_, ?_⟩
  · intro i j hij
    exact e.injective (Subtype.ext hij)
  · intro n
    have hmem : (e n).1 ∈ S := hTS (e n).2
    exact (Finset.mem_erase.mp hmem).1

/-- Pack a data block `v : Fin (N - 1) → 𝔽` and a single scalar mask `z : 𝔽` into `Fin N → 𝔽`. -/
def packBlock {𝔽 : Type*} {N : ℕ} (v : Fin (N - 1) → 𝔽) (z : 𝔽) : Fin N → 𝔽 :=
  fun j => if h : j.1 < N - 1 then v ⟨j.1, h⟩ else z

@[simp]
lemma packBlock_lt {𝔽 : Type*} {N : ℕ} (v : Fin (N - 1) → 𝔽) (z : 𝔽)
    (r : Fin (N - 1)) (hN : 1 ≤ N) :
    packBlock v z ⟨r.1, by omega⟩ = v r := by
  simp [packBlock, r.2]

@[simp]
lemma packBlock_last {𝔽 : Type*} {N : ℕ} (hN : 1 ≤ N) (v : Fin (N - 1) → 𝔽) (z : 𝔽) :
    packBlock v z ⟨N - 1, by omega⟩ = z := by
  simp [packBlock]

lemma packBlock_add {𝔽 : Type*} [AddCommGroup 𝔽] {N : ℕ}
    (v₁ v₂ : Fin (N - 1) → 𝔽) (z₁ z₂ : 𝔽) :
    packBlock (v₁ + v₂) (z₁ + z₂) = packBlock v₁ z₁ + packBlock v₂ z₂ := by
  ext j
  simp only [packBlock, Pi.add_apply]
  split_ifs <;> rfl

/-- Vandermonde secret-share encoding of one block `v : Fin (N - 1) → 𝔽` with mask `z : 𝔽`
    across `N` databases using evaluation points `α : Fin N → 𝔽`. -/
def encodeBlock {𝔽 : Type*} [CommRing 𝔽] {N : ℕ}
    (α : Fin N → 𝔽) (v : Fin (N - 1) → 𝔽) (z : 𝔽) : Fin N → 𝔽 :=
  (Matrix.vandermonde α).mulVec (packBlock v z)

lemma encodeBlock_apply_last_coeff {𝔽 : Type*} [CommRing 𝔽] {N : ℕ} (hN : 1 ≤ N)
    (α : Fin N → 𝔽) (v : Fin (N - 1) → 𝔽) (z : 𝔽) (n : Fin N) :
    encodeBlock α v z n =
      (∑ r : Fin (N - 1), v r * (α n) ^ r.1) + z * (α n) ^ (N - 1) := by
  unfold encodeBlock Matrix.mulVec dotProduct
  -- Split `Fin N` into the first `N - 1` indices and the last index `N - 1`.
  cases N with
  | zero => omega
  | succ k =>
    simp only [Nat.succ_sub_one]
    rw [Fin.sum_univ_castSucc]
    congr 1
    · apply Finset.sum_congr rfl
      intro r _
      simp [Matrix.vandermonde, packBlock, r.2, mul_comm]
    · simp [Matrix.vandermonde, packBlock, Fin.last, mul_comm]

lemma encodeBlock_add {𝔽 : Type*} [CommRing 𝔽] {N : ℕ}
    (α : Fin N → 𝔽) (v₁ v₂ : Fin (N - 1) → 𝔽) (z₁ z₂ : 𝔽) :
    encodeBlock α (v₁ + v₂) (z₁ + z₂) = encodeBlock α v₁ z₁ + encodeBlock α v₂ z₂ := by
  unfold encodeBlock
  rw [packBlock_add, Matrix.mulVec_add]

/-- Vandermonde decoding of `N` shares back to the data block `Fin (N - 1) → 𝔽`. -/
noncomputable def decodeBlock {𝔽 : Type*} [Field 𝔽] {N : ℕ} (hN : 1 ≤ N)
    (α : Fin N → 𝔽) (shares : Fin N → 𝔽) : Fin (N - 1) → 𝔽 :=
  fun r => ((Matrix.vandermonde α)⁻¹.mulVec shares) ⟨r.1, by omega⟩

/-- Exact Vandermonde reconstruction for any block `v` and any mask `z` when `α` is injective. -/
theorem decodeBlock_encodeBlock {𝔽 : Type*} [Field 𝔽] {N : ℕ} (hN : 1 ≤ N)
    (α : Fin N → 𝔽) (hα : Function.Injective α)
    (v : Fin (N - 1) → 𝔽) (z : 𝔽) :
    decodeBlock hN α (encodeBlock α v z) = v := by
  have hdet : (Matrix.vandermonde α).det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr hα
  have hunit : IsUnit (Matrix.vandermonde α).det := Ne.isUnit hdet
  ext r
  unfold decodeBlock encodeBlock
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
  exact packBlock_lt v z r hN

/-! ### Full Multi-Submodel, Multi-Block, Multi-Round Simultaneous PRUW Protocol -/

/-- Block-structured submodels: `M` submodels, each consisting of `S` blocks of `N - 1` symbols
    (so total submodel size is `L = (N - 1) * S` over `𝔽`). -/
abbrev BlockedModels (𝔽 : Type*) (M S B : ℕ) := Fin M → Fin S → Fin B → 𝔽

/-- Mask tensor for `M` submodels and `S` blocks: one random scalar in `𝔽` per `(m, s)`. -/
abbrev MaskTensor (𝔽 : Type*) (M S : ℕ) := Fin M → Fin S → 𝔽

/-- Per-database storage share tensor (`M * S = M * L / (N - 1)` field symbols at database `n`). -/
abbrev DBShare (𝔽 : Type*) (M S : ℕ) := Fin M → Fin S → 𝔽

/-- Full storage across all `N` databases. -/
abbrev SystemStorage (𝔽 : Type*) (N M S : ℕ) := Fin N → DBShare 𝔽 M S

/-- Simultaneous storage / upload encoding across `M` submodels and `S` blocks. -/
def shamirEncodeSystem {𝔽 : Type*} [CommRing 𝔽] {N M S : ℕ}
    (α : Fin N → 𝔽) (W : BlockedModels 𝔽 M S (N - 1)) (Z : MaskTensor 𝔽 M S) :
    SystemStorage 𝔽 N M S :=
  fun n m b => encodeBlock α (W m b) (Z m b) n

/-- Simultaneous decoding of all `M` submodels (hence any subset `Θ ⊆ Fin M`) from `SystemStorage`. -/
noncomputable def shamirDecodeSystem {𝔽 : Type*} [Field 𝔽] {N M S : ℕ} (hN : 1 ≤ N)
    (α : Fin N → 𝔽) (st : SystemStorage 𝔽 N M S) : BlockedModels 𝔽 M S (N - 1) :=
  fun m b => decodeBlock hN α (fun n => st n m b)

/-- Zero-pad non-selected submodels outside the simultaneously updated subset `Θ ⊆ Fin M`. -/
def maskUpdateSubset {𝔽 : Type*} [Zero 𝔽] {M S B : ℕ}
    (Θ : Finset (Fin M)) (Δ : BlockedModels 𝔽 M S B) : BlockedModels 𝔽 M S B :=
  fun m b => if m ∈ Θ then Δ m b else 0

/-- Upload message sent to each database `n` when simultaneously updating subset `Θ` with `Δ`
    and fresh uniform mask `Z'`. -/
def shamirSimultaneousUpload {𝔽 : Type*} [CommRing 𝔽] {N M S : ℕ}
    (α : Fin N → 𝔽) (Θ : Finset (Fin M))
    (Δ : BlockedModels 𝔽 M S (N - 1)) (Z' : MaskTensor 𝔽 M S) :
    SystemStorage 𝔽 N M S :=
  shamirEncodeSystem α (maskUpdateSubset Θ Δ) Z'

/-- Multi-round state evolution of `SystemStorage` over `t` rounds of simultaneous PRUW updates. -/
def multiRoundStorage {𝔽 : Type*} [CommRing 𝔽] {N M S : ℕ}
    (α : Fin N → 𝔽)
    (W₀ : BlockedModels 𝔽 M S (N - 1))
    (Z₀ : MaskTensor 𝔽 M S) :
    (T : ℕ) → (Fin T → Finset (Fin M)) →
    (Fin T → BlockedModels 𝔽 M S (N - 1)) →
    (Fin T → MaskTensor 𝔽 M S) →
    SystemStorage 𝔽 N M S
  | 0, _, _, _ => shamirEncodeSystem α W₀ Z₀
  | T + 1, Θs, Δs, Zs =>
      let prev := multiRoundStorage α W₀ Z₀ T (fun i => Θs i.castSucc)
        (fun i => Δs i.castSucc) (fun i => Zs i.castSucc)
      prev + shamirSimultaneousUpload α (Θs (Fin.last T)) (Δs (Fin.last T)) (Zs (Fin.last T))

/-- Exact mathematical ground-truth model state after `T` rounds of subset updates. -/
def multiRoundTargetModels {𝔽 : Type*} [AddCommMonoid 𝔽] {M S B : ℕ}
    (W₀ : BlockedModels 𝔽 M S B)
    (T : ℕ) (Θs : Fin T → Finset (Fin M)) (Δs : Fin T → BlockedModels 𝔽 M S B) :
    BlockedModels 𝔽 M S B :=
  W₀ + ∑ t : Fin T, maskUpdateSubset (Θs t) (Δs t)

lemma shamirEncodeSystem_add {𝔽 : Type*} [CommRing 𝔽] {N M S : ℕ}
    (α : Fin N → 𝔽) (W₁ W₂ : BlockedModels 𝔽 M S (N - 1)) (Z₁ Z₂ : MaskTensor 𝔽 M S) :
    shamirEncodeSystem α (W₁ + W₂) (Z₁ + Z₂) =
      shamirEncodeSystem α W₁ Z₁ + shamirEncodeSystem α W₂ Z₂ := by
  ext n m b
  exact congr_fun (encodeBlock_add α (W₁ m b) (W₂ m b) (Z₁ m b) (Z₂ m b)) n

/-- Exact closed form of `multiRoundStorage`: it equals the Shamir encoding of the cumulative
    updated models with the cumulative mask `Z₀ + ∑ t, Zs t`. -/
theorem multiRoundStorage_eq_encode {𝔽 : Type*} [CommRing 𝔽] {N M S : ℕ}
    (α : Fin N → 𝔽)
    (W₀ : BlockedModels 𝔽 M S (N - 1))
    (Z₀ : MaskTensor 𝔽 M S)
    (T : ℕ)
    (Θs : Fin T → Finset (Fin M))
    (Δs : Fin T → BlockedModels 𝔽 M S (N - 1))
    (Zs : Fin T → MaskTensor 𝔽 M S) :
    multiRoundStorage α W₀ Z₀ T Θs Δs Zs =
      shamirEncodeSystem α (multiRoundTargetModels W₀ T Θs Δs) (Z₀ + ∑ t : Fin T, Zs t) := by
  induction T with
  | zero =>
      simp [multiRoundStorage, multiRoundTargetModels]
  | succ T ih =>
      simp only [multiRoundStorage, ih, shamirSimultaneousUpload]
      rw [← shamirEncodeSystem_add]
      congr 1
      · simp only [multiRoundTargetModels, Fin.sum_univ_castSucc]
        abel
      · rw [Fin.sum_univ_castSucc]
        abel

/-- **Multi-Round Correctness Theorem (Reading & In-Place Writing Across Arbitrary Rounds)**:
    After ANY `T ≥ 0` rounds of simultaneous multi-submodel PRUW updates on arbitrary subsets
    `Θ_0, ..., Θ_{T-1} ⊆ Fin M`, decoding the in-place updated storage recovers with ZERO ERROR:
      `W_m^[T] = W_m^[0] + ∑_{t : m ∈ Θ_t} Δ_m^[t]`
    for every submodel `m ∈ Fin M` (preserving untouched submodels verbatim and adding `Δ_m^[t]`
    to every selected submodel `m ∈ Θ_t`). -/
theorem multiRound_decode_eq {𝔽 : Type*} [Field 𝔽] {N M S : ℕ} (hN : 2 ≤ N)
    (α : Fin N → 𝔽) (hα : Function.Injective α)
    (W₀ : BlockedModels 𝔽 M S (N - 1))
    (Z₀ : MaskTensor 𝔽 M S)
    (T : ℕ)
    (Θs : Fin T → Finset (Fin M))
    (Δs : Fin T → BlockedModels 𝔽 M S (N - 1))
    (Zs : Fin T → MaskTensor 𝔽 M S) :
    shamirDecodeSystem (by omega) α (multiRoundStorage α W₀ Z₀ T Θs Δs Zs) =
      multiRoundTargetModels W₀ T Θs Δs := by
  rw [multiRoundStorage_eq_encode]
  ext m b r
  unfold shamirDecodeSystem shamirEncodeSystem
  rw [decodeBlock_encodeBlock (by omega) α hα]

/-- Explicit per-submodel corollary: if submodel `m` was never in `Θ_t`, its decoded value
    is identically `W₀ m`; in a single round `T = 1` updating `Θ`, decoded submodel `m` equals
    `W₀ m + Δ m` if `m ∈ Θ` and `W₀ m` if `m ∉ Θ` (matching Eq. (5) of arXiv:2209.04421). -/
theorem singleRound_write_read_correct {𝔽 : Type*} [Field 𝔽] {N M S : ℕ} (hN : 2 ≤ N)
    (α : Fin N → 𝔽) (hα : Function.Injective α)
    (W₀ Δ : BlockedModels 𝔽 M S (N - 1))
    (Z₀ Z' : MaskTensor 𝔽 M S)
    (Θ : Finset (Fin M)) (m : Fin M) :
    shamirDecodeSystem (by omega) α
      (shamirEncodeSystem α W₀ Z₀ + shamirSimultaneousUpload α Θ Δ Z') m =
      if m ∈ Θ then W₀ m + Δ m else W₀ m := by
  have h := congr_fun (multiRound_decode_eq hN α hα W₀ Z₀ 1 (fun _ => Θ) (fun _ => Δ) (fun _ => Z')) m
  ext b r
  have hbr := congr_fun (congr_fun h b) r
  simp only [multiRoundStorage, multiRoundTargetModels, Fin.sum_univ_one,
    Pi.add_apply, maskUpdateSubset] at hbr ⊢
  by_cases hm : m ∈ Θ <;> simp [hm] at hbr ⊢ <;> exact hbr

/-! ### Exact Information-Theoretic 1-Security and Multi-Round 1-Privacy via `Equiv` Bijection -/

/-- One-time-pad bijection for a single Shamir share at database `n` when `α n ≠ 0`:
    for any fixed data block `v`, `z ↦ encodeBlock α v z n` is an equivalence `𝔽 ≃ 𝔽`. -/
noncomputable def encodeBlockMaskEquiv {𝔽 : Type*} [Field 𝔽] {N : ℕ} (hN : 1 ≤ N)
    (α : Fin N → 𝔽) (n : Fin N) (hα0 : α n ≠ 0) (v : Fin (N - 1) → 𝔽) : 𝔽 ≃ 𝔽 :=
  let c : 𝔽 := ∑ r : Fin (N - 1), v r * (α n) ^ r.1
  let a : 𝔽 := (α n) ^ (N - 1)
  have ha : a ≠ 0 := pow_ne_zero (N - 1) hα0
  { toFun := fun z => encodeBlock α v z n
    invFun := fun s => (s - c) * a⁻¹
    left_inv := fun z => by
      dsimp only
      rw [encodeBlock_apply_last_coeff hN]
      change (c + z * a - c) * a⁻¹ = z
      rw [add_sub_cancel_left, mul_assoc, mul_inv_cancel₀ ha, mul_one]
    right_inv := fun s => by
      dsimp only
      rw [encodeBlock_apply_last_coeff hN]
      change c + (s - c) * a⁻¹ * a = s
      rw [mul_assoc, inv_mul_cancel₀ ha, mul_one]
      ring }

/-- Full single-database multi-round transcript observed by database `n` over `T` rounds:
    the initial stored share `S_n^[0]` together with all `T` uploaded update shares
    `(U_n^[0], ..., U_n^[T-1])` (note that all intermediate storages `S_n^[t]` are deterministic
    prefix sums of this transcript, and reading requires zero query upload). -/
abbrev DBTranscript (𝔽 : Type*) (T M S : ℕ) :=
  DBShare 𝔽 M S × (Fin T → DBShare 𝔽 M S)

/-- Complete randomness space `(Z₀, Z'_0, ..., Z'_{T-1})` across initialization and `T` rounds. -/
abbrev TranscriptRandomness (𝔽 : Type*) (T M S : ℕ) :=
  MaskTensor 𝔽 M S × (Fin T → MaskTensor 𝔽 M S)

/-- Observed transcript of database `n` given initial models `W₀`, subset sequence `Θs`,
    update sequence `Δs`, and mask randomness `rnd`. -/
def observeDBTranscript {𝔽 : Type*} [CommRing 𝔽] {N M S : ℕ}
    (α : Fin N → 𝔽) (n : Fin N)
    (W₀ : BlockedModels 𝔽 M S (N - 1))
    (T : ℕ)
    (Θs : Fin T → Finset (Fin M))
    (Δs : Fin T → BlockedModels 𝔽 M S (N - 1))
    (rnd : TranscriptRandomness 𝔽 T M S) : DBTranscript 𝔽 T M S :=
  (shamirEncodeSystem α W₀ rnd.1 n,
   fun t => shamirSimultaneousUpload α (Θs t) (Δs t) (rnd.2 t) n)

/-- **Exact Multi-Round Transcript Bijection (`Equiv`)**:
    For EVERY database `n` (with `α n ≠ 0`), EVERY initial model tuple `W₀`, EVERY sequence of
    simultaneously updated submodel subsets `Θs`, and EVERY sequence of update values `Δs`,
    `observeDBTranscript` is a bijection `TranscriptRandomness 𝔽 T M S ≃ DBTranscript 𝔽 T M S`. -/
noncomputable def multiRound_transcript_equiv {𝔽 : Type*} [Field 𝔽] {N M S : ℕ} (hN : 1 ≤ N)
    (α : Fin N → 𝔽) (n : Fin N) (hα0 : α n ≠ 0)
    (W₀ : BlockedModels 𝔽 M S (N - 1))
    (T : ℕ)
    (Θs : Fin T → Finset (Fin M))
    (Δs : Fin T → BlockedModels 𝔽 M S (N - 1)) :
    TranscriptRandomness 𝔽 T M S ≃ DBTranscript 𝔽 T M S :=
  { toFun := observeDBTranscript α n W₀ T Θs Δs
    invFun := fun tr =>
      (fun m b => (encodeBlockMaskEquiv hN α n hα0 (W₀ m b)).symm (tr.1 m b),
       fun t m b => (encodeBlockMaskEquiv hN α n hα0 (maskUpdateSubset (Θs t) (Δs t) m b)).symm
         (tr.2 t m b))
    left_inv := fun rnd => by
      refine Prod.ext ?_ ?_
      · ext m b
        exact (encodeBlockMaskEquiv hN α n hα0 (W₀ m b)).left_inv (rnd.1 m b)
      · ext t m' b'
        exact (encodeBlockMaskEquiv hN α n hα0
          (maskUpdateSubset (Θs t) (Δs t) m' b')).left_inv (rnd.2 t m' b')
    right_inv := fun tr => by
      refine Prod.ext ?_ ?_
      · ext m b
        exact (encodeBlockMaskEquiv hN α n hα0 (W₀ m b)).right_inv (tr.1 m b)
      · ext t m' b'
        exact (encodeBlockMaskEquiv hN α n hα0
          (maskUpdateSubset (Θs t) (Δs t) m' b')).right_inv (tr.2 t m' b') }

/-- **Information-Theoretic Multi-Round Privacy & Security Theorem**:
    Under uniform mask randomness, for EVERY individual database `n`, EVERY transcript `tr`,
    and ANY two choices of `(W₀, Θs, Δs)` and `(W₀', Θs', Δs')`, there is a unique randomness
    realization producing `tr` (fiber cardinality = 1). Consequently, database `n`'s entire
    multi-round view `(S_n^[0], U_n^[0], ..., U_n^[T-1])` is identically uniformly distributed
    and completely independent of:
      (i) all initial and updated submodel weights (Storage 1-Security across all rounds),
      (ii) all updated submodel index subsets `Θ_0, ..., Θ_{T-1}` (Submodel-Index 1-Privacy),
      (iii) all update tensors `Δ_0, ..., Δ_{T-1}` (Update-Value 1-Privacy). -/
theorem multiRound_transcript_uniform_fiber
    {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽] {N M S : ℕ} (hN : 1 ≤ N)
    (α : Fin N → 𝔽) (n : Fin N) (hα0 : α n ≠ 0)
    (W₀ : BlockedModels 𝔽 M S (N - 1))
    (T : ℕ)
    (Θs : Fin T → Finset (Fin M))
    (Δs : Fin T → BlockedModels 𝔽 M S (N - 1))
    (tr : DBTranscript 𝔽 T M S) :
    (Finset.univ.filter
      (fun rnd : TranscriptRandomness 𝔽 T M S =>
        observeDBTranscript α n W₀ T Θs Δs rnd = tr)).card = 1 := by
  let e := multiRound_transcript_equiv hN α n hα0 W₀ T Θs Δs
  have huniq : Finset.univ.filter
      (fun rnd : TranscriptRandomness 𝔽 T M S =>
        observeDBTranscript α n W₀ T Θs Δs rnd = tr) = {e.symm tr} := by
    ext rnd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    change e rnd = tr ↔ rnd = e.symm tr
    exact e.apply_eq_iff_eq_symm_apply
  rw [huniq, Finset.card_singleton]

/-- Storage 1-security at round `T` for every database `n`: every possible stored state `s_n`
    at round `T` has identical probability `(Fintype.card 𝔽) ^ (-(M * S))` independent of
    `(W₀, Θs, Δs)`. -/
theorem multiRound_storage_roundT_security
    {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽] {N M S : ℕ} (hN : 1 ≤ N)
    (α : Fin N → 𝔽) (n : Fin N) (hα0 : α n ≠ 0)
    (W₀ W₀' : BlockedModels 𝔽 M S (N - 1))
    (T : ℕ)
    (Θs Θs' : Fin T → Finset (Fin M))
    (Δs Δs' : Fin T → BlockedModels 𝔽 M S (N - 1))
    (s_n : DBShare 𝔽 M S) :
    (Finset.univ.filter (fun rnd : TranscriptRandomness 𝔽 T M S =>
      multiRoundStorage α W₀ rnd.1 T Θs Δs rnd.2 n = s_n)).card =
    (Finset.univ.filter (fun rnd : TranscriptRandomness 𝔽 T M S =>
      multiRoundStorage α W₀' rnd.1 T Θs' Δs' rnd.2 n = s_n)).card := by
  -- Use `multiRoundStorage_eq_encode`: `S_n^[T]` is `shamirEncodeSystem` of target models with
  -- `rnd.1 + ∑ t, rnd.2 t`. For each fixed `rnd.2`, `rnd.1 ↦ S_n^[T]` is a bijection!
  have hcount : ∀ (W : BlockedModels 𝔽 M S (N - 1))
      (Θ : Fin T → Finset (Fin M)) (Δ : Fin T → BlockedModels 𝔽 M S (N - 1)),
      (Finset.univ.filter (fun rnd : TranscriptRandomness 𝔽 T M S =>
        multiRoundStorage α W rnd.1 T Θ Δ rnd.2 n = s_n)).card =
      Fintype.card (Fin T → MaskTensor 𝔽 M S) := by
    intro W Θ Δ
    let targetW := multiRoundTargetModels W T Θ Δ
    let f : (Fin T → MaskTensor 𝔽 M S) → TranscriptRandomness 𝔽 T M S :=
      fun zs =>
        (fun m b => (encodeBlockMaskEquiv hN α n hα0 (targetW m b)).symm (s_n m b) -
          ∑ t : Fin T, zs t m b, zs)
    have hbij : Finset.univ.filter (fun rnd : TranscriptRandomness 𝔽 T M S =>
        multiRoundStorage α W rnd.1 T Θ Δ rnd.2 n = s_n) =
        Finset.univ.image f := by
      ext ⟨z0, zs⟩
      simp only [f, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
      rw [multiRoundStorage_eq_encode]
      constructor
      · intro hs
        refine ⟨zs, ?_, rfl⟩
        ext m b
        have hmb := congr_fun (congr_fun hs m) b
        dsimp [shamirEncodeSystem] at hmb
        have heq : (encodeBlockMaskEquiv hN α n hα0 (targetW m b))
            (z0 m b + ∑ t : Fin T, zs t m b) = s_n m b := by
          simpa [Pi.add_apply, Finset.sum_apply, encodeBlockMaskEquiv] using hmb
        have hinv := (encodeBlockMaskEquiv hN α n hα0 (targetW m b)).apply_eq_iff_eq_symm_apply.mp heq
        exact (eq_sub_of_add_eq hinv).symm
      · rintro ⟨zs', h1, h2⟩
        subst h2
        ext m b
        have h1mb := congr_fun (congr_fun h1 m) b
        have hz0 : z0 m b + ∑ t : Fin T, zs' t m b =
            (encodeBlockMaskEquiv hN α n hα0 (targetW m b)).symm (s_n m b) := by
          rw [← h1mb]
          abel
        change encodeBlock α (targetW m b) ((z0 + ∑ t : Fin T, zs' t) m b) n = s_n m b
        have hsum_apply : (z0 + ∑ t : Fin T, zs' t) m b = z0 m b + ∑ t : Fin T, zs' t m b := by
          simp [Pi.add_apply, Finset.sum_apply]
        rw [hsum_apply, hz0]
        exact (encodeBlockMaskEquiv hN α n hα0 (targetW m b)).right_inv (s_n m b)
    have hinj : Function.Injective f := fun zs₁ zs₂ h => (Prod.mk.inj h).2
    rw [hbij, Finset.card_image_of_injective _ hinj, Finset.card_univ]
  rw [hcount W₀ Θs Δs, hcount W₀' Θs' Δs']

/-! ### Exact Embedding as a Valid `SingleSubmodelPRUW` Instance (Tightness of Open Problem #1) -/

/-- Flatten `(N - 1) * S` coordinates `(Fin S × Fin (N - 1))` into `Fin ((N - 1) * S)`. -/
def finProdEquiv (B S : ℕ) : Fin S × Fin B ≃ Fin (B * S) :=
  (Equiv.prodComm (Fin S) (Fin B)).trans finProdFinEquiv

/-- Uniform `FinitePMF` on any nonempty `Fintype`. -/
noncomputable def uniformPMF (Ω : Type*) [Fintype Ω] [Nonempty Ω] : FinitePMF Ω where
  prob := fun _ => (1 : ℝ) / (Fintype.card Ω : ℝ)
  nonneg := fun _ => by positivity
  sum_eq_one := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hpos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    exact mul_one_div_cancel (ne_of_gt hpos)

/-- Constructive `SingleSubmodelPRUW` instance realized by `(N, N - 1)` Shamir PRUW
    for `L = (N - 1) * S`, achieving `d_n = M * S` symbols per database (`C_R = M * N / (N - 1)`). -/
noncomputable def shamirSingleSubmodelPRUW
    (𝔽 : Type*) [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽]
    {N M S : ℕ} (hN : 2 ≤ N)
    (α : Fin N → 𝔽) (hα : Function.Injective α) (hα0 : ∀ n, α n ≠ 0) :
    SingleSubmodelPRUW 𝔽 N M ((N - 1) * S) :=
  let e := finProdEquiv (N - 1) S
  let toBlocked : ModelTuple 𝔽 M ((N - 1) * S) → BlockedModels 𝔽 M S (N - 1) :=
    fun w m b r => w m (e (b, r))
  let fromBlocked : BlockedModels 𝔽 M S (N - 1) → ModelTuple 𝔽 M ((N - 1) * S) :=
    fun W m idx => W m (e.symm idx).1 (e.symm idx).2
  { R_store := MaskTensor 𝔽 M S
    pmf_store := uniformPMF (MaskTensor 𝔽 M S)
    R_read := PUnit
    pmf_read := uniformPMF PUnit
    S_type := fun _ => Fin (M * S) → 𝔽
    Q_type := fun _ => PUnit
    A_type := fun _ => Fin (M * S) → 𝔽
    store := fun n w z => fun idx =>
      let mb := finProdFinEquiv.symm idx
      shamirEncodeSystem α (toBlocked w) z n mb.1 mb.2
    query := fun _ _ _ => PUnit.unit
    answer := fun _ s _ => s
    decode := fun θ _ ans =>
      let st : SystemStorage 𝔽 N M S := fun n m b => ans n (finProdFinEquiv (m, b))
      fromBlocked (shamirDecodeSystem (by omega) α st) θ
    storage_security := by
      intro n w w' s
      have hcard : ∀ w_in : ModelTuple 𝔽 M ((N - 1) * S),
          (Finset.univ.filter (fun z : MaskTensor 𝔽 M S =>
            (fun idx => shamirEncodeSystem α (toBlocked w_in) z n
              (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2) = s)).card = 1 := by
        intro w_in
        let z_sol : MaskTensor 𝔽 M S := fun m b =>
          (encodeBlockMaskEquiv (by omega) α n (hα0 n) (toBlocked w_in m b)).symm
            (s (finProdFinEquiv (m, b)))
        have hfilt : Finset.univ.filter (fun z : MaskTensor 𝔽 M S =>
            (fun idx => shamirEncodeSystem α (toBlocked w_in) z n
              (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2) = s) = {z_sol} := by
          ext z
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro hz
            ext m b
            have hidx := congr_fun hz (finProdFinEquiv (m, b))
            simp only [Equiv.symm_apply_apply, shamirEncodeSystem] at hidx
            exact (encodeBlockMaskEquiv (by omega) α n (hα0 n)
              (toBlocked w_in m b)).apply_eq_iff_eq_symm_apply.mp hidx
          · rintro rfl
            ext idx
            let m := (finProdFinEquiv.symm idx).1
            let b := (finProdFinEquiv.symm idx).2
            have hmb : finProdFinEquiv (m, b) = idx := by
              change finProdFinEquiv (finProdFinEquiv.symm idx) = idx
              exact finProdFinEquiv.apply_symm_apply idx
            dsimp only [shamirEncodeSystem, z_sol]
            change encodeBlock α (toBlocked w_in m b)
              ((encodeBlockMaskEquiv (by omega) α n (hα0 n) (toBlocked w_in m b)).symm
                (s (finProdFinEquiv (m, b)))) n = s idx
            rw [hmb]
            exact (encodeBlockMaskEquiv (by omega) α n (hα0 n)
              (toBlocked w_in m b)).right_inv (s idx)
        rw [hfilt, Finset.card_singleton]
      dsimp only
      simp only [uniformPMF, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [hcard w, hcard w']
    index_privacy := by
      intro n θ θ' q
      rfl
    read_correct := by
      intro w θ rs _ _ _
      dsimp
      have hdec := multiRound_decode_eq hN α hα (toBlocked w) rs 0 Fin.elim0 Fin.elim0 Fin.elim0
      simp only [multiRoundStorage, multiRoundTargetModels, Finset.univ_eq_empty,
        Finset.sum_empty, add_zero] at hdec
      ext idx
      dsimp [fromBlocked]
      have hst : (fun n m b => shamirEncodeSystem α (toBlocked w) rs n
          (finProdFinEquiv.symm (finProdFinEquiv (m, b))).1
          (finProdFinEquiv.symm (finProdFinEquiv (m, b))).2) =
          shamirEncodeSystem α (toBlocked w) rs := by
        ext n m b; simp
      rw [hst, hdec]
      dsimp [toBlocked]
      rw [e.apply_symm_apply] }

/-- **Exact Single-Submodel PRUW Reading Capacity (`M = 1, N ≥ 2` — Open Problem #1)**:
    For every `N ≥ 2`, `S ≥ 1`, and finite field `𝔽` with `|𝔽| > N`, the minimum achievable
    normalized reading cost over ALL valid `SingleSubmodelPRUW` protocols at `M = 1`,
    `L = (N - 1) * S` is **exactly `N / (N - 1)`** (both lower-bounded by Converse Theorem 1b
    and achieved by `shamirSingleSubmodelPRUW`). -/
theorem exact_reading_capacity_single_model
    (𝔽 : Type*) [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽]
    {N S : ℕ} (hN : 2 ≤ N) (hS : 0 < S) (hcard : N < Fintype.card 𝔽) :
    (∀ (d : Fin N → ℕ) (proto : SingleSubmodelPRUW 𝔽 N 1 ((N - 1) * S)),
      (∀ n, Fintype.card (proto.A_type n) = (Fintype.card 𝔽) ^ (d n)) →
      (N : ℚ) / ((N - 1 : ℕ) : ℚ) ≤ ((∑ n : Fin N, d n : ℕ) : ℚ) / (((N - 1) * S : ℕ) : ℚ)) ∧
    (∃ (d : Fin N → ℕ) (proto : SingleSubmodelPRUW 𝔽 N 1 ((N - 1) * S)),
      (∀ n, Fintype.card (proto.A_type n) = (Fintype.card 𝔽) ^ (d n)) ∧
      ((∑ n : Fin N, d n : ℕ) : ℚ) / (((N - 1) * S : ℕ) : ℚ) =
        (N : ℚ) / ((N - 1 : ℕ) : ℚ)) := by
  have hL : 0 < (N - 1) * S := Nat.mul_pos (by omega) hS
  refine ⟨fun d proto hA => pruw_reading_cost_ge_N_div_N_sub_one hN (by omega) hL d proto hA, ?_⟩
  obtain ⟨α, hα, hα0⟩ := exists_nonzero_injective_eval_points 𝔽 N hcard
  refine ⟨fun _ => 1 * S, shamirSingleSubmodelPRUW 𝔽 hN α hα hα0, ?_, ?_⟩
  · intro n
    simp [shamirSingleSubmodelPRUW]
  · simp only [one_mul, Finset.sum_const, Finset.card_fin, smul_eq_mul, Nat.cast_mul]
    have hS_ne : (S : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [mul_div_mul_right _ _ hS_ne]

/-- Transport `SingleSubmodelPRUW` across an equality of submodel lengths `L₁ = L₂`. -/
def SingleSubmodelPRUW.congrLength
    {𝔽 : Type*} [Fintype 𝔽] [DecidableEq 𝔽] {N M L₁ L₂ : ℕ} (h : L₁ = L₂)
    (proto : SingleSubmodelPRUW 𝔽 N M L₁) : SingleSubmodelPRUW 𝔽 N M L₂ :=
  h ▸ proto

@[simp]
lemma SingleSubmodelPRUW.congrLength_A_type_card
    {𝔽 : Type*} [Fintype 𝔽] [DecidableEq 𝔽] {N M L₁ L₂ : ℕ} (h : L₁ = L₂)
    (proto : SingleSubmodelPRUW 𝔽 N M L₁) (n : Fin N) :
    Fintype.card ((proto.congrLength h).A_type n) = Fintype.card (proto.A_type n) := by
  subst h; rfl

/-- **Exact 2-Database Multi-Submodel PRUW Reading Capacity (`N = 2, M ≥ 1` — Open Problem #1)**:
    For `N = 2` non-colluding databases, EVERY `M ≥ 1`, `L ≥ 1`, and finite field `𝔽` with
    `|𝔽| ≥ 3`, the minimum achievable normalized reading cost over ALL valid `SingleSubmodelPRUW`
    protocols is **exactly `2 * M`**. -/
theorem exact_reading_capacity_two_db
    (𝔽 : Type*) [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽]
    {M L : ℕ} (hM : 0 < M) (hL : 0 < L) (hcard : 2 < Fintype.card 𝔽) :
    (∀ (d : Fin 2 → ℕ) (proto : SingleSubmodelPRUW 𝔽 2 M L),
      (∀ n, Fintype.card (proto.A_type n) = (Fintype.card 𝔽) ^ (d n)) →
      (2 * M : ℚ) ≤ ((d 0 + d 1 : ℕ) : ℚ) / (L : ℚ)) ∧
    (∃ (d : Fin 2 → ℕ) (proto : SingleSubmodelPRUW 𝔽 2 M L),
      (∀ n, Fintype.card (proto.A_type n) = (Fintype.card 𝔽) ^ (d n)) ∧
      ((d 0 + d 1 : ℕ) : ℚ) / (L : ℚ) = (2 * M : ℚ)) := by
  refine ⟨fun d proto hA => pruw_reading_cost_ge_two_M_two_db hM hL d proto hA, ?_⟩
  obtain ⟨α, hα, hα0⟩ := exists_nonzero_injective_eval_points 𝔽 2 hcard
  have h1L : (2 - 1) * L = L := one_mul L
  let proto₀ : SingleSubmodelPRUW 𝔽 2 M L :=
    (shamirSingleSubmodelPRUW 𝔽 (N := 2) (M := M) (S := L) (by decide) α hα hα0).congrLength h1L
  refine ⟨fun _ => M * L, proto₀, ?_, ?_⟩
  · intro n
    rw [SingleSubmodelPRUW.congrLength_A_type_card]
    simp [shamirSingleSubmodelPRUW]
  · have hL_ne : (L : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp [hL_ne]
    ring

/-! ## Section 4: Affirmative Resolution of Open Problem #4 — Simultaneous Multi-Submodel PRUW -/

/-- Exact normalized reading cost `(N * M * S) / ((N - 1) * S) = M * N / (N - 1)` of
    simultaneous `(N, N - 1)` Shamir PRUW in FSL (per round, for ANY subset `Θ ⊆ Fin M`). -/
def shamirReadCost (N M S : ℕ) : ℚ :=
  ((N * (M * S) : ℕ) : ℚ) / (((N - 1) * S : ℕ) : ℚ)

/-- Exact normalized writing cost `(N * M * S) / ((N - 1) * S) = M * N / (N - 1)` of
    simultaneous `(N, N - 1)` Shamir PRUW in FSL (per round, for ANY subset `Θ ⊆ Fin M`). -/
def shamirWriteCost (N M S : ℕ) : ℚ :=
  ((N * (M * S) : ℕ) : ℚ) / (((N - 1) * S : ℕ) : ℚ)

/-- Exact normalized total communication cost `C_T = C_R + C_W` of simultaneous Shamir PRUW. -/
def shamirTotalCost (N M S : ℕ) : ℚ :=
  shamirReadCost N M S + shamirWriteCost N M S

theorem shamirTotalCost_eq {N M S : ℕ} (hN : 2 ≤ N) (hS : 0 < S) :
    shamirTotalCost N M S = (2 * M * N : ℚ) / ((N - 1 : ℕ) : ℚ) := by
  unfold shamirTotalCost shamirReadCost shamirWriteCost
  have hS_ne : (S : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1_ne : ((N - 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast
  field_simp [hS_ne, hN1_ne]
  ring

/-- Per-database storage size of `(N, N - 1)` Shamir PRUW is `M * S` field symbols, which never
    exceeds the uncoded full-model size `M * L = M * ((N - 1) * S)` for any `N ≥ 2` (matching
    the storage budget `μ ≤ 1` of Sections 5.4.1 & 5.4.4 of arXiv:2304.14397v1). -/
theorem shamir_per_db_storage_le_full_model {N M S : ℕ} (hN : 2 ≤ N) :
    M * S ≤ M * ((N - 1) * S) := by
  have h1 : 1 ≤ N - 1 := by omega
  calc M * S = M * (1 * S) := by ring
    _ ≤ M * ((N - 1) * S) := Nat.mul_le_mul_left M (Nat.mul_le_mul_right S h1)

/-- **Open Problem #4 — Unconditional Protocol-Independent Separation (`N = 2`)**:
    For `N = 2` non-colluding databases, EVERY `M ≥ 3`, `L ≥ 1`, subset size `3 ≤ P ≤ M`,
    and finite field `𝔽` with `|𝔽| ≥ 3`, simultaneous multi-submodel Shamir PRUW privately reads,
    updates, and writes ANY `P` submodels `Θ ⊆ Fin M` (`|Θ| = P`) with total read + write cost
      `shamirTotalCost 2 M L = 4 * M`,
    which is **strictly smaller** than `P` times the reading cost alone (`≥ 2 * P * M`) of
    **ANY** mathematically valid `SingleSubmodelPRUW` protocol `proto` carried out individually
    on each of the `P` submodels. -/
theorem simultaneous_strictly_beats_any_individual_pruw_two_db
    {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽]
    {M L P : ℕ} (hM : 3 ≤ M) (hL : 0 < L) (hP : 3 ≤ P) (_hPM : P ≤ M)
    (d : Fin 2 → ℕ)
    (proto : SingleSubmodelPRUW 𝔽 2 M L)
    (hA : ∀ n : Fin 2, Fintype.card (proto.A_type n) = (Fintype.card 𝔽) ^ (d n)) :
    shamirTotalCost 2 M L < (P : ℚ) * (((d 0 + d 1 : ℕ) : ℚ) / (L : ℚ)) := by
  have hsimul : shamirTotalCost 2 M L = (4 * M : ℚ) := by
    rw [shamirTotalCost_eq (by decide) hL]
    norm_num
    ring
  have hind : (2 * M : ℚ) ≤ ((d 0 + d 1 : ℕ) : ℚ) / (L : ℚ) :=
    pruw_reading_cost_ge_two_M_two_db (by omega) hL d proto hA
  have hPpos : (0 : ℚ) ≤ (P : ℚ) := Nat.cast_nonneg P
  have hmul : (P : ℚ) * (2 * M : ℚ) ≤ (P : ℚ) * (((d 0 + d 1 : ℕ) : ℚ) / (L : ℚ)) :=
    mul_le_mul_of_nonneg_left hind hPpos
  have hstrict : (4 * M : ℚ) < (P : ℚ) * (2 * M : ℚ) := by
    have hMpos : (0 : ℚ) < (M : ℚ) := Nat.cast_pos.mpr (by omega)
    have hP3 : (3 : ℚ) ≤ (P : ℚ) := by exact_mod_cast hP
    nlinarith
  linarith

/-- Exact single-submodel total communication cost `C_T = C_R + C_W` of the Vithana-Ulukus
    Cross-Subspace-Alignment (CSA) PRUW scheme (Theorem 1, Eqs. (6)-(7) of arXiv:2209.04421,
    summarized in Section 5.4.1 of arXiv:2304.14397v1) for `N ≥ 4` non-colluding databases:
      - Even `N ≥ 4`: `C_R = 2 / (1 - 2/N) = 2N / (N - 2)`, `C_W = 2N / (N - 2)`,
        total `C_T = 4N / (N - 2)`.
      - Odd `N ≥ 5`: `C_R = 2 / (1 - 3/N) = 2N / (N - 3)`,
        `C_W = (2 - 2/N) / (1 - 3/N) = (2N - 2) / (N - 3)`,
        total `C_T = (4N - 2) / (N - 3)`. -/
def vuSingleSubmodelTotalCost (N : ℕ) : ℚ :=
  if N % 2 = 0 then
    (4 * N : ℚ) / ((N - 2 : ℕ) : ℚ)
  else
    (4 * N - 2 : ℚ) / ((N - 3 : ℕ) : ℚ)

/-- **Open Problem #4 — Exact Necessary & Sufficient Threshold vs. Vithana-Ulukus PRUW (Even `N ≥ 4`)**:
    For any even `N ≥ 4`, `M ≥ 1`, `S ≥ 1`, and `P ≥ 1` simultaneously updated submodels,
    simultaneous Shamir PRUW strictly decreases total communication cost compared to `P`
    individual Vithana-Ulukus CSA-PRUW runs if and only if `M * (N - 2) < 2 * P * (N - 1)`. -/
theorem simultaneous_strictly_beats_vu_csa_even
    {N M S P : ℕ} (hN : 4 ≤ N) (hEven : N % 2 = 0) (hS : 0 < S) :
    shamirTotalCost N M S < (P : ℚ) * vuSingleSubmodelTotalCost N ↔
      M * (N - 2) < 2 * P * (N - 1) := by
  rw [shamirTotalCost_eq (by omega) hS]
  unfold vuSingleSubmodelTotalCost
  simp only [hEven, ↓reduceIte]
  have hN1 : (0 : ℚ) < ((N - 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
  have hN2 : (0 : ℚ) < ((N - 2 : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
  have hNpos : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr (by omega)
  rw [mul_div_assoc', div_lt_div_iff₀ hN1 hN2]
  constructor
  · intro h
    have hq : ((M * (N - 2) : ℕ) : ℚ) * (2 * N : ℚ) <
        ((2 * P * (N - 1) : ℕ) : ℚ) * (2 * N : ℚ) := by
      push_cast
      linarith
    have hlt : ((M * (N - 2) : ℕ) : ℚ) < ((2 * P * (N - 1) : ℕ) : ℚ) :=
      lt_of_mul_lt_mul_right hq (by positivity)
    exact_mod_cast hlt
  · intro h
    have hlt : ((M * (N - 2) : ℕ) : ℚ) < ((2 * P * (N - 1) : ℕ) : ℚ) := by
      exact_mod_cast h
    have hq : ((M * (N - 2) : ℕ) : ℚ) * (2 * N : ℚ) <
        ((2 * P * (N - 1) : ℕ) : ℚ) * (2 * N : ℚ) :=
      mul_lt_mul_of_pos_right hlt (by positivity)
    push_cast at hq
    linarith

/-- **Open Problem #4 — Exact Necessary & Sufficient Threshold vs. Vithana-Ulukus PRUW (Odd `N ≥ 5`)**:
    For any odd `N ≥ 5`, `M ≥ 1`, `S ≥ 1`, and `P ≥ 1` simultaneously updated submodels,
    simultaneous Shamir PRUW strictly decreases total communication cost compared to `P`
    individual Vithana-Ulukus CSA-PRUW runs if and only if
      `M * N * (N - 3) < P * (2 * N - 1) * (N - 1)`. -/
theorem simultaneous_strictly_beats_vu_csa_odd
    {N M S P : ℕ} (hN : 5 ≤ N) (hOdd : N % 2 = 1) (hS : 0 < S) :
    shamirTotalCost N M S < (P : ℚ) * vuSingleSubmodelTotalCost N ↔
      M * N * (N - 3) < P * (2 * N - 1) * (N - 1) := by
  rw [shamirTotalCost_eq (by omega) hS]
  unfold vuSingleSubmodelTotalCost
  have hne : N % 2 ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  have hN1 : (0 : ℚ) < ((N - 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
  have hN3 : (0 : ℚ) < ((N - 3 : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
  rw [mul_div_assoc', div_lt_div_iff₀ hN1 hN3]
  have h2N1 : ((2 * N - 1 : ℕ) : ℚ) = 2 * (N : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * N)]
    push_cast
    rfl
  constructor
  · intro h
    have hq : ((M * N * (N - 3) : ℕ) : ℚ) * 2 <
        ((P * (2 * N - 1) * (N - 1) : ℕ) : ℚ) * 2 := by
      push_cast [h2N1]
      linarith
    have hlt : ((M * N * (N - 3) : ℕ) : ℚ) < ((P * (2 * N - 1) * (N - 1) : ℕ) : ℚ) :=
      lt_of_mul_lt_mul_right hq (by norm_num)
    exact_mod_cast hlt
  · intro h
    have hlt : ((M * N * (N - 3) : ℕ) : ℚ) < ((P * (2 * N - 1) * (N - 1) : ℕ) : ℚ) := by
      exact_mod_cast h
    have hq : ((M * N * (N - 3) : ℕ) : ℚ) * 2 <
        ((P * (2 * N - 1) * (N - 1) : ℕ) : ℚ) * 2 :=
      mul_lt_mul_of_pos_right hlt (by norm_num)
    push_cast [h2N1] at hq
    linarith

/-- **Open Problem #4 — Unified Parity-Free Theorem (`∀ N ≥ 4, ∀ 2P ≥ M`)**:
    For EVERY `N ≥ 4` (both even and odd!), EVERY `M ≥ 1`, `S ≥ 1`, and EVERY subset size `P ≥ 1`
    satisfying `M ≤ 2 * P` (i.e. whenever the user simultaneously updates at least half of the
    submodels), simultaneous Shamir PRUW strictly decreases total communication cost below `P`
    individual runs of Vithana-Ulukus CSA-PRUW. -/
theorem simultaneous_strictly_beats_vu_csa_half_models
    {N M S P : ℕ} (hN : 4 ≤ N) (hS : 0 < S) (hP : 1 ≤ P) (hMP : M ≤ 2 * P) :
    shamirTotalCost N M S < (P : ℚ) * vuSingleSubmodelTotalCost N := by
  rcases Nat.even_or_odd' N with ⟨k, rfl | rfl⟩
  · -- N = 2 * k (even, k ≥ 2)
    rw [simultaneous_strictly_beats_vu_csa_even hN (by omega) hS]
    obtain ⟨d, rfl⟩ : ∃ d, k = d + 2 := ⟨k - 2, by omega⟩
    have h1 : 2 * (d + 2) - 2 = 2 * d + 2 := by omega
    have h2 : 2 * (d + 2) - 1 = 2 * d + 3 := by omega
    rw [h1, h2]
    calc M * (2 * d + 2) ≤ (2 * P) * (2 * d + 2) := Nat.mul_le_mul_right _ hMP
      _ < (2 * P) * (2 * d + 3) := by
          apply Nat.mul_lt_mul_of_pos_left _ (by omega)
          omega
  · -- N = 2 * k + 1 (odd, k ≥ 2 so N ≥ 5)
    rw [simultaneous_strictly_beats_vu_csa_odd (by omega) (by omega) hS]
    obtain ⟨d, rfl⟩ : ∃ d, k = d + 2 := ⟨k - 2, by omega⟩
    have h1 : 2 * (d + 2) + 1 - 3 = 2 * d + 2 := by omega
    have h2 : 2 * (2 * (d + 2) + 1) - 1 = 4 * d + 9 := by omega
    have h3 : 2 * (d + 2) + 1 - 1 = 2 * d + 4 := by omega
    rw [h1, h2, h3]
    calc M * (2 * (d + 2) + 1) * (2 * d + 2)
        ≤ (2 * P) * (2 * (d + 2) + 1) * (2 * d + 2) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hMP)
      _ = P * (2 * (2 * (d + 2) + 1) * (2 * d + 2)) := by ring
      _ < P * ((4 * d + 9) * (2 * d + 4)) := by
          apply Nat.mul_lt_mul_of_pos_left _ hP
          nlinarith
      _ = P * (4 * d + 9) * (2 * d + 4) := by ring

/-- Concrete verification on the flagship system example of Section 5.4.1 of Vithana, Wang, &
    Ulukus (`arXiv:2304.14397v1`, L476: `N = 4` databases, `M = 3` submodels `W_1, W_2, W_3`):
    - Updating `P = 2` submodels individually costs `16`, whereas simultaneous PRUW costs `8` (50% reduction).
    - Updating `P = 3` submodels individually costs `24`, whereas simultaneous PRUW costs `8` (66.7% reduction). -/
theorem flagship_example_N4_M3_cost_reduction :
    shamirTotalCost 4 3 1 = 8 ∧
    (2 : ℚ) * vuSingleSubmodelTotalCost 4 = 16 ∧
    (3 : ℚ) * vuSingleSubmodelTotalCost 4 = 24 ∧
    shamirTotalCost 4 3 1 < (2 : ℚ) * vuSingleSubmodelTotalCost 4 ∧
    shamirTotalCost 4 3 1 < (3 : ℚ) * vuSingleSubmodelTotalCost 4 := by
  unfold shamirTotalCost shamirReadCost shamirWriteCost vuSingleSubmodelTotalCost
  norm_num

end PruwFsl

