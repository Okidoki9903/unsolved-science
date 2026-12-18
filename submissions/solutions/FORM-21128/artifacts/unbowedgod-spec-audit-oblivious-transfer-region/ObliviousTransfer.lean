import Mathlib

/-!
# Oblivious transfer of unbounded length whenever ε + δ₁ + 2δ₂ ≥ 1

Tyagi and Watanabe, "Converses for Secret Key Agreement and Secure Computing" (arXiv:1404.5715), Remark 7, bound the
`(ε, δ₁, δ₂)`-OT capacity when `ε + δ₁ + 2δ₂ < 1` and leave the validity of the bound for `ε + δ₁ + 2δ₂ ≥ 1` open;
footnote 24 records only that the capacity is unbounded when `ε + δ₁ + δ₂ ≥ 1`.

In their condition (36) the choice bit is uniform, so the distance never exceeds 1/2 and `δ₂ = 1/2` is no condition
at all.  Time sharing between "send nothing", "send both strings" and "reveal the choice bit" gives strings of every
length in the whole region `ε + δ₁ + 2δ₂ ≥ 1` (`no_bound`), so no finite bound holds there.  Conditions (34)–(36) are
`Protocol.IsOT`; local randomness belongs to each party's view.
-/


open Finset
open scoped Classical

namespace ObliviousTransfer

/-! ### Finite probability -/

/-- Law of `Z` under the weights `w`. -/
noncomputable def law {Ω Z : Type} [Fintype Ω] (w : Ω → ℝ) (f : Ω → Z) (z : Z) : ℝ :=
  ∑ ω, if f ω = z then w ω else 0

/-- Variational distance `½ ∑ |P - Q|`. -/
noncomputable def tv {Z : Type} [Fintype Z] (P Q : Z → ℝ) : ℝ := (∑ z, |P z - Q z|) / 2

theorem tv_le_coupling {Ω Z : Type} [Fintype Ω] [Fintype Z] (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω)
    (f g : Ω → Z) : tv (law w f) (law w g) ≤ ∑ ω, if f ω = g ω then 0 else w ω := by
  unfold tv law
  rw [div_le_iff₀ (by norm_num)]
  calc ∑ z, |(∑ ω, if f ω = z then w ω else 0) - ∑ ω, if g ω = z then w ω else 0|
      ≤ ∑ z, ∑ ω, |(if f ω = z then w ω else 0) - if g ω = z then w ω else 0| := by
        refine sum_le_sum fun z _ => ?_
        rw [← sum_sub_distrib]
        exact abs_sum_le_sum_abs _ _
    _ = ∑ ω, ∑ z, |(if f ω = z then w ω else 0) - if g ω = z then w ω else 0| := sum_comm
    _ ≤ ∑ ω, (if f ω = g ω then 0 else w ω) * 2 := by
        refine sum_le_sum fun ω _ => ?_
        by_cases h : f ω = g ω
        · simp [h]
        · rw [ite_eq_right h]
          calc ∑ z, |(if f ω = z then w ω else 0) - if g ω = z then w ω else 0|
              ≤ ∑ z, ((if f ω = z then w ω else 0) + if g ω = z then w ω else 0) := by
                refine sum_le_sum fun z _ => ?_
                have h1 : 0 ≤ (if f ω = z then w ω else 0) := by split_ifs <;> simp [hw ω]
                have h2 : 0 ≤ (if g ω = z then w ω else 0) := by split_ifs <;> simp [hw ω]
                rw [abs_le]; constructor <;> linarith
            _ = w ω * 2 := by rw [sum_add_distrib]; simp; ring
    _ = (∑ ω, if f ω = g ω then 0 else w ω) * 2 := by rw [sum_mul]

/-- If, outside a bad event, the value `x ω ∈ T` can be resampled without changing the weight or `g`, then
`x` is uniform and independent of `g` up to the probability of the bad event times `1 - 1/|T|`. -/
theorem tv_le_bad {Ω T G : Type} [Fintype Ω] [Fintype T] [Fintype G] [Nonempty T]
    (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (x : Ω → T) (g : Ω → G) (good : Ω → Prop)
    (sw : Ω → T → Ω) (h1 : ∀ ω t, good ω → good (sw ω t)) (h2 : ∀ ω t, good ω → x (sw ω t) = t)
    (h3 : ∀ ω t, good ω → sw (sw ω t) (x ω) = ω) (h4 : ∀ ω t, good ω → g (sw ω t) = g ω)
    (h5 : ∀ ω t, good ω → w (sw ω t) = w ω) :
    tv (law w fun ω => (x ω, g ω)) (fun z => 1 / Fintype.card T * law w g z.2) ≤
      (∑ ω, if good ω then 0 else w ω) * (1 - 1 / Fintype.card T) := by
  have hT : (0 : ℝ) < Fintype.card T := by exact_mod_cast Fintype.card_pos
  let w' : Ω × T → ℝ := fun y => w y.1 / Fintype.card T
  let σ : Ω × T → Ω × T := fun y => if good y.1 then (sw y.1 y.2, x y.1) else y
  have hσ : Function.Involutive σ := by
    rintro ⟨ω, t⟩
    by_cases hg : good ω
    · have e1 : σ (ω, t) = (sw ω t, x ω) := ite_eq_left hg
      have e2 : σ (sw ω t, x ω) = (sw (sw ω t) (x ω), x (sw ω t)) := ite_eq_left (h1 ω t hg)
      rw [e1, e2, h3 ω t hg, h2 ω t hg]
    · have e1 : σ (ω, t) = (ω, t) := ite_eq_right hg
      rw [e1, e1]
  have hwσ : ∀ y, w' (σ y) = w' y := by
    rintro ⟨ω, t⟩
    by_cases hg : good ω
    · have e1 : σ (ω, t) = (sw ω t, x ω) := ite_eq_left hg
      rw [e1]
      change w (sw ω t) / _ = w ω / _
      rw [h5 ω t hg]
    · have e1 : σ (ω, t) = (ω, t) := ite_eq_right hg
      rw [e1]
  have l1 : law w (fun ω => (x ω, g ω)) = law w' fun y => (x y.1, g y.1) := by
    funext z
    unfold law
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun ω _ => ?_
    by_cases h : (x ω, g ω) = z
    · simp only [h, ite_true, w', sum_const, card_univ, nsmul_eq_mul]
      field_simp
    · simp [h]
  have l2 : (fun z : T × G => 1 / (Fintype.card T : ℝ) * law w g z.2) = law w' fun y => (y.2, g y.1) := by
    funext z
    unfold law
    rw [Fintype.sum_prod_type, mul_sum]
    refine sum_congr rfl fun ω _ => ?_
    by_cases h : g ω = z.2
    · rw [sum_eq_single z.1]
      · simp [h, w']; ring
      · intro t _ ht
        simp [Prod.ext_iff, ht]
      · simp
    · simp [Prod.ext_iff, h]
  have l3 : (law w' fun y => (y.2, g y.1)) = law w' fun y => ((σ y).2, g (σ y).1) := by
    funext z
    unfold law
    rw [← Equiv.sum_comp hσ.toPerm]
    refine sum_congr rfl fun y _ => ?_
    simp only [Function.Involutive.coe_toPerm, hwσ]
    congr
  rw [l1, l2, l3]
  refine le_trans (tv_le_coupling w' (fun y => div_nonneg (hw _) hT.le) _ _) ?_
  rw [Fintype.sum_prod_type, sum_mul]
  refine sum_le_sum fun ω _ => ?_
  by_cases hg : good ω
  · have : ∀ t, σ (ω, t) = (sw ω t, x ω) := fun t => ite_eq_left hg
    simp [this, h4 ω _ hg, hg]
  · have : ∀ t, σ (ω, t) = (ω, t) := fun t => ite_eq_right hg
    simp only [this, hg, ite_false, Prod.mk.injEq, and_true, w']
    have e : ∀ t : T, (if x ω = t then (0 : ℝ) else w ω / Fintype.card T) =
        w ω / Fintype.card T - if x ω = t then w ω / Fintype.card T else 0 := by
      intro t; split_ifs <;> ring
    rw [sum_congr rfl fun t _ => e t, sum_sub_distrib]
    simp only [sum_const, card_univ, nsmul_eq_mul, sum_ite_eq, mem_univ, ite_true]
    apply le_of_eq
    field_simp

/-! ### Interactive protocols for oblivious transfer -/

variable (S X₁ X₂ : Type)

/-- A protocol with three messages: party 1, party 2, party 1.  Party 1 holds `(K₀, K₁)`, its correlated
observation and local randomness; party 2 holds `B`, its observation and local randomness. -/
structure Protocol where
  (U₁ U₂ M₁ M₂ M₃ : Type)
  [fU₁ : Fintype U₁] [fU₂ : Fintype U₂] [fM₁ : Fintype M₁] [fM₂ : Fintype M₂] [fM₃ : Fintype M₃]
  p₁ : U₁ → ℝ
  p₂ : U₂ → ℝ
  p₁_nonneg : ∀ u, 0 ≤ p₁ u
  p₂_nonneg : ∀ u, 0 ≤ p₂ u
  p₁_sum : ∑ u, p₁ u = 1
  p₂_sum : ∑ u, p₂ u = 1
  m₁ : S × S → X₁ → U₁ → M₁
  m₂ : Bool → X₂ → U₂ → M₁ → M₂
  m₃ : S × S → X₁ → U₁ → M₁ → M₂ → M₃
  out : Bool → X₂ → U₂ → M₁ × M₂ × M₃ → S

attribute [instance] Protocol.fU₁ Protocol.fU₂ Protocol.fM₁ Protocol.fM₂ Protocol.fM₃

variable {S X₁ X₂}

namespace Protocol

variable (Q : Protocol S X₁ X₂)

/-- All randomness: strings, choice bit, correlated observations, local randomness. -/
abbrev Samp (Q : Protocol S X₁ X₂) : Type := ((S × S) × Bool) × (X₁ × X₂) × Q.U₁ × Q.U₂

variable [Fintype S] [Fintype X₁] [Fintype X₂]

/-- Strings and choice bit uniform, everything independent, `(X₁, X₂) ~ P`. -/
noncomputable def weight (P : X₁ × X₂ → ℝ) (ω : Q.Samp) : ℝ :=
  (1 / (Fintype.card S * Fintype.card S * 2)) * (P ω.2.1 * (Q.p₁ ω.2.2.1 * Q.p₂ ω.2.2.2))

/-- The transcript `F`. -/
def trans (ω : Q.Samp) : Q.M₁ × Q.M₂ × Q.M₃ :=
  let a := Q.m₁ ω.1.1 ω.2.1.1 ω.2.2.1
  let b := Q.m₂ ω.1.2 ω.2.1.2 ω.2.2.2 a
  (a, b, Q.m₃ ω.1.1 ω.2.1.1 ω.2.2.1 a b)

/-- `sel b (k₀, k₁) = k_b`. -/
def sel (b : Bool) (k : S × S) : S := if b then k.2 else k.1

/-- What party 2 sees: `(X₂, U₂), B, F`. -/
def view₂ (ω : Q.Samp) : (X₂ × Q.U₂) × Bool × (Q.M₁ × Q.M₂ × Q.M₃) :=
  ((ω.2.1.2, ω.2.2.2), ω.1.2, Q.trans ω)

/-- What party 1 sees: `K₀, K₁, (X₁, U₁), F`. -/
def view₁ (ω : Q.Samp) : (S × S) × (X₁ × Q.U₁) × (Q.M₁ × Q.M₂ × Q.M₃) :=
  (ω.1.1, (ω.2.1.1, ω.2.2.1), Q.trans ω)

/-- Conditions (34), (35), (36) of Tyagi–Watanabe for an `(ε, δ₁, δ₂)`-OT. -/
def IsOT (P : X₁ × X₂ → ℝ) (ε δ₁ δ₂ : ℝ) : Prop :=
  (∑ ω : Q.Samp, if Q.out ω.1.2 ω.2.1.2 ω.2.2.2 (Q.trans ω) = sel ω.1.2 ω.1.1 then 0 else Q.weight P ω) ≤ ε ∧
  tv (law (Q.weight P) fun ω => (sel (!ω.1.2) ω.1.1, Q.view₂ ω))
    (fun z => 1 / Fintype.card S * law (Q.weight P) Q.view₂ z.2) ≤ δ₁ ∧
  tv (law (Q.weight P) fun ω => (ω.1.2, Q.view₁ ω))
    (fun z => 1 / 2 * law (Q.weight P) Q.view₁ z.2) ≤ δ₂

end Protocol

open Protocol

variable [Fintype S] [Fintype X₁] [Fintype X₂]

/-- Public time sharing between three useless protocols.  Party 1 draws and announces `u`:
`u = 0`: nothing is sent; `u = 1`: party 1 sends both strings; `u = 2`: party 2 sends `B`, party 1 sends `K_B`. -/
noncomputable def mix (s₀ : S) (p : Fin 3 → ℝ) (hp : ∀ u, 0 ≤ p u) (hs : ∑ u, p u = 1) : Protocol S X₁ X₂ where
  U₁ := Fin 3
  U₂ := Unit
  M₁ := Fin 3 × Option (S × S)
  M₂ := Option Bool
  M₃ := Option S
  p₁ := p
  p₂ := fun _ => 1
  p₁_nonneg := hp
  p₂_nonneg := fun _ => zero_le_one
  p₁_sum := hs
  p₂_sum := by simp
  m₁ := fun k _ u => (u, if u = 1 then some k else none)
  m₂ := fun b _ _ a => if a.1 = 2 then some b else none
  m₃ := fun k _ _ _ b => b.map fun b => sel b k
  out := fun b _ _ F => (F.1.2.map fun k => sel b k).getD (F.2.2.getD s₀)

section

variable (s₀ : S) (p : Fin 3 → ℝ) (hp : ∀ u, 0 ≤ p u) (hs : ∑ u, p u = 1) (P : X₁ × X₂ → ℝ)

local notation "mx" => (mix (X₁ := X₁) (X₂ := X₂) s₀ p hp hs)

/-- The branch drawn by party 1. -/
def br (ω : (mx).Samp) : Fin 3 := ω.2.2.1

theorem weight_nonneg (hP : ∀ x, 0 ≤ P x) (ω : (mx).Samp) : 0 ≤ (mx).weight P ω := by
  unfold Protocol.weight
  exact mul_nonneg (by positivity) (mul_nonneg (hP _) (mul_nonneg ((mx).p₁_nonneg _) ((mx).p₂_nonneg _)))

/-- Total weight of the complement of a set of branches. -/
theorem branch_weight (hP : ∑ x, P x = 1) (v : Fin 3) :
    (∑ ω : (mx).Samp, if br s₀ p hp hs ω ≠ v then 0 else (mx).weight P ω) = p v := by
  have hS : (Fintype.card S : ℝ) ≠ 0 := by
    have : Nonempty S := ⟨s₀⟩
    exact_mod_cast Fintype.card_ne_zero
  have e : ∀ ω : (mx).Samp, (if br s₀ p hp hs ω ≠ v then 0 else (mx).weight P ω) =
      (1 / (Fintype.card S * Fintype.card S * 2)) * (P ω.2.1 * (if br s₀ p hp hs ω = v then p (br s₀ p hp hs ω) else 0)) := by
    intro ω
    have e1 : (mx).weight P ω = 1 / (Fintype.card S * Fintype.card S * 2) * (P ω.2.1 * (p (br s₀ p hp hs ω) * 1)) :=
      rfl
    rw [e1]
    by_cases h : br s₀ p hp hs ω = v <;> simp [h]
  rw [sum_congr rfl fun ω _ => e ω]
  change ∑ ω : ((S × S) × Bool) × (X₁ × X₂) × Fin 3 × Unit,
    (1 / ((Fintype.card S : ℝ) * Fintype.card S * 2)) * (P ω.2.1 * (if ω.2.2.1 = v then p ω.2.2.1 else 0)) = _
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type (α₁ := X₁ × X₂), Fintype.sum_prod_type (α₁ := Fin 3), univ_unique, sum_singleton,
    ← mul_sum, sum_ite_eq', mem_univ, ite_true, ← sum_mul, hP, one_mul, sum_const, card_univ, nsmul_eq_mul,
    Fintype.card_prod, Fintype.card_bool, card_singleton]
  push_cast
  field_simp

/-- Transcript of the mixture in the branch `v`. -/
def tr (v : Fin 3) (k : S × S) (b : Bool) : (Fin 3 × Option (S × S)) × Option Bool × Option S :=
  ((v, if v = 1 then some k else none), (if v = 2 then some b else none),
    (if v = 2 then some b else none : Option Bool).map fun b => sel b k)

theorem trans_eq (ω : (mx).Samp) : (mx).trans ω = tr (br s₀ p hp hs ω) ω.1.1 ω.1.2 := rfl

/-- The mixture is an `(p 0, p 1, p 2 / 2)`-OT, whatever the length of the strings. -/
theorem mix_isOT (hP0 : ∀ x, 0 ≤ P x) (hP : ∑ x, P x = 1) : (mx).IsOT P (p 0) (p 1) (p 2 / 2) := by
  have hne : Nonempty S := ⟨s₀⟩
  have hS : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos
  refine ⟨?_, ?_, ?_⟩
  · rw [← branch_weight s₀ p hp hs P hP 0]
    refine sum_le_sum fun ω _ => ?_
    by_cases hu : br s₀ p hp hs ω = 0
    · rw [ite_eq_right (not_not.2 hu)]
      split_ifs
      · exact weight_nonneg s₀ p hp hs P hP0 _
      · exact le_rfl
    · have hout : (mx).out ω.1.2 ω.2.1.2 ω.2.2.2 ((mx).trans ω) = sel ω.1.2 ω.1.1 := by
        change (((if br s₀ p hp hs ω = 1 then some ω.1.1 else none : Option (S × S)).map fun k => sel ω.1.2 k).getD
          (((if br s₀ p hp hs ω = 2 then some ω.1.2 else none : Option Bool).map fun b => sel b ω.1.1).getD s₀)) =
            sel ω.1.2 ω.1.1
        generalize br s₀ p hp hs ω = u at hu
        fin_cases u
        · exact absurd rfl hu
        · simp
        · simp
      rw [ite_eq_left hout, ite_eq_left hu]
  · refine le_trans (tv_le_bad ((mx).weight P) (weight_nonneg s₀ p hp hs P hP0) (fun ω => sel (!ω.1.2) ω.1.1)
      (mx).view₂ (fun ω => br s₀ p hp hs ω ≠ 1)
      (fun ω t => ((if ω.1.2 then (t, ω.1.1.2) else (ω.1.1.1, t), ω.1.2), ω.2)) ?_ ?_ ?_ ?_ ?_) ?_
    · intro ω t h; exact h
    · rintro ⟨⟨k, b⟩, r⟩ t _; cases b <;> rfl
    · rintro ⟨⟨k, b⟩, r⟩ t _; cases b <;> rfl
    · rintro ⟨⟨k, b⟩, r⟩ t h
      refine Prod.ext rfl (Prod.ext rfl ?_)
      change tr (br s₀ p hp hs ((k, b), r)) (if b then (t, k.2) else (k.1, t)) b =
        tr (br s₀ p hp hs ((k, b), r)) k b
      generalize br s₀ p hp hs ((k, b), r) = v at h
      fin_cases v
      · cases b <;> rfl
      · exact absurd rfl h
      · cases b <;> rfl
    · intro ω t _; rfl
    · have hb := branch_weight s₀ p hp hs P hP 1
      refine le_trans (le_of_eq (congrArg (· * (1 - 1 / (Fintype.card S : ℝ))) (Eq.trans ?_ hb))) ?_
      · refine sum_congr rfl fun ω _ => ?_
        congr
      exact mul_le_of_le_one_right (hp 1) (by linarith [div_pos one_pos hS])
  · have h := tv_le_bad ((mx).weight P) (weight_nonneg s₀ p hp hs P hP0) (fun ω => ω.1.2)
      (mx).view₁ (fun ω => br s₀ p hp hs ω ≠ 2) (fun ω t => ((ω.1.1, t), ω.2)) (fun ω t h => h) (fun ω t _ => rfl)
      (fun ω t _ => rfl) (by
        rintro ⟨⟨k, b⟩, r⟩ t h
        refine Prod.ext rfl (Prod.ext rfl ?_)
        change tr (br s₀ p hp hs ((k, b), r)) k t = tr (br s₀ p hp hs ((k, b), r)) k b
        generalize br s₀ p hp hs ((k, b), r) = v at h
        fin_cases v
        · rfl
        · rfl
        · exact absurd rfl h) (fun ω t _ => rfl)
    have hb := branch_weight s₀ p hp hs P hP 2
    have h' := h.trans (le_of_eq (congrArg (· * (1 - 1 / (Fintype.card Bool : ℝ))) (Eq.trans (by
      refine sum_congr rfl fun ω _ => ?_
      congr) hb)))
    rw [Fintype.card_bool] at h'
    refine le_trans (le_of_eq ?_) (le_trans h' (le_of_eq ?_))
    · norm_num
    · push_cast; ring

end

theorem IsOT.mono {Q : Protocol S X₁ X₂} {P : X₁ × X₂ → ℝ} {ε δ₁ δ₂ ε' δ₁' δ₂' : ℝ} (h : Q.IsOT P ε δ₁ δ₂)
    (h0 : ε ≤ ε') (h1 : δ₁ ≤ δ₁') (h2 : δ₂ ≤ δ₂') : Q.IsOT P ε' δ₁' δ₂' :=
  ⟨h.1.trans h0, h.2.1.trans h1, h.2.2.trans h2⟩

/-- **Unbounded length.**  If `ε + δ₁ + 2 δ₂ ≥ 1` then, for every distribution of the correlated observations
(even a useless one) and every nonempty finite set `S` of strings, an `(ε, δ₁, δ₂)`-OT exists. -/
theorem exists_OT (P : X₁ × X₂ → ℝ) (hP0 : ∀ x, 0 ≤ P x) (hP : ∑ x, P x = 1) [Nonempty S]
    {ε δ₁ δ₂ : ℝ} (h0 : 0 ≤ ε) (h1 : 0 ≤ δ₁) (h2 : 0 ≤ δ₂) (h : 1 ≤ ε + δ₁ + 2 * δ₂) :
    ∃ Q : Protocol S X₁ X₂, Q.IsOT P ε δ₁ δ₂ := by
  obtain ⟨s₀⟩ := (inferInstance : Nonempty S)
  set T := ε + δ₁ + 2 * δ₂ with hT
  have hT0 : 0 < T := by linarith
  let p : Fin 3 → ℝ := ![ε / T, δ₁ / T, 2 * δ₂ / T]
  have hp : ∀ u, 0 ≤ p u := by
    intro u
    fin_cases u
    · exact div_nonneg h0 hT0.le
    · exact div_nonneg h1 hT0.le
    · exact div_nonneg (by linarith) hT0.le
  have hs : ∑ u, p u = 1 := by
    rw [Fin.sum_univ_three]
    change ε / T + δ₁ / T + 2 * δ₂ / T = 1
    rw [← add_div, ← add_div, ← hT, div_self hT0.ne']
  refine ⟨mix s₀ p hp hs, IsOT.mono (mix_isOT s₀ p hp hs P hP0 hP) ?_ ?_ ?_⟩
  · exact div_le_self h0 h
  · exact div_le_self h1 h
  · change 2 * δ₂ / T / 2 ≤ δ₂
    have : 2 * δ₂ / T ≤ 2 * δ₂ := div_le_self (by linarith) h
    linarith

/-- Condition (36) is vacuous from `δ₂ = 1/2` on: revealing `B` in the clear gives a `(0, 0, 1/2)`-OT. -/
theorem half_is_trivial (P : X₁ × X₂ → ℝ) (hP0 : ∀ x, 0 ≤ P x) (hP : ∑ x, P x = 1) [Nonempty S] :
    ∃ Q : Protocol S X₁ X₂, Q.IsOT P 0 0 (1 / 2) :=
  exists_OT P hP0 hP le_rfl le_rfl (by norm_num) (by norm_num)

/-- No finite bound on the OT length holds in the region `ε + δ₁ + 2 δ₂ ≥ 1`: strings of every length `l` are
possible. -/
theorem no_bound (P : X₁ × X₂ → ℝ) (hP0 : ∀ x, 0 ≤ P x) (hP : ∑ x, P x = 1)
    {ε δ₁ δ₂ : ℝ} (h0 : 0 ≤ ε) (h1 : 0 ≤ δ₁) (h2 : 0 ≤ δ₂) (h : 1 ≤ ε + δ₁ + 2 * δ₂) (l : ℕ) :
    ∃ Q : Protocol (Fin l → Bool) X₁ X₂, Q.IsOT P ε δ₁ δ₂ :=
  exists_OT P hP0 hP h0 h1 h2 h

end ObliviousTransfer
