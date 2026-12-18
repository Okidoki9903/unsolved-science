import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.HalesJewett
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Chromatic numbers of space-times (FORM-20776)

Source: O. Kosheleva, V. Kreinovich, *On chromatic numbers of space-times: open problems*,
UTEP-CS-08-42 (2008); Geombinatorics 19 (2009), 14-17.

* `busemann_one_plane`, `busemann_one_all`, `busemann_one_rho`: the Busemann case `α = 1`. All three
  chromatic numbers of `R^{1,n}` are finite, and for the Minkowski plane all three are exactly `4`.
* `minkowski`: the First open problem and the pseudo-Euclidean case (`α = 2`). Known: Graham 1980,
  Davies 2023. Formalised here.
* `busemann_general`: for every real `α ≥ 1` and `m, n ≥ 1`, at least three colours are needed and
  countably many suffice.
* `literal_one`: the printed formula at `α = 1` without absolute values needs exactly two colours.
-/

open Finset

namespace SpaceTime

/-! ### Graham's theorem -/

/-- Integer form of Graham's theorem (J. Combin. Theory Ser. A 28 (1980)): for every number `r` of
colours there is `M > 0` such that every colouring of a large grid with at most `r` colours has two
points of one colour whose difference `(a, b)` satisfies `a * b = M`. -/
theorem graham (κ : Type*) [DecidableEq κ] : ∀ r : ℕ, ∃ M K J : ℕ, 0 < M ∧
    ∀ S : Finset κ, S.card ≤ r → ∀ c : ℕ → ℕ → κ,
      (∀ i < K, ∀ j < J, c i j ∈ S) →
      ∃ i j a b : ℕ, a * b = M ∧ c i j = c (i + a) (j + b) := by
  intro r
  induction r with
  | zero =>
    refine ⟨1, 1, 1, one_pos, fun S hS c hc => ?_⟩
    have : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hS)
    have h := hc 0 one_pos 0 one_pos
    simp [this] at h
  | succ r ih =>
    obtain ⟨M, K, J, hM, ih⟩ := ih
    set t := J.factorial with ht
    have htpos : 0 < t := Nat.factorial_pos J
    set m := M * t with hm
    set k := m + K * t + 1 with hk
    obtain ⟨ι, _, hHJ⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin k) (Fin (r + 1))
    set W := Fintype.card ι with hW
    refine ⟨m * W.factorial, W * k + W * k + 1, W.factorial * J + 1,
      Nat.mul_pos (Nat.mul_pos hM htpos) (Nat.factorial_pos _), fun S hS c hc => ?_⟩
    by_contra hno
    push Not at hno
    have hno' : ∀ i j a b : ℕ, a * b = m * W.factorial → c i j ≠ c (i + a) (j + b) := by
      intro i j a b hab; exact hno i j a b hab
    -- row zero: a monochromatic progression with common difference at most `W`
    have hsum : ∀ v : ι → Fin k, ∑ i, (v i : ℕ) < W * k + W * k + 1 := by
      intro v
      have : ∑ i, (v i : ℕ) ≤ ∑ _i : ι, k := Finset.sum_le_sum fun i _ => (v i).2.le
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at this
      have h2 : Fintype.card ι * k = W * k := rfl
      omega
    have hmem : ∀ v : ι → Fin k, c (∑ i, (v i : ℕ)) 0 ∈ S := fun v =>
      hc _ (hsum v) 0 (Nat.succ_pos _)
    obtain ⟨l, col, hl⟩ := hHJ fun v =>
      Fin.castLE hS (S.equivFin ⟨c (∑ i, (v i : ℕ)) 0, hmem v⟩)
    set d := (Finset.univ.filter fun i => l.idxFun i = none).card with hd
    set x0 := ∑ i ∈ Finset.univ.filter (fun i => l.idxFun i ≠ none), ((l ⟨0, by omega⟩ i : Fin k) : ℕ)
      with hx0
    have hline : ∀ x : Fin k, ∑ i, ((l x i : Fin k) : ℕ) = x0 + d * x := by
      intro x
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => l.idxFun i ≠ none)]
      congr 1
      · refine Finset.sum_congr rfl fun i hi => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hi
        rw [l.apply_some ha, l.apply_some ha]
      · rw [hd, ← smul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_congr (by ext i; simp) fun i hi => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rw [l.apply_none _ _ hi]
    have hd1 : 0 < d := by
      obtain ⟨i, hi⟩ := l.proper
      exact Finset.card_pos.mpr ⟨i, by simp [hi]⟩
    have hdW : d ≤ W := Finset.card_le_univ _
    have hk0 : 0 < k := by omega
    have hx0W : x0 ≤ W * k := by
      have h0 := hline ⟨0, hk0⟩
      have h1 : ∑ i, ((l ⟨0, hk0⟩ i : Fin k) : ℕ) ≤ ∑ _i : ι, k :=
        Finset.sum_le_sum fun i _ => (l ⟨0, hk0⟩ i).2.le
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_zero, add_zero] at h0 h1
      have h2 : Fintype.card ι * k = W * k := rfl
      omega
    set γ := c x0 0 with hγ
    have hrow : ∀ x < k, c (x0 + d * x) 0 = γ := by
      intro x hx
      have h1 := (hl ⟨x, hx⟩).trans (hl ⟨0, hk0⟩).symm
      have h2 := S.equivFin.injective (Fin.castLE_injective hS h1)
      have h3 : c (∑ i, ((l ⟨x, hx⟩ i : Fin k) : ℕ)) 0 = c (∑ i, ((l ⟨0, hk0⟩ i : Fin k) : ℕ)) 0 :=
        congrArg Subtype.val h2
      rw [hline, hline] at h3
      simpa using h3
    have hγS : γ ∈ S := by
      have := hmem (l ⟨0, hk0⟩)
      rw [hline] at this
      simpa using this
    obtain ⟨b0, hb0⟩ : d ∣ W.factorial := Nat.dvd_factorial hd1 hdW
    have hb0W : b0 ≤ W.factorial := by
      rw [hb0]; exact Nat.le_mul_of_pos_left _ hd1
    -- the sub-grid in later rows avoids the colour `γ`
    have havoid : ∀ i' < K * t, ∀ j < J, c (x0 + d * (m + i')) (b0 * (j + 1)) ∈ S.erase γ := by
      intro i' hi' j hj
      obtain ⟨q, hq⟩ : (j + 1) ∣ m :=
        (Nat.dvd_factorial (Nat.succ_pos j) hj).mul_left M
      have hqm : q ≤ m := by rw [hq]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos j)
      refine Finset.mem_erase.mpr ⟨fun hEq => ?_, hc _ ?_ _ ?_⟩
      · have hx : m + i' - q < k := by omega
        refine hno' (x0 + d * (m + i' - q)) 0 (d * q) (b0 * (j + 1)) ?_ ?_
        · rw [hb0, hq]; ring
        · rw [hrow _ hx, zero_add, add_assoc, ← mul_add, Nat.sub_add_cancel (by omega), hEq]
      · have h1 : m + i' ≤ k := by omega
        have h2 : d * (m + i') ≤ W * k := Nat.mul_le_mul hdW h1
        omega
      · have : b0 * (j + 1) ≤ W.factorial * J := Nat.mul_le_mul hb0W hj
        omega
    have hcard : (S.erase γ).card ≤ r := by
      rw [Finset.card_erase_of_mem hγS]; omega
    obtain ⟨i, j, a, b, hab, hEq⟩ := ih (S.erase γ) hcard
      (fun i j => c (x0 + d * (m + t * i)) (b0 * (j + 1)))
      (fun i hi j hj => havoid _ (by rw [mul_comm]; exact Nat.mul_lt_mul_of_pos_right hi htpos) j hj)
    refine hno' (x0 + d * (m + t * i)) (b0 * (j + 1)) (d * (t * a)) (b0 * b) ?_ ?_
    · rw [hb0, hm, ← hab]; ring
    · rw [hEq]
      congr 1 <;> ring

/-! ### Definitions -/

/-- Points of `R^{m,n}`: `m` time coordinates (`Sum.inl`), `n` space coordinates (`Sum.inr`). -/
abbrev Pt (m n : ℕ) := Fin m ⊕ Fin n → ℝ

/-- `Σ |tᵢ|^α - Σ |xⱼ|^α`. -/
noncomputable def form (α : ℝ) {m n : ℕ} (x : Pt m n) : ℝ :=
  ∑ i, |x (Sum.inl i)| ^ α - ∑ j, |x (Sum.inr j)| ^ α

theorem form_sub_comm (α : ℝ) {m n : ℕ} (A B : Pt m n) : form α (A - B) = form α (B - A) := by
  simp only [form, Pi.sub_apply, abs_sub_comm]

/-- Distinct points at temporal distance `1`:
`τ_α(A,B) = (form α (A-B))^{1/α}`, defined when `form α (A-B) ≥ 0`. -/
noncomputable def tau (α : ℝ) (m n : ℕ) : SimpleGraph (Pt m n) where
  Adj A B := A ≠ B ∧ 0 ≤ form α (A - B) ∧ form α (A - B) ^ (1 / α) = 1
  symm := ⟨fun A B h => ⟨h.1.symm, by rw [form_sub_comm]; exact h.2.1,
    by rw [form_sub_comm]; exact h.2.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Distinct points at spatial distance `1`:
`ρ_α(A,B) = (-form α (A-B))^{1/α}`, defined when `form α (A-B) ≤ 0`. -/
noncomputable def rho (α : ℝ) (m n : ℕ) : SimpleGraph (Pt m n) where
  Adj A B := A ≠ B ∧ form α (A - B) ≤ 0 ∧ (-form α (A - B)) ^ (1 / α) = 1
  symm := ⟨fun A B h => ⟨h.1.symm, by rw [form_sub_comm]; exact h.2.1,
    by rw [form_sub_comm]; exact h.2.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Distinct points at temporal or spatial distance `1`. -/
noncomputable def tauRho (α : ℝ) (m n : ℕ) : SimpleGraph (Pt m n) := tau α m n ⊔ rho α m n

theorem root_eq_one {α y : ℝ} (hα : 0 < α) : (0 ≤ y ∧ y ^ (1 / α) = 1) ↔ y = 1 := by
  constructor
  · rintro ⟨h0, h1⟩
    have := congrArg (· ^ α) h1
    simpa [← Real.rpow_mul h0, hα.ne'] using this
  · rintro rfl; simp

theorem form_zero {α : ℝ} (hα : 0 < α) {m n : ℕ} : form α (0 : Pt m n) = 0 := by
  simp [form, Real.zero_rpow hα.ne']

theorem tau_adj {α : ℝ} (hα : 0 < α) {m n : ℕ} {A B : Pt m n} :
    (tau α m n).Adj A B ↔ form α (A - B) = 1 := by
  rw [← root_eq_one hα]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rintro rfl
  have := (root_eq_one hα).1 h
  rw [sub_self, form_zero hα] at this
  exact zero_ne_one this

theorem rho_adj {α : ℝ} (hα : 0 < α) {m n : ℕ} {A B : Pt m n} :
    (rho α m n).Adj A B ↔ form α (A - B) = -1 := by
  have key : (form α (A - B) ≤ 0 ∧ (-form α (A - B)) ^ (1 / α) = 1) ↔ form α (A - B) = -1 := by
    rw [← neg_nonneg, root_eq_one hα, neg_eq_iff_eq_neg]
  refine ⟨fun h => key.1 h.2, fun h => ⟨?_, key.2 h⟩⟩
  rintro rfl
  rw [sub_self, form_zero hα] at h
  norm_num at h

theorem tau_le (α : ℝ) (m n : ℕ) : tau α m n ≤ tauRho α m n := le_sup_left
theorem rho_le (α : ℝ) (m n : ℕ) : rho α m n ≤ tauRho α m n := le_sup_right

theorem tauRho_adj {α : ℝ} (hα : 0 < α) {m n : ℕ} {A B : Pt m n} :
    (tauRho α m n).Adj A B ↔ form α (A - B) = 1 ∨ form α (A - B) = -1 := by
  rw [← tau_adj hα, ← rho_adj hα]; rfl

/-! ### Transfer between space-times -/

theorem form_swap (α : ℝ) {m n : ℕ} (x : Pt m n) : form α (x ∘ Sum.swap : Pt n m) = -form α x := by
  simp [form]

/-- Exchanging time and space exchanges `τ` and `ρ`. -/
def swapHom {α : ℝ} (hα : 0 < α) (m n : ℕ) : tau α m n →g rho α n m where
  toFun x := x ∘ Sum.swap
  map_rel' {A B} h := by
    rw [rho_adj hα, show (A ∘ Sum.swap - B ∘ Sum.swap : Pt n m) = (A - B) ∘ Sum.swap from rfl,
      form_swap, (tau_adj hα).1 h]

def swapHom' {α : ℝ} (hα : 0 < α) (m n : ℕ) : rho α m n →g tau α n m where
  toFun x := x ∘ Sum.swap
  map_rel' {A B} h := by
    rw [tau_adj hα, show (A ∘ Sum.swap - B ∘ Sum.swap : Pt n m) = (A - B) ∘ Sum.swap from rfl,
      form_swap, (rho_adj hα).1 h, neg_neg]

/-- The Minkowski plane inside `R^{m,n}`. -/
noncomputable def emb {m n : ℕ} (i : Fin m) (j : Fin n) (x : Pt 1 1) : Pt m n :=
  Sum.elim (Pi.single i (x (Sum.inl 0))) (Pi.single j (x (Sum.inr 0)))

theorem sum_single_rpow {α : ℝ} (hα : 0 < α) {m : ℕ} (i : Fin m) (a : ℝ) :
    ∑ k, |(Pi.single i a : Fin m → ℝ) k| ^ α = |a| ^ α := by
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk; simp [Pi.single_eq_of_ne hk, Real.zero_rpow hα.ne']
  · simp

theorem form_emb {α : ℝ} (hα : 0 < α) {m n : ℕ} (i : Fin m) (j : Fin n) (A B : Pt 1 1) :
    form α (emb i j A - emb i j B) = form α (A - B) := by
  have h : emb i j A - emb i j B = emb i j (A - B) := by
    funext k
    rcases k with k | k
    · by_cases hk : k = i
      · subst hk; simp [emb]
      · simp [emb, Pi.single_eq_of_ne hk]
    · by_cases hk : k = j
      · subst hk; simp [emb]
      · simp [emb, Pi.single_eq_of_ne hk]
  rw [h, form, form]
  simp only [emb, Sum.elim_inl, Sum.elim_inr, sum_single_rpow hα]
  simp

noncomputable def tauEmb {α : ℝ} (hα : 0 < α) {m n : ℕ} (i : Fin m) (j : Fin n) :
    tau α 1 1 →g tau α m n where
  toFun := emb i j
  map_rel' {A B} h := by rw [tau_adj hα] at h ⊢; rw [form_emb hα, h]

/-! ### Countably many colours always suffice -/

theorem countable_coloring {α : ℝ} (hα : 1 ≤ α) (m n : ℕ) : Nonempty ((tauRho α m n).Coloring ℕ) := by
  have hα0 : 0 < α := by linarith
  obtain ⟨g, hg⟩ := exists_injective_nat (Fin m ⊕ Fin n → ℤ)
  refine ⟨SimpleGraph.Coloring.mk
    (fun A => g fun k : Fin m ⊕ Fin n => ⌊((m + n + 1 : ℕ) : ℝ) * A k⌋) ?_⟩
  intro A B hAB heq
  have hfl := hg heq
  have hN : (0 : ℝ) < ((m + n + 1 : ℕ) : ℝ) := by positivity
  have hsmall : ∀ k, |(A - B) k| ^ α ≤ 1 / ((m + n + 1 : ℕ) : ℝ) := by
    intro k
    have h1 := Int.abs_sub_lt_one_of_floor_eq_floor (congrFun hfl k)
    rw [← mul_sub, abs_mul, abs_of_pos hN] at h1
    have h2 : |(A - B) k| ≤ 1 / ((m + n + 1 : ℕ) : ℝ) := by
      rw [le_div_iff₀ hN, Pi.sub_apply]; linarith [mul_comm |A k - B k| ((m + n + 1 : ℕ) : ℝ)]
    have h3 : 1 / ((m + n + 1 : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one hN]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
    calc |(A - B) k| ^ α ≤ |(A - B) k| ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) (h2.trans h3) zero_le_one hα
      _ ≤ _ := by rwa [Real.rpow_one]
  have hT0 : 0 ≤ ∑ i, |(A - B) (Sum.inl i)| ^ α := Finset.sum_nonneg fun i _ => by positivity
  have hS0 : 0 ≤ ∑ j, |(A - B) (Sum.inr j)| ^ α := Finset.sum_nonneg fun i _ => by positivity
  have hT : ∑ i, |(A - B) (Sum.inl i)| ^ α ≤ m * (1 / ((m + n + 1 : ℕ) : ℝ)) := by
    simpa using Finset.sum_le_sum fun (i : Fin m) (_ : i ∈ Finset.univ) => hsmall (Sum.inl i)
  have hS : ∑ j, |(A - B) (Sum.inr j)| ^ α ≤ n * (1 / ((m + n + 1 : ℕ) : ℝ)) := by
    simpa using Finset.sum_le_sum fun (i : Fin n) (_ : i ∈ Finset.univ) => hsmall (Sum.inr i)
  have hm1 : (m : ℝ) * (1 / ((m + n + 1 : ℕ) : ℝ)) < 1 := by
    rw [mul_one_div, div_lt_one hN]; push_cast; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hn1 : (n : ℝ) * (1 / ((m + n + 1 : ℕ) : ℝ)) < 1 := by
    rw [mul_one_div, div_lt_one hN]; push_cast; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  rcases (tauRho_adj hα0).1 hAB with h | h <;> simp only [form] at h <;> linarith

/-! ### The Minkowski plane: `α = 2` -/

def pt (a b : ℝ) : Pt 1 1 := Sum.elim (fun _ => a) (fun _ => b)

theorem form_pt (α a b c d : ℝ) : form α (pt a b - pt c d) = |a - c| ^ α - |b - d| ^ α := by
  simp [form, pt]

/-- Graham 1980 / Davies 2023: no finite number of colours suffices for `τ` in the Minkowski
plane. -/
theorem minkowski_plane_not_colorable (r : ℕ) : ¬ (tau 2 1 1).Colorable r := by
  rintro ⟨C⟩
  obtain ⟨M, K, J, hM, h⟩ := graham (Fin r) r
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  obtain ⟨i, j, a, b, hab, hEq⟩ := h Finset.univ (by simp)
    (fun i j => C (pt (((i : ℝ) + j / M) / 2) (((i : ℝ) - j / M) / 2))) (fun _ _ _ _ => by simp)
  refine C.valid ((tau_adj two_pos).2 ?_) hEq
  rw [form_pt]
  have hab' : (a : ℝ) * b = M := by exact_mod_cast hab
  have h2 : ∀ x : ℝ, |x| ^ (2 : ℝ) = x ^ 2 := fun x => by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
  rw [h2, h2]
  push_cast
  field_simp
  linear_combination 4 * (M : ℝ) * hab'

/-! ### Two colours never suffice -/

theorem not_two_colorable {α : ℝ} (hα : 1 ≤ α) : ¬ (tau α 1 1).Colorable 2 := by
  rintro ⟨C⟩
  have hα0 : 0 < α := by linarith
  have key : ∀ a : ℝ, 1 ≤ a → ∃ s : ℝ, |a| ^ α - |s| ^ α = 1 := by
    intro a ha
    have h1 : 1 ≤ a ^ α := Real.one_le_rpow ha hα0.le
    refine ⟨(a ^ α - 1) ^ (1 / α), ?_⟩
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ a),
      abs_of_nonneg (Real.rpow_nonneg (by linarith) _), ← Real.rpow_mul (by linarith),
      one_div_mul_cancel hα0.ne', Real.rpow_one]
    ring
  obtain ⟨s, hs⟩ := key 2 (by norm_num)
  obtain ⟨u, hu⟩ := key (3 / 2) (by norm_num)
  have adj : ∀ a b c d : ℝ, |a - c| ^ α - |b - d| ^ α = 1 → C (pt a b) ≠ C (pt c d) :=
    fun a b c d h => C.valid ((tau_adj hα0).2 (by rw [form_pt, h]))
  have e1 := adj 2 s 0 0 (by simpa using hs)
  have e2 := adj 4 0 2 s (by norm_num; simpa using hs)
  have e3 := adj 4 0 3 0 (by norm_num [Real.zero_rpow hα0.ne'])
  have e4 := adj 3 0 (3 / 2) u
    (by rw [show (3 : ℝ) - 3 / 2 = 3 / 2 by norm_num, zero_sub, abs_neg]; exact hu)
  have e5 := adj (3 / 2) u 0 0 (by simpa using hu)
  omega

/-! ### `α = 1`: upper bound -/

theorem form_one {m n : ℕ} (x : Pt m n) :
    form 1 x = ∑ i, |x (Sum.inl i)| - ∑ j, |x (Sum.inr j)| := by
  simp [form]

/-- The linear functional `t + Σ ± xⱼ`. -/
noncomputable def lin {n : ℕ} (e : Fin n → Bool) (x : Pt 1 n) : ℝ :=
  x (Sum.inl 0) + ∑ j, (if e j then 1 else -1) * x (Sum.inr j)

theorem lin_sub {n : ℕ} (e : Fin n → Bool) (A B : Pt 1 n) : lin e (A - B) = lin e A - lin e B := by
  simp only [lin, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]; ring

/-- Some functional evaluates to `± form 1 x`. -/
theorem exists_lin {n : ℕ} (x : Pt 1 n) : ∃ e, lin e x = form 1 x ∨ lin e x = -form 1 x := by
  rw [form_one]
  rcases le_total 0 (x (Sum.inl 0)) with h | h
  · refine ⟨fun j => decide (x (Sum.inr j) ≤ 0), Or.inl ?_⟩
    simp only [lin, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, abs_of_nonneg h,
      sub_eq_add_neg, ← Finset.sum_neg_distrib, decide_eq_true_eq]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hj
    · rw [abs_of_nonpos hj]; ring
    · rw [abs_of_pos (not_le.mp hj)]; ring
  · refine ⟨fun j => decide (0 ≤ x (Sum.inr j)), Or.inr ?_⟩
    simp only [lin, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, abs_of_nonpos h,
      neg_sub, sub_neg_eq_add, decide_eq_true_eq]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hj
    · rw [abs_of_nonneg hj]; ring
    · rw [abs_of_neg (not_le.mp hj)]; ring

theorem parity_ne {a b : ℝ} (h : a - b = 1 ∨ a - b = -1) :
    decide (Even ⌊a⌋) ≠ decide (Even ⌊b⌋) := by
  have key : ∀ y : ℝ, decide (Even ⌊y + 1⌋) ≠ decide (Even ⌊y⌋) := by
    intro y
    rw [Int.floor_add_one, Ne, decide_eq_decide, Int.even_add_one]
    tauto
  rcases h with h | h
  · rw [show a = b + 1 by linarith]; exact key b
  · rw [show b = a + 1 by linarith]; exact (key a).symm

theorem upper_bound (n : ℕ) : (tauRho 1 1 n).Colorable (2 ^ 2 ^ n) := by
  have C : (tauRho 1 1 n).Coloring ((Fin n → Bool) → Bool) :=
    SimpleGraph.Coloring.mk (fun A e => decide (Even ⌊lin e A⌋)) (by
      intro A B hAB heq
      obtain ⟨e, he⟩ := exists_lin (A - B)
      rw [lin_sub] at he
      refine parity_ne ?_ (congrFun heq e)
      rcases (tauRho_adj one_pos).1 hAB with h | h <;> rw [h] at he <;> simpa [or_comm] using he)
  simpa using C.colorable

/-! ### `α = 1`: lower bound -/

open Filter in
theorem exists_ulim {κ : Type*} [Finite κ] (f : ℕ → κ) :
    ∃ k, ∀ᶠ t in (hyperfilter ℕ : Filter ℕ), f t = k :=
  Ultrafilter.eventually_exists_iff.1 (Eventually.of_forall fun t => ⟨f t, rfl⟩)

open Filter in
theorem eventually_large (T : ℕ) : ∀ᶠ t in (hyperfilter ℕ : Filter ℕ), T ≤ t :=
  Nat.hyperfilter_le_atTop (eventually_ge_atTop T)

/-- The point of `R^{1,n+1}` whose null coordinates `t - x_last`, `t + x_last` are `p₀`, `y` and
whose other space coordinates are those of `p`. -/
noncomputable def lift {n : ℕ} (p : Pt 1 n) (y : ℝ) : Pt 1 (n + 1) :=
  Sum.elim (fun _ => (p (Sum.inl 0) + y) / 2)
    (Fin.snoc (α := fun _ => ℝ) (fun j => p (Sum.inr j)) ((y - p (Sum.inl 0)) / 2))

theorem form_lift {n : ℕ} (p q : Pt 1 n) (y y' : ℝ) :
    form 1 (lift p y - lift q y') =
      |((p (Sum.inl 0) - q (Sum.inl 0)) + (y - y')) / 2|
        - |((y - y') - (p (Sum.inl 0) - q (Sum.inl 0))) / 2|
        - ∑ j, |p (Sum.inr j) - q (Sum.inr j)| := by
  rw [form_one, Fin.sum_univ_one, Fin.sum_univ_castSucc]
  simp only [lift, Pi.sub_apply, Sum.elim_inl, Sum.elim_inr, Fin.snoc_castSucc, Fin.snoc_last]
  rw [show (p (Sum.inl 0) + y) / 2 - (q (Sum.inl 0) + y') / 2
      = ((p (Sum.inl 0) - q (Sum.inl 0)) + (y - y')) / 2 by ring,
    show (y - p (Sum.inl 0)) / 2 - (y' - q (Sum.inl 0)) / 2
      = ((y - y') - (p (Sum.inl 0) - q (Sum.inl 0))) / 2 by ring]
  ring

/-- If the null coordinate `y` dominates, the form of the lift is the lower-dimensional form. -/
theorem form_lift_far {n : ℕ} (p q : Pt 1 n) (y y' : ℝ) (h0 : 0 ≤ p (Sum.inl 0) - q (Sum.inl 0))
    (h1 : p (Sum.inl 0) - q (Sum.inl 0) ≤ y - y') :
    form 1 (lift p y - lift q y') = form 1 (p - q) := by
  rw [form_lift, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), form_one]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Pi.sub_apply]
  rw [abs_of_nonneg h0]
  ring

/-- If the other null coordinate dominates, only the difference `y - y'` matters. -/
theorem form_lift_near {n : ℕ} (p q : Pt 1 n) (y y' : ℝ) (h0 : 0 ≤ y - y')
    (h1 : y - y' ≤ p (Sum.inl 0) - q (Sum.inl 0)) :
    form 1 (lift p y - lift q y') = (y - y') - ∑ j, |p (Sum.inr j) - q (Sum.inr j)| := by
  rw [form_lift, abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
  ring

open Filter in
/-- The limit colouring along a null direction is a proper colouring one dimension lower. -/
theorem limit_coloring {n k : ℕ} (C : (tau 1 1 (n + 1)).Coloring (Fin k)) (Y : Pt 1 n → ℝ) :
    ∃ f : (tau 1 1 n).Coloring (Fin k), ∀ p,
      ∀ᶠ t in (hyperfilter ℕ : Filter ℕ), C (lift p (Y p + (t : ℕ))) = f p := by
  choose f hf using fun p : Pt 1 n => exists_ulim fun t : ℕ => C (lift p (Y p + t))
  have key : ∀ p q : Pt 1 n, (tau 1 1 n).Adj p q → 0 ≤ p (Sum.inl 0) - q (Sum.inl 0) → f p ≠ f q := by
    intro p q hpq h0 heq
    obtain ⟨s, hs⟩ := (hf q).exists
    obtain ⟨T, hT⟩ := exists_nat_ge (s + Y q - Y p + (p (Sum.inl 0) - q (Sum.inl 0)))
    obtain ⟨t, ht, htT⟩ := ((hf p).and (eventually_large T)).exists
    have htT' : (T : ℝ) ≤ t := by exact_mod_cast htT
    refine C.valid ((tau_adj one_pos).2 ?_) (ht.trans (heq.trans hs.symm))
    rw [form_lift_far p q _ _ h0 (by linarith)]
    exact (tau_adj one_pos).1 hpq
  refine ⟨SimpleGraph.Coloring.mk f ?_, hf⟩
  intro p q hpq
  rcases le_total 0 (p (Sum.inl 0) - q (Sum.inl 0)) with h | h
  · exact key p q hpq h
  · exact (key q p hpq.symm (by linarith)).symm

/-- Two proper colourings with disjoint ranges need twice as many colours. -/
theorem two_mul_le {V : Type*} {G : SimpleGraph V} {N k : ℕ} (hG : ∀ r < N, ¬ G.Colorable r)
    (f g : G.Coloring (Fin k)) (hfg : ∀ p q, f p ≠ g q) : 2 * N ≤ k := by
  classical
  have card : ∀ h : G.Coloring (Fin k), N ≤ (Finset.univ.filter fun c => ∃ v, h v = c).card := by
    intro h
    by_contra hlt
    push Not at hlt
    refine hG _ hlt ?_
    have C : G.Coloring {c // c ∈ Finset.univ.filter fun c => ∃ v, h v = c} :=
      SimpleGraph.Coloring.mk (fun v => ⟨h v, by simp⟩)
        (fun {v w} hvw heq => h.valid hvw (congrArg Subtype.val heq))
    have hC := C.colorable
    rwa [Fintype.card_coe] at hC
  have hdis : Disjoint (Finset.univ.filter fun c => ∃ v, f v = c)
      (Finset.univ.filter fun c => ∃ v, g v = c) := by
    rw [Finset.disjoint_left]
    intro c hc hc'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc hc'
    obtain ⟨p, hp⟩ := hc
    obtain ⟨q, hq⟩ := hc'
    exact hfg p q (hp.trans hq.symm)
  have hU := Finset.card_le_univ ((Finset.univ.filter fun c => ∃ v, f v = c) ∪
    (Finset.univ.filter fun c => ∃ v, g v = c))
  rw [Finset.card_union_of_disjoint hdis, Fintype.card_fin] at hU
  have := card f
  have := card g
  omega

open Filter in
/-- `τ` at `α = 1` in `R^{1,n}` needs at least `2^{n+1}` colours. -/
theorem lower_bound (n : ℕ) : ∀ r < 2 ^ (n + 1), ¬ (tau 1 1 n).Colorable r := by
  induction n with
  | zero =>
    rintro r hr hC
    have hadj : (tau 1 1 0).Adj (fun _ => 1) (fun _ => 0) := by
      rw [tau_adj one_pos, form_one]; simp
    have h2 := SimpleGraph.two_le_chromaticNumber_of_adj hadj
    have h3 := h2.trans hC.chromaticNumber_le
    have h4 : 2 ≤ r := by exact_mod_cast h3
    omega
  | succ n ih =>
    rintro r hr ⟨C⟩
    -- two families, one unit of `y` apart; the second is moved far in the direction `(n+1, 1, …, 1)`
    let Y : Pt 1 n → ℝ := fun p => ∑ j, p (Sum.inr j)
    let sh : ℕ → Pt 1 n → Pt 1 n := fun L q =>
      Sum.elim (fun _ => q (Sum.inl 0) + (n + 1) * L) (fun j => q (Sum.inr j) + L)
    obtain ⟨f, hf⟩ := limit_coloring C Y
    obtain ⟨h, hh⟩ := limit_coloring C fun p => 1 + Y p
    choose g hg using fun q : Pt 1 n => exists_ulim fun L : ℕ => h (sh L q)
    have hsh : ∀ L p q, (tau 1 1 n).Adj p q → (tau 1 1 n).Adj (sh L p) (sh L q) := by
      intro L p q hpq
      rw [tau_adj one_pos] at hpq ⊢
      rw [← hpq]
      congr 1
      funext k
      rcases k with k | k
      · simp [sh, Subsingleton.elim k 0]
      · simp [sh]
    let g' : (tau 1 1 n).Coloring (Fin r) := SimpleGraph.Coloring.mk g (by
      intro p q hpq heq
      obtain ⟨L, h1, h2⟩ := ((hg p).and (hg q)).exists
      exact h.valid (hsh L p q hpq) (h1.trans (heq.trans h2.symm)))
    have hdis : ∀ p q, f p ≠ g' q := by
      intro p q heq
      obtain ⟨L1, hL1⟩ := exists_nat_ge (∑ j, |p (Sum.inr j) - q (Sum.inr j)|)
      obtain ⟨L2, hL2⟩ := exists_nat_ge
        (p (Sum.inl 0) - q (Sum.inl 0) + 1 + (Y q - Y p))
      obtain ⟨L, hL, hL'⟩ := ((hg q).and (eventually_large (L1 + L2))).exists
      obtain ⟨t, h1, h2⟩ := ((hf p).and (hh (sh L q))).exists
      have hLr : (L1 : ℝ) + L2 ≤ L := by exact_mod_cast hL'
      have hL10 : (0 : ℝ) ≤ L1 := Nat.cast_nonneg _
      have hL20 : (0 : ℝ) ≤ L2 := Nat.cast_nonneg _
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      have hge : ∀ j, 0 ≤ q (Sum.inr j) + L - p (Sum.inr j) := by
        intro j
        have hj : |p (Sum.inr j) - q (Sum.inr j)| ≤ ∑ j, |p (Sum.inr j) - q (Sum.inr j)| :=
          Finset.single_le_sum (f := fun j => |p (Sum.inr j) - q (Sum.inr j)|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
        linarith [le_abs_self (p (Sum.inr j) - q (Sum.inr j))]
      have hYsh : Y (sh L q) = Y q + n * L := by
        simp [Y, sh, Finset.sum_add_distrib]
      have hsum : ∑ j, |(sh L q) (Sum.inr j) - p (Sum.inr j)| = Y q + n * L - Y p := by
        rw [← hYsh, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => abs_of_nonneg (hge j)
      have hnn : 0 ≤ Y q + n * L - Y p := by
        rw [← hsum]; exact Finset.sum_nonneg fun _ _ => abs_nonneg _
      refine C.valid ((tau_adj one_pos).2 ?_)
        (h2.trans (hL.trans (heq.symm.trans h1.symm)))
      rw [form_lift_near]
      · rw [hsum, hYsh]; ring
      · rw [hYsh]; linarith
      · have h0 : (sh L q) (Sum.inl 0) = q (Sum.inl 0) + (n + 1) * L := rfl
        rw [hYsh, h0]
        nlinarith
    have := two_mul_le ih f g' hdis
    rw [pow_succ] at hr
    omega

/-! ### Literal reading of the printed formula at `α = 1` (no absolute values) -/

/-- Distinct points with `±((a₀-b₀) - (a₁-b₁) - … - (aₙ-bₙ)) = 1`. -/
def literalOne (n : ℕ) : SimpleGraph (Pt 1 n) where
  Adj A B := (A - B) (Sum.inl 0) - ∑ j, (A - B) (Sum.inr j) = 1 ∨
    (A - B) (Sum.inl 0) - ∑ j, (A - B) (Sum.inr j) = -1
  symm := ⟨fun A B h => by
    have e : (B - A) (Sum.inl 0) - ∑ j, (B - A) (Sum.inr j)
        = -((A - B) (Sum.inl 0) - ∑ j, (A - B) (Sum.inr j)) := by
      simp only [Pi.sub_apply, Finset.sum_sub_distrib]; ring
    rw [e, neg_eq_iff_eq_neg, neg_inj]; exact h.symm⟩
  loopless := ⟨fun _ h => by simp at h⟩

/-! ### Main theorems -/

/-- **`α = 1`, Minkowski plane: all three chromatic numbers equal `4`.** -/
theorem busemann_one_plane :
    (tau 1 1 1).chromaticNumber = 4 ∧ (rho 1 1 1).chromaticNumber = 4 ∧
      (tauRho 1 1 1).chromaticNumber = 4 := by
  have hup : (tauRho 1 1 1).chromaticNumber ≤ 4 := (upper_bound 1).chromaticNumber_le
  have hlow : (4 : ℕ∞) ≤ (tau 1 1 1).chromaticNumber := by
    refine SimpleGraph.le_chromaticNumber_iff_colorable.2 fun r hr => ?_
    by_contra hlt
    exact lower_bound 1 r (by exact_mod_cast not_le.mp hlt) hr
  have hst : (tau 1 1 1).chromaticNumber ≤ (rho 1 1 1).chromaticNumber :=
    SimpleGraph.chromaticNumber_mono_of_hom (swapHom one_pos 1 1)
  have h1 := SimpleGraph.chromaticNumber_mono _ (tau_le 1 1 1)
  have h2 := SimpleGraph.chromaticNumber_mono _ (rho_le 1 1 1)
  exact ⟨le_antisymm (h1.trans hup) hlow, le_antisymm (h2.trans hup) (hlow.trans hst),
    le_antisymm hup (hlow.trans h1)⟩

/-- **`α = 1`, every dimension: all three chromatic numbers are finite**, with
`2^{n+1} ≤ χ_τ(R^{1,n}) ≤ χ_{τρ}(R^{1,n}) ≤ 2^{2^n}` and `χ_ρ(R^{1,n}) ≤ 2^{2^n}`. -/
theorem busemann_one_all (n : ℕ) :
    ((2 ^ (n + 1) : ℕ) : ℕ∞) ≤ (tau 1 1 n).chromaticNumber ∧
    (tau 1 1 n).chromaticNumber ≤ ((2 ^ 2 ^ n : ℕ) : ℕ∞) ∧
    (rho 1 1 n).chromaticNumber ≤ ((2 ^ 2 ^ n : ℕ) : ℕ∞) ∧
    (tauRho 1 1 n).chromaticNumber ≤ ((2 ^ 2 ^ n : ℕ) : ℕ∞) := by
  have hup := (upper_bound n).chromaticNumber_le
  refine ⟨?_, (SimpleGraph.chromaticNumber_mono _ (tau_le 1 1 n)).trans hup,
    (SimpleGraph.chromaticNumber_mono _ (rho_le 1 1 n)).trans hup, hup⟩
  refine SimpleGraph.le_chromaticNumber_iff_colorable.2 fun r hr => ?_
  by_contra hlt
  exact lower_bound n r (by exact_mod_cast not_le.mp hlt) hr

/-- `α = 1`: in every space dimension `n ≥ 1`, `χ_ρ(R^{1,n}) ≥ 4`. -/
theorem busemann_one_rho {n : ℕ} (hn : 1 ≤ n) : 4 ≤ (rho 1 1 n).chromaticNumber :=
  busemann_one_plane.1.symm.le.trans
    ((SimpleGraph.chromaticNumber_mono_of_hom (tauEmb one_pos ⟨0, hn⟩ 0)).trans
      (SimpleGraph.chromaticNumber_mono_of_hom (swapHom one_pos n 1)))

/-- Literal reading at `α = 1`: exactly two colours. -/
theorem literal_one (n : ℕ) : (literalOne n).chromaticNumber = 2 := by
  refine le_antisymm ?_ (SimpleGraph.two_le_chromaticNumber_of_adj
    (u := fun k => Sum.elim (fun _ => (1 : ℝ)) (fun _ => 0) k) (v := 0) (Or.inl (by simp)))
  have C : (literalOne n).Coloring Bool :=
    SimpleGraph.Coloring.mk
      (fun A => decide (Even ⌊A (Sum.inl 0) - ∑ j, A (Sum.inr j)⌋)) (by
        intro A B hAB
        refine parity_ne ?_
        have e : A (Sum.inl 0) - ∑ j, A (Sum.inr j) - (B (Sum.inl 0) - ∑ j, B (Sum.inr j))
            = (A - B) (Sum.inl 0) - ∑ j, (A - B) (Sum.inr j) := by
          simp only [Pi.sub_apply, Finset.sum_sub_distrib]; ring
        rw [e]; exact hAB)
  simpa using C.colorable.chromaticNumber_le

/-- Every `α ≥ 1` and every `m, n ≥ 1`: at least three colours, and countably many suffice. -/
theorem busemann_general {α : ℝ} (hα : 1 ≤ α) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    3 ≤ (tau α m n).chromaticNumber ∧ 3 ≤ (rho α m n).chromaticNumber ∧
      Nonempty ((tauRho α m n).Coloring ℕ) := by
  have hα0 : 0 < α := by linarith
  have plane : 3 ≤ (tau α 1 1).chromaticNumber := by
    refine SimpleGraph.le_chromaticNumber_iff_colorable.2 fun r hr => ?_
    by_contra hlt
    have : r < 3 := by exact_mod_cast not_le.mp hlt
    exact not_two_colorable hα (hr.mono (by omega))
  refine ⟨plane.trans (SimpleGraph.chromaticNumber_mono_of_hom (tauEmb hα0 ⟨0, hm⟩ ⟨0, hn⟩)),
    plane.trans (SimpleGraph.chromaticNumber_mono_of_hom
      ((swapHom hα0 n m).comp (tauEmb hα0 ⟨0, hn⟩ ⟨0, hm⟩))), countable_coloring hα m n⟩

/-- **`α = 2` (Graham 1980, Davies 2023; formalised here): the First open problem.** For all
`m, n ≥ 1` no finite number of colours suffices in `R^{m,n}` for `τ`, for `ρ`, or for both, and
countably many colours do suffice. With `m = n = 1` this is `χ_τ(R^{1,1}) = ℵ₀`. -/
theorem minkowski {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (tau 2 m n).chromaticNumber = ⊤ ∧ (rho 2 m n).chromaticNumber = ⊤ ∧
      (tauRho 2 m n).chromaticNumber = ⊤ ∧ Nonempty ((tauRho 2 m n).Coloring ℕ) := by
  have plane : (tau 2 1 1).chromaticNumber = ⊤ := by
    by_contra h
    obtain ⟨r, hr⟩ := SimpleGraph.chromaticNumber_ne_top_iff_exists.1 h
    exact minkowski_plane_not_colorable r hr
  have ht : (tau 2 m n).chromaticNumber = ⊤ := top_le_iff.1 (plane.symm.le.trans
    (SimpleGraph.chromaticNumber_mono_of_hom (tauEmb two_pos ⟨0, hm⟩ ⟨0, hn⟩)))
  refine ⟨ht, top_le_iff.1 (plane.symm.le.trans (SimpleGraph.chromaticNumber_mono_of_hom
    ((swapHom two_pos n m).comp (tauEmb two_pos ⟨0, hn⟩ ⟨0, hm⟩)))),
    top_le_iff.1 (ht.symm.le.trans (SimpleGraph.chromaticNumber_mono _ (tau_le 2 m n))),
    countable_coloring one_le_two m n⟩

/-- At `α = 2` the form is the pseudo-Euclidean one of the source, and the distance is its square
root. -/
theorem form_two {m n : ℕ} (x : Pt m n) :
    form 2 x = ∑ i, x (Sum.inl i) ^ 2 - ∑ j, x (Sum.inr j) ^ 2 := by
  have h2 : ∀ y : ℝ, |y| ^ (2 : ℝ) = y ^ 2 := fun y => by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
  simp only [form, h2]

theorem tau_two_adj {m n : ℕ} {A B : Pt m n} : (tau 2 m n).Adj A B ↔
    A ≠ B ∧ 0 ≤ form 2 (A - B) ∧ Real.sqrt (form 2 (A - B)) = 1 := by
  rw [Real.sqrt_eq_rpow]; rfl

end SpaceTime
