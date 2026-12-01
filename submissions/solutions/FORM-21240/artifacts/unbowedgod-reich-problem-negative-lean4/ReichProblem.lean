import Mathlib

/-!
# Reich's problem on Halpern's iteration has a negative answer

S. Reich, *Some problems and results in fixed point theory*, Contemp. Math. 21 (1983), 179-187,
Problem 6, as quoted in arXiv:0903.1529 (Problem 2.19) and arXiv:1107.3215 (Problem 3.1, where it
is called "still open in its full generality"):

> Let `X` be a Banach space. Is there a sequence `(λ_n)` such that whenever a weakly compact convex
> subset `C` of `X` possesses the fixed point property for nonexpansive mappings, then `(x_n)`
> converges to a fixed point of `T` for all `x ∈ C` and all nonexpansive mappings `T : C → C`?

Here `x_0 = x` and `x_{n+1} = λ_{n+1} x + (1 - λ_{n+1}) T x_n` with `λ_n ∈ [0, 1]`.

Answer: no. In `ℝ × ℝ` with the maximum norm *every* sequence `(λ_n)` in `[0, 1]` fails, on a
compact convex set (`not_reichProblem_plane`). Every Banach space that contains a linear isometric
copy of that plane is a counterexample (`not_reichProblem_of_isometry`).
-/

open Filter Topology Set

namespace HalpernReich

/-! ## The problem -/

section Definitions

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Halpern's iteration with anchor and starting point `x`. -/
def halpern (lam : ℕ → ℝ) (T : X → X) (x : X) : ℕ → X
  | 0 => x
  | n + 1 => lam (n + 1) • x + (1 - lam (n + 1)) • T (halpern lam T x n)

/-- `T` is nonexpansive on `C`. -/
def NonexpansiveOn (T : X → X) (C : Set X) : Prop :=
  ∀ p ∈ C, ∀ q ∈ C, ‖T p - T q‖ ≤ ‖p - q‖

/-- The fixed point property for nonexpansive self-mappings of `C`. -/
def HasFPP (C : Set X) : Prop :=
  ∀ T : X → X, MapsTo T C C → NonexpansiveOn T C → ∃ p ∈ C, T p = p

/-- Weak compactness. -/
def IsWeaklyCompact (C : Set X) : Prop := IsCompact (toWeakSpace ℝ X '' C)

variable (X) in
/-- Reich's Problem 6 for the space `X`. -/
def ReichProblem : Prop :=
  ∃ lam : ℕ → ℝ, (∀ n, lam n ∈ Icc (0 : ℝ) 1) ∧
    ∀ C : Set X, C.Nonempty → Convex ℝ C → IsWeaklyCompact C → HasFPP C →
      ∀ T : X → X, MapsTo T C C → NonexpansiveOn T C → ∀ x ∈ C,
        ∃ p ∈ C, T p = p ∧ Tendsto (halpern lam T x) atTop (𝓝 p)

variable (X) in
/-- The sequence `lam` fails on some norm-compact convex set of `X`. -/
def Fails (lam : ℕ → ℝ) : Prop :=
  ∃ C : Set X, C.Nonempty ∧ Convex ℝ C ∧ IsCompact C ∧
    ∃ T : X → X, MapsTo T C C ∧ NonexpansiveOn T C ∧
      ∃ x ∈ C, ¬ ∃ p ∈ C, T p = p ∧ Tendsto (halpern lam T x) atTop (𝓝 p)

end Definitions

/-! ## General facts -/

section General

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Norm-compact sets are weakly compact. -/
theorem isWeaklyCompact_of_isCompact {C : Set X} (hC : IsCompact C) : IsWeaklyCompact C :=
  hC.image (toWeakSpaceCLM ℝ X).continuous

/-- Nonempty compact convex sets have the fixed point property for nonexpansive mappings. -/
theorem hasFPP_of_isCompact {C : Set X} (hne : C.Nonempty) (hconv : Convex ℝ C)
    (hC : IsCompact C) : HasFPP C := by
  intro T hT hTn
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨R, hR⟩ := hC.isBounded.exists_norm_le
  have hcont : ContinuousOn T C := by
    intro p hp
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun {q} hq hd => ?_⟩
    rw [dist_eq_norm] at hd ⊢
    exact (hTn q hq p hp).trans_lt hd
  obtain ⟨p, hp, hmin⟩ := hC.exists_isMinOn ⟨x₀, hx₀⟩ (hcont.sub continuousOn_id).norm
  refine ⟨p, hp, ?_⟩
  by_contra hne
  have hpos : 0 < ‖T p - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  -- a contraction close to `T`
  obtain ⟨t, ht0, ht1, htR⟩ : ∃ t : ℝ, 0 < t ∧ t < 1 ∧ t * (2 * R) < ‖T p - p‖ := by
    have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR x₀ hx₀)
    refine ⟨min (1 / 2) (‖T p - p‖ / (2 * (2 * R + 1))), by positivity, ?_, ?_⟩
    · exact (min_le_left _ _).trans_lt (by norm_num)
    · have h1 : min (1 / 2) (‖T p - p‖ / (2 * (2 * R + 1))) * (2 * R)
          ≤ ‖T p - p‖ / (2 * (2 * R + 1)) * (2 * R) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
      refine h1.trans_lt ?_
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
  set S : X → X := fun q => t • x₀ + (1 - t) • T q with hS
  have hSC : MapsTo S C C := fun q hq =>
    hconv hx₀ (hT hq) ht0.le (by linarith) (by ring)
  have hSk : ContractingWith (Real.toNNReal (1 - t)) (hSC.restrict S C C) := by
    refine ⟨?_, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
    · rw [← Real.toNNReal_one]
      exact (Real.toNNReal_lt_toNNReal_iff one_pos).mpr (by linarith)
    · rw [Subtype.dist_eq, Subtype.dist_eq, Real.coe_toNNReal _ (by linarith), dist_eq_norm,
        dist_eq_norm]
      have : S a - S b = (1 - t) • (T a - T b) := by simp only [hS, smul_sub]; abel
      change ‖S a - S b‖ ≤ _
      rw [this, norm_smul, Real.norm_of_nonneg (by linarith)]
      exact mul_le_mul_of_nonneg_left (hTn a a.2 b b.2) (by linarith)
  obtain ⟨q, hq, hfix, -⟩ := hSk.exists_fixedPoint' hC.isComplete hSC hx₀ (edist_ne_top _ _)
  have hq' : t • x₀ + (1 - t) • T q = q := hfix
  have key : T q - q = t • (T q - x₀) := by
    have : T q - q = T q - (t • x₀ + (1 - t) • T q) := by rw [hq']
    rw [this, smul_sub, sub_smul, one_smul]; abel
  have h1 : ‖T q - q‖ ≤ t * (2 * R) := by
    rw [key, norm_smul, Real.norm_of_nonneg ht0.le]
    refine mul_le_mul_of_nonneg_left ?_ ht0.le
    calc ‖T q - x₀‖ ≤ ‖T q‖ + ‖x₀‖ := norm_sub_le _ _
      _ ≤ 2 * R := by linarith [hR _ (hT hq), hR _ hx₀]
  have h2 : ‖T p - p‖ ≤ ‖T q - q‖ := hmin hq
  linarith

/-- If every admissible sequence fails, then Reich's problem has a negative answer. -/
theorem not_reichProblem_of_fails
    (h : ∀ lam : ℕ → ℝ, (∀ n, lam n ∈ Icc (0 : ℝ) 1) → Fails X lam) : ¬ ReichProblem X := by
  rintro ⟨lam, hlam, hall⟩
  obtain ⟨C, hne, hconv, hC, T, hT, hTn, x, hx, hbad⟩ := h lam hlam
  exact hbad (hall C hne hconv (isWeaklyCompact_of_isCompact hC)
    (hasFPP_of_isCompact hne hconv hC) T hT hTn x hx)

/-- Failure is inherited along linear isometric embeddings. -/
theorem Fails.map (J : Y →ₗᵢ[ℝ] X) {lam : ℕ → ℝ} (h : Fails Y lam) : Fails X lam := by
  obtain ⟨C, hne, hconv, hC, T, hT, hTn, x, hx, hbad⟩ := h
  set T' : X → X := fun z => J (T (Function.invFun J z)) with hT'
  have hJ : ∀ y, T' (J y) = J (T y) := fun y => by
    simp only [hT', Function.leftInverse_invFun J.injective y]
  refine ⟨J '' C, hne.image _, hconv.linear_image J.toLinearMap, hC.image J.continuous, T',
    ?_, ?_, J x, mem_image_of_mem _ hx, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    rw [hJ]
    exact mem_image_of_mem _ (hT hy)
  · rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
    rw [hJ, hJ, ← map_sub, ← map_sub, J.norm_map, J.norm_map]
    exact hTn y hy z hz
  · rintro ⟨_, ⟨p, hp, rfl⟩, hfix, hlim⟩
    refine hbad ⟨p, hp, J.injective (by rw [← hJ]; exact hfix), ?_⟩
    have hit : halpern lam T' (J x) = fun n => J (halpern lam T x n) := by
      funext n
      induction n with
      | zero => rfl
      | succ n ih => simp only [halpern, ih, hJ, map_add, map_smul]
    rw [hit] at hlim
    exact J.isometry.isEmbedding.tendsto_nhds_iff.mpr hlim

end General

/-! ## Sequences that do not tend to zero -/

theorem fails_of_not_tendsto {lam : ℕ → ℝ} (h : ¬ Tendsto lam atTop (𝓝 0)) : Fails ℝ lam := by
  refine ⟨Icc 0 1, ⟨0, by simp⟩, convex_Icc _ _, isCompact_Icc, fun _ => 1, fun _ _ => by simp,
    fun _ _ _ _ => by simp, 0, by simp, ?_⟩
  rintro ⟨p, -, hp, hlim⟩
  apply h
  rw [← hp] at hlim
  have h1 : Tendsto (fun n => halpern lam (fun _ : ℝ => (1 : ℝ)) 0 (n + 1)) atTop (𝓝 1) :=
    hlim.comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun n => lam (n + 1)) atTop (𝓝 0) := by
    have := h1.const_sub 1
    simpa [halpern] using this
  exact (tendsto_add_atTop_iff_nat 1).mp h2

/-! ## Summable sequences: a truncated reflection of the line -/

/-- Halpern's iteration for `y ↦ -min y c` with anchor and start `1`. -/
def yit (lam : ℕ → ℝ) (c : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => lam (n + 1) - (1 - lam (n + 1)) * min (yit lam c n) c

theorem yit_mem {lam : ℕ → ℝ} (hlam : ∀ n, lam n ∈ Icc (0 : ℝ) 1) {c : ℝ} (hc : c ∈ Icc (1 / 2 : ℝ) 1)
    (n : ℕ) : yit lam c n ∈ Icc (-1 : ℝ) 1 := by
  induction n with
  | zero => simp [yit]
  | succ n ih =>
    obtain ⟨h0, h1⟩ := hlam (n + 1)
    obtain ⟨hy0, hy1⟩ := ih
    obtain ⟨hc0, hc1⟩ := hc
    have hm1 : min (yit lam c n) c ≤ 1 := (min_le_left _ _).trans hy1
    have hm0 : -1 ≤ min (yit lam c n) c := le_min hy0 (by linarith)
    refine ⟨?_, ?_⟩ <;> simp only [yit] <;> nlinarith

/-- Either the sequence fails on the line, or all truncated reflections converge to `0`. -/
theorem fails_or_yit_tendsto {lam : ℕ → ℝ} {c : ℝ}
    (hc : c ∈ Icc (1 / 2 : ℝ) 1) : Fails ℝ lam ∨ Tendsto (yit lam c) atTop (𝓝 0) := by
  by_cases h : Tendsto (yit lam c) atTop (𝓝 0)
  · exact Or.inr h
  left
  obtain ⟨hc0, hc1⟩ := hc
  refine ⟨Icc (-1) 1, ⟨0, by simp⟩, convex_Icc _ _, isCompact_Icc, fun y => -min y c, ?_, ?_, 1,
    by simp, ?_⟩
  · rintro y ⟨hy0, hy1⟩
    have hm1 : min y c ≤ 1 := (min_le_left _ _).trans hy1
    have hm0 : -1 ≤ min y c := le_min hy0 (by linarith)
    exact ⟨by linarith, by linarith⟩
  · intro y _ z _
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    change |(-min y c) - (-min z c)| ≤ |y - z|
    rcases le_total y c with hy | hy <;> rcases le_total z c with hz | hz
    · rw [min_eq_left hy, min_eq_left hz, neg_sub_neg, abs_sub_comm]
    · rw [min_eq_left hy, min_eq_right hz, neg_sub_neg, abs_of_nonneg (by linarith),
        abs_of_nonpos (by linarith)]
      linarith
    · rw [min_eq_right hy, min_eq_left hz, neg_sub_neg, abs_of_nonpos (by linarith),
        abs_of_nonneg (by linarith)]
      linarith
    · rw [min_eq_right hy, min_eq_right hz]
      simp
  · rintro ⟨p, -, hp, hlim⟩
    change -min p c = p at hp
    have hp0 : p = 0 := by
      rcases le_total p c with hpc | hpc
      · rw [min_eq_left hpc] at hp; linarith
      · rw [min_eq_right hpc] at hp; linarith
    have hit : halpern lam (fun y => -min y c) (1 : ℝ) = yit lam c := by
      funext n
      induction n with
      | zero => rfl
      | succ n ih => simp only [halpern, yit, ih, smul_eq_mul]; ring
    rw [hit, hp0] at hlim
    exact h hlim

/-- After the last index with `lam = 1` the iteration restarts from `1`. -/
theorem exists_restart {lam : ℕ → ℝ} (hlam : ∀ n, lam n ∈ Icc (0 : ℝ) 1) (M : ℕ)
    (hM : ∀ n, M < n → lam n < 1) :
    ∃ n₀, (∀ c, yit lam c n₀ = 1) ∧ ∀ n, n₀ < n → lam n < 1 := by
  induction M with
  | zero => exact ⟨0, fun _ => rfl, hM⟩
  | succ M ih =>
    rcases lt_or_eq_of_le (hlam (M + 1)).2 with h | h
    · refine ih fun n hn => ?_
      rcases Nat.lt_or_ge (M + 1) n with hn' | hn'
      · exact hM n hn'
      · rw [show n = M + 1 by omega]; exact h
    · exact ⟨M + 1, fun c => by simp [yit, h], hM⟩

/-- After a restart the iterates are, on some interval of truncation levels, affine with a nonzero
slope. -/
theorem exists_slope {lam : ℕ → ℝ} (n₀ : ℕ) (h1 : ∀ c, yit lam c n₀ = 1)
    (hlt : ∀ n, n₀ < n → lam n < 1) (k : ℕ) :
    ∃ a b s t : ℝ, 1 / 2 ≤ a ∧ a < b ∧ b ≤ 1 ∧ s ≠ 0 ∧
      ∀ c ∈ Icc a b, yit lam c (n₀ + 1 + k) = s * c + t := by
  induction k with
  | zero =>
    refine ⟨1 / 2, 1, -(1 - lam (n₀ + 1)), lam (n₀ + 1), le_rfl, by norm_num, le_rfl, ?_, ?_⟩
    · have := hlt (n₀ + 1) (by omega)
      intro h; linarith
    · rintro c ⟨-, hc⟩
      simp only [yit, h1, min_eq_right hc]
      ring
  | succ k ih =>
    obtain ⟨a, b, s, t, ha, hab, hb, hs, hy⟩ := ih
    have hl : 1 - lam (n₀ + 1 + k + 1) ≠ 0 := by
      have := hlt (n₀ + 1 + k + 1) (by omega)
      intro h; linarith
    have hstep : ∀ c, yit lam c (n₀ + 1 + (k + 1)) =
        lam (n₀ + 1 + k + 1) - (1 - lam (n₀ + 1 + k + 1)) * min (yit lam c (n₀ + 1 + k)) c :=
      fun c => rfl
    -- a subinterval on which `(s - 1) c + t` has constant sign
    obtain ⟨a', b', ha', hab', hb', hsign⟩ : ∃ a' b' : ℝ, a ≤ a' ∧ a' < b' ∧ b' ≤ b ∧
        ((∀ c ∈ Icc a' b', s * c + t ≤ c) ∨ (∀ c ∈ Icc a' b', c ≤ s * c + t)) := by
      rcases le_total (s * ((a + b) / 2) + t) ((a + b) / 2) with hm | hm
      · rcases le_total (s * a + t) a with hA | hA
        · refine ⟨a, (a + b) / 2, le_rfl, by linarith, by linarith, Or.inl ?_⟩
          rintro c ⟨hc1, hc2⟩
          nlinarith [mul_nonneg (sub_nonneg.mpr hc1) (sub_nonneg.mpr hm),
            mul_nonneg (sub_nonneg.mpr hc2) (sub_nonneg.mpr hA)]
        · refine ⟨(a + b) / 2, b, by linarith, by linarith, le_rfl, Or.inl ?_⟩
          rintro c ⟨hc1, hc2⟩
          have hs1 : (s - 1) * (b - a) ≤ 0 := by linarith
          have hs2 : s - 1 ≤ 0 := by
            by_contra hcon
            have := mul_pos (not_le.mp hcon) (sub_pos.mpr hab)
            linarith
          nlinarith [mul_nonneg (sub_nonneg.mpr hc1) (neg_nonneg.mpr hs2)]
      · rcases le_total a (s * a + t) with hA | hA
        · refine ⟨a, (a + b) / 2, le_rfl, by linarith, by linarith, Or.inr ?_⟩
          rintro c ⟨hc1, hc2⟩
          nlinarith [mul_nonneg (sub_nonneg.mpr hc1) (sub_nonneg.mpr hm),
            mul_nonneg (sub_nonneg.mpr hc2) (sub_nonneg.mpr hA)]
        · refine ⟨(a + b) / 2, b, by linarith, by linarith, le_rfl, Or.inr ?_⟩
          rintro c ⟨hc1, hc2⟩
          have hs1 : 0 ≤ (s - 1) * (b - a) := by linarith
          have hs2 : 0 ≤ s - 1 := by
            by_contra hcon
            have := mul_pos (neg_pos.mpr (not_le.mp hcon)) (sub_pos.mpr hab)
            linarith
          nlinarith [mul_nonneg (sub_nonneg.mpr hc1) hs2]
    rcases hsign with hsign | hsign
    · refine ⟨a', b', -(1 - lam (n₀ + 1 + k + 1)) * s,
        lam (n₀ + 1 + k + 1) - (1 - lam (n₀ + 1 + k + 1)) * t, by linarith, hab', by linarith,
        mul_ne_zero (neg_ne_zero.mpr hl) hs, fun c hc => ?_⟩
      rw [hstep, hy c ⟨by linarith [hc.1], by linarith [hc.2]⟩, min_eq_left (hsign c hc)]
      ring
    · refine ⟨a', b', -(1 - lam (n₀ + 1 + k + 1)), lam (n₀ + 1 + k + 1), by linarith, hab',
        by linarith, neg_ne_zero.mpr hl, fun c hc => ?_⟩
      rw [hstep, hy c ⟨by linarith [hc.1], by linarith [hc.2]⟩, min_eq_right (hsign c hc)]
      ring

theorem fails_of_summable {lam : ℕ → ℝ} (hlam : ∀ n, lam n ∈ Icc (0 : ℝ) 1)
    (hs : Summable lam) : Fails ℝ lam := by
  by_contra hF
  have hconv : ∀ c ∈ Icc (1 / 2 : ℝ) 1, Tendsto (yit lam c) atTop (𝓝 0) := fun c hc =>
    (fails_or_yit_tendsto hc).resolve_left hF
  -- restart index
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    (hs.tendsto_atTop_zero.eventually (gt_mem_nhds (zero_lt_one)))
  obtain ⟨n₀, h1, hlt⟩ := exists_restart hlam M fun n hn => hM n hn.le
  -- partial sums
  set S : ℕ → ℝ := fun n => ∑ i ∈ Finset.range (n + 1), lam i with hS
  have hSsucc : ∀ n, S (n + 1) = S n + lam (n + 1) := fun n => Finset.sum_range_succ _ _
  have hSmono : Monotone S := monotone_nat_of_le_succ fun n => by
    rw [hSsucc]; linarith [(hlam (n + 1)).1]
  have hSle : ∀ n, S n ≤ ∑' i, lam i := fun n =>
    hs.sum_le_tsum _ fun i _ => (hlam i).1
  have hSlim : Tendsto S atTop (𝓝 (∑' i, lam i)) :=
    hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (hSlim.eventually (lt_mem_nhds (show ∑' i, lam i - 1 / 16 < ∑' i, lam i by linarith)))
  set N := n₀ + 1 + N₀ with hN
  have htail : ∀ k, S (N + k) - S N ≤ 1 / 16 := fun k => by
    have := hN₀ N (by omega)
    linarith [hSle (N + k)]
  -- uniform smallness
  have hsmall : ∀ c ∈ Icc (1 / 2 : ℝ) 1, ∀ k, |yit lam c (N + k)| < 1 / 4 := by
    intro c hc k
    by_contra hbig
    rw [not_lt] at hbig
    have hge : ∀ i, 1 / 4 - 2 * (S (N + k + i) - S (N + k)) ≤ |yit lam c (N + k + i)| := by
      intro i
      induction i with
      | zero => simpa using hbig
      | succ i ih =>
        have hy := yit_mem hlam hc (N + k + i)
        obtain ⟨hl0, hl1⟩ := hlam (N + k + i + 1)
        have hm : min |yit lam c (N + k + i)| (1 / 2) ≤ |min (yit lam c (N + k + i)) c| := by
          rcases le_total (yit lam c (N + k + i)) c with h | h
          · rw [min_eq_left h]; exact min_le_left _ _
          · rw [min_eq_right h, abs_of_nonneg (show 0 ≤ c by linarith [hc.1])]
            exact (min_le_right _ _).trans hc.1
        have hm1 : |min (yit lam c (N + k + i)) c| ≤ 1 := by
          rw [abs_le]
          exact ⟨le_min hy.1 (by linarith [hc.1]), (min_le_left _ _).trans hy.2⟩
        have hS1 : S (N + k + (i + 1)) = S (N + k + i) + lam (N + k + i + 1) := hSsucc _
        have hSge : S (N + k) ≤ S (N + k + i) := hSmono (by omega)
        have hq : 1 / 4 - 2 * (S (N + k + i) - S (N + k)) ≤
            min |yit lam c (N + k + i)| (1 / 2) := le_min ih (by linarith)
        have hval : yit lam c (N + k + (i + 1)) = lam (N + k + i + 1) -
            (1 - lam (N + k + i + 1)) * min (yit lam c (N + k + i)) c := rfl
        rw [hval, hS1]
        set m := min (yit lam c (N + k + i)) c
        set l := lam (N + k + i + 1)
        have e1 : |m| - |l + l * m| ≤ |l - (1 - l) * m| := by
          have := abs_sub_abs_le_abs_sub m (l + l * m)
          rwa [show m - (l + l * m) = -(l - (1 - l) * m) by ring, abs_neg] at this
        have e2 : |l + l * m| ≤ 2 * l := by
          calc |l + l * m| = |l * (1 + m)| := by ring_nf
            _ = l * |1 + m| := by rw [abs_mul, abs_of_nonneg hl0]
            _ ≤ l * 2 := by
              refine mul_le_mul_of_nonneg_left ?_ hl0
              calc |1 + m| ≤ |1| + |m| := abs_add_le _ _
                _ ≤ 2 := by rw [abs_one]; linarith
            _ = 2 * l := by ring
        linarith
    have hlim : Tendsto (fun i => |yit lam c (N + k + i)|) atTop (𝓝 0) := by
      have := ((hconv c hc).comp (tendsto_add_atTop_nat (N + k))).abs
      simpa [Function.comp_def, add_comm, add_left_comm] using this
    have : (1 / 8 : ℝ) ≤ 0 := ge_of_tendsto' hlim fun i => by
      have h2 := htail (k + i)
      have h3 : S N ≤ S (N + k) := hSmono (by omega)
      rw [← add_assoc] at h2
      linarith [hge i]
    norm_num at this
  -- two truncation levels with different iterates
  obtain ⟨a, b, s, t, ha, hab, hb, hs0, hy⟩ := exists_slope n₀ h1 hlt N₀
  have hac : a ∈ Icc (1 / 2 : ℝ) 1 := ⟨ha, by linarith⟩
  have hbc : b ∈ Icc (1 / 2 : ℝ) 1 := ⟨by linarith, hb⟩
  have hdN : yit lam a N - yit lam b N = s * (a - b) := by
    rw [hy a ⟨le_rfl, hab.le⟩, hy b ⟨hab.le, le_rfl⟩]; ring
  have hdpos : 0 < |yit lam a N - yit lam b N| := by
    rw [hdN]
    exact abs_pos.mpr (mul_ne_zero hs0 (by intro h; linarith))
  have hd : ∀ k, |yit lam a N - yit lam b N| * (1 - (S (N + k) - S N)) ≤
      |yit lam a (N + k) - yit lam b (N + k)| := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨hl0, hl1⟩ := hlam (N + k + 1)
      have hma : min (yit lam a (N + k)) a = yit lam a (N + k) :=
        min_eq_left (by linarith [(abs_lt.mp (hsmall a hac k)).2])
      have hmb : min (yit lam b (N + k)) b = yit lam b (N + k) :=
        min_eq_left (by linarith [(abs_lt.mp (hsmall b hbc k)).2])
      have hva : yit lam a (N + (k + 1)) = lam (N + k + 1) -
          (1 - lam (N + k + 1)) * min (yit lam a (N + k)) a := rfl
      have hvb : yit lam b (N + (k + 1)) = lam (N + k + 1) -
          (1 - lam (N + k + 1)) * min (yit lam b (N + k)) b := rfl
      have hS1 : S (N + (k + 1)) = S (N + k) + lam (N + k + 1) := hSsucc _
      have hSge : S N ≤ S (N + k) := hSmono (by omega)
      rw [hva, hvb, hma, hmb, hS1,
        show lam (N + k + 1) - (1 - lam (N + k + 1)) * yit lam a (N + k) -
          (lam (N + k + 1) - (1 - lam (N + k + 1)) * yit lam b (N + k)) =
          -((1 - lam (N + k + 1)) * (yit lam a (N + k) - yit lam b (N + k))) by ring,
        abs_neg, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - lam (N + k + 1))]
      have hmul := mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ 1 - lam (N + k + 1))
      refine le_trans ?_ hmul
      have hD := hdpos.le
      nlinarith [mul_nonneg hD (mul_nonneg hl0 (sub_nonneg.mpr hSge))]
  have hlim : Tendsto (fun k => |yit lam a (N + k) - yit lam b (N + k)|) atTop (𝓝 0) := by
    have := (((hconv a hac).sub (hconv b hbc)).comp (tendsto_add_atTop_nat N)).abs
    simpa [Function.comp_def, add_comm] using this
  have : |yit lam a N - yit lam b N| * (15 / 16) ≤ 0 := ge_of_tendsto' hlim fun k => by
    refine le_trans ?_ (hd k)
    exact mul_le_mul_of_nonneg_left (by linarith [htail k]) hdpos.le
  linarith

/-! ## Divergent sequences tending to zero: an oscillating retraction of a triangle -/

/-- The scalar recursion that drives the iteration on the triangle. -/
def bit (lam : ℕ → ℝ) (f : ℝ → ℝ) : ℕ → ℝ
  | 0 => f 1
  | n + 1 => (1 - lam (n + 1)) * bit lam f n + f (lam (n + 1))

section Bit

variable {lam : ℕ → ℝ} (hlam : ∀ n, lam n ∈ Icc (0 : ℝ) 1)
include hlam

theorem bit_mono {f g : ℝ → ℝ} (hfg : ∀ r ∈ Icc (0 : ℝ) 1, f r ≤ g r) (n : ℕ) :
    bit lam f n ≤ bit lam g n := by
  induction n with
  | zero => exact hfg 1 (by simp)
  | succ n ih =>
    have h1 := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (hlam (n + 1)).2)
    have h2 := hfg _ (hlam (n + 1))
    simp only [bit]
    linarith

theorem bit_one_le (n : ℕ) : bit lam (fun _ => 1) n ≤ n + 1 := by
  induction n with
  | zero => simp [bit]
  | succ n ih =>
    obtain ⟨h0, h1⟩ := hlam (n + 1)
    simp only [bit]
    push_cast
    nlinarith [mul_nonneg h0 (by positivity : (0 : ℝ) ≤ n + 1),
      mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr h1)]

omit hlam in
theorem bit_comb (a b c : ℝ) (f g h : ℝ → ℝ) (n : ℕ) :
    bit lam (fun r => a * f r + b * g r + c * h r) n =
      a * bit lam f n + b * bit lam g n + c * bit lam h n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [bit, ih]; ring

omit hlam in
theorem bit_id (n : ℕ) : bit lam (fun r => r) n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [bit, ih]; ring

theorem bit_cut_tendsto (h0 : Tendsto lam atTop (𝓝 0)) (hdiv : ¬ Summable lam) {c : ℝ}
    (hc : 0 < c) : Tendsto (bit lam (fun r => max (r - c) 0)) atTop (𝓝 0) := by
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (h0.eventually (gt_mem_nhds hc))
  set B := bit lam (fun r => max (r - c) 0) with hB
  set S : ℕ → ℝ := fun n => ∑ i ∈ Finset.range (n + 1), lam i with hS
  have hSsucc : ∀ n, S (n + 1) = S n + lam (n + 1) := fun n => Finset.sum_range_succ _ _
  have hSlim : Tendsto S atTop atTop :=
    ((not_summable_iff_tendsto_nat_atTop_of_nonneg fun n => (hlam n).1).mp hdiv).comp
      (tendsto_add_atTop_nat 1)
  have hBnn : ∀ n, 0 ≤ B n := by
    intro n
    induction n with
    | zero => exact le_max_right _ _
    | succ n ih =>
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr (hlam (n + 1)).2) ih) (le_max_right _ _)
  have hle : ∀ n, J ≤ n → B n ≤ B J * Real.exp (S J - S n) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      have hz : max (lam (n + 1) - c) 0 = 0 :=
        max_eq_right (by linarith [hJ (n + 1) (by omega)])
      have e1 : B (n + 1) = (1 - lam (n + 1)) * B n := by
        change (1 - lam (n + 1)) * B n + max (lam (n + 1) - c) 0 = _
        rw [hz, add_zero]
      have e2 : Real.exp (S J - S (n + 1)) =
          Real.exp (-lam (n + 1)) * Real.exp (S J - S n) := by
        rw [← Real.exp_add, hSsucc]; ring_nf
      rw [e1, e2]
      calc (1 - lam (n + 1)) * B n ≤ Real.exp (-lam (n + 1)) * B n :=
            mul_le_mul_of_nonneg_right (Real.one_sub_le_exp_neg _) (hBnn n)
        _ ≤ Real.exp (-lam (n + 1)) * (B J * Real.exp (S J - S n)) :=
            mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
        _ = B J * (Real.exp (-lam (n + 1)) * Real.exp (S J - S n)) := by ring
  have hexp : Tendsto (fun n => B J * Real.exp (S J - S n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => S J - S n) atTop atBot :=
      tendsto_atBot_add_const_left _ (S J) (tendsto_neg_atTop_atBot.comp hSlim)
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (B J)
  exact squeeze_zero' (Eventually.of_forall hBnn) (eventually_atTop.mpr ⟨J, hle⟩) hexp

/-- Thresholds `c j ↓ 0` and times `m j → ∞` such that at time `m j` the recursion only sees values
between `c (j + 1)` and `c j`. -/
theorem exists_scales (h0 : Tendsto lam atTop (𝓝 0)) (hdiv : ¬ Summable lam) :
    ∃ (c : ℕ → ℝ) (m : ℕ → ℕ), (∀ j, 0 < c j) ∧ (∀ j, c (j + 1) ≤ c j) ∧ (∀ j, j ≤ m j) ∧
      (∀ j, bit lam (fun r => max (r - c j) 0) (m j) ≤ 1 / 10) ∧
      (∀ j, c (j + 1) * (m j + 1) ≤ 1 / 10) := by
  have hex : ∀ (c : {c : ℝ // 0 < c}) (j : ℕ),
      ∃ n, j ≤ n ∧ bit lam (fun r => max (r - c.1) 0) n ≤ 1 / 10 := by
    intro c j
    have h1 := (bit_cut_tendsto hlam h0 hdiv c.2).eventually
      (gt_mem_nhds (show (0 : ℝ) < 1 / 10 by norm_num))
    obtain ⟨n, hn, hjn⟩ := (h1.and (eventually_ge_atTop j)).exists
    exact ⟨n, hjn, hn.le⟩
  choose N hNge hNle using hex
  let c : ℕ → {c : ℝ // 0 < c} := fun j => Nat.rec (⟨1, one_pos⟩ : {c : ℝ // 0 < c})
    (fun j x => ⟨min x.1 (1 / (10 * (N x j + 1))), lt_min x.2 (by positivity)⟩) j
  have hc : ∀ j, (c (j + 1)).1 = min (c j).1 (1 / (10 * ((N (c j) j : ℕ) + 1))) := fun _ => rfl
  refine ⟨fun j => (c j).1, fun j => N (c j) j, fun j => (c j).2, fun j => ?_,
    fun j => hNge _ _, fun j => hNle _ _, fun j => ?_⟩
  · change (c (j + 1)).1 ≤ (c j).1
    rw [hc]; exact min_le_left _ _
  · change (c (j + 1)).1 * _ ≤ _
    rw [hc]
    have hpos : (0 : ℝ) < (N (c j) j : ℝ) + 1 := by positivity
    calc min (c j).1 (1 / (10 * ((N (c j) j : ℝ) + 1))) * ((N (c j) j : ℝ) + 1)
        ≤ 1 / (10 * ((N (c j) j : ℝ) + 1)) * ((N (c j) j : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hpos.le
      _ = 1 / 10 := by field_simp

/-- A monotone 1-Lipschitz profile `h` for which the recursion oscillates. -/
theorem exists_profile (h0 : Tendsto lam atTop (𝓝 0)) (hdiv : ¬ Summable lam) :
    ∃ h : ℝ → ℝ, (∀ r, 0 ≤ h r) ∧ (∀ r, 0 ≤ r → h r ≤ r) ∧
      (∀ r s, r ≤ s → h r ≤ h s ∧ h s - h r ≤ s - r) ∧
      ¬ ∃ L, Tendsto (bit lam h) atTop (𝓝 L) := by
  obtain ⟨c, m, hc0, hcs, hm, hcut, hsmall⟩ := exists_scales hlam h0 hdiv
  have hanti : Antitone c := antitone_nat_of_succ_le hcs
  set A : Set ℝ := ⋃ k : ℕ, Ioc (c (2 * k + 1)) (c (2 * k)) with hA
  set h : ℝ → ℝ := fun r => MeasureTheory.volume.real (A ∩ Ioc 0 r) with hh
  have hfin : ∀ r, MeasureTheory.volume (A ∩ Ioc 0 r) ≠ ⊤ := fun r =>
    ((MeasureTheory.measure_mono inter_subset_right).trans_lt measure_Ioc_lt_top).ne
  have hstep : ∀ r s, r ≤ s → h r ≤ h s ∧ h s - h r ≤ s - r := by
    intro r s hrs
    refine ⟨MeasureTheory.measureReal_mono
      (inter_subset_inter_right _ (Ioc_subset_Ioc_right hrs)) (hfin s), ?_⟩
    have hsub : A ∩ Ioc 0 s ⊆ (A ∩ Ioc 0 r) ∪ Ioc r s := by
      rintro x ⟨hxA, hx0, hxs⟩
      rcases le_or_gt x r with hxr | hxr
      · exact Or.inl ⟨hxA, hx0, hxr⟩
      · exact Or.inr ⟨hxr, hxs⟩
    have h1 : h s ≤ h r + MeasureTheory.volume.real (Ioc r s) :=
      (MeasureTheory.measureReal_mono hsub
        (MeasureTheory.measure_union_ne_top (hfin r) measure_Ioc_lt_top.ne)).trans
        (MeasureTheory.measureReal_union_le _ _)
    rw [Real.volume_real_Ioc_of_le hrs] at h1
    linarith
  have hlow : ∀ k r, 0 ≤ r → min r (c (2 * k)) - c (2 * k + 1) ≤ h r := by
    intro k r hr
    rcases le_total (min r (c (2 * k))) (c (2 * k + 1)) with hle | hle
    · exact (sub_nonpos.mpr hle).trans MeasureTheory.measureReal_nonneg
    · rw [← Real.volume_real_Ioc_of_le hle]
      refine MeasureTheory.measureReal_mono ?_ (hfin r)
      rintro x ⟨hx1, hx2⟩
      exact ⟨mem_iUnion.mpr ⟨k, hx1, hx2.trans (min_le_right _ _)⟩, (hc0 _).trans hx1,
        hx2.trans (min_le_left _ _)⟩
  have hupp : ∀ k r, h r ≤ c (2 * k + 2) + max (r - c (2 * k + 1)) 0 := by
    intro k r
    have hsub : A ∩ Ioc 0 r ⊆ Ioc 0 (c (2 * k + 2)) ∪ Ioc (c (2 * k + 1)) (max r (c (2 * k + 1))) := by
      rintro x ⟨hxA, hx0, hxr⟩
      obtain ⟨i, hi1, hi2⟩ := mem_iUnion.mp hxA
      rcases Nat.lt_or_ge k i with hki | hki
      · exact Or.inl ⟨hx0, hi2.trans (hanti (by omega))⟩
      · exact Or.inr ⟨(hanti (by omega)).trans_lt hi1, hxr.trans (le_max_left _ _)⟩
    have h1 := (MeasureTheory.measureReal_mono hsub
        (MeasureTheory.measure_union_ne_top measure_Ioc_lt_top.ne measure_Ioc_lt_top.ne)).trans
        (MeasureTheory.measureReal_union_le (μ := MeasureTheory.volume) _ _)
    rw [Real.volume_real_Ioc_of_le (hc0 _).le, Real.volume_real_Ioc_of_le (le_max_right _ _),
      sub_zero] at h1
    refine h1.trans (add_le_add le_rfl ?_)
    rcases le_total r (c (2 * k + 1)) with hr | hr
    · rw [max_eq_right hr, sub_self]; exact le_max_right _ _
    · rw [max_eq_left hr]; exact le_max_left _ _
  refine ⟨h, fun r => MeasureTheory.measureReal_nonneg, fun r hr => ?_, hstep, ?_⟩
  · have := (hstep 0 r hr).2
    have h00 : h 0 = 0 := by simp [hh]
    linarith
  · rintro ⟨L, hL⟩
    have hone : ∀ j, c (j + 1) * bit lam (fun _ => 1) (m j) ≤ 1 / 10 := fun j =>
      (mul_le_mul_of_nonneg_left (bit_one_le hlam (m j)) (hc0 _).le).trans (hsmall j)
    have hmt : Tendsto m atTop atTop := tendsto_atTop_mono hm tendsto_id
    have heven : ∀ k, (4 / 5 : ℝ) ≤ bit lam h (m (2 * k)) := by
      intro k
      have h1 : bit lam (fun r => 1 * r + (-1) * max (r - c (2 * k)) 0 + (-c (2 * k + 1)) * 1)
          (m (2 * k)) ≤ bit lam h (m (2 * k)) := by
        refine bit_mono hlam (fun r hr => ?_) _
        refine le_trans (le_of_eq ?_) (hlow k r hr.1)
        rcases le_total r (c (2 * k)) with hrc | hrc
        · rw [max_eq_right (by linarith), min_eq_left hrc]; ring
        · rw [max_eq_left (by linarith), min_eq_right hrc]; ring
      rw [bit_comb 1 (-1) (-c (2 * k + 1)) (fun r => r) (fun r => max (r - c (2 * k)) 0)
        (fun _ => 1), bit_id] at h1
      have h2 := hcut (2 * k)
      have h3 := hone (2 * k)
      linarith
    have hodd : ∀ k, bit lam h (m (2 * k + 1)) ≤ 1 / 5 := by
      intro k
      have h1 : bit lam h (m (2 * k + 1)) ≤
          bit lam (fun r => 0 * r + 1 * max (r - c (2 * k + 1)) 0 + c (2 * k + 2) * 1)
            (m (2 * k + 1)) := by
        refine bit_mono hlam (fun r _ => ?_) _
        have := hupp k r
        linarith
      rw [bit_comb 0 1 (c (2 * k + 2)) (fun r => r) (fun r => max (r - c (2 * k + 1)) 0)
        (fun _ => 1)] at h1
      have h2 := hcut (2 * k + 1)
      have h3 := hone (2 * k + 1)
      rw [show 2 * k + 1 + 1 = 2 * k + 2 by ring] at h3
      linarith
    have t1 : Tendsto (fun k : ℕ => m (2 * k)) atTop atTop :=
      hmt.comp (tendsto_atTop_mono (fun k => show k ≤ 2 * k by omega) tendsto_id)
    have t2 : Tendsto (fun k : ℕ => m (2 * k + 1)) atTop atTop :=
      hmt.comp (tendsto_atTop_mono (fun k => show k ≤ 2 * k + 1 by omega) tendsto_id)
    have g1 : (4 / 5 : ℝ) ≤ L := ge_of_tendsto' (hL.comp t1) heven
    have g2 : L ≤ 1 / 5 := le_of_tendsto' (hL.comp t2) hodd
    linarith

end Bit

/-- The triangle `a, b ≥ 0`, `a + b ≤ 1`. -/
def triangle : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}

/-- The retraction of the triangle onto its hypotenuse with profile `h`. -/
def retract (h : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 + ((1 - p.1 - p.2) - h (1 - p.1 - p.2)), p.2 + h (1 - p.1 - p.2))

theorem convex_triangle : Convex ℝ triangle := by
  rintro ⟨a, b⟩ ⟨ha, hb, hab⟩ ⟨a', b'⟩ ⟨ha', hb', hab'⟩ s t hs ht hst
  simp only at ha hb hab ha' hb' hab'
  refine ⟨?_, ?_, ?_⟩ <;> simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  · positivity
  · positivity
  · nlinarith [mul_le_mul_of_nonneg_left hab hs, mul_le_mul_of_nonneg_left hab' ht]

theorem isCompact_triangle : IsCompact triangle := by
  have hcl : IsClosed triangle :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
  refine (isCompact_Icc (a := (0 : ℝ × ℝ)) (b := (1, 1))).of_isClosed_subset hcl ?_
  rintro ⟨a, b⟩ ⟨ha, hb, hab⟩
  simp only at ha hb hab
  exact ⟨⟨ha, hb⟩, ⟨by simp only; linarith, by simp only; linarith⟩⟩

theorem mapsTo_retract {h : ℝ → ℝ} (h0 : ∀ r, 0 ≤ h r) (h1 : ∀ r, 0 ≤ r → h r ≤ r) :
    MapsTo (retract h) triangle triangle := by
  rintro ⟨a, b⟩ ⟨ha, hb, hab⟩
  simp only at ha hb hab
  have e0 := h0 (1 - a - b)
  have e1 := h1 (1 - a - b) (by linarith)
  refine ⟨?_, ?_, ?_⟩ <;> simp only [retract] <;> linarith

theorem nonexpansive_retract {h : ℝ → ℝ}
    (hl : ∀ r s, r ≤ s → h r ≤ h s ∧ h s - h r ≤ s - r) (C : Set (ℝ × ℝ)) :
    NonexpansiveOn (retract h) C := by
  rintro ⟨a, b⟩ - ⟨a', b'⟩ -
  simp only [retract, Prod.mk_sub_mk, Prod.norm_mk, Real.norm_eq_abs]
  set r := 1 - a - b with hr
  set s := 1 - a' - b' with hs
  have key : |b + h r - (b' + h s)| ≤ max |a - a'| |b - b'| := by
    rw [abs_le]
    have m1 := le_max_left |a - a'| |b - b'|
    have m2 := le_max_right |a - a'| |b - b'|
    have a1 := le_abs_self (a - a')
    have a2 := neg_abs_le (a - a')
    have b1 := le_abs_self (b - b')
    have b2 := neg_abs_le (b - b')
    rcases le_total r s with h' | h'
    · obtain ⟨c1, c2⟩ := hl r s h'
      constructor <;> linarith
    · obtain ⟨c1, c2⟩ := hl s r h'
      constructor <;> linarith
  refine max_le ?_ key
  rw [show a + (r - h r) - (a' + (s - h s)) = -(b + h r - (b' + h s)) by rw [hr, hs]; ring, abs_neg]
  exact key

theorem fails_of_divergent {lam : ℕ → ℝ} (hlam : ∀ n, lam n ∈ Icc (0 : ℝ) 1)
    (h0 : Tendsto lam atTop (𝓝 0)) (hdiv : ¬ Summable lam) : Fails (ℝ × ℝ) lam := by
  obtain ⟨h, hnn, hle, hl, hosc⟩ := exists_profile hlam h0 hdiv
  have hzero : (0 : ℝ × ℝ) ∈ triangle := ⟨le_rfl, le_rfl, by simp⟩
  refine ⟨triangle, ⟨0, hzero⟩, convex_triangle, isCompact_triangle, retract h,
    mapsTo_retract hnn hle, nonexpansive_retract hl _, 0, hzero, ?_⟩
  rintro ⟨p, -, -, hlim⟩
  -- the images of the iterates on the hypotenuse
  have hT : ∀ n, retract h (halpern lam (retract h) 0 n) = (1 - bit lam h n, bit lam h n) := by
    intro n
    induction n with
    | zero => simp [halpern, retract, bit]
    | succ n ih =>
      have hx : halpern lam (retract h) 0 (n + 1) =
          ((1 - lam (n + 1)) * (1 - bit lam h n), (1 - lam (n + 1)) * bit lam h n) := by
        simp only [halpern, ih, smul_zero, zero_add, Prod.smul_mk, smul_eq_mul]
      rw [hx]
      simp only [retract, bit]
      rw [show 1 - (1 - lam (n + 1)) * (1 - bit lam h n) - (1 - lam (n + 1)) * bit lam h n =
        lam (n + 1) by ring]
      ext
      · simp only; ring
      · rfl
  have hx2 : ∀ n, (halpern lam (retract h) 0 (n + 1)).2 = (1 - lam (n + 1)) * bit lam h n := by
    intro n
    simp only [halpern, hT, smul_zero, zero_add, Prod.smul_mk, smul_eq_mul]
  have hbd : ∀ n, |bit lam h n| ≤ 1 := by
    intro n
    have h1 : 0 ≤ bit lam h n := by
      have := bit_mono hlam (f := fun r => 0 * r + 0 * r + 0 * r) (g := h)
        (fun r _ => by simpa using hnn r) n
      rw [bit_comb] at this
      linarith
    have h2 : bit lam h n ≤ 1 := by
      rw [← bit_id (lam := lam) n]
      exact bit_mono hlam (fun r hr => hle r hr.1) n
    rw [abs_of_nonneg h1]; exact h2
  have hlam1 : Tendsto (fun n => lam (n + 1)) atTop (𝓝 0) := h0.comp (tendsto_add_atTop_nat 1)
  have hprod : Tendsto (fun n => lam (n + 1) * bit lam h n) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) hlam1
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hlam (n + 1)).1]
    exact mul_le_of_le_one_right (hlam (n + 1)).1 (hbd n)
  refine hosc ⟨p.2, ?_⟩
  have h2 : Tendsto (fun n => (halpern lam (retract h) 0 (n + 1)).2) atTop (𝓝 p.2) :=
    ((continuous_snd.tendsto p).comp hlim).comp (tendsto_add_atTop_nat 1)
  have := h2.add hprod
  rw [add_zero] at this
  refine this.congr fun n => ?_
  rw [hx2]; ring

/-! ## The answer to Reich's problem -/

/-- The embedding of the line as the first axis of the plane with the maximum norm. -/
def axis : ℝ →ₗᵢ[ℝ] ℝ × ℝ where
  toLinearMap := LinearMap.inl ℝ ℝ ℝ
  norm_map' x := by simp [Prod.norm_def]

/-- In the plane with the maximum norm every sequence in `[0, 1]` fails. -/
theorem fails_plane {lam : ℕ → ℝ} (hlam : ∀ n, lam n ∈ Icc (0 : ℝ) 1) : Fails (ℝ × ℝ) lam := by
  by_cases h0 : Tendsto lam atTop (𝓝 0)
  · by_cases hs : Summable lam
    · exact (fails_of_summable hlam hs).map axis
    · exact fails_of_divergent hlam h0 hs
  · exact (fails_of_not_tendsto h0).map axis

/-- **Reich's problem has a negative answer in the plane with the maximum norm.** -/
theorem not_reichProblem_plane : ¬ ReichProblem (ℝ × ℝ) :=
  not_reichProblem_of_fails fun _ hlam => fails_plane hlam

/-- **Reich's problem has a negative answer in every Banach space that contains a linear isometric
copy of the plane with the maximum norm.** -/
theorem not_reichProblem_of_isometry {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (J : (ℝ × ℝ) →ₗᵢ[ℝ] X) : ¬ ReichProblem X :=
  not_reichProblem_of_fails fun _ hlam => (fails_plane hlam).map J

/-- The general form: it is not true that every Banach space has a good sequence. -/
theorem not_forall_reichProblem :
    ¬ ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X], ReichProblem X :=
  fun h => not_reichProblem_plane (h (ℝ × ℝ))

/-- Even the pair of conditions `λ_n → 0`, `∑ λ_n = ∞` gives no convergence in that plane: every
such sequence fails there. -/
theorem halpern_conditions_fail {lam : ℕ → ℝ} (hlam : ∀ n, lam n ∈ Icc (0 : ℝ) 1)
    (h0 : Tendsto lam atTop (𝓝 0)) (hdiv : ¬ Summable lam) : ¬ ∀ C : Set (ℝ × ℝ), C.Nonempty →
      Convex ℝ C → IsCompact C → ∀ T : ℝ × ℝ → ℝ × ℝ, MapsTo T C C → NonexpansiveOn T C →
        ∀ x ∈ C, ∃ p ∈ C, T p = p ∧ Tendsto (halpern lam T x) atTop (𝓝 p) := by
  intro hall
  obtain ⟨C, hne, hconv, hC, T, hT, hTn, x, hx, hbad⟩ := fails_of_divergent hlam h0 hdiv
  exact hbad (hall C hne hconv hC T hT hTn x hx)

/-- On the real line (which is `p`-uniformly smooth for every `1 < p ≤ 2`) the two classical
conditions cannot be dropped: a good sequence satisfies `λ_n → 0` and `∑ λ_n = ∞`. -/
theorem necessary_on_line {lam : ℕ → ℝ} (hlam : ∀ n, lam n ∈ Icc (0 : ℝ) 1)
    (hgood : ¬ Fails ℝ lam) : Tendsto lam atTop (𝓝 0) ∧ ¬ Summable lam :=
  ⟨by_contra fun h => hgood (fails_of_not_tendsto h), fun h => hgood (fails_of_summable hlam h)⟩


end HalpernReich
