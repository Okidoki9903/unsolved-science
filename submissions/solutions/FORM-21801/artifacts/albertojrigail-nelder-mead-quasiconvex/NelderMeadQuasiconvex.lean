import Mathlib.Analysis.Convex.Quasiconvex
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic

open Filter Topology

namespace NelderMeadQuasiconvex

/-!
# Sharp Resolution of Galántai's (2024) Quasiconvexity Open Question for the Nelder–Mead Algorithm

We resolve the convexity-relaxation open question in Aurél Galántai,
*"The Nelder–Mead Simplex Algorithm Is Sixty Years Old: New Convergence Results and Open Questions"*,
Algorithms 17(11), 523 (2024), for both Algorithm 1 (original Nelder–Mead) and
Algorithm 2 (ordered Nelder–Mead of Lagarias–Reeds–Wright–Wright):

1. **General-Dimension Worst-Vertex Convergence (`alg2_last_two_eq`, `alg1_top_two_eq`)**:
   In every dimension `n = d + 1 ≥ 1`, if `f : E → ℝ` (on a real Banach space `E`, e.g., `Fin n → ℝ`)
   is quasiconvex, upper semicontinuous, and bounded below, then the top two limiting vertex values
   agree (`f_n^* = f_{n+1}^*` for Algorithm 2; `f_{i_n}^* = f_{i_{n+1}}^*` for Algorithm 1).

2. **Complete 2D Convergence (`alg2_converges_R2`, `alg1_converges_R2`)**:
   For `n = 2` (a 3-vertex simplex in `ℝ²`, or any real Banach space), if `f` is quasiconvex,
   upper semicontinuous (in particular, continuous), and bounded below, then ALL three limiting
   vertex values agree (`f_1^* = f_2^* = f_3^*`), for both Algorithm 2 and Algorithm 1, with no
   convexity, bounded-level-set, or simplex non-degeneracy assumptions.

3. **Sharp Counterexamples Without Upper Semicontinuity**:
   - `counterexample_three_distinct_limits`: A quasiconvex, lower semicontinuous, coercive function
     on `ℝ²` (compact convex sublevel sets) with a non-degenerate initial simplex for which BOTH
     Algorithm 1 and Algorithm 2 yield `f_1^* = 0 < f_2^* = 1 < f_3^* = 2` (refuting Galántai's
     unqualified assertion that `f_2^* = f_3^*` holds for every quasiconvex function bounded below).
   - `counterexample_strictly_quasiconvex`: A strictly quasiconvex, lower semicontinuous, coercive
     function on `ℝ²` with a unique global minimizer and a non-degenerate initial simplex for which
     EVERY Algorithm 1 and Algorithm 2 trajectory yields `f_1^* = 0 < 1 = f_2^* = f_3^*`.
-/

/-! ## Part 1: Hexagonal Lyapunov Norm & 2-Simplex Tail Impossibility Lemma -/

section TwoSimplexTail

variable {E : Type*} [NormedAddCommGroup E]

/-- Hexagonal Lyapunov seminorm for the 2-simplex tail with best vertex translated to `0`. -/
noncomputable def hexNorm (u w : E) : ℝ :=
  max (max ‖u‖ ‖w‖) ‖u - w‖

lemma norm_fst_le_hexNorm (u w : E) : ‖u‖ ≤ hexNorm u w :=
  le_trans (le_max_left _ _) (le_max_left _ _)

lemma norm_snd_le_hexNorm (u w : E) : ‖w‖ ≤ hexNorm u w :=
  le_trans (le_max_right _ _) (le_max_left _ _)

lemma norm_sub_le_hexNorm (u w : E) : ‖u - w‖ ≤ hexNorm u w :=
  le_max_right _ _

lemma hexNorm_nonneg (u w : E) : 0 ≤ hexNorm u w :=
  le_trans (norm_nonneg u) (norm_fst_le_hexNorm u w)

lemma hexNorm_le_iff {u w : E} {c : ℝ} :
    hexNorm u w ≤ c ↔ ‖u‖ ≤ c ∧ ‖w‖ ≤ c ∧ ‖u - w‖ ≤ c := by
  simp [hexNorm, max_le_iff, and_assoc]

lemma hexNorm_lt_iff {u w : E} {c : ℝ} :
    hexNorm u w < c ↔ ‖u‖ < c ∧ ‖w‖ < c ∧ ‖u - w‖ < c := by
  simp [hexNorm, max_lt_iff, and_assoc]

lemma hexNorm_reflect (u w : E) : hexNorm (u - w) u = hexNorm u w := by
  have hsub : (u - w) - u = -w := by abel
  unfold hexNorm
  rw [hsub, norm_neg]
  exact le_antisymm
    (max_le (max_le (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
      (le_trans (le_max_right _ _) (le_max_left _ _)))
    (max_le (max_le (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _))
      (le_trans (le_max_left _ _) (le_max_left _ _)))

lemma hexNorm_swap (u w : E) : hexNorm w u = hexNorm u w := by
  unfold hexNorm
  rw [norm_sub_rev]
  congr 1
  exact max_comm _ _

variable [NormedSpace ℝ E]

lemma hexNorm_half (u w : E) :
    hexNorm ((1 / 2 : ℝ) • u) ((1 / 2 : ℝ) • w) = (1 / 2 : ℝ) * hexNorm u w := by
  have hsub : (1 / 2 : ℝ) • u - (1 / 2 : ℝ) • w = (1 / 2 : ℝ) • (u - w) := by
    rw [smul_sub]
  unfold hexNorm
  rw [hsub, norm_smul, norm_smul, norm_smul]
  have hhalf : ‖(1 / 2 : ℝ)‖ = 1 / 2 := by norm_num
  rw [hhalf]
  have h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  rw [← mul_max_of_nonneg _ _ h0, ← mul_max_of_nonneg _ _ h0]

lemma norm_inContract_le (u w : E) :
    ‖(1 / 4 : ℝ) • u + (1 / 2 : ℝ) • w‖ ≤ (3 / 4 : ℝ) * hexNorm u w := by
  have h1 := norm_fst_le_hexNorm u w
  have h2 := norm_snd_le_hexNorm u w
  calc ‖(1 / 4 : ℝ) • u + (1 / 2 : ℝ) • w‖
      ≤ ‖(1 / 4 : ℝ) • u‖ + ‖(1 / 2 : ℝ) • w‖ := norm_add_le _ _
    _ = (1 / 4 : ℝ) * ‖u‖ + (1 / 2 : ℝ) * ‖w‖ := by
        rw [norm_smul, norm_smul]; norm_num
    _ ≤ (1 / 4 : ℝ) * hexNorm u w + (1 / 2 : ℝ) * hexNorm u w := by linarith
    _ = (3 / 4 : ℝ) * hexNorm u w := by ring

lemma norm_outContract_le (u w : E) :
    ‖(3 / 4 : ℝ) • u - (1 / 2 : ℝ) • w‖ ≤ (3 / 4 : ℝ) * hexNorm u w := by
  have heq : (3 / 4 : ℝ) • u - (1 / 2 : ℝ) • w = (1 / 4 : ℝ) • u + (1 / 2 : ℝ) • (u - w) := by
    rw [smul_sub]
    module
  have h1 := norm_fst_le_hexNorm u w
  have h3 := norm_sub_le_hexNorm u w
  rw [heq]
  calc ‖(1 / 4 : ℝ) • u + (1 / 2 : ℝ) • (u - w)‖
      ≤ ‖(1 / 4 : ℝ) • u‖ + ‖(1 / 2 : ℝ) • (u - w)‖ := norm_add_le _ _
    _ = (1 / 4 : ℝ) * ‖u‖ + (1 / 2 : ℝ) * ‖u - w‖ := by
        rw [norm_smul, norm_smul]; norm_num
    _ ≤ (1 / 4 : ℝ) * hexNorm u w + (1 / 2 : ℝ) * hexNorm u w := by linarith
    _ = (3 / 4 : ℝ) * hexNorm u w := by ring

lemma sub_inContract (u w : E) :
    u - ((1 / 4 : ℝ) • u + (1 / 2 : ℝ) • w) = (3 / 4 : ℝ) • u - (1 / 2 : ℝ) • w := by
  module

lemma sub_outContract (u w : E) :
    u - ((3 / 4 : ℝ) • u - (1 / 2 : ℝ) • w) = (1 / 4 : ℝ) • u + (1 / 2 : ℝ) • w := by
  module

/-- Allowed tail transitions for `(u_k, w_k)` with `x₁ = 0` fixed. -/
inductive TailStep (f : E → ℝ) (u w u' w' : E) : Prop
  | reflect :
      f (u - w) < f u →
      u' = u - w → w' = u →
      TailStep f u w u' w'
  | out2 :
      f u ≤ f (u - w) → f (u - w) < f w →
      f ((3 / 4 : ℝ) • u - (1 / 2 : ℝ) • w) ≤ f (u - w) →
      u' = (3 / 4 : ℝ) • u - (1 / 2 : ℝ) • w → w' = u →
      TailStep f u w u' w'
  | out3 :
      f u ≤ f (u - w) → f (u - w) < f w →
      f ((3 / 4 : ℝ) • u - (1 / 2 : ℝ) • w) ≤ f (u - w) →
      u' = u → w' = (3 / 4 : ℝ) • u - (1 / 2 : ℝ) • w →
      TailStep f u w u' w'
  | in2 :
      f w ≤ f (u - w) →
      f ((1 / 4 : ℝ) • u + (1 / 2 : ℝ) • w) < f w →
      u' = (1 / 4 : ℝ) • u + (1 / 2 : ℝ) • w → w' = u →
      TailStep f u w u' w'
  | in3 :
      f w ≤ f (u - w) →
      f ((1 / 4 : ℝ) • u + (1 / 2 : ℝ) • w) < f w →
      u' = u → w' = (1 / 4 : ℝ) • u + (1 / 2 : ℝ) • w →
      TailStep f u w u' w'
  | shrink :
      ((u' = (1 / 2 : ℝ) • u ∧ w' = (1 / 2 : ℝ) • w) ∨
       (u' = (1 / 2 : ℝ) • w ∧ w' = (1 / 2 : ℝ) • u)) →
      TailStep f u w u' w'

lemma TailStep.hexNorm_le {f : E → ℝ} {u w u' w' : E} (h : TailStep f u w u' w') :
    hexNorm u' w' ≤ hexNorm u w := by
  have h0 : 0 ≤ hexNorm u w := hexNorm_nonneg u w
  cases h with
  | reflect _ hu' hw' =>
    rw [hu', hw', hexNorm_reflect]
  | out2 _ _ _ hu' hw' =>
    rw [hu', hw', hexNorm_swap, hexNorm_le_iff]
    refine ⟨norm_fst_le_hexNorm u w, ?_, ?_⟩
    · exact le_trans (norm_outContract_le u w) (by linarith)
    · rw [sub_outContract]; exact le_trans (norm_inContract_le u w) (by linarith)
  | out3 _ _ _ hu' hw' =>
    rw [hu', hw', hexNorm_le_iff]
    refine ⟨norm_fst_le_hexNorm u w, ?_, ?_⟩
    · exact le_trans (norm_outContract_le u w) (by linarith)
    · rw [sub_outContract]; exact le_trans (norm_inContract_le u w) (by linarith)
  | in2 _ _ hu' hw' =>
    rw [hu', hw', hexNorm_swap, hexNorm_le_iff]
    refine ⟨norm_fst_le_hexNorm u w, ?_, ?_⟩
    · exact le_trans (norm_inContract_le u w) (by linarith)
    · rw [sub_inContract]; exact le_trans (norm_outContract_le u w) (by linarith)
  | in3 _ _ hu' hw' =>
    rw [hu', hw', hexNorm_le_iff]
    refine ⟨norm_fst_le_hexNorm u w, ?_, ?_⟩
    · exact le_trans (norm_inContract_le u w) (by linarith)
    · rw [sub_inContract]; exact le_trans (norm_outContract_le u w) (by linarith)
  | shrink hshr =>
    rcases hshr with ⟨hu', hw'⟩ | ⟨hu', hw'⟩
    · rw [hu', hw', hexNorm_half]; linarith
    · rw [hu', hw', hexNorm_swap, hexNorm_half]; linarith

/-- Three-state `v`-dominated invariant for the 2-simplex tail automaton. -/
def Dominated (v : E) (Φ : ℝ) (u w : E) : Prop :=
  ((u = v ∨ u = -v) ∧ ‖w‖ < (6 / 7 : ℝ) * Φ ∧ ‖u - w‖ < (6 / 7 : ℝ) * Φ) ∨
  ((w = v ∨ w = -v) ∧ ‖u‖ < (6 / 7 : ℝ) * Φ ∧ ‖u - w‖ < (6 / 7 : ℝ) * Φ) ∨
  ((u - w = v ∨ u - w = -v) ∧ ‖u‖ < (6 / 7 : ℝ) * Φ ∧ ‖w‖ < (6 / 7 : ℝ) * Φ)

/-- Core 2-simplex tail impossibility lemma:
    If `f` is quasiconvex and upper semicontinuous at `0` with `f 0 < L`, then no
    tail sequence `(u_k, w_k)` with `L ≤ f (u_k) ≤ f (w_k)` and `f (u_k) → L` can exist. -/
theorem no_gap_two_simplex
    {f : E → ℝ} {L : ℝ} {u w : ℕ → E}
    (hqc : QuasiconvexOn ℝ Set.univ f)
    (husc : UpperSemicontinuousAt f 0)
    (hf0 : f 0 < L)
    (hL : ∀ k, L ≤ f (u k))
    (hle : ∀ k, f (u k) ≤ f (w k))
    (hlim : Tendsto (fun k => f (u k)) atTop (nhds L))
    (hstep : ∀ k, TailStep f (u k) (w k) (u (k + 1)) (w (k + 1))) :
    False := by
  have hnhds : ∀ᶠ x in nhds (0 : E), f x < L := husc L hf0
  rw [Metric.eventually_nhds_iff] at hnhds
  rcases hnhds with ⟨r, hr_pos, hr⟩
  have hnorm_u : ∀ k, r ≤ ‖u k‖ := by
    intro k
    by_contra hlt
    push Not at hlt
    have hfx : f (u k) < L := hr (by simpa [dist_zero_right] using hlt)
    linarith [hL k]
  let Φ : ℕ → ℝ := fun k => hexNorm (u k) (w k)
  have hΦ_ge_r : ∀ k, r ≤ Φ k := fun k => le_trans (hnorm_u k) (norm_fst_le_hexNorm _ _)
  have hΦ_anti : Antitone Φ := antitone_nat_of_succ_le (fun k => (hstep k).hexNorm_le)
  have hΦ_bdd : BddBelow (Set.range Φ) := ⟨r, by rintro _ ⟨k, rfl⟩; exact hΦ_ge_r k⟩
  let Φstar : ℝ := ⨅ k, Φ k
  have hΦ_tendsto : Tendsto Φ atTop (nhds Φstar) := tendsto_atTop_ciInf hΦ_anti hΦ_bdd
  have hΦstar_ge_r : r ≤ Φstar := le_ciInf hΦ_ge_r
  have hΦstar_pos : 0 < Φstar := lt_of_lt_of_le hr_pos hΦstar_ge_r
  have hΦstar_le : ∀ k, Φstar ≤ Φ k := fun k => ciInf_le hΦ_bdd k
  have hΦ_ev : ∀ᶠ k in atTop, Φ k < (8 / 7 : ℝ) * Φstar :=
    hΦ_tendsto.eventually (Iio_mem_nhds (by linarith))
  rw [eventually_atTop] at hΦ_ev
  rcases hΦ_ev with ⟨K₁, hK₁⟩
  have hno_shrink : ∀ k ≥ K₁, ¬ ((u (k + 1) = (1 / 2 : ℝ) • u k ∧ w (k + 1) = (1 / 2 : ℝ) • w k) ∨
      (u (k + 1) = (1 / 2 : ℝ) • w k ∧ w (k + 1) = (1 / 2 : ℝ) • u k)) := by
    intro k hk hshr
    have hhalf : Φ (k + 1) = (1 / 2 : ℝ) * Φ k := by
      rcases hshr with ⟨hu', hw'⟩ | ⟨hu', hw'⟩
      · simp only [Φ, hu', hw', hexNorm_half]
      · simp only [Φ, hu', hw', hexNorm_swap, hexNorm_half]
    have h1 := hΦstar_le (k + 1)
    have h2 := hK₁ k hk
    linarith
  have hnot_both_L : ∀ k ≥ K₁, ¬ (f (u k) = L ∧ f (w k) = L) := by
    intro k hk ⟨hfu, hfw⟩
    cases hstep k with
    | reflect hlt hu' _ =>
      have := hL (k + 1); rw [hu'] at this; linarith
    | out2 h1 h2 _ _ _ => linarith
    | out3 h1 h2 _ _ _ => linarith
    | in2 _ hlt hu' _ =>
      have := hL (k + 1); rw [hu'] at this; linarith
    | in3 _ hlt _ hw' =>
      have := le_trans (hL (k + 1)) (hle (k + 1)); rw [hw'] at this; linarith
    | shrink hshr => exact hno_shrink k hk hshr
  let isContract (k : ℕ) : Prop :=
    ((u (k + 1) = (3 / 4 : ℝ) • u k - (1 / 2 : ℝ) • w k ∧ w (k + 1) = u k) ∨
     (u (k + 1) = u k ∧ w (k + 1) = (3 / 4 : ℝ) • u k - (1 / 2 : ℝ) • w k) ∨
     (u (k + 1) = (1 / 4 : ℝ) • u k + (1 / 2 : ℝ) • w k ∧ w (k + 1) = u k) ∨
     (u (k + 1) = u k ∧ w (k + 1) = (1 / 4 : ℝ) • u k + (1 / 2 : ℝ) • w k))
  have hstep_cases : ∀ k ≥ K₁,
      (f (u k - w k) < f (u k) ∧ u (k + 1) = u k - w k ∧ w (k + 1) = u k) ∨ isContract k := by
    intro k hk
    cases hstep k with
    | reflect hlt hu' hw' => exact Or.inl ⟨hlt, hu', hw'⟩
    | out2 _ _ _ hu' hw' => exact Or.inr (Or.inl ⟨hu', hw'⟩)
    | out3 _ _ _ hu' hw' => exact Or.inr (Or.inr (Or.inl ⟨hu', hw'⟩))
    | in2 _ _ hu' hw' => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hu', hw'⟩)))
    | in3 _ _ hu' hw' => exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hu', hw'⟩)))
    | shrink hshr => exact (hno_shrink k hk hshr).elim
  have hexists_contract : ∀ m ≥ K₁, ∃ k ≥ m, isContract k := by
    intro m hm
    by_contra hall
    push Not at hall
    have href : ∀ j, f (u (m + j) - w (m + j)) < f (u (m + j)) ∧
        u (m + j + 1) = u (m + j) - w (m + j) ∧ w (m + j + 1) = u (m + j) := by
      intro j
      rcases hstep_cases (m + j) (by omega) with h | hc
      · exact h
      · exact (hall (m + j) (by omega) hc).elim
    have hdec : ∀ j, f (u (m + j + 1)) + f (w (m + j + 1)) < f (u (m + j)) + f (w (m + j)) := by
      intro j
      rcases href j with ⟨hlt, hu', hw'⟩
      rw [hu', hw']
      linarith [hle (m + j)]
    have hlt6 : f (u (m + 6)) + f (w (m + 6)) < f (u m) + f (w m) := by
      have h0 := hdec 0; have h1 := hdec 1; have h2 := hdec 2
      have h3 := hdec 3; have h4 := hdec 4; have h5 := hdec 5
      simp only [add_assoc, add_zero] at h0 h1 h2 h3 h4 h5
      linarith
    have h0 := (href 0).2; have h1 := (href 1).2; have h2 := (href 2).2
    have h3 := (href 3).2; have h4 := (href 4).2; have h5 := (href 5).2
    simp only [add_assoc, add_zero] at h0 h1 h2 h3 h4 h5
    have hu6 : u (m + 6) = u m := by
      rw [h5.1, h4.1, h4.2, h3.1, h3.2, h2.1, h2.2, h1.1, h1.2, h0.1, h0.2]; abel
    have hw6 : w (m + 6) = w m := by
      rw [h5.2, h4.1, h3.1, h3.2, h2.1, h2.2, h1.1, h1.2, h0.1, h0.2]; abel
    rw [hu6, hw6] at hlt6
    exact lt_irrefl _ hlt6
  rcases hexists_contract K₁ le_rfl with ⟨k₀, hk₀_ge, hk₀_c⟩
  set v : E := u k₀
  have hv_norm : ‖v‖ < (8 / 7 : ℝ) * Φstar :=
    lt_of_le_of_lt (norm_fst_le_hexNorm (u k₀) (w k₀)) (hK₁ k₀ hk₀_ge)
  have hcontract_land : ∀ k ≥ K₁, isContract k →
      ((u (k + 1) = u k ∧ ‖w (k + 1)‖ < (6 / 7 : ℝ) * Φstar ∧
          ‖u (k + 1) - w (k + 1)‖ < (6 / 7 : ℝ) * Φstar) ∨
       (w (k + 1) = u k ∧ ‖u (k + 1)‖ < (6 / 7 : ℝ) * Φstar ∧
          ‖u (k + 1) - w (k + 1)‖ < (6 / 7 : ℝ) * Φstar)) := by
    intro k hk hc
    have hΦk : Φ k < (8 / 7 : ℝ) * Φstar := hK₁ k hk
    have hin : ‖(1 / 4 : ℝ) • u k + (1 / 2 : ℝ) • w k‖ < (6 / 7 : ℝ) * Φstar := by
      have := norm_inContract_le (u k) (w k); linarith
    have hout : ‖(3 / 4 : ℝ) • u k - (1 / 2 : ℝ) • w k‖ < (6 / 7 : ℝ) * Φstar := by
      have := norm_outContract_le (u k) (w k); linarith
    rcases hc with ⟨hu', hw'⟩ | ⟨hu', hw'⟩ | ⟨hu', hw'⟩ | ⟨hu', hw'⟩
    · refine Or.inr ⟨hw', by rw [hu']; exact hout, ?_⟩
      rw [hu', hw', norm_sub_rev, sub_outContract]; exact hin
    · refine Or.inl ⟨hu', by rw [hw']; exact hout, ?_⟩
      rw [hu', hw', sub_outContract]; exact hin
    · refine Or.inr ⟨hw', by rw [hu']; exact hin, ?_⟩
      rw [hu', hw', norm_sub_rev, sub_inContract]; exact hout
    · refine Or.inl ⟨hu', by rw [hw']; exact hin, ?_⟩
      rw [hu', hw', sub_inContract]; exact hout
  have hdom_base : Dominated v Φstar (u (k₀ + 1)) (w (k₀ + 1)) := by
    rcases hcontract_land k₀ hk₀_ge hk₀_c with ⟨hu', h1, h2⟩ | ⟨hw', h1, h2⟩
    · exact Or.inl ⟨Or.inl hu', h1, h2⟩
    · exact Or.inr (Or.inl ⟨Or.inl hw', h1, h2⟩)
  have hno_contract_BC : ∀ k ≥ K₁,
      (((w k = v ∨ w k = -v) ∧ ‖u k‖ < (6 / 7 : ℝ) * Φstar ∧ ‖u k - w k‖ < (6 / 7 : ℝ) * Φstar) ∨
       ((u k - w k = v ∨ u k - w k = -v) ∧ ‖u k‖ < (6 / 7 : ℝ) * Φstar ∧ ‖w k‖ < (6 / 7 : ℝ) * Φstar)) →
      ¬ isContract k := by
    intro k hk hBC hc
    have hlt_all : ‖u k‖ < Φstar ∧
        ‖(1 / 4 : ℝ) • u k + (1 / 2 : ℝ) • w k‖ < Φstar ∧
        ‖(3 / 4 : ℝ) • u k - (1 / 2 : ℝ) • w k‖ < Φstar := by
      rcases hBC with ⟨hwv, hu_lt, hsub_lt⟩ | ⟨hsubv, hu_lt, hw_lt⟩
      · have hw_norm : ‖w k‖ < (8 / 7 : ℝ) * Φstar := by
          rcases hwv with h | h <;> rw [h]
          · exact hv_norm
          · rw [norm_neg]; exact hv_norm
        refine ⟨by linarith, ?_, ?_⟩
        · calc ‖(1 / 4 : ℝ) • u k + (1 / 2 : ℝ) • w k‖
              ≤ ‖(1 / 4 : ℝ) • u k‖ + ‖(1 / 2 : ℝ) • w k‖ := norm_add_le _ _
            _ = (1 / 4 : ℝ) * ‖u k‖ + (1 / 2 : ℝ) * ‖w k‖ := by
                rw [norm_smul, norm_smul]; norm_num
            _ < (1 / 4 : ℝ) * ((6 / 7 : ℝ) * Φstar) + (1 / 2 : ℝ) * ((8 / 7 : ℝ) * Φstar) := by
                linarith
            _ < Φstar := by linarith
        · have heq : (3 / 4 : ℝ) • u k - (1 / 2 : ℝ) • w k =
              (1 / 4 : ℝ) • u k + (1 / 2 : ℝ) • (u k - w k) := by rw [smul_sub]; module
          rw [heq]
          calc ‖(1 / 4 : ℝ) • u k + (1 / 2 : ℝ) • (u k - w k)‖
              ≤ ‖(1 / 4 : ℝ) • u k‖ + ‖(1 / 2 : ℝ) • (u k - w k)‖ := norm_add_le _ _
            _ = (1 / 4 : ℝ) * ‖u k‖ + (1 / 2 : ℝ) * ‖u k - w k‖ := by
                rw [norm_smul, norm_smul]; norm_num
            _ < (1 / 4 : ℝ) * ((6 / 7 : ℝ) * Φstar) + (1 / 2 : ℝ) * ((6 / 7 : ℝ) * Φstar) := by
                linarith
            _ < Φstar := by linarith
      · have hsub_norm : ‖u k - w k‖ < (8 / 7 : ℝ) * Φstar := by
          rcases hsubv with h | h <;> rw [h]
          · exact hv_norm
          · rw [norm_neg]; exact hv_norm
        refine ⟨by linarith, ?_, ?_⟩
        · calc ‖(1 / 4 : ℝ) • u k + (1 / 2 : ℝ) • w k‖
              ≤ ‖(1 / 4 : ℝ) • u k‖ + ‖(1 / 2 : ℝ) • w k‖ := norm_add_le _ _
            _ = (1 / 4 : ℝ) * ‖u k‖ + (1 / 2 : ℝ) * ‖w k‖ := by
                rw [norm_smul, norm_smul]; norm_num
            _ < (1 / 4 : ℝ) * ((6 / 7 : ℝ) * Φstar) + (1 / 2 : ℝ) * ((6 / 7 : ℝ) * Φstar) := by
                linarith
            _ < Φstar := by linarith
        · have heq : (3 / 4 : ℝ) • u k - (1 / 2 : ℝ) • w k =
              (1 / 4 : ℝ) • u k + (1 / 2 : ℝ) • (u k - w k) := by rw [smul_sub]; module
          rw [heq]
          calc ‖(1 / 4 : ℝ) • u k + (1 / 2 : ℝ) • (u k - w k)‖
              ≤ ‖(1 / 4 : ℝ) • u k‖ + ‖(1 / 2 : ℝ) • (u k - w k)‖ := norm_add_le _ _
            _ = (1 / 4 : ℝ) * ‖u k‖ + (1 / 2 : ℝ) * ‖u k - w k‖ := by
                rw [norm_smul, norm_smul]; norm_num
            _ < (1 / 4 : ℝ) * ((6 / 7 : ℝ) * Φstar) + (1 / 2 : ℝ) * ((8 / 7 : ℝ) * Φstar) := by
                linarith
            _ < Φstar := by linarith
    have hΦ_lt : Φ (k + 1) < Φstar := by
      rcases hlt_all with ⟨hu_lt, hin_lt, hout_lt⟩
      rcases hc with ⟨hu', hw'⟩ | ⟨hu', hw'⟩ | ⟨hu', hw'⟩ | ⟨hu', hw'⟩
      · simp only [Φ, hu', hw', hexNorm_swap, hexNorm_lt_iff, sub_outContract]
        exact ⟨hu_lt, hout_lt, hin_lt⟩
      · simp only [Φ, hu', hw', hexNorm_lt_iff, sub_outContract]
        exact ⟨hu_lt, hout_lt, hin_lt⟩
      · simp only [Φ, hu', hw', hexNorm_swap, hexNorm_lt_iff, sub_inContract]
        exact ⟨hu_lt, hin_lt, hout_lt⟩
      · simp only [Φ, hu', hw', hexNorm_lt_iff, sub_inContract]
        exact ⟨hu_lt, hin_lt, hout_lt⟩
    linarith [hΦstar_le (k + 1)]
  have hdom : ∀ m, Dominated v Φstar (u (k₀ + 1 + m)) (w (k₀ + 1 + m)) := by
    intro m
    induction m with
    | zero => exact hdom_base
    | succ m ih =>
      rw [← add_assoc]
      set k := k₀ + 1 + m
      have hk : k ≥ K₁ := by omega
      rcases ih with ⟨huv, hw_lt, hsub_lt⟩ | ⟨hwv, hu_lt, hsub_lt⟩ | ⟨hsubv, hu_lt, hw_lt⟩
      · rcases hstep_cases k hk with ⟨_, hu', hw'⟩ | hc
        · refine Or.inr (Or.inl ⟨by rw [hw']; exact huv, by rw [hu']; exact hsub_lt, ?_⟩)
          have h : u (k + 1) - w (k + 1) = -w k := by rw [hu', hw']; abel
          rw [h, norm_neg]; exact hw_lt
        · rcases hcontract_land k hk hc with ⟨hu', h1, h2⟩ | ⟨hw', h1, h2⟩
          · exact Or.inl ⟨by rw [hu']; exact huv, h1, h2⟩
          · exact Or.inr (Or.inl ⟨by rw [hw']; exact huv, h1, h2⟩)
      · rcases hstep_cases k hk with ⟨_, hu', hw'⟩ | hc
        · refine Or.inr (Or.inr ⟨?_, by rw [hu']; exact hsub_lt, by rw [hw']; exact hu_lt⟩)
          have h : u (k + 1) - w (k + 1) = -w k := by rw [hu', hw']; abel
          rw [h]
          rcases hwv with h1 | h1
          · exact Or.inr (by rw [h1])
          · exact Or.inl (by rw [h1, neg_neg])
        · exact (hno_contract_BC k hk (Or.inl ⟨hwv, hu_lt, hsub_lt⟩) hc).elim
      · rcases hstep_cases k hk with ⟨_, hu', hw'⟩ | hc
        · refine Or.inl ⟨by rw [hu']; exact hsubv, by rw [hw']; exact hu_lt, ?_⟩
          have h : u (k + 1) - w (k + 1) = -w k := by rw [hu', hw']; abel
          rw [h, norm_neg]; exact hw_lt
        · exact (hno_contract_BC k hk (Or.inr ⟨hsubv, hu_lt, hw_lt⟩) hc).elim
  have hcontract_pm : ∀ k ≥ k₀ + 1, isContract k → (u k = v ∨ u k = -v) := by
    intro k hk hc
    have hdk : Dominated v Φstar (u k) (w k) := by
      have := hdom (k - (k₀ + 1))
      rwa [show k₀ + 1 + (k - (k₀ + 1)) = k by omega] at this
    rcases hdk with ⟨huv, _, _⟩ | hB | hC
    · exact huv
    · exact (hno_contract_BC k (by omega) (Or.inl hB) hc).elim
    · exact (hno_contract_BC k (by omega) (Or.inr hC) hc).elim
  have hfreq_or : (∀ N, ∃ k ≥ N, u k = v) ∨ (∀ N, ∃ k ≥ N, u k = -v) := by
    by_contra hneither
    push Not at hneither
    rcases hneither with ⟨⟨N₁, hN₁⟩, ⟨N₂, hN₂⟩⟩
    rcases hexists_contract (max (max N₁ N₂) (k₀ + 1)) (by omega) with ⟨k, hk, hc⟩
    rcases hcontract_pm k (by omega) hc with hv1 | hv2
    · exact hN₁ k (by omega) hv1
    · exact hN₂ k (by omega) hv2
  obtain ⟨vstar, hvstar_inf⟩ : ∃ vstar : E, ∀ N, ∃ k ≥ N, u k = vstar := by
    rcases hfreq_or with h1 | h2
    · exact ⟨v, h1⟩
    · exact ⟨-v, h2⟩
  have hfvstar : f vstar = L := by
    by_contra hne
    have hdist_pos : 0 < |f vstar - L| := abs_pos.mpr (sub_ne_zero.mpr hne)
    have hev : ∀ᶠ k in atTop, |f (u k) - L| < |f vstar - L| := by
      have h := Metric.tendsto_atTop.mp hlim |f vstar - L| hdist_pos
      rcases h with ⟨N, hN⟩
      exact eventually_atTop.mpr ⟨N, fun k hk => by simpa [Real.dist_eq] using hN k hk⟩
    rw [eventually_atTop] at hev
    rcases hev with ⟨N, hN⟩
    rcases hvstar_inf N with ⟨k, hk, huk⟩
    have := hN k hk
    rw [huk] at this
    exact lt_irrefl _ this
  rcases hvstar_inf K₁ with ⟨k₁, hk₁_ge, hk₁_eq⟩
  have hlock : ∀ m, u (k₁ + m) = vstar ∧
      ‖w (k₁ + m) - (1 / 2 : ℝ) • vstar‖ = (1 / 2 : ℝ) ^ m * ‖w k₁ - (1 / 2 : ℝ) • vstar‖ := by
    intro m
    induction m with
    | zero => simp [hk₁_eq]
    | succ m ih =>
      rw [← add_assoc]
      rcases ih with ⟨hum, hwm⟩
      set k := k₁ + m
      have hk : k ≥ K₁ := by omega
      have hfu_eq : f (u k) = L := by rw [hum, hfvstar]
      cases hstep k with
      | reflect hlt hu' _ =>
        have := hL (k + 1); rw [hu'] at this; linarith
      | out2 _ _ _ _ hw' =>
        have h1 := hL (k + 1); have h2 := hle (k + 1); rw [hw'] at h2
        exact (hnot_both_L (k + 1) (by omega) ⟨by linarith, by rw [hw']; exact hfu_eq⟩).elim
      | in2 _ _ _ hw' =>
        have h1 := hL (k + 1); have h2 := hle (k + 1); rw [hw'] at h2
        exact (hnot_both_L (k + 1) (by omega) ⟨by linarith, by rw [hw']; exact hfu_eq⟩).elim
      | shrink hshr => exact (hno_shrink k hk hshr).elim
      | out3 _ _ _ hu' hw' =>
        refine ⟨by rw [hu', hum], ?_⟩
        have hsub : w (k + 1) - (1 / 2 : ℝ) • vstar =
            (-(1 / 2 : ℝ)) • (w k - (1 / 2 : ℝ) • vstar) := by
          rw [hw', hum]; module
        rw [hsub, norm_smul]
        have hhalf : ‖-(1 / 2 : ℝ)‖ = 1 / 2 := by norm_num
        rw [hhalf, hwm, pow_succ']
        ring
      | in3 _ _ hu' hw' =>
        refine ⟨by rw [hu', hum], ?_⟩
        have hsub : w (k + 1) - (1 / 2 : ℝ) • vstar =
            (1 / 2 : ℝ) • (w k - (1 / 2 : ℝ) • vstar) := by
          rw [hw', hum]; module
        rw [hsub, norm_smul]
        have hhalf : ‖(1 / 2 : ℝ)‖ = 1 / 2 := by norm_num
        rw [hhalf, hwm, pow_succ']
        ring
  have hpow : Tendsto (fun m : ℕ => (1 / 2 : ℝ) ^ m * ‖w k₁ - (1 / 2 : ℝ) • vstar‖)
      atTop (nhds (0 * ‖w k₁ - (1 / 2 : ℝ) • vstar‖)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const _
  rw [zero_mul] at hpow
  have hev_m : ∀ᶠ m in atTop,
      (1 / 2 : ℝ) ^ m * ‖w k₁ - (1 / 2 : ℝ) • vstar‖ < r / 2 :=
    hpow.eventually (Iio_mem_nhds (by linarith))
  rw [eventually_atTop] at hev_m
  rcases hev_m with ⟨m, hm⟩
  have hmlt := hm m le_rfl
  rcases hlock m with ⟨hum, hwm⟩
  set y : E := (2 : ℝ) • w (k₁ + m) - vstar
  have hy_norm : ‖y‖ < r := by
    have heq : y = (2 : ℝ) • (w (k₁ + m) - (1 / 2 : ℝ) • vstar) := by
      dsimp only [y]; module
    rw [heq, norm_smul]
    have h2 : ‖(2 : ℝ)‖ = 2 := by norm_num
    rw [h2, hwm]
    linarith
  have hfy : f y < L := hr (by simpa [dist_zero_right] using hy_norm)
  have hmid : (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • vstar = w (k₁ + m) := by
    dsimp only [y]; module
  have hfw_le : f (w (k₁ + m)) ≤ L := by
    rw [← hmid]
    have hq := (quasiconvexOn_iff_le_max.mp hqc).2 (Set.mem_univ y) (Set.mem_univ vstar)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [hfvstar] at hq
    exact le_trans hq (max_le (le_of_lt hfy) le_rfl)
  have hfw_ge : L ≤ f (w (k₁ + m)) := le_trans (hL (k₁ + m)) (hle (k₁ + m))
  exact hnot_both_L (k₁ + m) (by omega) ⟨by rw [hum, hfvstar], le_antisymm hfw_le hfw_ge⟩

end TwoSimplexTail

/-! ## Part 2: General-Dimension Worst-Vertex Tail Impossibility Lemma -/

section WorstVertexTail

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Centroid of `d + 1` points in `E`. -/
noncomputable def faceCentroid {d : ℕ} (g : Fin (d + 1) → E) : E :=
  (((d + 1 : ℕ) : ℝ)⁻¹) • ∑ i : Fin (d + 1), g i

lemma faceCentroid_mem_convexHull {d : ℕ} (g : Fin (d + 1) → E) :
    faceCentroid g ∈ convexHull ℝ (Set.range g) := by
  have hpos : (0 : ℝ) < (d + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos d)
  have hsum : ∑ _i : Fin (d + 1), (((d + 1 : ℕ) : ℝ)⁻¹) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ (ne_of_gt hpos)]
  have hmem := (convex_convexHull ℝ (Set.range g)).sum_mem
    (t := Finset.univ)
    (w := fun _ : Fin (d + 1) => (((d + 1 : ℕ) : ℝ)⁻¹))
    (z := g)
    (fun _ _ => inv_nonneg.mpr (le_of_lt hpos))
    hsum
    (fun i _ => subset_convexHull ℝ (Set.range g) ⟨i, rfl⟩)
  simpa [faceCentroid, Finset.smul_sum] using hmem

lemma norm_sub_faceCentroid_le {d : ℕ} (g : Fin (d + 1) → E) (D : ℝ)
    (hD : ∀ i j, ‖g i - g j‖ ≤ D) (i₀ : Fin (d + 1)) :
    ‖g i₀ - faceCentroid g‖ ≤ D := by
  have hpos : (0 : ℝ) < (d + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos d)
  have heq : g i₀ - faceCentroid g =
      (((d + 1 : ℕ) : ℝ)⁻¹) • ∑ j : Fin (d + 1), (g i₀ - g j) := by
    unfold faceCentroid
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ (ne_of_gt hpos), one_smul]
  rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
  calc (((d + 1 : ℕ) : ℝ)⁻¹) * ‖∑ j : Fin (d + 1), (g i₀ - g j)‖
      ≤ (((d + 1 : ℕ) : ℝ)⁻¹) * ∑ j : Fin (d + 1), ‖g i₀ - g j‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (le_of_lt hpos))
    _ ≤ (((d + 1 : ℕ) : ℝ)⁻¹) * ∑ _j : Fin (d + 1), D :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hD i₀ j)
          (inv_nonneg.mpr (le_of_lt hpos))
    _ = D := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hpos), one_mul]

lemma faceCentroid_shrink {d : ℕ} (g g' : Fin (d + 1) → E) (ℓ : Fin (d + 1))
    (σ : Equiv.Perm (Fin (d + 1))) (hg' : ∀ i, g' i = (1 / 2 : ℝ) • (g ℓ + g (σ i))) :
    faceCentroid g' = (1 / 2 : ℝ) • (g ℓ + faceCentroid g) := by
  unfold faceCentroid
  have hpos : (0 : ℝ) < (d + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos d)
  have hsum_perm : ∑ i : Fin (d + 1), g (σ i) = ∑ i : Fin (d + 1), g i :=
    Equiv.sum_comp σ g
  calc (((d + 1 : ℕ) : ℝ)⁻¹) • ∑ i : Fin (d + 1), g' i
      = (((d + 1 : ℕ) : ℝ)⁻¹) • ∑ i : Fin (d + 1), (1 / 2 : ℝ) • (g ℓ + g (σ i)) := by
        congr 1; exact Finset.sum_congr rfl fun i _ => hg' i
    _ = (1 / 2 : ℝ) • ((((d + 1 : ℕ) : ℝ)⁻¹) • ∑ i : Fin (d + 1), (g ℓ + g (σ i))) := by
        rw [← Finset.smul_sum, smul_comm]
    _ = (1 / 2 : ℝ) • (g ℓ + (((d + 1 : ℕ) : ℝ)⁻¹) • ∑ i : Fin (d + 1), g i) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          hsum_perm, smul_add, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
          inv_mul_cancel₀ (ne_of_gt hpos), one_smul]

/-- Allowed tail step when the worst vertex `w k` strictly exceeds all other `d + 1` vertices `g k`. -/
inductive WorstTailStep {d : ℕ} (g g' : Fin (d + 1) → E) (w w' : E) : Prop
  | contract (α : ℝ) :
      |α| = 1 / 2 →
      g' = g →
      w' = (1 + α) • faceCentroid g - α • w →
      WorstTailStep g g' w w'
  | shrink (ℓ : Fin (d + 1)) (σ : Equiv.Perm (Fin (d + 1))) :
      (∀ i, g' i = (1 / 2 : ℝ) • (g ℓ + g (σ i))) →
      w' = (1 / 2 : ℝ) • (g ℓ + w) →
      WorstTailStep g g' w w'

/-- General-dimension (`n = d + 1 ≥ 1`) worst-vertex tail impossibility lemma. -/
theorem no_gap_worst_vertex [CompleteSpace E] {d : ℕ}
    {f : E → ℝ} {M L : ℝ} {g : ℕ → Fin (d + 1) → E} {w : ℕ → E}
    (hqc : QuasiconvexOn ℝ Set.univ f)
    (husc : UpperSemicontinuous f)
    (hML : M < L)
    (hg0 : ∀ i, f (g 0 i) ≤ M)
    (hwL : ∀ k, L ≤ f (w k))
    (hstep : ∀ k, WorstTailStep (g k) (g (k + 1)) (w k) (w (k + 1))) :
    False := by
  classical
  let C : Set E := convexHull ℝ (Set.range (g 0))
  have hC_conv : Convex ℝ C := convex_convexHull ℝ _
  have hC_closed : IsClosed C :=
    (Set.finite_range (g 0)).isCompact_convexHull ℝ |>.isClosed
  have hg_mem : ∀ k i, g k i ∈ C := by
    intro k
    induction k with
    | zero => intro i; exact subset_convexHull ℝ _ ⟨i, rfl⟩
    | succ k ih =>
      intro i
      cases hstep k with
      | contract _ _ hg' _ => rw [hg']; exact ih i
      | shrink ℓ σ hg' _ =>
        rw [hg' i, smul_add]
        exact hC_conv (ih ℓ) (ih (σ i)) (by norm_num) (by norm_num) (by norm_num)
  have hc_mem : ∀ k, faceCentroid (g k) ∈ C := by
    intro k
    have hsub : convexHull ℝ (Set.range (g k)) ⊆ C :=
      convexHull_min (by rintro _ ⟨i, rfl⟩; exact hg_mem k i) hC_conv
    exact hsub (faceCentroid_mem_convexHull (g k))
  have hw_dist : ∀ k, ‖w k - faceCentroid (g k)‖ = (1 / 2 : ℝ) ^ k * ‖w 0 - faceCentroid (g 0)‖ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      cases hstep k with
      | contract α hα hg' hw' =>
        have heq : w (k + 1) - faceCentroid (g (k + 1)) = (-α) • (w k - faceCentroid (g k)) := by
          rw [hg', hw']; module
        rw [heq, norm_smul, Real.norm_eq_abs, abs_neg, hα, ih, pow_succ']
        ring
      | shrink ℓ σ hg' hw' =>
        have hcent := faceCentroid_shrink (g k) (g (k + 1)) ℓ σ hg'
        have heq : w (k + 1) - faceCentroid (g (k + 1)) = (1 / 2 : ℝ) • (w k - faceCentroid (g k)) := by
          rw [hw', hcent]; module
        rw [heq, norm_smul]
        have hhalf : ‖(1 / 2 : ℝ)‖ = 1 / 2 := by norm_num
        rw [hhalf, ih, pow_succ']
        ring
  let isShr : ℕ → Prop := fun k => ∃ (ℓ : Fin (d + 1)) (σ : Equiv.Perm (Fin (d + 1))),
    ∀ i, g (k + 1) i = (1 / 2 : ℝ) • (g k ℓ + g k (σ i))
  let s : ℕ → ℕ := fun k => ((Finset.range k).filter isShr).card
  have hs_zero : s 0 = 0 := by simp [s]
  have hs_succ : ∀ k, s (k + 1) = s k + if isShr k then 1 else 0 := by
    intro k
    simp only [s, Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp)]
    · rfl
  let D₀ : ℝ := ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), ‖g 0 i - g 0 j‖
  have hD₀_nonneg : 0 ≤ D₀ :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hdiam0 : ∀ i j, ‖g 0 i - g 0 j‖ ≤ D₀ := by
    intro i j
    have h1 : ‖g 0 i - g 0 j‖ ≤ ∑ j' : Fin (d + 1), ‖g 0 i - g 0 j'‖ :=
      Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
    have h2 : ∑ j' : Fin (d + 1), ‖g 0 i - g 0 j'‖ ≤ D₀ :=
      Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i)
    exact le_trans h1 h2
  have hdiam : ∀ k i j, ‖g k i - g k j‖ ≤ (1 / 2 : ℝ) ^ (s k) * D₀ := by
    intro k
    induction k with
    | zero => simpa [hs_zero] using hdiam0
    | succ k ih =>
      intro i j
      by_cases hsh : isShr k
      · rcases hsh with ⟨ℓ, σ, hg'⟩
        have hs1 : s (k + 1) = s k + 1 := by
          have h1 : isShr k := ⟨ℓ, σ, hg'⟩
          simp [hs_succ, h1]
        have hsub : g (k + 1) i - g (k + 1) j = (1 / 2 : ℝ) • (g k (σ i) - g k (σ j)) := by
          rw [hg' i, hg' j]; module
        rw [hsub, norm_smul, hs1, pow_succ']
        have hhalf : ‖(1 / 2 : ℝ)‖ = 1 / 2 := by norm_num
        rw [hhalf, mul_assoc]
        exact mul_le_mul_of_nonneg_left (ih (σ i) (σ j)) (by norm_num)
      · have hs0 : s (k + 1) = s k := by simp [hs_succ, hsh]
        cases hstep k with
        | contract _ _ hg' _ => rw [hg', hs0]; exact ih i j
        | shrink ℓ σ hg' _ => exact (hsh ⟨ℓ, σ, hg'⟩).elim
  have hc_step : ∀ k, ‖faceCentroid (g (k + 1)) - faceCentroid (g k)‖ ≤
      ((1 / 2 : ℝ) ^ (s k) - (1 / 2 : ℝ) ^ (s (k + 1))) * D₀ := by
    intro k
    by_cases hsh : isShr k
    · rcases hsh with ⟨ℓ, σ, hg'⟩
      have hs1 : s (k + 1) = s k + 1 := by
        have h1 : isShr k := ⟨ℓ, σ, hg'⟩
        simp [hs_succ, h1]
      have hcent := faceCentroid_shrink (g k) (g (k + 1)) ℓ σ hg'
      have hsub : faceCentroid (g (k + 1)) - faceCentroid (g k) =
          (1 / 2 : ℝ) • (g k ℓ - faceCentroid (g k)) := by
        rw [hcent]; module
      rw [hsub, norm_smul, hs1, pow_succ']
      have hhalf : ‖(1 / 2 : ℝ)‖ = 1 / 2 := by norm_num
      rw [hhalf]
      have hle := norm_sub_faceCentroid_le (g k) ((1 / 2 : ℝ) ^ (s k) * D₀) (hdiam k) ℓ
      linarith
    · have hs0 : s (k + 1) = s k := by simp [hs_succ, hsh]
      cases hstep k with
      | contract _ _ hg' _ => simp [hg', hs0]
      | shrink ℓ σ hg' _ => exact (hsh ⟨ℓ, σ, hg'⟩).elim
  have hc_tele : ∀ k m, k ≤ m →
      ‖faceCentroid (g m) - faceCentroid (g k)‖ ≤
      ((1 / 2 : ℝ) ^ (s k) - (1 / 2 : ℝ) ^ (s m)) * D₀ := by
    intro k m hkm
    induction m, hkm using Nat.le_induction with
    | base => simp
    | succ m hkm ih =>
      calc ‖faceCentroid (g (m + 1)) - faceCentroid (g k)‖
          = ‖(faceCentroid (g (m + 1)) - faceCentroid (g m)) +
              (faceCentroid (g m) - faceCentroid (g k))‖ := by abel_nf
        _ ≤ ‖faceCentroid (g (m + 1)) - faceCentroid (g m)‖ +
              ‖faceCentroid (g m) - faceCentroid (g k)‖ := norm_add_le _ _
        _ ≤ ((1 / 2 : ℝ) ^ (s m) - (1 / 2 : ℝ) ^ (s (m + 1))) * D₀ +
              ((1 / 2 : ℝ) ^ (s k) - (1 / 2 : ℝ) ^ (s m)) * D₀ := add_le_add (hc_step m) ih
        _ = ((1 / 2 : ℝ) ^ (s k) - (1 / 2 : ℝ) ^ (s (m + 1))) * D₀ := by ring
  let a : ℕ → ℝ := fun k => (1 / 2 : ℝ) ^ (s k)
  have ha_anti : Antitone a := antitone_nat_of_succ_le (fun k => by
    show (1 / 2 : ℝ) ^ (s (k + 1)) ≤ (1 / 2 : ℝ) ^ (s k)
    rw [hs_succ]
    split_ifs
    · rw [pow_succ']; have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (s k) := by positivity
      linarith
    · simp)
  have ha_bdd : BddBelow (Set.range a) := ⟨0, by rintro _ ⟨k, rfl⟩; positivity⟩
  let astar : ℝ := ⨅ k, a k
  have ha_lim : Tendsto a atTop (nhds astar) := tendsto_atTop_ciInf ha_anti ha_bdd
  have ha_ge : ∀ k, astar ≤ a k := fun k => ciInf_le ha_bdd k
  have hc_cauchy : CauchySeq (fun k => faceCentroid (g k)) := by
    rw [cauchySeq_iff_le_tendsto_0]
    refine ⟨fun N => 2 * ((a N - astar) * D₀), ?_, ?_, ?_⟩
    · intro N
      have h1 : 0 ≤ a N - astar := sub_nonneg.mpr (ha_ge N)
      positivity
    · intro n m N hNn hNm
      have h1 : ‖faceCentroid (g n) - faceCentroid (g N)‖ ≤ (a N - astar) * D₀ := by
        have ht := hc_tele N n hNn
        have h2 : a N - a n ≤ a N - astar := sub_le_sub_left (ha_ge n) _
        exact le_trans ht (mul_le_mul_of_nonneg_right h2 hD₀_nonneg)
      have h2 : ‖faceCentroid (g m) - faceCentroid (g N)‖ ≤ (a N - astar) * D₀ := by
        have ht := hc_tele N m hNm
        have h3 : a N - a m ≤ a N - astar := sub_le_sub_left (ha_ge m) _
        exact le_trans ht (mul_le_mul_of_nonneg_right h3 hD₀_nonneg)
      rw [dist_eq_norm]
      calc ‖faceCentroid (g n) - faceCentroid (g m)‖
          = ‖(faceCentroid (g n) - faceCentroid (g N)) -
              (faceCentroid (g m) - faceCentroid (g N))‖ := by abel_nf
        _ ≤ ‖faceCentroid (g n) - faceCentroid (g N)‖ +
              ‖faceCentroid (g m) - faceCentroid (g N)‖ := norm_sub_le _ _
        _ ≤ (a N - astar) * D₀ + (a N - astar) * D₀ := add_le_add h1 h2
        _ = 2 * ((a N - astar) * D₀) := by ring
    · have h0 : Tendsto (fun N => 2 * ((a N - astar) * D₀)) atTop
          (nhds (2 * ((astar - astar) * D₀))) :=
        ((ha_lim.sub_const astar).mul_const D₀).const_mul 2
      simpa using h0
  rcases cauchySeq_tendsto_of_complete hc_cauchy with ⟨xstar, hxstar_lim⟩
  have hxstar_mem : xstar ∈ C :=
    hC_closed.mem_of_tendsto hxstar_lim (Eventually.of_forall hc_mem)
  have hsublevel : C ⊆ {x | f x ≤ M} := by
    have hconv_sub : Convex ℝ {x | f x ≤ M} := by
      simpa [Set.univ_inter] using hqc M
    exact convexHull_min (by rintro _ ⟨i, rfl⟩; exact hg0 i) hconv_sub
  have hfxstar : f xstar < L := lt_of_le_of_lt (hsublevel hxstar_mem) hML
  have hw_sub_lim : Tendsto (fun k => w k - faceCentroid (g k)) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hpow : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k * ‖w 0 - faceCentroid (g 0)‖)
        atTop (nhds (0 * ‖w 0 - faceCentroid (g 0)‖)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const _
    rw [zero_mul] at hpow
    exact hpow.congr (fun k => (hw_dist k).symm)
  have hw_lim : Tendsto w atTop (nhds xstar) := by
    have h := hw_sub_lim.add hxstar_lim
    simpa using h
  have hev_lt : ∀ᶠ k in atTop, f (w k) < L :=
    hw_lim.eventually (husc xstar L hfxstar)
  rw [eventually_atTop] at hev_lt
  rcases hev_lt with ⟨K, hK⟩
  linarith [hK K le_rfl, hwL K]

end WorstVertexTail

/-! ## Part 3: Exact Definitions of Algorithm 2 (Ordered) and Algorithm 1 (Original) Nelder–Mead -/

section NelderMeadDefinitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Centroid of all simplex vertices except `h` (dimension `n = d + 1`). -/
noncomputable def nmCentroid {d : ℕ} (x : Fin (d + 2) → E) (h : Fin (d + 2)) : E :=
  (((d + 1 : ℕ) : ℝ)⁻¹) • ∑ i ∈ Finset.univ.erase h, x i

/-- Trial point `x(α) = (1 + α) x_c - α x_h` on the Nelder–Mead search line. -/
noncomputable def nmLine {d : ℕ} (x : Fin (d + 2) → E) (h : Fin (d + 2)) (α : ℝ) : E :=
  (1 + α) • nmCentroid x h - α • x h

noncomputable def nmReflect {d : ℕ} (x : Fin (d + 2) → E) (h : Fin (d + 2)) : E :=
  nmLine x h 1

noncomputable def nmExpand {d : ℕ} (x : Fin (d + 2) → E) (h : Fin (d + 2)) : E :=
  nmLine x h 2

noncomputable def nmOutContract {d : ℕ} (x : Fin (d + 2) → E) (h : Fin (d + 2)) : E :=
  nmLine x h (1 / 2)

noncomputable def nmInContract {d : ℕ} (x : Fin (d + 2) → E) (h : Fin (d + 2)) : E :=
  nmLine x h (-(1 / 2))

lemma nmCentroid_last {d : ℕ} (x : Fin (d + 2) → E) :
    nmCentroid x (Fin.last (d + 1)) = faceCentroid (fun i : Fin (d + 1) => x i.castSucc) := by
  unfold nmCentroid faceCentroid
  congr 1
  have hsum := Finset.add_sum_erase Finset.univ x (Finset.mem_univ (Fin.last (d + 1)))
  have hcast : ∑ i : Fin (d + 2), x i = (∑ i : Fin (d + 1), x i.castSucc) + x (Fin.last (d + 1)) :=
    Fin.sum_univ_castSucc x
  have h : x (Fin.last (d + 1)) + ∑ i ∈ Finset.univ.erase (Fin.last (d + 1)), x i =
      x (Fin.last (d + 1)) + ∑ i : Fin (d + 1), x i.castSucc := by
    rw [hsum, hcast, add_comm]
  exact add_left_cancel h

/-- Sorting predicate for Algorithm 2: `f (x 0) ≤ f (x 1) ≤ ⋯ ≤ f (x (d + 1))`. -/
def IsSorted {d : ℕ} (f : E → ℝ) (x : Fin (d + 2) → E) : Prop :=
  Monotone (f ∘ x)

/-- Exact insertion relation of Algorithm 2 (Galántai 2024, Eq. (2)–(3)):
    `v` replaces `x (Fin.last (d + 1))` and is inserted at the highest valid index `j`. -/
def IsInserted {d : ℕ} (f : E → ℝ) (x : Fin (d + 2) → E) (v : E) (x' : Fin (d + 2) → E) : Prop :=
  ∃ j : Fin (d + 2),
    (∀ i : Fin (d + 2), i < j → f (x i) ≤ f v) ∧
    f v < f (x j) ∧
    ∀ i : Fin (d + 2),
      if i < j then x' i = x i
      else if i = j then x' i = v
      else x' i = x ⟨i.1 - 1, by omega⟩

/-- Exact shrink relation of Algorithm 2 (Galántai 2024, Section 2):
    `z_i = (1/2) • (x 0 + x i)` are sorted by `f` (preserving `x 0` first when minimal). -/
def IsAlg2Shrink {d : ℕ} (f : E → ℝ) (x x' : Fin (d + 2) → E) : Prop :=
  ∃ σ : Equiv.Perm (Fin (d + 2)),
    (∀ i, x' i = (1 / 2 : ℝ) • (x 0 + x (σ i))) ∧
    IsSorted f x' ∧
    ((∀ i, f (x 0) ≤ f ((1 / 2 : ℝ) • (x 0 + x i))) → x' 0 = x 0)

/-- One iteration of Algorithm 2 (Ordered Nelder–Mead, Lagarias–Reeds–Wright–Wright / Galántai 2024). -/
def IsAlg2Step {d : ℕ} (f : E → ℝ) (x x' : Fin (d + 2) → E) : Prop :=
  let h := Fin.last (d + 1)
  let m := (Fin.last d).castSucc
  let xr := nmReflect x h
  let xe := nmExpand x h
  let xoc := nmOutContract x h
  let xic := nmInContract x h
  (f (x 0) ≤ f xr ∧ f xr < f (x m) ∧ IsInserted f x xr x') ∨
  (f xr < f (x 0) ∧ f xe < f xr ∧ IsInserted f x xe x') ∨
  (f xr < f (x 0) ∧ f xr ≤ f xe ∧ IsInserted f x xr x') ∨
  (f (x m) ≤ f xr ∧ f xr < f (x h) ∧ f xoc ≤ f xr ∧ IsInserted f x xoc x') ∨
  (f (x h) ≤ f xr ∧ f xic < f (x h) ∧ IsInserted f x xic x') ∨
  (((f (x m) ≤ f xr ∧ f xr < f (x h) ∧ f xr < f xoc) ∨
    (f (x h) ≤ f xr ∧ f (x h) ≤ f xic)) ∧ IsAlg2Shrink f x x')

/-- A full trajectory of Algorithm 2 starting from a sorted initial simplex. -/
def IsAlg2Seq {d : ℕ} (f : E → ℝ) (S : ℕ → Fin (d + 2) → E) : Prop :=
  IsSorted f (S 0) ∧ ∀ k, IsAlg2Step f (S k) (S (k + 1))

/-- One iteration of Algorithm 1 (Original Nelder–Mead, Galántai 2024, Section 2, p. 2–3).
    Note that per Galántai (2024), only `m ≠ h` is required (`m` maximizes over `i ≠ h`);
    `ℓ` may coincide with `m` or `h` when vertex values tie. -/
def IsAlg1Step {d : ℕ} (f : E → ℝ) (x x' : Fin (d + 2) → E) : Prop :=
  ∃ ℓ m h : Fin (d + 2),
    m ≠ h ∧
    (∀ i, f (x ℓ) ≤ f (x i)) ∧
    (∀ i, f (x i) ≤ f (x h)) ∧
    (∀ i, i ≠ h → f (x i) ≤ f (x m)) ∧
    let xr := nmReflect x h
    let xe := nmExpand x h
    let xoc := nmOutContract x h
    let xic := nmInContract x h
    ((f (x ℓ) ≤ f xr ∧ f xr < f (x m) ∧ x' = Function.update x h xr) ∨
     (f xr < f (x ℓ) ∧ f xe < f xr ∧ x' = Function.update x h xe) ∨
     (f xr < f (x ℓ) ∧ f xr ≤ f xe ∧ x' = Function.update x h xr) ∨
     (f (x m) ≤ f xr ∧ f xr < f (x h) ∧ f xoc ≤ f xr ∧ x' = Function.update x h xoc) ∨
     (f (x h) ≤ f xr ∧ f xic < f (x h) ∧ x' = Function.update x h xic) ∨
     (((f (x m) ≤ f xr ∧ f xr < f (x h) ∧ f xr < f xoc) ∨
       (f (x h) ≤ f xr ∧ f (x h) ≤ f xic)) ∧
      ∀ i, x' i = (1 / 2 : ℝ) • (x i + x ℓ)))

/-- A full trajectory of Algorithm 1. -/
def IsAlg1Seq {d : ℕ} (f : E → ℝ) (S : ℕ → Fin (d + 2) → E) : Prop :=
  ∀ k, IsAlg1Step f (S k) (S (k + 1))

/-! ### Monotonicity and Convergence of Vertex Values (Lemmas 3 & 7) -/

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma isInserted_sorted_and_le {d : ℕ} {f : E → ℝ} {x x' : Fin (d + 2) → E} {v : E}
    (hsort : IsSorted f x) (hins : IsInserted f x v x') :
    IsSorted f x' ∧ ∀ i, f (x' i) ≤ f (x i) := by
  rcases hins with ⟨j, hlt_j, hfv_lt, hdef⟩
  have hle : ∀ i, f (x' i) ≤ f (x i) := by
    intro i
    have hi := hdef i
    split_ifs at hi with h1 h2
    · rw [hi]
    · rw [hi, h2]; exact le_of_lt hfv_lt
    · rw [hi]
      exact hsort (show (⟨i.1 - 1, by omega⟩ : Fin (d + 2)) ≤ i by
        change i.1 - 1 ≤ i.1; omega)
  refine ⟨?_, hle⟩
  intro a b hab
  change f (x' a) ≤ f (x' b)
  have ha := hdef a
  have hb := hdef b
  split_ifs at ha with ha1 ha2 <;> split_ifs at hb with hb1 hb2
  · rw [ha, hb]; exact hsort hab
  · rw [ha, hb]; exact hlt_j a ha1
  · rw [ha, hb]; exact hsort (show a ≤ ⟨b.1 - 1, by omega⟩ by
      change a.1 ≤ b.1 - 1
      have : a.1 < j.1 := ha1
      have : ¬ b.1 < j.1 := hb1
      have : b.1 ≠ j.1 := fun h => hb2 (Fin.ext h)
      omega)
  · exfalso; exact not_lt.mpr hab (ha2 ▸ hb1)
  · rw [ha, hb]
  · rw [ha, hb]
    have hjb : j ≤ ⟨b.1 - 1, by omega⟩ := by
      change j.1 ≤ b.1 - 1
      have : ¬ b.1 < j.1 := hb1
      have : b.1 ≠ j.1 := fun h => hb2 (Fin.ext h)
      omega
    exact le_trans (le_of_lt hfv_lt) (hsort hjb)
  · exfalso
    have : a.1 ≤ b.1 := hab
    have : b.1 < j.1 := hb1
    have : ¬ a.1 < j.1 := ha1
    omega
  · exfalso
    have : a.1 ≤ b.1 := hab
    have : b.1 = j.1 := congrArg Fin.val hb2
    have : ¬ a.1 < j.1 := ha1
    have : a.1 ≠ j.1 := fun h => ha2 (Fin.ext h)
    omega
  · rw [ha, hb]
    exact hsort (show (⟨a.1 - 1, by omega⟩ : Fin (d + 2)) ≤ ⟨b.1 - 1, by omega⟩ by
      change a.1 - 1 ≤ b.1 - 1
      have : a.1 ≤ b.1 := hab
      omega)

/-- Pigeonhole monotonicity: sorting a componentwise-smaller vector preserves componentwise `≤`. -/
lemma sorted_perm_le {m : ℕ} {a b : Fin m → ℝ} (ha : Monotone a) (hb : Monotone b)
    (σ : Equiv.Perm (Fin m)) (hpt : ∀ i, b (σ.symm i) ≤ a i) :
    ∀ i, b i ≤ a i := by
  intro i
  by_contra hlt
  push Not at hlt
  let S : Finset (Fin m) := Finset.univ.filter (fun k : Fin m => i ≤ k)
  let T : Finset (Fin m) := Finset.univ.filter (fun k : Fin m => k ≤ i)
  have hdisj : Disjoint (S.image σ) T := by
    rw [Finset.disjoint_left]
    intro x hxS hxT
    rw [Finset.mem_image] at hxS
    rcases hxS with ⟨k, hkS, rfl⟩
    simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hkS hxT
    have h1 : a i < b k := lt_of_lt_of_le hlt (hb hkS)
    have h2 : b k ≤ a (σ k) := by
      have := hpt (σ k)
      rwa [Equiv.symm_apply_apply] at this
    have h3 : a (σ k) ≤ a i := ha hxT
    linarith
  have hcard_union : (S.image σ ∪ T).card ≤ m := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (S.image σ ∪ T)
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ σ.injective] at hcard_union
  have hS : S.card = m - i.1 := by
    have : S = (Finset.univ.filter (fun k : Fin m => k.1 < i.1))ᶜ := by
      ext k
      simp only [S, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => Nat.not_lt.mpr h, fun h => Nat.le_of_not_lt h⟩
    rw [this, Finset.card_compl, Fintype.card_fin]
    have hlt_card : (Finset.univ.filter (fun k : Fin m => k.1 < i.1)).card = i.1 := by
      have hbij : (Finset.univ.filter (fun k : Fin m => k.1 < i.1)).card = (Finset.range i.1).card := by
        apply Finset.card_bij (fun k _ => k.1)
        · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk; exact Finset.mem_range.mpr hk
        · intro k₁ _ k₂ _ h; exact Fin.ext h
        · intro n hn
          rw [Finset.mem_range] at hn
          exact ⟨⟨n, lt_trans hn i.2⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hn, rfl⟩
      rw [hbij, Finset.card_range]
    rw [hlt_card]
  have hT : T.card = i.1 + 1 := by
    have hbij : T.card = (Finset.range (i.1 + 1)).card := by
      apply Finset.card_bij (fun k _ => k.1)
      · intro k hk
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
      · intro k₁ _ k₂ _ h; exact Fin.ext h
      · intro n hn
        rw [Finset.mem_range] at hn
        exact ⟨⟨n, by omega⟩, by
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
          exact Fin.le_def.mpr (by dsimp; omega), rfl⟩
    rw [hbij, Finset.card_range]
  omega

lemma alg2_step_sorted_and_le {d : ℕ} {f : E → ℝ} {x x' : Fin (d + 2) → E}
    (hqc : QuasiconvexOn ℝ Set.univ f) (hsort : IsSorted f x) (hstep : IsAlg2Step f x x') :
    IsSorted f x' ∧ ∀ i, f (x' i) ≤ f (x i) := by
  rcases hstep with ⟨_, _, hins⟩ | ⟨_, _, hins⟩ | ⟨_, _, hins⟩ | ⟨_, _, _, hins⟩ | ⟨_, _, hins⟩ | ⟨_, hshr⟩
  · exact isInserted_sorted_and_le hsort hins
  · exact isInserted_sorted_and_le hsort hins
  · exact isInserted_sorted_and_le hsort hins
  · exact isInserted_sorted_and_le hsort hins
  · exact isInserted_sorted_and_le hsort hins
  · rcases hshr with ⟨σ, hx', hsort', _⟩
    refine ⟨hsort', ?_⟩
    apply sorted_perm_le hsort hsort' σ
    intro i
    change f (x' (σ.symm i)) ≤ f (x i)
    rw [hx' (σ.symm i), Equiv.apply_symm_apply, smul_add]
    have hq := (quasiconvexOn_iff_le_max.mp hqc).2 (Set.mem_univ (x 0)) (Set.mem_univ (x i))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    exact le_trans hq (max_le (hsort (Fin.zero_le i)) le_rfl)

lemma alg2_sorted_and_antitone {d : ℕ} {f : E → ℝ} {S : ℕ → Fin (d + 2) → E}
    (hqc : QuasiconvexOn ℝ Set.univ f) (hseq : IsAlg2Seq f S) :
    (∀ k, IsSorted f (S k)) ∧ ∀ i, Antitone (fun k => f (S k i)) := by
  have hsort : ∀ k, IsSorted f (S k) := by
    intro k
    induction k with
    | zero => exact hseq.1
    | succ k ih => exact (alg2_step_sorted_and_le hqc ih (hseq.2 k)).1
  refine ⟨hsort, fun i => antitone_nat_of_succ_le fun k => ?_⟩
  exact (alg2_step_sorted_and_le hqc (hsort k) (hseq.2 k)).2 i

lemma alg2_tendsto_limits {d : ℕ} {f : E → ℝ} {S : ℕ → Fin (d + 2) → E}
    (hqc : QuasiconvexOn ℝ Set.univ f) (hbdd : BddBelow (Set.range f)) (hseq : IsAlg2Seq f S) :
    (∀ i, Tendsto (fun k => f (S k i)) atTop (nhds (⨅ k, f (S k i)))) ∧
    Monotone (fun i => ⨅ k, f (S k i)) := by
  have ⟨hsort, hanti⟩ := alg2_sorted_and_antitone hqc hseq
  have hbdd_i : ∀ i, BddBelow (Set.range (fun k => f (S k i))) := by
    intro i
    rcases hbdd with ⟨c, hc⟩
    exact ⟨c, by rintro _ ⟨k, rfl⟩; exact hc ⟨S k i, rfl⟩⟩
  refine ⟨fun i => tendsto_atTop_ciInf (hanti i) (hbdd_i i), fun i j hij => ?_⟩
  exact ciInf_mono (hbdd_i i) (fun k => hsort k hij)

lemma alg1_step_le {d : ℕ} {f : E → ℝ} {x x' : Fin (d + 2) → E}
    (hqc : QuasiconvexOn ℝ Set.univ f) (hstep : IsAlg1Step f x x') :
    ∀ i, f (x' i) ≤ f (x i) := by
  rcases hstep with ⟨ℓ, m, h, _, hmin, hmax, hm, hbr⟩
  have hupd : ∀ v, f v ≤ f (x h) → ∀ i, f (Function.update x h v i) ≤ f (x i) := by
    intro v hv i
    by_cases hi : i = h
    · subst hi; simpa using hv
    · simp [Function.update_of_ne hi]
  rcases hbr with ⟨_, hlt, rfl⟩ | ⟨hlt1, hlt2, rfl⟩ | ⟨hlt1, _, rfl⟩ | ⟨_, hlt, hle, rfl⟩ | ⟨_, hlt, rfl⟩ | ⟨_, hshr⟩
  · exact hupd _ (le_trans (le_of_lt hlt) (hmax m))
  · exact hupd _ (le_trans (le_of_lt (lt_trans hlt2 hlt1)) (hmax ℓ))
  · exact hupd _ (le_trans (le_of_lt hlt1) (hmax ℓ))
  · exact hupd _ (le_trans hle (le_of_lt hlt))
  · exact hupd _ (le_of_lt hlt)
  · intro i
    rw [hshr i, smul_add]
    have hq := (quasiconvexOn_iff_le_max.mp hqc).2 (Set.mem_univ (x i)) (Set.mem_univ (x ℓ))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    exact le_trans hq (max_le le_rfl (hmin i))

lemma alg1_antitone {d : ℕ} {f : E → ℝ} {S : ℕ → Fin (d + 2) → E}
    (hqc : QuasiconvexOn ℝ Set.univ f) (hseq : IsAlg1Seq f S) :
    ∀ i, Antitone (fun k => f (S k i)) :=
  fun i => antitone_nat_of_succ_le fun k => alg1_step_le hqc (hseq k) i

lemma alg1_tendsto_limits {d : ℕ} {f : E → ℝ} {S : ℕ → Fin (d + 2) → E}
    (hqc : QuasiconvexOn ℝ Set.univ f) (hbdd : BddBelow (Set.range f)) (hseq : IsAlg1Seq f S) :
    ∀ i, Tendsto (fun k => f (S k i)) atTop (nhds (⨅ k, f (S k i))) := by
  have hanti := alg1_antitone hqc hseq
  intro i
  rcases hbdd with ⟨c, hc⟩
  exact tendsto_atTop_ciInf (hanti i) ⟨c, by rintro _ ⟨k, rfl⟩; exact hc ⟨S k i, rfl⟩⟩

/-! ## Part 4: Theorem A — `f_n^* = f_{n+1}^*` in ALL Dimensions `n = d + 1 ≥ 1` -/

/-- **Theorem A1 (Algorithm 2, all dimensions `n = d + 1 ≥ 1`)**:
    For any quasiconvex, upper semicontinuous function `f : E → ℝ` bounded below on a real
    Banach space `E`, the top two limiting vertex values of Algorithm 2 coincide:
    `f_n^* = f_{n+1}^*`. -/
theorem alg2_last_two_eq [CompleteSpace E] {d : ℕ}
    {f : E → ℝ} {S : ℕ → Fin (d + 2) → E}
    (hqc : QuasiconvexOn ℝ Set.univ f)
    (husc : UpperSemicontinuous f)
    (hbdd : BddBelow (Set.range f))
    (hseq : IsAlg2Seq f S) :
    (⨅ k, f (S k (Fin.last d).castSucc)) = (⨅ k, f (S k (Fin.last (d + 1)))) := by
  have ⟨hsort, hanti⟩ := alg2_sorted_and_antitone hqc hseq
  have ⟨hlim, hmonoL⟩ := alg2_tendsto_limits hqc hbdd hseq
  set L : Fin (d + 2) → ℝ := fun i => ⨅ k, f (S k i)
  have hbdd_i : ∀ i, BddBelow (Set.range (fun k => f (S k i))) := by
    intro i; rcases hbdd with ⟨c, hc⟩
    exact ⟨c, by rintro _ ⟨k, rfl⟩; exact hc ⟨S k i, rfl⟩⟩
  have hL_le : ∀ i k, L i ≤ f (S k i) := fun i k => ciInf_le (hbdd_i i) k
  set m : Fin (d + 2) := (Fin.last d).castSucc
  set h : Fin (d + 2) := Fin.last (d + 1)
  have hle_mh : L m ≤ L h := hmonoL (show m ≤ h by simp [m, h, Fin.le_iff_val_le_val])
  by_contra hne
  have hlt_mh : L m < L h := lt_of_le_of_ne hle_mh hne
  -- Choose `K` so that `f (S K m) < L h`.
  have hev : ∀ᶠ k in atTop, f (S k m) < L h := (hlim m).eventually (Iio_mem_nhds hlt_mh)
  rw [eventually_atTop] at hev
  rcases hev with ⟨K, hK⟩
  set M : ℝ := f (S K m)
  have hML : M < L h := hK K le_rfl
  -- Define shifted good vertices `g k` and worst vertex `w k`.
  let g : ℕ → Fin (d + 1) → E := fun k i => S (K + k) i.castSucc
  let w : ℕ → E := fun k => S (K + k) h
  have hg_le_M : ∀ k (i : Fin (d + 1)), f (g k i) ≤ M := by
    intro k i
    have h1 : f (S (K + k) i.castSucc) ≤ f (S (K + k) m) :=
      hsort (K + k) (show i.castSucc ≤ m by simp [m, Fin.le_iff_val_le_val]; omega)
    have h2 : f (S (K + k) m) ≤ f (S K m) := hanti m (Nat.le_add_right K k)
    exact le_trans h1 h2
  have hw_ge_L : ∀ k, L h ≤ f (w k) := fun k => hL_le h (K + k)
  -- Every step `k` in the tail is a `WorstTailStep`.
  have htail : ∀ k, WorstTailStep (g k) (g (k + 1)) (w k) (w (k + 1)) := by
    intro k
    have hstep := hseq.2 (K + k)
    have hgm_lt : f (S (K + k) m) < L h := lt_of_le_of_lt (hanti m (Nat.le_add_right K k)) hML
    have h0_lt : f (S (K + k) 0) < L h :=
      lt_of_le_of_lt (hsort (K + k) (Fin.zero_le m)) hgm_lt
    -- Helper: insertion of `v` with `f v < L h` is impossible because `f (S (K+k+1) h) ≥ L h`.
    have hno_ins_lt : ∀ v, f v < L h → ¬ IsInserted f (S (K + k)) v (S (K + k + 1)) := by
      intro v hv ⟨j, _, _, hdef⟩
      have hLh := hL_le h (K + k + 1)
      have hh := hdef h
      split_ifs at hh with h1 h2
      · exact (not_lt.mpr (Fin.le_last j) h1)
      · rw [hh] at hLh; linarith
      · have hprev : (⟨h.1 - 1, by omega⟩ : Fin (d + 2)) = m := by ext; simp [h, m]
        rw [hprev] at hh
        rw [hh] at hLh
        linarith
    -- Helper: insertion of `v` with `L h ≤ f v` must put `j = h`, keeping `g` fixed!
    have hins_last : ∀ v, L h ≤ f v → IsInserted f (S (K + k)) v (S (K + k + 1)) →
        g (k + 1) = g k ∧ w (k + 1) = v := by
      intro v hv ⟨j, _, hfv_lt, hdef⟩
      have hj : j = h := by
        by_contra hne_j
        have hjm : j ≤ m := by
          simp only [m, Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_last]
          have : j.1 < d + 1 := lt_of_le_of_ne (Nat.le_of_lt_succ j.2) (fun e => hne_j (Fin.ext e))
          omega
        have hlt1 : f (S (K + k) j) ≤ f (S (K + k) m) := hsort (K + k) hjm
        linarith
      subst hj
      constructor
      · funext i
        change S (K + (k + 1)) i.castSucc = S (K + k) i.castSucc
        rw [← add_assoc]
        have hi := hdef i.castSucc
        have hilt : i.castSucc < h := Fin.lt_def.mpr (by simp [h]; omega)
        simpa [hilt] using hi
      · change S (K + (k + 1)) h = v
        rw [← add_assoc]
        have hh := hdef h
        simpa using hh
    rcases hstep with ⟨_, hlt, hins⟩ | ⟨hlt1, hlt2, hins⟩ | ⟨hlt1, _, hins⟩ |
      ⟨_, _, hle_oc, hins⟩ | ⟨_, _, hins⟩ | ⟨_, hshr⟩
    · exact (hno_ins_lt _ (lt_trans hlt hgm_lt) hins).elim
    · exact (hno_ins_lt _ (lt_trans (lt_trans hlt2 hlt1) h0_lt) hins).elim
    · exact (hno_ins_lt _ (lt_trans hlt1 h0_lt) hins).elim
    · have hge : L h ≤ f (nmOutContract (S (K + k)) h) := by
        by_contra hlt; push Not at hlt; exact hno_ins_lt _ hlt hins
      rcases hins_last _ hge hins with ⟨hg', hw'⟩
      refine WorstTailStep.contract (1 / 2) (by norm_num) hg' ?_
      rw [hw']
      unfold nmOutContract nmLine
      rw [nmCentroid_last]
    · have hge : L h ≤ f (nmInContract (S (K + k)) h) := by
        by_contra hlt; push Not at hlt; exact hno_ins_lt _ hlt hins
      rcases hins_last _ hge hins with ⟨hg', hw'⟩
      refine WorstTailStep.contract (-(1 / 2)) (by norm_num) hg' ?_
      rw [hw']
      unfold nmInContract nmLine
      rw [nmCentroid_last]
    · -- Shrink step: `σ h = h` because `z_i` for `i < h` all have `f < L h`!
      rcases hshr with ⟨σ, hx', _, _⟩
      have hz_lt : ∀ i : Fin (d + 1),
          f ((1 / 2 : ℝ) • (S (K + k) 0 + S (K + k) i.castSucc)) < L h := by
        intro i
        rw [smul_add]
        have hq := (quasiconvexOn_iff_le_max.mp hqc).2
          (Set.mem_univ (S (K + k) 0)) (Set.mem_univ (S (K + k) i.castSucc))
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        have hi_lt : f (S (K + k) i.castSucc) < L h :=
          lt_of_le_of_lt (hsort (K + k) (show i.castSucc ≤ m by simp [m, Fin.le_iff_val_le_val]; omega)) hgm_lt
        exact lt_of_le_of_lt hq (max_lt h0_lt hi_lt)
      have hσh : σ h = h := by
        by_contra hne_σ
        have hval : (σ h).1 < d + 1 :=
          lt_of_le_of_ne (Nat.le_of_lt_succ (σ h).2) (fun e => hne_σ (Fin.ext e))
        let i₀ : Fin (d + 1) := ⟨(σ h).1, hval⟩
        have hi₀ : i₀.castSucc = σ h := Fin.ext rfl
        have hlt_h : f (S (K + k + 1) h) < L h := by
          rw [hx' h, ← hi₀]; exact hz_lt i₀
        linarith [hL_le h (K + k + 1)]
      -- Restrict `σ` to a permutation `τ` of `Fin (d + 1)`.
      let τFun : Fin (d + 1) → Fin (d + 1) := fun i =>
        ⟨(σ i.castSucc).1, by
          have hne_i : σ i.castSucc ≠ h := by
            intro heq
            have := σ.injective (heq.trans hσh.symm)
            have : i.1 = d + 1 := congrArg Fin.val this
            omega
          exact lt_of_le_of_ne (Nat.le_of_lt_succ (σ i.castSucc).2) (fun e => hne_i (Fin.ext e))⟩
      have hτ_inj : Function.Injective τFun := by
        intro a b hab
        have hval : (σ a.castSucc).1 = (σ b.castSucc).1 := by
          simpa [τFun] using congrArg Fin.val hab
        have hfin : a.castSucc = b.castSucc := σ.injective (Fin.ext hval)
        exact Fin.castSucc_injective _ hfin
      let τ : Equiv.Perm (Fin (d + 1)) := Equiv.ofBijective τFun (Finite.injective_iff_bijective.mp hτ_inj)
      refine WorstTailStep.shrink (0 : Fin (d + 1)) τ ?_ ?_
      · intro i
        change S (K + (k + 1)) i.castSucc = (1 / 2 : ℝ) • (S (K + k) 0 + S (K + k) (τ i).castSucc)
        rw [← add_assoc, hx' i.castSucc]
        have hcast : (τ i).castSucc = σ i.castSucc := Fin.ext rfl
        rw [hcast]
      · change S (K + (k + 1)) h = (1 / 2 : ℝ) • (S (K + k) 0 + S (K + k) h)
        rw [← add_assoc, hx' h, hσh]
  exact no_gap_worst_vertex hqc husc hML (hg_le_M 0) hw_ge_L htail

/-- **Theorem A2 (Algorithm 1, all dimensions `n = d + 1 ≥ 1`)**:
    For any quasiconvex, upper semicontinuous function `f : E → ℝ` bounded below on a real
    Banach space `E`, if `h` achieves the largest limiting vertex value among `Fin (d + 2)`,
    then some other index `j ≠ h` achieves the exact same limiting value (`f_{i_n}^* = f_{i_{n+1}}^*`). -/
theorem alg1_top_two_eq [CompleteSpace E] {d : ℕ}
    {f : E → ℝ} {S : ℕ → Fin (d + 2) → E}
    (hqc : QuasiconvexOn ℝ Set.univ f)
    (husc : UpperSemicontinuous f)
    (hbdd : BddBelow (Set.range f))
    (hseq : IsAlg1Seq f S)
    (h : Fin (d + 2))
    (hmaxL : ∀ i, (⨅ k, f (S k i)) ≤ (⨅ k, f (S k h))) :
    ∃ j : Fin (d + 2), j ≠ h ∧ (⨅ k, f (S k j)) = (⨅ k, f (S k h)) := by
  have hanti := alg1_antitone hqc hseq
  have hlim := alg1_tendsto_limits hqc hbdd hseq
  set L : Fin (d + 2) → ℝ := fun i => ⨅ k, f (S k i)
  have hbdd_i : ∀ i, BddBelow (Set.range (fun k => f (S k i))) := by
    intro i; rcases hbdd with ⟨c, hc⟩
    exact ⟨c, by rintro _ ⟨k, rfl⟩; exact hc ⟨S k i, rfl⟩⟩
  have hL_le : ∀ i k, L i ≤ f (S k i) := fun i k => ciInf_le (hbdd_i i) k
  by_contra hnone
  push Not at hnone
  have hstrict : ∀ i, i ≠ h → L i < L h := fun i hi => lt_of_le_of_ne (hmaxL i) (hnone i hi)
  -- For each `i ≠ h`, eventually `f (S k i) < L h`; take max over the finite set `Fin (d + 2)`.
  have hexK : ∀ i : Fin (d + 2), ∃ K_i : ℕ, i ≠ h → f (S K_i i) < L h := by
    intro i
    by_cases hi : i = h
    · exact ⟨0, fun hne => (hne hi).elim⟩
    · have hev := (hlim i).eventually (Iio_mem_nhds (hstrict i hi))
      rw [eventually_atTop] at hev
      rcases hev with ⟨K_i, hKi⟩
      exact ⟨K_i, fun _ => hKi K_i le_rfl⟩
  choose Kf hKf using hexK
  let K : ℕ := Finset.univ.sup Kf
  have hK_lt : ∀ i, i ≠ h → f (S K i) < L h := by
    intro i hi
    have hleK : Kf i ≤ K := Finset.le_sup (Finset.mem_univ i)
    exact lt_of_le_of_lt (hanti i hleK) (hKf i hi)
  -- Bijection `e : Fin (d + 1) ≃ {i : Fin (d + 2) // i ≠ h}` using `h.succAbove`.
  let emb : Fin (d + 1) → Fin (d + 2) := h.succAbove
  have hemb_ne : ∀ i : Fin (d + 1), emb i ≠ h := fun i => Fin.succAbove_ne h i
  have hemb_inj : Function.Injective emb := Fin.succAbove_right_injective
  have hemb_surj : ∀ j : Fin (d + 2), j ≠ h → ∃ i : Fin (d + 1), emb i = j :=
    fun j hj => Fin.exists_succAbove_eq hj
  let M : ℝ := (Finset.univ.image (fun i : Fin (d + 1) => f (S K (emb i)))).max'
    (by simp)
  have hM_ge : ∀ i : Fin (d + 1), f (S K (emb i)) ≤ M := fun i =>
    Finset.le_max' (Finset.univ.image (fun j : Fin (d + 1) => f (S K (emb j))))
      (f (S K (emb i))) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hML : M < L h := by
    rw [Finset.max'_lt_iff]
    rintro y hy
    rw [Finset.mem_image] at hy
    rcases hy with ⟨i, _, rfl⟩
    exact hK_lt (emb i) (hemb_ne i)
  let g : ℕ → Fin (d + 1) → E := fun k i => S (K + k) (emb i)
  let w : ℕ → E := fun k => S (K + k) h
  have hg_le_M : ∀ k i, f (g k i) ≤ M := fun k i =>
    le_trans (hanti (emb i) (Nat.le_add_right K k)) (hM_ge i)
  have hw_ge_L : ∀ k, L h ≤ f (w k) := fun k => hL_le h (K + k)
  -- Check `nmCentroid (S (K + k)) h = faceCentroid (g k)`.
  have hcent_eq : ∀ k, nmCentroid (S (K + k)) h = faceCentroid (g k) := by
    intro k
    unfold nmCentroid faceCentroid
    congr 1
    symm
    apply Finset.sum_nbij emb
    · intro i _; exact Finset.mem_erase.mpr ⟨hemb_ne i, Finset.mem_univ _⟩
    · intro a _ b _ hab; exact hemb_inj hab
    · intro j hj
      rw [Finset.mem_coe, Finset.mem_erase] at hj
      rcases hemb_surj j hj.1 with ⟨i, rfl⟩
      exact ⟨i, Finset.mem_coe.mpr (Finset.mem_univ i), rfl⟩
    · intro _ _; rfl
  have htail : ∀ k, WorstTailStep (g k) (g (k + 1)) (w k) (w (k + 1)) := by
    intro k
    rcases hseq (K + k) with ⟨ℓ, m, hk, hmh, hmin, hmax, hm, hbr⟩
    -- Prove `hk = h` because `h` is the unique vertex with `f ≥ L h`.
    have hhk : hk = h := by
      by_contra hne_hk
      rcases hemb_surj hk hne_hk with ⟨i, hi⟩
      have h1 : f (S (K + k) h) ≤ f (S (K + k) hk) := hmax h
      have h2 : f (S (K + k) hk) ≤ M := by rw [← hi]; exact hg_le_M k i
      have h3 : L h ≤ f (S (K + k) h) := hw_ge_L k
      linarith
    rcases hhk.symm with rfl
    have hℓh : ℓ ≠ h := by
      intro hEq
      have h1 : f (S (K + k) h) ≤ f (S (K + k) (emb 0)) := by rw [← hEq]; exact hmin (emb 0)
      have h2 : f (S (K + k) (emb 0)) ≤ M := hg_le_M k 0
      have h3 : L h ≤ f (S (K + k) h) := hw_ge_L k
      linarith
    rcases hemb_surj ℓ hℓh with ⟨iℓ, hiℓ⟩
    rcases hemb_surj m hmh with ⟨im, him⟩
    have hfℓ_lt : f (S (K + k) ℓ) < L h := by rw [← hiℓ]; exact lt_of_le_of_lt (hg_le_M k iℓ) hML
    have hfm_lt : f (S (K + k) m) < L h := by rw [← him]; exact lt_of_le_of_lt (hg_le_M k im) hML
    have hupd_eq : ∀ v, S (K + k + 1) = Function.update (S (K + k)) h v →
        g (k + 1) = g k ∧ w (k + 1) = v := by
      intro v hup
      constructor
      · funext i
        change S (K + (k + 1)) (emb i) = S (K + k) (emb i)
        rw [← add_assoc, hup, Function.update_of_ne (hemb_ne i)]
      · change S (K + (k + 1)) h = v
        rw [← add_assoc, hup, Function.update_self]
    rcases hbr with ⟨_, hlt, hup⟩ | ⟨hlt1, hlt2, hup⟩ | ⟨hlt1, _, hup⟩ |
      ⟨_, _, _, hup⟩ | ⟨_, _, hup⟩ | ⟨_, hshr⟩
    · have hw1 := (hupd_eq _ hup).2
      have := hw_ge_L (k + 1); rw [hw1] at this; linarith
    · have hw1 := (hupd_eq _ hup).2
      have := hw_ge_L (k + 1); rw [hw1] at this; linarith
    · have hw1 := (hupd_eq _ hup).2
      have := hw_ge_L (k + 1); rw [hw1] at this; linarith
    · rcases hupd_eq _ hup with ⟨hg', hw'⟩
      refine WorstTailStep.contract (1 / 2) (by norm_num) hg' ?_
      rw [hw']
      unfold nmOutContract nmLine
      rw [hcent_eq k]
    · rcases hupd_eq _ hup with ⟨hg', hw'⟩
      refine WorstTailStep.contract (-(1 / 2)) (by norm_num) hg' ?_
      rw [hw']
      unfold nmInContract nmLine
      rw [hcent_eq k]
    · refine WorstTailStep.shrink iℓ (Equiv.refl _) ?_ ?_
      · intro i
        change S (K + (k + 1)) (emb i) = (1 / 2 : ℝ) • (S (K + k) (emb iℓ) + S (K + k) (emb i))
        rw [← add_assoc, hshr (emb i), hiℓ, add_comm]
      · change S (K + (k + 1)) h = (1 / 2 : ℝ) • (S (K + k) (emb iℓ) + S (K + k) h)
        rw [← add_assoc, hshr h, hiℓ, add_comm]
  exact no_gap_worst_vertex hqc husc hML (hg_le_M 0) hw_ge_L htail

/-- Explicit limit (`Tendsto`) form of Theorem A1 (Algorithm 2, all dimensions `n = d + 1 ≥ 1`). -/
theorem alg2_last_two_tendsto [CompleteSpace E] {d : ℕ}
    {f : E → ℝ} {S : ℕ → Fin (d + 2) → E}
    (hqc : QuasiconvexOn ℝ Set.univ f)
    (husc : UpperSemicontinuous f)
    (hbdd : BddBelow (Set.range f))
    (hseq : IsAlg2Seq f S) :
    ∃ L : ℝ,
      Tendsto (fun k => f (S k (Fin.last d).castSucc)) atTop (nhds L) ∧
      Tendsto (fun k => f (S k (Fin.last (d + 1)))) atTop (nhds L) := by
  have hlim := (alg2_tendsto_limits hqc hbdd hseq).1
  have heq := alg2_last_two_eq hqc husc hbdd hseq
  exact ⟨⨅ k, f (S k (Fin.last (d + 1))), heq ▸ hlim (Fin.last d).castSucc, hlim (Fin.last (d + 1))⟩

/-- Explicit limit (`Tendsto`) form of Theorem A2 (Algorithm 1, all dimensions `n = d + 1 ≥ 1`). -/
theorem alg1_top_two_tendsto [CompleteSpace E] {d : ℕ}
    {f : E → ℝ} {S : ℕ → Fin (d + 2) → E}
    (hqc : QuasiconvexOn ℝ Set.univ f)
    (husc : UpperSemicontinuous f)
    (hbdd : BddBelow (Set.range f))
    (hseq : IsAlg1Seq f S)
    (h : Fin (d + 2))
    (hmaxL : ∀ i, (⨅ k, f (S k i)) ≤ (⨅ k, f (S k h))) :
    ∃ j : Fin (d + 2), j ≠ h ∧ ∃ L : ℝ,
      Tendsto (fun k => f (S k j)) atTop (nhds L) ∧
      Tendsto (fun k => f (S k h)) atTop (nhds L) := by
  have hlim := alg1_tendsto_limits hqc hbdd hseq
  rcases alg1_top_two_eq hqc husc hbdd hseq h hmaxL with ⟨j, hjne, hjeq⟩
  exact ⟨j, hjne, ⨅ k, f (S k h), hjeq ▸ hlim j, hlim h⟩

/-! ## Part 5: Theorem B — Full Convergence `f_1^* = f_2^* = f_3^*` for 2-Simplices (Resolving Open Question 2) -/

/-- Helper: translating a quasiconvex upper-semicontinuous function preserves both properties. -/
lemma quasiconvexOn_translate {f : E → ℝ} (hqc : QuasiconvexOn ℝ Set.univ f) (x₀ : E) :
    QuasiconvexOn ℝ Set.univ (fun y => f (x₀ + y)) := by
  rw [quasiconvexOn_iff_le_max] at hqc ⊢
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab => ?_⟩
  have heq : x₀ + (a • u + b • v) = a • (x₀ + u) + b • (x₀ + v) := by
    rw [smul_add, smul_add]
    have h1 : a • x₀ + b • x₀ = x₀ := by rw [← add_smul, hab, one_smul]
    calc x₀ + (a • u + b • v) = (a • x₀ + b • x₀) + (a • u + b • v) := by rw [h1]
      _ = (a • x₀ + a • u) + (b • x₀ + b • v) := by abel
  rw [heq]
  exact hqc.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

omit [NormedSpace ℝ E] in
lemma upperSemicontinuousAt_translate {f : E → ℝ} (husc : UpperSemicontinuous f) (x₀ : E) :
    UpperSemicontinuousAt (fun y => f (x₀ + y)) 0 := by
  have hcont : ContinuousAt (fun y : E => x₀ + y) 0 :=
    (continuous_const.add continuous_id).continuousAt
  have h0 : UpperSemicontinuousAt f (x₀ + 0) := husc (x₀ + 0)
  intro y hy
  exact hcont.eventually (h0 y hy)

lemma nmLine_dim2 (x : Fin 3 → E) (i₀ i₁ i₂ : Fin 3) (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂)
    (h12 : i₁ ≠ i₂) (α : ℝ) :
    nmLine x i₂ α = x i₀ + (((1 + α) / 2 : ℝ) • (x i₁ - x i₀) - α • (x i₂ - x i₀)) := by
  have herase : Finset.univ.erase i₂ = {i₀, i₁} := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert, Finset.mem_singleton]
    fin_cases i₀ <;> fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j <;> simp_all
  have hcent : nmCentroid x i₂ = (1 / 2 : ℝ) • (x i₀ + x i₁) := by
    unfold nmCentroid
    rw [herase, Finset.sum_pair h01]
    norm_num
  unfold nmLine
  rw [hcent]
  module

/-- **Theorem B1 (Algorithm 2 on `ℝ²` / any real Banach space)**:
    If `f : E → ℝ` is quasiconvex, upper semicontinuous, and bounded below, then EVERY
    Algorithm 2 trajectory `S : ℕ → Fin 3 → E` converges to a common limiting function value:
    `f_1^* = f_2^* = f_3^*`. -/
theorem alg2_converges_R2 [CompleteSpace E]
    {f : E → ℝ} {S : ℕ → Fin 3 → E}
    (hqc : QuasiconvexOn ℝ Set.univ f)
    (husc : UpperSemicontinuous f)
    (hbdd : BddBelow (Set.range f))
    (hseq : IsAlg2Seq f S) :
    (⨅ k, f (S k 0)) = (⨅ k, f (S k 1)) ∧ (⨅ k, f (S k 1)) = (⨅ k, f (S k 2)) := by
  have h12 : (⨅ k, f (S k 1)) = (⨅ k, f (S k 2)) :=
    alg2_last_two_eq (d := 1) hqc husc hbdd hseq
  refine ⟨?_, h12⟩
  have ⟨hsort, hanti⟩ := alg2_sorted_and_antitone hqc hseq
  have ⟨hlim, hmonoL⟩ := alg2_tendsto_limits hqc hbdd hseq
  set L : Fin 3 → ℝ := fun i => ⨅ k, f (S k i)
  have hbdd_i : ∀ i, BddBelow (Set.range (fun k => f (S k i))) := by
    intro i; rcases hbdd with ⟨c, hc⟩
    exact ⟨c, by rintro _ ⟨k, rfl⟩; exact hc ⟨S k i, rfl⟩⟩
  have hL_le : ∀ i k, L i ≤ f (S k i) := fun i k => ciInf_le (hbdd_i i) k
  by_contra hne
  have hlt01 : L 0 < L 1 := lt_of_le_of_ne (hmonoL (by decide : (0 : Fin 3) ≤ 1)) hne
  have hev : ∀ᶠ k in atTop, f (S k 0) < L 1 := (hlim 0).eventually (Iio_mem_nhds hlt01)
  rw [eventually_atTop] at hev
  rcases hev with ⟨K, hK⟩
  set x₀ : E := S K 0
  have hfx₀ : f x₀ < L 1 := hK K le_rfl
  -- Prove by induction that `S (K + k) 0 = x₀` for all `k`.
  have hx0_fix : ∀ k, S (K + k) 0 = x₀ := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← add_assoc]
      have hst := hseq.2 (K + k)
      have h0_lt : f (S (K + k) 0) < L 1 := by rw [ih]; exact hfx₀
      have hins0 : ∀ v, IsInserted f (S (K + k)) v (S (K + k + 1)) → S (K + k + 1) 0 = x₀ := by
        intro v ⟨j, _, _, hdef⟩
        have hj0 : j ≠ 0 := by
          intro hjeq
          have h1 := hdef 1
          have h1_not_lt : ¬ (1 : Fin 3) < j := by rw [hjeq]; decide
          have h1_ne : (1 : Fin 3) ≠ j := by rw [hjeq]; decide
          simp only [h1_not_lt, h1_ne, ↓reduceIte] at h1
          have hL1 := hL_le 1 (K + k + 1)
          rw [h1] at hL1
          have h0eq : (⟨(1 : Fin 3).1 - 1, by omega⟩ : Fin 3) = 0 := rfl
          rw [h0eq] at hL1
          linarith
        have h0lt : (0 : Fin 3) < j := Fin.pos_iff_ne_zero.mpr hj0
        have h0 := hdef 0
        simpa [h0lt, ih] using h0
      rcases hst with ⟨_, _, hins⟩ | ⟨_, _, hins⟩ | ⟨_, _, hins⟩ | ⟨_, _, _, hins⟩ | ⟨_, _, hins⟩ | ⟨_, hshr⟩
      · exact hins0 _ hins
      · exact hins0 _ hins
      · exact hins0 _ hins
      · exact hins0 _ hins
      · exact hins0 _ hins
      · rcases hshr with ⟨σ, hx', _, hkeep⟩
        rw [← ih]
        apply hkeep
        intro i
        by_cases hi0 : i = 0
        · subst hi0; rw [← two_smul ℝ (S (K + k) 0), smul_smul]; norm_num
        · have hz0 : f ((1 / 2 : ℝ) • (S (K + k) 0 + S (K + k) 0)) < L 1 := by
            rw [← two_smul ℝ, smul_smul]; norm_num; exact h0_lt
          have hzi : L 1 ≤ f ((1 / 2 : ℝ) • (S (K + k) 0 + S (K + k) i)) := by
            by_contra hlt_zi
            push Not at hlt_zi
            have hne_symm : σ.symm 0 ≠ σ.symm i := fun h => hi0 (σ.symm.injective h).symm
            have hge1_lem : ∀ a b : Fin 3, a ≠ b → (1 : Fin 3) ≤ a ∨ (1 : Fin 3) ≤ b := by decide
            rcases hge1_lem (σ.symm 0) (σ.symm i) hne_symm with hge | hge
            · have hle1 : f (S (K + k + 1) 1) ≤ f (S (K + k + 1) (σ.symm 0)) := hsort (K + k + 1) hge
              rw [hx' (σ.symm 0), Equiv.apply_symm_apply] at hle1
              linarith [hL_le 1 (K + k + 1)]
            · have hle1 : f (S (K + k + 1) 1) ≤ f (S (K + k + 1) (σ.symm i)) := hsort (K + k + 1) hge
              rw [hx' (σ.symm i), Equiv.apply_symm_apply] at hle1
              linarith [hL_le 1 (K + k + 1)]
          linarith
  -- Now translate by `x₀` and apply `no_gap_two_simplex`!
  let g : E → ℝ := fun y => f (x₀ + y)
  let u : ℕ → E := fun k => S (K + k) 1 - x₀
  let w : ℕ → E := fun k => S (K + k) 2 - x₀
  have hgu : ∀ k, g (u k) = f (S (K + k) 1) := fun k => by simp [g, u]
  have hgw : ∀ k, g (w k) = f (S (K + k) 2) := fun k => by simp [g, w]
  have htail : ∀ k, TailStep g (u k) (w k) (u (k + 1)) (w (k + 1)) := by
    intro k
    have hst := hseq.2 (K + k)
    have hlast2 : Fin.last (1 + 1) = (2 : Fin 3) := rfl
    have hmid1 : (Fin.last 1).castSucc = (1 : Fin 3) := rfl
    dsimp only [IsAlg2Step] at hst
    rw [hlast2, hmid1] at hst
    have h0k : S (K + k) 0 = x₀ := hx0_fix k
    have h0k1 : S (K + k + 1) 0 = x₀ := by rw [add_assoc]; exact hx0_fix (k + 1)
    have hxr : nmReflect (S (K + k)) 2 = x₀ + (u k - w k) := by
      unfold nmReflect
      rw [nmLine_dim2 (S (K + k)) 0 1 2 (by decide) (by decide) (by decide) 1, h0k]
      dsimp only [u, w]; module
    have hxoc : nmOutContract (S (K + k)) 2 = x₀ + ((3 / 4 : ℝ) • u k - (1 / 2 : ℝ) • w k) := by
      unfold nmOutContract
      rw [nmLine_dim2 (S (K + k)) 0 1 2 (by decide) (by decide) (by decide) (1 / 2), h0k]
      dsimp only [u, w]; module
    have hxic : nmInContract (S (K + k)) 2 = x₀ + ((1 / 4 : ℝ) • u k + (1 / 2 : ℝ) • w k) := by
      unfold nmInContract
      rw [nmLine_dim2 (S (K + k)) 0 1 2 (by decide) (by decide) (by decide) (-(1 / 2)), h0k]
      dsimp only [u, w]; module
    have hins_cases : ∀ v, IsInserted f (S (K + k)) v (S (K + k + 1)) →
        (S (K + k + 1) 1 = v ∧ S (K + k + 1) 2 = S (K + k) 1) ∨
        (S (K + k + 1) 1 = S (K + k) 1 ∧ S (K + k + 1) 2 = v) := by
      intro v ⟨j, _, _, hdef⟩
      have hj0 : j ≠ 0 := by
        intro hjeq
        have h1 := hdef 1
        simp only [hjeq] at h1
        have h1' : S (K + k + 1) 1 = S (K + k) 0 := by simpa using h1
        have hL1 := hL_le 1 (K + k + 1)
        rw [h1', h0k] at hL1
        linarith
      fin_cases j
      · exact (hj0 rfl).elim
      · left
        exact ⟨by simpa using hdef 1, by simpa using hdef 2⟩
      · right
        exact ⟨by simpa using hdef 1, by simpa using hdef 2⟩
    rcases hst with ⟨_, hlt, hins⟩ | ⟨hlt1, hlt2, hins⟩ | ⟨hlt1, _, hins⟩ |
      ⟨hle1, hlt2, hle_oc, hins⟩ | ⟨hle1, hlt_ic, hins⟩ | ⟨_, hshr⟩
    · -- Reflect: `f xr < f (S (K+k) 1)` forces `j = 1`.
      have hxr_lt : g (u k - w k) < g (u k) := by simpa [g, hxr, hgu] using hlt
      rcases hins_cases _ hins with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine TailStep.reflect hxr_lt ?_ ?_
        · change S (K + (k + 1)) 1 - x₀ = u k - w k
          rw [← add_assoc, h1, hxr]; abel
        · change S (K + (k + 1)) 2 - x₀ = u k
          rw [← add_assoc, h2]
      · -- Cannot insert at `j = 2` since `f xr < f (S (K+k) 1)`.
        rcases hins with ⟨j, hle_j, hfv_lt, hdef⟩
        have hj2 : j = 2 := by
          fin_cases j
          · exfalso
            have h1' : S (K + k + 1) 1 = S (K + k) 0 := by simpa using hdef 1
            have := hL_le 1 (K + k + 1); rw [h1', h0k] at this; linarith
          · exfalso
            have h2' : S (K + k + 1) 2 = S (K + k) 1 := by simpa using hdef 2
            have h1' : S (K + k + 1) 1 = nmReflect (S (K + k)) 2 := by simpa using hdef 1
            rw [h1] at h1'; rw [h1'] at hlt; exact lt_irrefl _ hlt
          · rfl
        have := hle_j 1 (by rw [hj2]; decide)
        linarith
    · -- Expand (xe) impossible since `f xe < f xr < f x₀ < L 1`.
      rcases hins_cases _ hins with ⟨h1, _⟩ | ⟨_, h2⟩
      · have := hL_le 1 (K + k + 1); rw [h1] at this; rw [h0k] at hlt1; linarith
      · have := hL_le 2 (K + k + 1); rw [h2] at this; rw [h0k] at hlt1; linarith [h12]
    · -- Expand (xr) impossible since `f xr < f x₀ < L 1`.
      rcases hins_cases _ hins with ⟨h1, _⟩ | ⟨_, h2⟩
      · have := hL_le 1 (K + k + 1); rw [h1] at this; rw [h0k] at hlt1; linarith
      · have := hL_le 2 (K + k + 1); rw [h2] at this; rw [h0k] at hlt1; linarith [h12]
    · -- Outside contraction:
      have h1 : g (u k) ≤ g (u k - w k) := by simpa [g, hxr, hgu] using hle1
      have h2 : g (u k - w k) < g (w k) := by simpa [g, hxr, hgw] using hlt2
      have h3 : g ((3 / 4 : ℝ) • u k - (1 / 2 : ℝ) • w k) ≤ g (u k - w k) := by
        simpa [g, hxr, hxoc] using hle_oc
      rcases hins_cases _ hins with ⟨hs1, hs2⟩ | ⟨hs1, hs2⟩
      · refine TailStep.out2 h1 h2 h3 ?_ ?_
        · change S (K + (k + 1)) 1 - x₀ = _
          rw [← add_assoc, hs1, hxoc]; abel
        · change S (K + (k + 1)) 2 - x₀ = u k
          rw [← add_assoc, hs2]
      · refine TailStep.out3 h1 h2 h3 ?_ ?_
        · change S (K + (k + 1)) 1 - x₀ = u k
          rw [← add_assoc, hs1]
        · change S (K + (k + 1)) 2 - x₀ = _
          rw [← add_assoc, hs2, hxoc]; abel
    · -- Inside contraction:
      have h1 : g (w k) ≤ g (u k - w k) := by simpa [g, hxr, hgw] using hle1
      have h2 : g ((1 / 4 : ℝ) • u k + (1 / 2 : ℝ) • w k) < g (w k) := by
        simpa [g, hxic, hgw] using hlt_ic
      rcases hins_cases _ hins with ⟨hs1, hs2⟩ | ⟨hs1, hs2⟩
      · refine TailStep.in2 h1 h2 ?_ ?_
        · change S (K + (k + 1)) 1 - x₀ = _
          rw [← add_assoc, hs1, hxic]; abel
        · change S (K + (k + 1)) 2 - x₀ = u k
          rw [← add_assoc, hs2]
      · refine TailStep.in3 h1 h2 ?_ ?_
        · change S (K + (k + 1)) 1 - x₀ = u k
          rw [← add_assoc, hs1]
        · change S (K + (k + 1)) 2 - x₀ = _
          rw [← add_assoc, hs2, hxic]; abel
    · -- Shrink step:
      rcases hshr with ⟨σ, hx', _, _⟩
      have hσ0 : σ 0 = 0 := by
        by_contra hne0
        have hne_s : σ.symm 0 ≠ 0 := by
          intro h
          have heq := Equiv.apply_symm_apply σ 0
          rw [h] at heq
          exact hne0 heq
        have hge1_lem : ∀ a : Fin 3, a ≠ 0 → (1 : Fin 3) ≤ a := by decide
        have hge1 : (1 : Fin 3) ≤ σ.symm 0 := hge1_lem (σ.symm 0) hne_s
        have hle1 := hsort (K + k + 1) hge1
        change f (S (K + k + 1) 1) ≤ f (S (K + k + 1) (σ.symm 0)) at hle1
        rw [hx' (σ.symm 0), Equiv.apply_symm_apply, h0k, ← two_smul ℝ x₀, smul_smul] at hle1
        norm_num at hle1
        linarith [hL_le 1 (K + k + 1)]
      have h12_cases : (σ 1 = 1 ∧ σ 2 = 2) ∨ (σ 1 = 2 ∧ σ 2 = 1) := by
        have h1ne : σ 1 ≠ 0 := fun h => by have := σ.injective (h.trans hσ0.symm); exact absurd this (by decide)
        have h2ne : σ 2 ≠ 0 := fun h => by have := σ.injective (h.trans hσ0.symm); exact absurd this (by decide)
        have h12ne : σ 1 ≠ σ 2 := fun h => absurd (σ.injective h) (by decide)
        have hlem : ∀ a b : Fin 3, a ≠ 0 → b ≠ 0 → a ≠ b → (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) := by decide
        exact hlem (σ 1) (σ 2) h1ne h2ne h12ne
      apply TailStep.shrink
      rcases h12_cases with ⟨hσ1, hσ2⟩ | ⟨hσ1, hσ2⟩
      · left
        constructor
        · change S (K + (k + 1)) 1 - x₀ = (1 / 2 : ℝ) • u k
          rw [← add_assoc, hx' 1, hσ1, h0k]; dsimp only [u]; module
        · change S (K + (k + 1)) 2 - x₀ = (1 / 2 : ℝ) • w k
          rw [← add_assoc, hx' 2, hσ2, h0k]; dsimp only [w]; module
      · right
        constructor
        · change S (K + (k + 1)) 1 - x₀ = (1 / 2 : ℝ) • w k
          rw [← add_assoc, hx' 1, hσ1, h0k]; dsimp only [w]; module
        · change S (K + (k + 1)) 2 - x₀ = (1 / 2 : ℝ) • u k
          rw [← add_assoc, hx' 2, hσ2, h0k]; dsimp only [u]; module
  have hlim_u : Tendsto (fun k => g (u k)) atTop (nhds (L 1)) := by
    have hshift : Tendsto (fun k => f (S (K + k) 1)) atTop (nhds (L 1)) :=
      (hlim 1).comp ((tendsto_add_atTop_nat K).congr fun k => add_comm k K)
    exact hshift.congr (fun k => (hgu k).symm)
  exact no_gap_two_simplex (f := g)
    (quasiconvexOn_translate hqc x₀)
    (upperSemicontinuousAt_translate husc x₀)
    (by simpa [g] using hfx₀)
    (fun k => by rw [hgu k]; exact hL_le 1 (K + k))
    (fun k => by rw [hgu k, hgw k]; exact hsort (K + k) (by decide : (1 : Fin 3) ≤ 2))
    hlim_u
    htail

/-- Corollary for continuous quasiconvex functions (Algorithm 2). -/
theorem alg2_converges_R2_continuous [CompleteSpace E]
    {f : E → ℝ} {S : ℕ → Fin 3 → E}
    (hqc : QuasiconvexOn ℝ Set.univ f)
    (hcont : Continuous f)
    (hbdd : BddBelow (Set.range f))
    (hseq : IsAlg2Seq f S) :
    (⨅ k, f (S k 0)) = (⨅ k, f (S k 1)) ∧ (⨅ k, f (S k 1)) = (⨅ k, f (S k 2)) :=
  alg2_converges_R2 hqc hcont.upperSemicontinuous hbdd hseq

/-- Explicit limit (`Tendsto`) form of Theorem B1 (Algorithm 2 on `ℝ²` / any real Banach space):
    all three vertex value sequences converge to a common finite limit `L`. -/
theorem alg2_converges_R2_tendsto [CompleteSpace E]
    {f : E → ℝ} {S : ℕ → Fin 3 → E}
    (hqc : QuasiconvexOn ℝ Set.univ f)
    (husc : UpperSemicontinuous f)
    (hbdd : BddBelow (Set.range f))
    (hseq : IsAlg2Seq f S) :
    ∃ L : ℝ, ∀ i : Fin 3, Tendsto (fun k => f (S k i)) atTop (nhds L) := by
  have hlim := (alg2_tendsto_limits hqc hbdd hseq).1
  have ⟨h01, h12⟩ := alg2_converges_R2 hqc husc hbdd hseq
  refine ⟨⨅ k, f (S k 0), fun i => ?_⟩
  fin_cases i
  · exact hlim 0
  · exact h01 ▸ hlim 1
  · exact (h01.trans h12) ▸ hlim 2

/-- **Theorem B2 (Algorithm 1 on `ℝ²` / any real Banach space)**:
    If `f : E → ℝ` is quasiconvex, upper semicontinuous, and bounded below, then EVERY
    Algorithm 1 trajectory `S : ℕ → Fin 3 → E` converges to a common limiting function value:
    `f_1^* = f_2^* = f_3^*`. -/
theorem alg1_converges_R2 [CompleteSpace E]
    {f : E → ℝ} {S : ℕ → Fin 3 → E}
    (hqc : QuasiconvexOn ℝ Set.univ f)
    (husc : UpperSemicontinuous f)
    (hbdd : BddBelow (Set.range f))
    (hseq : IsAlg1Seq f S) :
    (⨅ k, f (S k 0)) = (⨅ k, f (S k 1)) ∧ (⨅ k, f (S k 1)) = (⨅ k, f (S k 2)) := by
  have hanti := alg1_antitone hqc hseq
  have hlim := alg1_tendsto_limits hqc hbdd hseq
  set L : Fin 3 → ℝ := fun i => ⨅ k, f (S k i)
  have hbdd_i : ∀ i, BddBelow (Set.range (fun k => f (S k i))) := by
    intro i; rcases hbdd with ⟨c, hc⟩
    exact ⟨c, by rintro _ ⟨k, rfl⟩; exact hc ⟨S k i, rfl⟩⟩
  have hL_le : ∀ i k, L i ≤ f (S k i) := fun i k => ciInf_le (hbdd_i i) k
  -- Pick `i_max` maximizing `L i`.
  obtain ⟨i_max, _, himax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3)) L (by simp)
  -- By Theorem A2, some `i_mid ≠ i_max` has `L i_mid = L i_max`.
  rcases alg1_top_two_eq (d := 1) hqc husc hbdd hseq i_max (fun i => himax i (Finset.mem_univ i)) with
    ⟨i_mid, hmid_ne, hL_mid⟩
  change L i_mid = L i_max at hL_mid
  -- Let `i_min` be the remaining third index of `Fin 3`.
  have hfin3_third : ∀ a b : Fin 3, a ≠ b → ∃ c : Fin 3, c ≠ a ∧ c ≠ b := by decide
  obtain ⟨i_min, hmin_ne_mid, hmin_ne_max⟩ := hfin3_third i_mid i_max hmid_ne
  have hfin3_cover : ∀ a b c i : Fin 3, a ≠ b → a ≠ c → b ≠ c → i = a ∨ i = b ∨ i = c := by decide
  -- It suffices to prove `L i_min = L i_max`.
  suffices hL_min : L i_min = L i_max by
    have hall : ∀ i : Fin 3, L i = L i_max := by
      intro i
      rcases hfin3_cover i_min i_mid i_max i hmin_ne_mid hmin_ne_max hmid_ne with rfl | rfl | rfl
      · exact hL_min
      · exact hL_mid
      · rfl
    exact ⟨(hall 0).trans (hall 1).symm, (hall 1).trans (hall 2).symm⟩
  have hL_le_max : L i_min ≤ L i_max := himax i_min (Finset.mem_univ i_min)
  by_contra hne_min
  have hlt_min : L i_min < L i_max := lt_of_le_of_ne hL_le_max hne_min
  -- Choose `K` so that `f (S K i_min) < L i_max`.
  have hev : ∀ᶠ k in atTop, f (S k i_min) < L i_max := (hlim i_min).eventually (Iio_mem_nhds hlt_min)
  rw [eventually_atTop] at hev
  rcases hev with ⟨K, hK⟩
  set x₀ : E := S K i_min
  have hfx₀ : f x₀ < L i_max := hK K le_rfl
  -- Extract step data `(ℓ_k, m_k, h_k)` for all `k` via `Classical.choose`.
  have hstep_data : ∀ k, ∃ m h : Fin 3,
      i_min ≠ h ∧ m ≠ h ∧ i_min ≠ m ∧
      (∀ i, f (S (K + k) i_min) ≤ f (S (K + k) i)) ∧
      (∀ i, f (S (K + k) i) ≤ f (S (K + k) h)) ∧
      (∀ i, i ≠ h → f (S (K + k) i) ≤ f (S (K + k) m)) ∧
      let xr := nmReflect (S (K + k)) h
      let xe := nmExpand (S (K + k)) h
      let xoc := nmOutContract (S (K + k)) h
      let xic := nmInContract (S (K + k)) h
      ((f (S (K + k) i_min) ≤ f xr ∧ f xr < f (S (K + k) m) ∧
          S (K + k + 1) = Function.update (S (K + k)) h xr) ∨
       (f xr < f (S (K + k) i_min) ∧ f xe < f xr ∧
          S (K + k + 1) = Function.update (S (K + k)) h xe) ∨
       (f xr < f (S (K + k) i_min) ∧ f xr ≤ f xe ∧
          S (K + k + 1) = Function.update (S (K + k)) h xr) ∨
       (f (S (K + k) m) ≤ f xr ∧ f xr < f (S (K + k) h) ∧ f xoc ≤ f xr ∧
          S (K + k + 1) = Function.update (S (K + k)) h xoc) ∨
       (f (S (K + k) h) ≤ f xr ∧ f xic < f (S (K + k) h) ∧
          S (K + k + 1) = Function.update (S (K + k)) h xic) ∨
       (((f (S (K + k) m) ≤ f xr ∧ f xr < f (S (K + k) h) ∧ f xr < f xoc) ∨
         (f (S (K + k) h) ≤ f xr ∧ f (S (K + k) h) ≤ f xic)) ∧
        ∀ i, S (K + k + 1) i = (1 / 2 : ℝ) • (S (K + k) i + S (K + k) i_min))) := by
    intro k
    rcases hseq (K + k) with ⟨ℓ, m, h, hmh, hmin, hmax, hm, hbr⟩
    have hlt_k : f (S (K + k) i_min) < L i_max :=
      lt_of_le_of_lt (hanti i_min (Nat.le_add_right K k)) hfx₀
    have hℓ_eq : ℓ = i_min := by
      by_contra hne
      have hcov : ℓ = i_mid ∨ ℓ = i_max := by
        rcases hfin3_cover i_min i_mid i_max ℓ hmin_ne_mid hmin_ne_max hmid_ne with rfl | h1 | h2
        · exact (hne rfl).elim
        · exact Or.inl h1
        · exact Or.inr h2
      have hge : L i_max ≤ f (S (K + k) ℓ) := by
        rcases hcov with hℓ | hℓ
        · rw [hℓ, ← hL_mid]; exact hL_le i_mid (K + k)
        · rw [hℓ]; exact hL_le i_max (K + k)
      have hle_min := hmin i_min
      linarith
    rcases hℓ_eq.symm with rfl
    have hℓh : i_min ≠ h := by
      intro hEq
      have h1 : L i_max ≤ f (S (K + k) i_max) := hL_le i_max (K + k)
      have h2 : f (S (K + k) i_max) ≤ f (S (K + k) i_min) := hEq ▸ hmax i_max
      linarith
    have hℓm : i_min ≠ m := by
      intro hEq
      by_cases h_eq_max : h = i_max
      · have h1 : L i_max ≤ f (S (K + k) i_mid) := by rw [← hL_mid]; exact hL_le i_mid (K + k)
        have h2 : f (S (K + k) i_mid) ≤ f (S (K + k) i_min) :=
          hEq ▸ hm i_mid (by rw [h_eq_max]; exact hmid_ne)
        linarith
      · have h1 : L i_max ≤ f (S (K + k) i_max) := hL_le i_max (K + k)
        have h2 : f (S (K + k) i_max) ≤ f (S (K + k) i_min) :=
          hEq ▸ hm i_max (Ne.symm h_eq_max)
        linarith
    exact ⟨m, h, hℓh, hmh, hℓm, hmin, hmax, hm, hbr⟩
  -- Prove `S (K + k) i_min = x₀` for all `k`.
  have hx0_fix : ∀ k, S (K + k) i_min = x₀ := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← add_assoc]
      rcases hstep_data k with ⟨m, h, hℓh, _, _, _, _, _, hbr⟩
      rcases hbr with ⟨_, _, hup⟩ | ⟨_, _, hup⟩ | ⟨_, _, hup⟩ | ⟨_, _, _, hup⟩ | ⟨_, _, hup⟩ | ⟨_, hshr⟩
      · rw [hup, Function.update_of_ne hℓh, ih]
      · rw [hup, Function.update_of_ne hℓh, ih]
      · rw [hup, Function.update_of_ne hℓh, ih]
      · rw [hup, Function.update_of_ne hℓh, ih]
      · rw [hup, Function.update_of_ne hℓh, ih]
      · rw [hshr i_min, ih, ← two_smul ℝ x₀, smul_smul]; norm_num
  -- Choose canonical `(mk k, hk k)` for each `k` from `hstep_data`.
  choose mk hk hstep_k using hstep_data
  have hfin3_pair : ∀ a b c x y : Fin 3, a ≠ b → a ≠ c → b ≠ c →
      x ≠ a → y ≠ a → x ≠ y → (x = b ∧ y = c) ∨ (x = c ∧ y = b) := by decide
  have hmk_hk_pair : ∀ k, (mk k = i_mid ∧ hk k = i_max) ∨ (mk k = i_max ∧ hk k = i_mid) := by
    intro k
    have ⟨hℓh, hmh, hℓm, _⟩ := hstep_k k
    exact hfin3_pair i_min i_mid i_max (mk k) (hk k) hmin_ne_mid hmin_ne_max hmid_ne
      hℓm.symm hℓh.symm hmh
  let g : E → ℝ := fun y => f (x₀ + y)
  let u : ℕ → E := fun k => S (K + k) (mk k) - x₀
  let w : ℕ → E := fun k => S (K + k) (hk k) - x₀
  have hgu : ∀ k, g (u k) = f (S (K + k) (mk k)) := fun k => by simp [g, u]
  have hgw : ∀ k, g (w k) = f (S (K + k) (hk k)) := fun k => by simp [g, w]
  have hL_mk : ∀ k, L i_max ≤ f (S (K + k) (mk k)) := by
    intro k
    rcases hmk_hk_pair k with ⟨hm, _⟩ | ⟨hm, _⟩
    · rw [hm, ← hL_mid]; exact hL_le i_mid (K + k)
    · rw [hm]; exact hL_le i_max (K + k)
  have hL_hk : ∀ k, L i_max ≤ f (S (K + k) (hk k)) := by
    intro k
    rcases hmk_hk_pair k with ⟨_, hh⟩ | ⟨_, hh⟩
    · rw [hh]; exact hL_le i_max (K + k)
    · rw [hh, ← hL_mid]; exact hL_le i_mid (K + k)
  have htail : ∀ k, TailStep g (u k) (w k) (u (k + 1)) (w (k + 1)) := by
    intro k
    have ⟨hℓh, hmh, hℓm, _, hmax_k, _, hbr⟩ := hstep_k k
    have h0k : S (K + k) i_min = x₀ := hx0_fix k
    have hxr : nmReflect (S (K + k)) (hk k) = x₀ + (u k - w k) := by
      unfold nmReflect
      rw [nmLine_dim2 (S (K + k)) i_min (mk k) (hk k) hℓm hℓh hmh 1, h0k]
      dsimp only [u, w]; module
    have hxoc : nmOutContract (S (K + k)) (hk k) = x₀ + ((3 / 4 : ℝ) • u k - (1 / 2 : ℝ) • w k) := by
      unfold nmOutContract
      rw [nmLine_dim2 (S (K + k)) i_min (mk k) (hk k) hℓm hℓh hmh (1 / 2), h0k]
      dsimp only [u, w]; module
    have hxic : nmInContract (S (K + k)) (hk k) = x₀ + ((1 / 4 : ℝ) • u k + (1 / 2 : ℝ) • w k) := by
      unfold nmInContract
      rw [nmLine_dim2 (S (K + k)) i_min (mk k) (hk k) hℓm hℓh hmh (-(1 / 2)), h0k]
      dsimp only [u, w]; module
    -- Next pair `(mk (k+1), hk (k+1))` is either `(mk k, hk k)` or `(hk k, mk k)`.
    have hnext_pair : (mk (k + 1) = mk k ∧ hk (k + 1) = hk k) ∨
        (mk (k + 1) = hk k ∧ hk (k + 1) = mk k) := by
      rcases hmk_hk_pair k with ⟨hm0, hh0⟩ | ⟨hm0, hh0⟩ <;>
        rcases hmk_hk_pair (k + 1) with ⟨hm1, hh1⟩ | ⟨hm1, hh1⟩
      · left; exact ⟨hm1.trans hm0.symm, hh1.trans hh0.symm⟩
      · right; exact ⟨hm1.trans hh0.symm, hh1.trans hm0.symm⟩
      · right; exact ⟨hm1.trans hh0.symm, hh1.trans hm0.symm⟩
      · left; exact ⟨hm1.trans hm0.symm, hh1.trans hh0.symm⟩
    rcases hbr with ⟨_, hlt, hup⟩ | ⟨hlt1, hlt2, hup⟩ | ⟨hlt1, _, hup⟩ |
      ⟨hle1, hlt2, hle_oc, hup⟩ | ⟨hle1, hlt_ic, hup⟩ | ⟨_, hshr⟩
    · -- Reflect: `f xr < f (S (K+k) (mk k))` forces `mk (k+1) = hk k, hk (k+1) = mk k`.
      have hxr_lt : g (u k - w k) < g (u k) := by simpa [g, hxr, hgu] using hlt
      rcases hnext_pair with ⟨hm1, hh1⟩ | ⟨hm1, hh1⟩
      · exfalso
        have hmax1 := (hstep_k (k + 1)).2.2.2.2.1 (mk (k + 1))
        rw [← add_assoc, hm1, hh1, hup, Function.update_self, Function.update_of_ne hmh] at hmax1
        linarith
      · refine TailStep.reflect hxr_lt ?_ ?_
        · change S (K + (k + 1)) (mk (k + 1)) - x₀ = u k - w k
          rw [← add_assoc, hm1, hup, Function.update_self, hxr]; abel
        · change S (K + (k + 1)) (hk (k + 1)) - x₀ = u k
          rw [← add_assoc, hh1, hup, Function.update_of_ne hmh]
    · -- Expand (xe) impossible.
      have hge := hL_hk k
      have hge1 : L i_max ≤ f (S (K + k + 1) (hk k)) := by
        rcases hmk_hk_pair k with ⟨_, hh⟩ | ⟨_, hh⟩
        · rw [hh]; exact hL_le i_max (K + k + 1)
        · rw [hh, ← hL_mid]; exact hL_le i_mid (K + k + 1)
      rw [hup, Function.update_self] at hge1
      rw [h0k] at hlt1
      linarith
    · -- Expand (xr) impossible.
      have hge1 : L i_max ≤ f (S (K + k + 1) (hk k)) := by
        rcases hmk_hk_pair k with ⟨_, hh⟩ | ⟨_, hh⟩
        · rw [hh]; exact hL_le i_max (K + k + 1)
        · rw [hh, ← hL_mid]; exact hL_le i_mid (K + k + 1)
      rw [hup, Function.update_self] at hge1
      rw [h0k] at hlt1
      linarith
    · -- Outside contraction:
      have h1 : g (u k) ≤ g (u k - w k) := by simpa [g, hxr, hgu] using hle1
      have h2 : g (u k - w k) < g (w k) := by simpa [g, hxr, hgw] using hlt2
      have h3 : g ((3 / 4 : ℝ) • u k - (1 / 2 : ℝ) • w k) ≤ g (u k - w k) := by
        simpa [g, hxr, hxoc] using hle_oc
      rcases hnext_pair with ⟨hm1, hh1⟩ | ⟨hm1, hh1⟩
      · refine TailStep.out3 h1 h2 h3 ?_ ?_
        · change S (K + (k + 1)) (mk (k + 1)) - x₀ = u k
          rw [← add_assoc, hm1, hup, Function.update_of_ne hmh]
        · change S (K + (k + 1)) (hk (k + 1)) - x₀ = _
          rw [← add_assoc, hh1, hup, Function.update_self, hxoc]; abel
      · refine TailStep.out2 h1 h2 h3 ?_ ?_
        · change S (K + (k + 1)) (mk (k + 1)) - x₀ = _
          rw [← add_assoc, hm1, hup, Function.update_self, hxoc]; abel
        · change S (K + (k + 1)) (hk (k + 1)) - x₀ = u k
          rw [← add_assoc, hh1, hup, Function.update_of_ne hmh]
    · -- Inside contraction:
      have h1 : g (w k) ≤ g (u k - w k) := by simpa [g, hxr, hgw] using hle1
      have h2 : g ((1 / 4 : ℝ) • u k + (1 / 2 : ℝ) • w k) < g (w k) := by
        simpa [g, hxic, hgw] using hlt_ic
      rcases hnext_pair with ⟨hm1, hh1⟩ | ⟨hm1, hh1⟩
      · refine TailStep.in3 h1 h2 ?_ ?_
        · change S (K + (k + 1)) (mk (k + 1)) - x₀ = u k
          rw [← add_assoc, hm1, hup, Function.update_of_ne hmh]
        · change S (K + (k + 1)) (hk (k + 1)) - x₀ = _
          rw [← add_assoc, hh1, hup, Function.update_self, hxic]; abel
      · refine TailStep.in2 h1 h2 ?_ ?_
        · change S (K + (k + 1)) (mk (k + 1)) - x₀ = _
          rw [← add_assoc, hm1, hup, Function.update_self, hxic]; abel
        · change S (K + (k + 1)) (hk (k + 1)) - x₀ = u k
          rw [← add_assoc, hh1, hup, Function.update_of_ne hmh]
    · -- Shrink:
      apply TailStep.shrink
      rcases hnext_pair with ⟨hm1, hh1⟩ | ⟨hm1, hh1⟩
      · left
        constructor
        · change S (K + (k + 1)) (mk (k + 1)) - x₀ = (1 / 2 : ℝ) • u k
          rw [← add_assoc, hm1, hshr (mk k), h0k]; dsimp only [u]; module
        · change S (K + (k + 1)) (hk (k + 1)) - x₀ = (1 / 2 : ℝ) • w k
          rw [← add_assoc, hh1, hshr (hk k), h0k]; dsimp only [w]; module
      · right
        constructor
        · change S (K + (k + 1)) (mk (k + 1)) - x₀ = (1 / 2 : ℝ) • w k
          rw [← add_assoc, hm1, hshr (hk k), h0k]; dsimp only [w]; module
        · change S (K + (k + 1)) (hk (k + 1)) - x₀ = (1 / 2 : ℝ) • u k
          rw [← add_assoc, hh1, hshr (mk k), h0k]; dsimp only [u]; module
  -- Show `g (u k) → L i_max` by squeezing between `L i_max` and `max (f (S (K+k) i_mid)) (f (S (K+k) i_max))`.
  have hlim_u : Tendsto (fun k => g (u k)) atTop (nhds (L i_max)) := by
    have hadd : Tendsto (fun k => K + k) atTop atTop :=
      (tendsto_add_atTop_nat K).congr fun k => add_comm k K
    have hlim_mid : Tendsto (fun k => f (S (K + k) i_mid)) atTop (nhds (L i_max)) := by
      rw [← hL_mid]; exact (hlim i_mid).comp hadd
    have hlim_max : Tendsto (fun k => f (S (K + k) i_max)) atTop (nhds (L i_max)) :=
      (hlim i_max).comp hadd
    have hlim_top : Tendsto (fun k => max (f (S (K + k) i_mid)) (f (S (K + k) i_max)))
        atTop (nhds (L i_max)) := by
      simpa using hlim_mid.max hlim_max
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_top
      (fun k => by rw [hgu k]; exact hL_mk k) (fun k => ?_)
    rw [hgu k]
    rcases hmk_hk_pair k with ⟨hm, _⟩ | ⟨hm, _⟩
    · rw [hm]; exact le_max_left _ _
    · rw [hm]; exact le_max_right _ _
  exact no_gap_two_simplex (f := g)
    (quasiconvexOn_translate hqc x₀)
    (upperSemicontinuousAt_translate husc x₀)
    (by simpa [g] using hfx₀)
    (fun k => by rw [hgu k]; exact hL_mk k)
    (fun k => by rw [hgu k, hgw k]; exact (hstep_k k).2.2.2.2.1 (mk k))
    hlim_u
    htail

/-- Corollary for continuous quasiconvex functions (Algorithm 1). -/
theorem alg1_converges_R2_continuous [CompleteSpace E]
    {f : E → ℝ} {S : ℕ → Fin 3 → E}
    (hqc : QuasiconvexOn ℝ Set.univ f)
    (hcont : Continuous f)
    (hbdd : BddBelow (Set.range f))
    (hseq : IsAlg1Seq f S) :
    (⨅ k, f (S k 0)) = (⨅ k, f (S k 1)) ∧ (⨅ k, f (S k 1)) = (⨅ k, f (S k 2)) :=
  alg1_converges_R2 hqc hcont.upperSemicontinuous hbdd hseq

/-- Explicit limit (`Tendsto`) form of Theorem B2 (Algorithm 1 on `ℝ²` / any real Banach space):
    all three vertex value sequences converge to a common finite limit `L`. -/
theorem alg1_converges_R2_tendsto [CompleteSpace E]
    {f : E → ℝ} {S : ℕ → Fin 3 → E}
    (hqc : QuasiconvexOn ℝ Set.univ f)
    (husc : UpperSemicontinuous f)
    (hbdd : BddBelow (Set.range f))
    (hseq : IsAlg1Seq f S) :
    ∃ L : ℝ, ∀ i : Fin 3, Tendsto (fun k => f (S k i)) atTop (nhds L) := by
  have hlim := alg1_tendsto_limits hqc hbdd hseq
  have ⟨h01, h12⟩ := alg1_converges_R2 hqc husc hbdd hseq
  refine ⟨⨅ k, f (S k 0), fun i => ?_⟩
  fin_cases i
  · exact hlim 0
  · exact h01 ▸ hlim 1
  · exact (h01.trans h12) ▸ hlim 2

/-! ### Step-Existence Lemmas (Non-Vacuity of Algorithm 1 and Algorithm 2 Trajectories) -/

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Insertion always exists for any simplex `x` and `v` with `f v < f (x (Fin.last (d+1)))`. -/
lemma isInserted_exists {d : ℕ} (f : E → ℝ) (x : Fin (d + 2) → E) (v : E)
    (hlt : f v < f (x (Fin.last (d + 1)))) :
    ∃ x' : Fin (d + 2) → E, IsInserted f x v x' := by
  classical
  have hne : (Finset.univ.filter (fun j : Fin (d + 2) => f v < f (x j))).Nonempty :=
    ⟨Fin.last (d + 1), by simp [hlt]⟩
  let j := (Finset.univ.filter (fun j : Fin (d + 2) => f v < f (x j))).min' hne
  have hj_mem : j ∈ Finset.univ.filter (fun j : Fin (d + 2) => f v < f (x j)) :=
    Finset.min'_mem _ hne
  have hfv_lt : f v < f (x j) := (Finset.mem_filter.mp hj_mem).2
  have hle_j : ∀ i : Fin (d + 2), i < j → f (x i) ≤ f v := by
    intro i hi
    by_contra hlt_i
    push Not at hlt_i
    have hi_mem : i ∈ Finset.univ.filter (fun j : Fin (d + 2) => f v < f (x j)) := by
      simp [hlt_i]
    exact not_lt.mpr (Finset.min'_le _ i hi_mem) hi
  let x' : Fin (d + 2) → E := fun i =>
    if i < j then x i else if i = j then v else x ⟨i.1 - 1, by omega⟩
  exact ⟨x', j, hle_j, hfv_lt, fun i => by dsimp only [x']; split_ifs <;> rfl⟩

/-- Shrink always exists for any simplex `x` in Algorithm 2. -/
lemma isAlg2Shrink_exists {d : ℕ} (f : E → ℝ) (x : Fin (d + 2) → E) :
    ∃ x' : Fin (d + 2) → E, IsAlg2Shrink f x x' := by
  classical
  let z : Fin (d + 2) → E := fun i => (1 / 2 : ℝ) • (x 0 + x i)
  let σ₀ : Equiv.Perm (Fin (d + 2)) := Tuple.sort (f ∘ z)
  have hmono₀ : Monotone (f ∘ z ∘ σ₀) := Tuple.monotone_sort (f ∘ z)
  by_cases h0min : ∀ i : Fin (d + 2), f (x 0) ≤ f (z i)
  · -- Swap `0` and `σ₀.symm 0` so `x' 0 = z 0 = x 0` while preserving monotonicity!
    let σ : Equiv.Perm (Fin (d + 2)) := Equiv.swap 0 (σ₀.symm 0) |>.trans σ₀
    have hσ0 : σ 0 = 0 := by simp [σ]
    have hz0 : z 0 = x 0 := by
      dsimp only [z]; rw [← two_smul ℝ (x 0), smul_smul]; norm_num
    have hfz0_le : ∀ i, f (z 0) ≤ f (z i) := fun i => by rw [hz0]; exact h0min i
    have hfz_eq : f (z (σ₀ 0)) = f (z 0) := by
      have h1 : f (z 0) ≤ f (z (σ₀ 0)) := hfz0_le (σ₀ 0)
      have h2 : f (z (σ₀ 0)) ≤ f (z (σ₀ (σ₀.symm 0))) := hmono₀ (Fin.zero_le _)
      rw [Equiv.apply_symm_apply] at h2
      exact le_antisymm h2 h1
    have hval_eq : ∀ i, f (z (σ i)) = f (z (σ₀ i)) := by
      intro i
      by_cases hi0 : i = 0
      · subst hi0; rw [hσ0, hfz_eq]
      · by_cases his : i = σ₀.symm 0
        · subst his
          have hσi : σ (σ₀.symm 0) = σ₀ 0 := by simp [σ]
          rw [hσi, Equiv.apply_symm_apply, hfz_eq]
        · have hσi : σ i = σ₀ i := by simp [σ, Equiv.swap_apply_of_ne_of_ne hi0 his]
          rw [hσi]
    refine ⟨z ∘ σ, σ, fun i => rfl, ?_, fun _ => by simp [Function.comp, hσ0, hz0]⟩
    intro a b hab
    change f (z (σ a)) ≤ f (z (σ b))
    rw [hval_eq a, hval_eq b]
    exact hmono₀ hab
  · refine ⟨z ∘ σ₀, σ₀, fun i => rfl, ?_, fun h => (h0min h).elim⟩
    intro a b hab
    exact hmono₀ hab

/-- Every sorted simplex has a next Algorithm 2 iterate. -/
lemma alg2_step_exists {d : ℕ} (f : E → ℝ) (x : Fin (d + 2) → E) (hsort : IsSorted f x) :
    ∃ x' : Fin (d + 2) → E, IsAlg2Step f x x' := by
  let h := Fin.last (d + 1)
  let m := (Fin.last d).castSucc
  let xr := nmReflect x h
  let xe := nmExpand x h
  let xoc := nmOutContract x h
  let xic := nmInContract x h
  have hmh : f (x m) ≤ f (x h) := hsort (by simp [m, h, Fin.le_iff_val_le_val])
  have h0h : f (x 0) ≤ f (x h) := hsort (Fin.zero_le h)
  by_cases hlt_r0 : f xr < f (x 0)
  · by_cases hlt_er : f xe < f xr
    · rcases isInserted_exists f x xe (lt_of_lt_of_le (lt_trans hlt_er hlt_r0) h0h) with ⟨x', hx'⟩
      exact ⟨x', Or.inr (Or.inl ⟨hlt_r0, hlt_er, hx'⟩)⟩
    · push Not at hlt_er
      rcases isInserted_exists f x xr (lt_of_lt_of_le hlt_r0 h0h) with ⟨x', hx'⟩
      exact ⟨x', Or.inr (Or.inr (Or.inl ⟨hlt_r0, hlt_er, hx'⟩))⟩
  · push Not at hlt_r0
    by_cases hlt_rm : f xr < f (x m)
    · rcases isInserted_exists f x xr (lt_of_lt_of_le hlt_rm hmh) with ⟨x', hx'⟩
      exact ⟨x', Or.inl ⟨hlt_r0, hlt_rm, hx'⟩⟩
    · push Not at hlt_rm
      by_cases hlt_rh : f xr < f (x h)
      · by_cases hle_oc : f xoc ≤ f xr
        · rcases isInserted_exists f x xoc (lt_of_le_of_lt hle_oc hlt_rh) with ⟨x', hx'⟩
          exact ⟨x', Or.inr (Or.inr (Or.inr (Or.inl ⟨hlt_rm, hlt_rh, hle_oc, hx'⟩)))⟩
        · push Not at hle_oc
          rcases isAlg2Shrink_exists f x with ⟨x', hx'⟩
          exact ⟨x', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inl ⟨hlt_rm, hlt_rh, hle_oc⟩, hx'⟩))))⟩
      · push Not at hlt_rh
        by_cases hlt_ic : f xic < f (x h)
        · rcases isInserted_exists f x xic hlt_ic with ⟨x', hx'⟩
          exact ⟨x', Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hlt_rh, hlt_ic, hx'⟩))))⟩
        · push Not at hlt_ic
          rcases isAlg2Shrink_exists f x with ⟨x', hx'⟩
          exact ⟨x', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inr ⟨hlt_rh, hlt_ic⟩, hx'⟩))))⟩

/-- For any quasiconvex `f` and sorted `S₀`, an infinite Algorithm 2 sequence starting at `S₀` exists. -/
theorem alg2_seq_exists {d : ℕ} (f : E → ℝ) (S₀ : Fin (d + 2) → E)
    (hqc : QuasiconvexOn ℝ Set.univ f) (hsort0 : IsSorted f S₀) :
    ∃ S : ℕ → Fin (d + 2) → E, S 0 = S₀ ∧ IsAlg2Seq f S := by
  let step : {x : Fin (d + 2) → E // IsSorted f x} → {x : Fin (d + 2) → E // IsSorted f x} :=
    fun ⟨x, hx⟩ =>
      let ex := alg2_step_exists f x hx
      ⟨Classical.choose ex, (alg2_step_sorted_and_le hqc hx (Classical.choose_spec ex)).1⟩
  let seq : ℕ → {x : Fin (d + 2) → E // IsSorted f x} :=
    fun k => step^[k] ⟨S₀, hsort0⟩
  refine ⟨fun k => (seq k).1, rfl, hsort0, fun k => ?_⟩
  dsimp only
  have hsucc : seq (k + 1) = step (seq k) := Function.iterate_succ_apply' step k ⟨S₀, hsort0⟩
  rw [hsucc]
  exact Classical.choose_spec (alg2_step_exists f (seq k).1 (seq k).2)

/-- Every simplex has a next Algorithm 1 iterate. -/
lemma alg1_step_exists {d : ℕ} (f : E → ℝ) (x : Fin (d + 2) → E) :
    ∃ x' : Fin (d + 2) → E, IsAlg1Step f x x' := by
  let σ : Equiv.Perm (Fin (d + 2)) := Tuple.sort (f ∘ x)
  have hmono : Monotone (f ∘ x ∘ σ) := Tuple.monotone_sort (f ∘ x)
  let ℓ : Fin (d + 2) := σ 0
  let m : Fin (d + 2) := σ (Fin.last d).castSucc
  let h : Fin (d + 2) := σ (Fin.last (d + 1))
  have hmh : m ≠ h := fun heq => by
    have := σ.injective heq
    have : ((Fin.last d).castSucc : Fin (d + 2)).1 = (Fin.last (d + 1)).1 := congrArg Fin.val this
    simp at this
  have hmin : ∀ i, f (x ℓ) ≤ f (x i) := fun i => by
    have := hmono (Fin.zero_le (σ.symm i))
    simpa [ℓ, Function.comp] using this
  have hmax : ∀ i, f (x i) ≤ f (x h) := fun i => by
    have := hmono (Fin.le_last (σ.symm i))
    simpa [h, Function.comp] using this
  have hm : ∀ i, i ≠ h → f (x i) ≤ f (x m) := fun i hi => by
    have hne : σ.symm i ≠ Fin.last (d + 1) := fun heq => hi (by simpa [h, heq] using (Equiv.apply_symm_apply σ i).symm)
    have hle : σ.symm i ≤ (Fin.last d).castSucc := by
      rw [Fin.le_def]
      have hlt : (σ.symm i).1 < d + 1 := lt_of_le_of_ne (Nat.le_of_lt_succ (σ.symm i).2) (fun e => hne (Fin.ext e))
      simp; omega
    have := hmono hle
    simpa [m, Function.comp] using this
  let xr := nmReflect x h
  let xe := nmExpand x h
  let xoc := nmOutContract x h
  let xic := nmInContract x h
  by_cases hlt_r0 : f xr < f (x ℓ)
  · by_cases hlt_er : f xe < f xr
    · exact ⟨Function.update x h xe, ℓ, m, h, hmh, hmin, hmax, hm, Or.inr (Or.inl ⟨hlt_r0, hlt_er, rfl⟩)⟩
    · push Not at hlt_er
      exact ⟨Function.update x h xr, ℓ, m, h, hmh, hmin, hmax, hm, Or.inr (Or.inr (Or.inl ⟨hlt_r0, hlt_er, rfl⟩))⟩
  · push Not at hlt_r0
    by_cases hlt_rm : f xr < f (x m)
    · exact ⟨Function.update x h xr, ℓ, m, h, hmh, hmin, hmax, hm, Or.inl ⟨hlt_r0, hlt_rm, rfl⟩⟩
    · push Not at hlt_rm
      by_cases hlt_rh : f xr < f (x h)
      · by_cases hle_oc : f xoc ≤ f xr
        · exact ⟨Function.update x h xoc, ℓ, m, h, hmh, hmin, hmax, hm, Or.inr (Or.inr (Or.inr (Or.inl ⟨hlt_rm, hlt_rh, hle_oc, rfl⟩)))⟩
        · push Not at hle_oc
          exact ⟨fun i => (1 / 2 : ℝ) • (x i + x ℓ), ℓ, m, h, hmh, hmin, hmax, hm, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inl ⟨hlt_rm, hlt_rh, hle_oc⟩, fun _ => rfl⟩))))⟩
      · push Not at hlt_rh
        by_cases hlt_ic : f xic < f (x h)
        · exact ⟨Function.update x h xic, ℓ, m, h, hmh, hmin, hmax, hm, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hlt_rh, hlt_ic, rfl⟩))))⟩
        · push Not at hlt_ic
          exact ⟨fun i => (1 / 2 : ℝ) • (x i + x ℓ), ℓ, m, h, hmh, hmin, hmax, hm, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inr ⟨hlt_rh, hlt_ic⟩, fun _ => rfl⟩))))⟩

/-- For any `f` and initial simplex `S₀`, an infinite Algorithm 1 sequence starting at `S₀` exists. -/
theorem alg1_seq_exists {d : ℕ} (f : E → ℝ) (S₀ : Fin (d + 2) → E) :
    ∃ S : ℕ → Fin (d + 2) → E, S 0 = S₀ ∧ IsAlg1Seq f S := by
  let step : (Fin (d + 2) → E) → (Fin (d + 2) → E) :=
    fun x => Classical.choose (alg1_step_exists f x)
  refine ⟨fun k => step^[k] S₀, rfl, fun k => ?_⟩
  dsimp only
  rw [Function.iterate_succ_apply']
  exact Classical.choose_spec (alg1_step_exists f (step^[k] S₀))

end NelderMeadDefinitions

/-! ## Part 6: Sharp Counterexamples Without Upper Semicontinuity -/

section Counterexamples

abbrev R2 := Fin 2 → ℝ

/-- 2D determinant measuring non-degeneracy of a 2-simplex `(x₀, x₁, x₂)` via `(x₁ - x₀, x₂ - x₀)`. -/
def det2 (u v : R2) : ℝ := u 0 * v 1 - u 1 * v 0

lemma det2_ne_zero_fst_ne_zero {u v : R2} (h : det2 u v ≠ 0) : u ≠ 0 := by
  intro hu; apply h; simp [det2, hu]

lemma det2_ne_zero_snd_ne_zero {u v : R2} (h : det2 u v ≠ 0) : v ≠ 0 := by
  intro hv; apply h; simp [det2, hv]

lemma det2_lin_comb_ne_zero {u v : R2} (h : det2 u v ≠ 0) {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) :
    a • u + b • v ≠ 0 := by
  intro hzero
  have h0 : a * u 0 + b * v 0 = 0 := by
    have := congrFun hzero 0; simpa using this
  have h1 : a * u 1 + b * v 1 = 0 := by
    have := congrFun hzero 1; simpa using this
  apply h
  rcases hab with ha | hb
  · have : a * (u 0 * v 1 - u 1 * v 0) = 0 := by
      calc a * (u 0 * v 1 - u 1 * v 0)
          = (a * u 0 + b * v 0) * v 1 - (a * u 1 + b * v 1) * v 0 := by ring
        _ = 0 := by rw [h0, h1]; ring
    exact (mul_eq_zero.mp this).resolve_left ha
  · have : b * (u 0 * v 1 - u 1 * v 0) = 0 := by
      calc b * (u 0 * v 1 - u 1 * v 0)
          = u 0 * (a * u 1 + b * v 1) - u 1 * (a * u 0 + b * v 0) := by ring
        _ = 0 := by rw [h0, h1]; ring
    exact (mul_eq_zero.mp this).resolve_left hb

/-! ### Counterexample 1: Quasiconvex, Lower Semicontinuous, Coercive Function with `0 = f₁* < 1 = f₂* < 2 = f₃*` -/

/-- Counterexample 1: refutes both `f₁* = f₂*` AND Galántai's unqualified claim `f₂* = f₃*`. -/
noncomputable def fThree (x : R2) : ℝ :=
  max (if x = 0 then (0 : ℝ) else if x 1 = 0 then 1 else 2) (|x 0| + |x 1|)

lemma fThree_nonneg (x : R2) : 0 ≤ fThree x := by
  unfold fThree
  exact le_trans (by positivity : (0 : ℝ) ≤ |x 0| + |x 1|) (le_max_right _ _)

lemma fThree_bddBelow : BddBelow (Set.range fThree) :=
  ⟨0, by rintro _ ⟨x, rfl⟩; exact fThree_nonneg x⟩

lemma ciInf_const_add {a : ℕ → ℝ} (c : ℝ) (hbdd : BddBelow (Set.range a)) :
    (⨅ k, (c + a k)) = c + ⨅ k, a k := by
  have hbdd' : BddBelow (Set.range (fun k => c + a k)) := by
    rcases hbdd with ⟨m, hm⟩
    exact ⟨c + m, by rintro _ ⟨k, rfl⟩; linarith [hm ⟨k, rfl⟩]⟩
  apply le_antisymm
  · have hle : ∀ k, (⨅ j, (c + a j)) - c ≤ a k := fun k => by
      have := ciInf_le hbdd' k; linarith
    have := le_ciInf hle
    linarith
  · exact le_ciInf fun k => by linarith [ciInf_le hbdd k]

lemma fThree_quasiconvex : QuasiconvexOn ℝ Set.univ fThree := by
  rw [quasiconvexOn_iff_le_max]
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  unfold fThree
  have hnorm : |a * x 0 + b * y 0| + |a * x 1 + b * y 1| ≤
      max (|x 0| + |x 1|) (|y 0| + |y 1|) := by
    have h0 : |a * x 0 + b * y 0| ≤ a * |x 0| + b * |y 0| :=
      le_trans (abs_add_le _ _) (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    have h1 : |a * x 1 + b * y 1| ≤ a * |x 1| + b * |y 1| :=
      le_trans (abs_add_le _ _) (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    set M := max (|x 0| + |x 1|) (|y 0| + |y 1|)
    have hx : a * (|x 0| + |x 1|) ≤ a * M := mul_le_mul_of_nonneg_left (le_max_left _ _) ha
    have hy : b * (|y 0| + |y 1|) ≤ b * M := mul_le_mul_of_nonneg_left (le_max_right _ _) hb
    have hM : a * M + b * M = M := by rw [← add_mul, hab, one_mul]
    linarith
  have hbase : (if a • x + b • y = 0 then (0 : ℝ) else if (a • x + b • y) 1 = 0 then 1 else 2) ≤
      max (if x = 0 then (0 : ℝ) else if x 1 = 0 then 1 else 2)
          (if y = 0 then (0 : ℝ) else if y 1 = 0 then 1 else 2) := by
    by_cases hxy0 : a • x + b • y = 0
    · simp only [hxy0, ↓reduceIte]
      exact le_trans (by split_ifs <;> norm_num) (le_max_left _ _)
    · simp only [hxy0, ↓reduceIte]
      by_cases hxy1 : (a • x + b • y) 1 = 0
      · simp only [hxy1, ↓reduceIte]
        by_cases hx0 : x = 0
        · by_cases hy0 : y = 0
          · exfalso; apply hxy0; simp [hx0, hy0]
          · simp only [hy0, ↓reduceIte]
            exact le_trans (by split_ifs <;> norm_num) (le_max_right _ _)
        · simp only [hx0, ↓reduceIte]
          exact le_trans (by split_ifs <;> norm_num) (le_max_left _ _)
      · simp only [hxy1, ↓reduceIte]
        by_cases hx1 : x 1 = 0
        · by_cases hy1 : y 1 = 0
          · exfalso; apply hxy1; simp [hx1, hy1]
          · have hy0 : y ≠ 0 := fun h => hy1 (by simp [h])
            simp only [hy0, hy1, ↓reduceIte]
            exact le_max_right _ _
        · have hx0 : x ≠ 0 := fun h => hx1 (by simp [h])
          simp only [hx0, hx1, ↓reduceIte]
          exact le_max_left _ _
  have h1 : (if a • x + b • y = 0 then (0 : ℝ) else if (a • x + b • y) 1 = 0 then 1 else 2) ≤
      max (max (if x = 0 then (0 : ℝ) else if x 1 = 0 then 1 else 2) (|x 0| + |x 1|))
          (max (if y = 0 then (0 : ℝ) else if y 1 = 0 then 1 else 2) (|y 0| + |y 1|)) :=
    le_trans hbase (max_le (le_trans (le_max_left _ _) (le_max_left _ _))
      (le_trans (le_max_left _ _) (le_max_right _ _)))
  have h2 : |(a • x + b • y) 0| + |(a • x + b • y) 1| ≤
      max (max (if x = 0 then (0 : ℝ) else if x 1 = 0 then 1 else 2) (|x 0| + |x 1|))
          (max (if y = 0 then (0 : ℝ) else if y 1 = 0 then 1 else 2) (|y 0| + |y 1|)) := by
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      le_trans hnorm (max_le (le_trans (le_max_right _ _) (le_max_left _ _))
        (le_trans (le_max_right _ _) (le_max_right _ _)))
  exact max_le h1 h2

lemma fThree_isClosed_sublevel (c : ℝ) : IsClosed {x : R2 | fThree x ≤ c} := by
  have hcont_l1 : Continuous (fun x : R2 => |x 0| + |x 1|) :=
    ((continuous_apply 0).abs).add ((continuous_apply 1).abs)
  have hcl_l1 : IsClosed {x : R2 | |x 0| + |x 1| ≤ c} :=
    isClosed_le hcont_l1 continuous_const
  have hcl_y0 : IsClosed {x : R2 | x 1 = 0} :=
    isClosed_eq (continuous_apply 1) continuous_const
  by_cases hc0 : c < 0
  · have hset : {x : R2 | fThree x ≤ c} = ∅ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le hc0 (fThree_nonneg x)
    rw [hset]; exact isClosed_empty
  · push Not at hc0
    by_cases hc1 : c < 1
    · have hset : {x : R2 | fThree x ≤ c} = {0} := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · intro hx
          by_contra hne
          have hge1 : (1 : ℝ) ≤ fThree x := by
            unfold fThree; simp only [hne, ↓reduceIte]
            exact le_trans (by split_ifs <;> norm_num) (le_max_left _ _)
          linarith
        · rintro rfl; simp [fThree, hc0]
      rw [hset]; exact isClosed_singleton
    · push Not at hc1
      by_cases hc2 : c < 2
      · have hset : {x : R2 | fThree x ≤ c} = {x : R2 | x 1 = 0} ∩ {x : R2 | |x 0| + |x 1| ≤ c} := by
          ext x; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, fThree, max_le_iff]
          constructor
          · rintro ⟨hb, hl1⟩
            refine ⟨?_, hl1⟩
            by_contra hy1
            have hx0 : x ≠ 0 := fun h => hy1 (by simp [h])
            simp only [hx0, hy1, ↓reduceIte] at hb
            linarith
          · rintro ⟨hy1, hl1⟩
            refine ⟨?_, hl1⟩
            by_cases hx0 : x = 0
            · simp [hx0, hc0]
            · simp [hx0, hy1, hc1]
        rw [hset]; exact hcl_y0.inter hcl_l1
      · push Not at hc2
        have hset : {x : R2 | fThree x ≤ c} = {x : R2 | |x 0| + |x 1| ≤ c} := by
          ext x; simp only [Set.mem_ofPred_eq, fThree, max_le_iff]
          constructor
          · exact And.right
          · intro hl1
            refine ⟨?_, hl1⟩
            split_ifs <;> linarith
        rw [hset]; exact hcl_l1

lemma fThree_lsc : LowerSemicontinuous fThree :=
  lowerSemicontinuous_iff_isClosed_preimage.mpr fun c => fThree_isClosed_sublevel c

lemma fThree_compact_sublevel (c : ℝ) : IsCompact {x : R2 | fThree x ≤ c} := by
  refine (isCompact_closedBall (0 : R2) c).of_isClosed_subset (fThree_isClosed_sublevel c) ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  have hc0 : 0 ≤ c := le_trans (fThree_nonneg x) hx
  rw [pi_norm_le_iff_of_nonneg hc0]
  have hl1 : |x 0| + |x 1| ≤ c := le_trans (le_max_right _ _) hx
  intro i
  rw [Real.norm_eq_abs]
  fin_cases i
  · change |x 0| ≤ c; linarith [abs_nonneg (x 1)]
  · change |x 1| ≤ c; linarith [abs_nonneg (x 0)]

/-- Explicit shrink trajectory on `fThree` starting at the non-degenerate simplex `(0, (1/2,0), (0,1/2))`. -/
noncomputable def SThree (k : ℕ) : Fin 3 → R2 :=
  ![0, ![(1 / 2 : ℝ) ^ (k + 1), 0], ![0, (1 / 2 : ℝ) ^ (k + 1)]]

lemma SThree_nondegenerate : det2 (SThree 0 1 - SThree 0 0) (SThree 0 2 - SThree 0 0) ≠ 0 := by
  simp [det2, SThree]

lemma fThree_SThree (k : ℕ) :
    fThree (SThree k 0) = 0 ∧ fThree (SThree k 1) = 1 ∧ fThree (SThree k 2) = 2 := by
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1) := by positivity
  have hle_half : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 / 2 := by
    rw [pow_succ']
    have h1 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  refine ⟨?_, ?_, ?_⟩
  · simp [fThree, SThree]
  · have hne : SThree k 1 ≠ 0 := by
      intro h; have := congrFun h 0; simp [SThree] at this
    have hy0 : (SThree k 1) 1 = 0 := by simp [SThree]
    unfold fThree
    simp only [hne, hy0, ↓reduceIte]
    have hx0 : (SThree k 1) 0 = (1 / 2 : ℝ) ^ (k + 1) := by simp [SThree]
    rw [hx0, abs_zero, add_zero, abs_of_pos hpos]
    exact max_eq_left (by linarith)
  · have hne : SThree k 2 ≠ 0 := by
      intro h; have := congrFun h 1; simp [SThree] at this
    have hy1 : (SThree k 2) 1 ≠ 0 := by simp [SThree]
    unfold fThree
    simp only [hne, hy1, ↓reduceIte]
    have hx0 : (SThree k 2) 0 = 0 := by simp [SThree]
    have hx1 : (SThree k 2) 1 = (1 / 2 : ℝ) ^ (k + 1) := by simp [SThree]
    rw [hx0, hx1, abs_zero, zero_add, abs_of_pos hpos]
    exact max_eq_left (by linarith)

lemma SThree_reflect_inContract (k : ℕ) :
    fThree (nmReflect (SThree k) 2) = 2 ∧ fThree (nmInContract (SThree k) 2) = 2 := by
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1) := by positivity
  have hle_half : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 / 2 := by
    rw [pow_succ']
    have h1 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hxr : nmReflect (SThree k) 2 = ![(1 / 2 : ℝ) ^ (k + 1), -((1 / 2 : ℝ) ^ (k + 1))] := by
    unfold nmReflect
    rw [nmLine_dim2 (SThree k) 0 1 2 (by decide) (by decide) (by decide) 1]
    ext i; fin_cases i <;> simp [SThree]
  have hxic : nmInContract (SThree k) 2 = ![(1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (k + 1), (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (k + 1)] := by
    unfold nmInContract
    rw [nmLine_dim2 (SThree k) 0 1 2 (by decide) (by decide) (by decide) (-(1 / 2))]
    ext i; fin_cases i
    · simp [SThree]; ring
    · simp [SThree]
  constructor
  · rw [hxr]
    set p : R2 := ![(1 / 2 : ℝ) ^ (k + 1), -((1 / 2 : ℝ) ^ (k + 1))]
    have hp0 : p 0 = (1 / 2 : ℝ) ^ (k + 1) := by simp [p]
    have hp1 : p 1 = -((1 / 2 : ℝ) ^ (k + 1)) := by simp [p]
    have hy1 : p 1 ≠ 0 := by rw [hp1]; linarith
    have hne : p ≠ 0 := fun h => hy1 (by simp [h])
    unfold fThree
    simp only [hne, hy1, ↓reduceIte]
    rw [hp0, hp1, abs_neg, abs_of_pos hpos]
    exact max_eq_left (by linarith)
  · rw [hxic]
    set q : R2 := ![(1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (k + 1), (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (k + 1)]
    have hq0 : q 0 = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (k + 1) := by simp [q]
    have hq1 : q 1 = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (k + 1) := by simp [q]
    have h0pos : (0 : ℝ) < (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (k + 1) := by positivity
    have h1pos : (0 : ℝ) < (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (k + 1) := by positivity
    have hy1 : q 1 ≠ 0 := by rw [hq1]; linarith
    have hne : q ≠ 0 := fun h => hy1 (by simp [h])
    unfold fThree
    simp only [hne, hy1, ↓reduceIte]
    rw [hq0, hq1, abs_of_pos h0pos, abs_of_pos h1pos]
    exact max_eq_left (by linarith)

lemma SThree_shrink_eq (k : ℕ) (i : Fin 3) :
    SThree (k + 1) i = (1 / 2 : ℝ) • (SThree k 0 + SThree k i) := by
  fin_cases i <;> ext j <;> fin_cases j <;> simp [SThree, pow_succ']

/-- **Counterexample 1**: `SThree` is the UNIQUE trajectory of BOTH Algorithm 2 AND Algorithm 1
    on the quasiconvex, lower semicontinuous, coercive function `fThree` starting from the
    non-degenerate simplex `SThree 0 = (0, (1/2, 0), (0, 1/2))`, with three distinct limiting
    vertex values `fThree (S k 0) → 0`, `fThree (S k 1) → 1`, `fThree (S k 2) → 2`. -/
theorem counterexample_three_distinct_limits :
    QuasiconvexOn ℝ Set.univ fThree ∧
    LowerSemicontinuous fThree ∧
    BddBelow (Set.range fThree) ∧
    (∀ c, IsCompact {x : R2 | fThree x ≤ c}) ∧
    det2 (SThree 0 1 - SThree 0 0) (SThree 0 2 - SThree 0 0) ≠ 0 ∧
    IsAlg2Seq fThree SThree ∧
    IsAlg1Seq fThree SThree ∧
    (∀ S, S 0 = SThree 0 → IsAlg2Seq fThree S → S = SThree) ∧
    (∀ S, S 0 = SThree 0 → IsAlg1Seq fThree S → S = SThree) ∧
    Tendsto (fun k => fThree (SThree k 0)) atTop (nhds 0) ∧
    Tendsto (fun k => fThree (SThree k 1)) atTop (nhds 1) ∧
    Tendsto (fun k => fThree (SThree k 2)) atTop (nhds 2) ∧
    (⨅ k, fThree (SThree k 0)) = 0 ∧
    (⨅ k, fThree (SThree k 1)) = 1 ∧
    (⨅ k, fThree (SThree k 2)) = 2 := by
  have hsort : ∀ k, IsSorted fThree (SThree k) := by
    intro k a b hab
    change fThree (SThree k a) ≤ fThree (SThree k b)
    rcases fThree_SThree k with ⟨h0, h1, h2⟩
    fin_cases a <;> fin_cases b <;> simp_all
  have halg2 : IsAlg2Seq fThree SThree := by
    refine ⟨hsort 0, fun k => ?_⟩
    dsimp only [IsAlg2Step]
    have hlast2 : Fin.last (1 + 1) = (2 : Fin 3) := rfl
    rw [hlast2]
    rcases fThree_SThree k with ⟨_, _, h2⟩
    rcases SThree_reflect_inContract k with ⟨hr, hic⟩
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inr ⟨by linarith, by linarith⟩, ?_⟩))))
    exact ⟨Equiv.refl _, fun i => SThree_shrink_eq k i, hsort (k + 1), fun _ => by simp [SThree]⟩
  have halg1 : IsAlg1Seq fThree SThree := by
    intro k
    rcases fThree_SThree k with ⟨h0, h1, h2⟩
    rcases SThree_reflect_inContract k with ⟨hr, hic⟩
    refine ⟨0, 1, 2, by decide, ?_, ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> simp_all
    · intro i; fin_cases i <;> simp_all
    · intro i hi; fin_cases i <;> simp_all
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inr ⟨by linarith, by linarith⟩, fun i => ?_⟩))))
      rw [SThree_shrink_eq k i, add_comm]
  have huniq2 : ∀ S, S 0 = SThree 0 → IsAlg2Seq fThree S → S = SThree := by
    intro S hS0 hseq
    funext k
    induction k with
    | zero => exact hS0
    | succ k ih =>
      have hst := hseq.2 k
      rw [ih] at hst
      dsimp only [IsAlg2Step] at hst
      have hlast2 : Fin.last (1 + 1) = (2 : Fin 3) := rfl
      have hmid1 : (Fin.last 1).castSucc = (1 : Fin 3) := rfl
      rw [hlast2, hmid1] at hst
      rcases fThree_SThree k with ⟨h0, h1, h2⟩
      rcases SThree_reflect_inContract k with ⟨hr, hic⟩
      rcases hst with ⟨_, hlt, _⟩ | ⟨hlt, _, _⟩ | ⟨hlt, _, _⟩ | ⟨_, hlt, _, _⟩ | ⟨_, hlt, _⟩ | ⟨_, hshr⟩
      · linarith
      · linarith
      · linarith
      · linarith
      · linarith
      · rcases hshr with ⟨σ, hx', hsort', _⟩
        have hval : ∀ i : Fin 3, fThree (S (k + 1) i) = fThree (SThree (k + 1) (σ i)) := by
          intro i; rw [hx' i, ← SThree_shrink_eq k (σ i)]
        have hσ0 : σ 0 = 0 := by
          by_contra hne0
          have hge1 : (1 : ℝ) ≤ fThree (SThree (k + 1) (σ 0)) := by
            rcases fThree_SThree (k + 1) with ⟨_, ha, hb⟩
            have hcases : σ 0 = 1 ∨ σ 0 = 2 := by
              have hlem : ∀ a : Fin 3, a ≠ 0 → a = 1 ∨ a = 2 := by decide
              exact hlem (σ 0) hne0
            rcases hcases with h | h <;> rw [h] <;> linarith
          have hle := hsort' (Fin.zero_le (σ.symm 0))
          change fThree (S (k + 1) 0) ≤ fThree (S (k + 1) (σ.symm 0)) at hle
          rw [hval 0, hval (σ.symm 0), Equiv.apply_symm_apply, (fThree_SThree (k + 1)).1] at hle
          linarith
        have hσ2 : σ 2 = 2 := by
          by_contra hne2
          have hle1 : fThree (SThree (k + 1) (σ 2)) ≤ 1 := by
            rcases fThree_SThree (k + 1) with ⟨ha, hb, _⟩
            have hcases : σ 2 = 0 ∨ σ 2 = 1 := by
              have hlem : ∀ a : Fin 3, a ≠ 2 → a = 0 ∨ a = 1 := by decide
              exact hlem (σ 2) hne2
            rcases hcases with h | h <;> rw [h] <;> linarith
          have hle := hsort' (Fin.le_last (σ.symm 2))
          change fThree (S (k + 1) (σ.symm 2)) ≤ fThree (S (k + 1) 2) at hle
          rw [hval (σ.symm 2), Equiv.apply_symm_apply, hval 2, (fThree_SThree (k + 1)).2.2] at hle
          linarith
        have hσ1 : σ 1 = 1 := by
          have h10 : σ 1 ≠ 0 := fun h => absurd (σ.injective (h.trans hσ0.symm)) (by decide)
          have h12 : σ 1 ≠ 2 := fun h => absurd (σ.injective (h.trans hσ2.symm)) (by decide)
          have hlem : ∀ a : Fin 3, a ≠ 0 → a ≠ 2 → a = 1 := by decide
          exact hlem (σ 1) h10 h12
        funext i
        rw [hx' i, ← SThree_shrink_eq k (σ i)]
        fin_cases i
        · simp [hσ0]
        · simp [hσ1]
        · simp [hσ2]
  have huniq1 : ∀ S, S 0 = SThree 0 → IsAlg1Seq fThree S → S = SThree := by
    intro S hS0 hseq
    funext k
    induction k with
    | zero => exact hS0
    | succ k ih =>
      have hst := hseq k
      rw [ih] at hst
      rcases hst with ⟨ℓ, m, h, hmh, hmin, hmax, hm, hbr⟩
      rcases fThree_SThree k with ⟨h0, h1, h2⟩
      have hℓ0 : ℓ = 0 := by
        have hle := hmin 0
        fin_cases ℓ
        · rfl
        · change fThree (SThree k 1) ≤ fThree (SThree k 0) at hle; linarith
        · change fThree (SThree k 2) ≤ fThree (SThree k 0) at hle; linarith
      have hh2 : h = 2 := by
        have hle := hmax 2
        fin_cases h
        · change fThree (SThree k 2) ≤ fThree (SThree k 0) at hle; linarith
        · change fThree (SThree k 2) ≤ fThree (SThree k 1) at hle; linarith
        · rfl
      subst hℓ0; subst hh2
      have hm1 : m = 1 := by
        have hle := hm 1 (by decide)
        fin_cases m
        · change fThree (SThree k 1) ≤ fThree (SThree k 0) at hle; linarith
        · rfl
        · exact (hmh rfl).elim
      subst hm1
      rcases SThree_reflect_inContract k with ⟨hr, hic⟩
      rcases hbr with ⟨_, hlt, _⟩ | ⟨hlt, _, _⟩ | ⟨hlt, _, _⟩ | ⟨_, hlt, _, _⟩ | ⟨_, hlt, _⟩ | ⟨_, hshr⟩
      · linarith
      · linarith
      · linarith
      · linarith
      · linarith
      · funext i
        rw [hshr i, add_comm, ← SThree_shrink_eq k i]
  refine ⟨fThree_quasiconvex, fThree_lsc, fThree_bddBelow, fThree_compact_sublevel,
    SThree_nondegenerate, halg2, halg1, huniq2, huniq1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [fun k => (fThree_SThree k).1]
  · simp [fun k => (fThree_SThree k).2.1]
  · simp [fun k => (fThree_SThree k).2.2]
  · simp [fun k => (fThree_SThree k).1]
  · simp [fun k => (fThree_SThree k).2.1]
  · simp [fun k => (fThree_SThree k).2.2]

/-! ### Counterexample 2: Strictly Quasiconvex, Lower Semicontinuous, Coercive Function with `0 = f₁* < 1 = f₂* = f₃*` -/

/-- Smooth strictly convex quadratic on `ℝ²`. -/
def gQuad (x : R2) : ℝ := (x 0) ^ 2 + (x 1) ^ 2

/-- Counterexample 2: strictly quasiconvex, lower semicontinuous, coercive, unique global minimizer `0`. -/
noncomputable def fStrict (x : R2) : ℝ :=
  if x = 0 then 0 else 1 + gQuad x

lemma gQuad_nonneg (x : R2) : 0 ≤ gQuad x := by unfold gQuad; positivity

lemma gQuad_pos_of_ne_zero {x : R2} (hx : x ≠ 0) : 0 < gQuad x := by
  unfold gQuad
  by_contra hle
  push Not at hle
  apply hx
  ext i; fin_cases i <;> simp <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

lemma gQuad_continuous : Continuous gQuad := by
  unfold gQuad
  exact ((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)

lemma gQuad_convex_id (x y : R2) {a b : ℝ} (hab : a + b = 1) :
    gQuad (a • x + b • y) = a * gQuad x + b * gQuad y - a * b * gQuad (x - y) := by
  unfold gQuad
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  have hb : b = 1 - a := by linarith
  subst hb
  ring

lemma gQuad_quasiconvex : QuasiconvexOn ℝ Set.univ gQuad := by
  rw [quasiconvexOn_iff_le_max]
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  rw [gQuad_convex_id x y hab]
  set M := max (gQuad x) (gQuad y)
  have h1 : 0 ≤ a * b * gQuad (x - y) := mul_nonneg (mul_nonneg ha hb) (gQuad_nonneg _)
  have hx : a * gQuad x ≤ a * M := mul_le_mul_of_nonneg_left (le_max_left _ _) ha
  have hy : b * gQuad y ≤ b * M := mul_le_mul_of_nonneg_left (le_max_right _ _) hb
  have hM : a * M + b * M = M := by rw [← add_mul, hab, one_mul]
  linarith

lemma fStrict_strictly_quasiconvex :
    ∀ x y : R2, x ≠ y → ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
      fStrict (a • x + b • y) < max (fStrict x) (fStrict y) := by
  intro x y hxy a b ha hb hab
  by_cases hxy0 : a • x + b • y = 0
  · simp only [fStrict, hxy0, ↓reduceIte]
    by_cases hx0 : x = 0
    · have hy0 : y ≠ 0 := fun h => hxy (hx0.trans h.symm)
      have hpos : 0 < fStrict y := by
        simp only [fStrict, hy0, ↓reduceIte]; linarith [gQuad_nonneg y]
      exact lt_of_lt_of_le hpos (le_max_right _ _)
    · have hpos : 0 < fStrict x := by
        simp only [fStrict, hx0, ↓reduceIte]; linarith [gQuad_nonneg x]
      exact lt_of_lt_of_le hpos (le_max_left _ _)
  · simp only [fStrict, hxy0, ↓reduceIte]
    have hdiff_pos : 0 < gQuad (x - y) := gQuad_pos_of_ne_zero (sub_ne_zero.mpr hxy)
    have hstrict_g : gQuad (a • x + b • y) < max (gQuad x) (gQuad y) := by
      rw [gQuad_convex_id x y hab]
      set M := max (gQuad x) (gQuad y)
      have hsub : 0 < a * b * gQuad (x - y) := mul_pos (mul_pos ha hb) hdiff_pos
      have hx : a * gQuad x ≤ a * M := mul_le_mul_of_nonneg_left (le_max_left _ _) (le_of_lt ha)
      have hy : b * gQuad y ≤ b * M := mul_le_mul_of_nonneg_left (le_max_right _ _) (le_of_lt hb)
      have hM : a * M + b * M = M := by rw [← add_mul, hab, one_mul]
      linarith
    by_cases hx0 : x = 0
    · subst hx0
      have hy0 : y ≠ 0 := fun h => hxy h.symm
      have hgx : gQuad 0 = 0 := by simp [gQuad]
      have hgy : 0 < gQuad y := gQuad_pos_of_ne_zero hy0
      rw [hgx, max_eq_right (le_of_lt hgy)] at hstrict_g
      simp only [hy0, ↓reduceIte]
      exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
    · by_cases hy0 : y = 0
      · subst hy0
        have hgy : gQuad 0 = 0 := by simp [gQuad]
        have hgx : 0 < gQuad x := gQuad_pos_of_ne_zero hx0
        rw [hgy, max_eq_left (le_of_lt hgx)] at hstrict_g
        simp only [hx0, ↓reduceIte]
        exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
      · simp only [hx0, hy0, ↓reduceIte]
        rcases le_total (gQuad x) (gQuad y) with hle | hle
        · rw [max_eq_right hle] at hstrict_g
          exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
        · rw [max_eq_left hle] at hstrict_g
          exact lt_of_lt_of_le (by linarith) (le_max_left _ _)

lemma fStrict_quasiconvex : QuasiconvexOn ℝ Set.univ fStrict := by
  rw [quasiconvexOn_iff_le_max]
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  by_cases hxy : x = y
  · subst hxy
    have : a • x + b • x = x := by rw [← add_smul, hab, one_smul]
    simp [this]
  · by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith
      simp [ha0, hb1]
    · by_cases hb0 : b = 0
      · have ha1 : a = 1 := by linarith
        simp [ha1, hb0]
      · exact le_of_lt (fStrict_strictly_quasiconvex x y hxy a b
          (lt_of_le_of_ne ha (Ne.symm ha0)) (lt_of_le_of_ne hb (Ne.symm hb0)) hab)

lemma fStrict_nonneg (x : R2) : 0 ≤ fStrict x := by
  unfold fStrict
  split_ifs
  · norm_num
  · linarith [gQuad_nonneg x]

lemma fStrict_isClosed_sublevel (c : ℝ) : IsClosed {x : R2 | fStrict x ≤ c} := by
  by_cases hc0 : c < 0
  · have hset : {x : R2 | fStrict x ≤ c} = ∅ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le hc0 (fStrict_nonneg x)
    rw [hset]; exact isClosed_empty
  · push Not at hc0
    by_cases hc1 : c ≤ 1
    · have hset : {x : R2 | fStrict x ≤ c} = {0} := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · intro hx
          by_contra hne
          simp only [fStrict, hne, ↓reduceIte] at hx
          linarith [gQuad_pos_of_ne_zero hne]
        · rintro rfl; simp [fStrict, hc0]
      rw [hset]; exact isClosed_singleton
    · push Not at hc1
      have hset : {x : R2 | fStrict x ≤ c} = {x : R2 | gQuad x ≤ c - 1} := by
        ext x; simp only [Set.mem_ofPred_eq]
        by_cases hx0 : x = 0
        · subst hx0; simp [fStrict, gQuad]; constructor <;> intro <;> linarith
        · simp only [fStrict, hx0, ↓reduceIte]; constructor <;> intro <;> linarith
      rw [hset]
      exact isClosed_le gQuad_continuous (continuous_const (y := c - 1))

lemma fStrict_lsc : LowerSemicontinuous fStrict :=
  lowerSemicontinuous_iff_isClosed_preimage.mpr fun c => fStrict_isClosed_sublevel c

lemma fStrict_compact_sublevel (c : ℝ) : IsCompact {x : R2 | fStrict x ≤ c} := by
  refine (isCompact_closedBall (0 : R2) (Real.sqrt (max c 0))).of_isClosed_subset
    (fStrict_isClosed_sublevel c) ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  have hgx_le : gQuad x ≤ max c 0 := by
    by_cases hx0 : x = 0
    · simp [gQuad, hx0]
    · simp only [Set.mem_ofPred_eq, fStrict, hx0, ↓reduceIte] at hx
      exact le_trans (by linarith) (le_max_left c 0)
  unfold gQuad at hgx_le
  intro i
  rw [Real.norm_eq_abs]
  have hsq : |x i| ^ 2 ≤ max c 0 := by
    rw [sq_abs]
    fin_cases i
    · change (x 0) ^ 2 ≤ max c 0; linarith [sq_nonneg (x 1)]
    · change (x 1) ^ 2 ≤ max c 0; linarith [sq_nonneg (x 0)]
  rw [← Real.sqrt_sq (abs_nonneg (x i))]
  exact Real.sqrt_le_sqrt hsq

lemma fStrict_unique_min : ∀ x : R2, x ≠ 0 → fStrict 0 < fStrict x := by
  intro x hx
  simp only [fStrict, ↓reduceIte, hx]
  linarith [gQuad_nonneg x]

/-- Order-isomorphism between `fStrict` and `gQuad` on `ℝ²`: `fStrict` and `gQuad` agree on all
    strict and non-strict comparisons everywhere on `ℝ²`! -/
lemma fStrict_le_iff_gQuad_le (x y : R2) : fStrict x ≤ fStrict y ↔ gQuad x ≤ gQuad y := by
  by_cases hx : x = 0 <;> by_cases hy : y = 0
  · simp [hx, hy]
  · simp only [fStrict, hx, hy, ↓reduceIte, gQuad]
    have hgy := gQuad_pos_of_ne_zero hy
    unfold gQuad at hgy
    simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    constructor <;> intro <;> linarith
  · simp only [fStrict, hx, hy, ↓reduceIte, gQuad]
    have hgx := gQuad_pos_of_ne_zero hx
    unfold gQuad at hgx
    simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    constructor <;> intro <;> linarith
  · simp only [fStrict, hx, hy, ↓reduceIte]
    constructor <;> intro <;> linarith

lemma fStrict_lt_iff_gQuad_lt (x y : R2) : fStrict x < fStrict y ↔ gQuad x < gQuad y := by
  rw [lt_iff_not_ge, lt_iff_not_ge, fStrict_le_iff_gQuad_le]

/-- Non-degenerate initial simplex for Counterexample 2: `(0, (1,0), (0,1))`. -/
def SStrict0 : Fin 3 → R2 := ![0, ![1, 0], ![0, 1]]

lemma SStrict0_sorted : IsSorted fStrict SStrict0 := by
  intro a b hab
  change fStrict (SStrict0 a) ≤ fStrict (SStrict0 b)
  have h0 : fStrict (SStrict0 0) = 0 := by simp [fStrict, SStrict0]
  have h1 : fStrict (SStrict0 1) = 2 := by
    have hne : SStrict0 1 ≠ 0 := fun h => by have := congrFun h 0; simp [SStrict0] at this
    unfold fStrict; simp only [hne, ↓reduceIte]
    simp [gQuad, SStrict0]; norm_num
  have h2 : fStrict (SStrict0 2) = 2 := by
    have hne : SStrict0 2 ≠ 0 := fun h => by have := congrFun h 1; simp [SStrict0] at this
    unfold fStrict; simp only [hne, ↓reduceIte]
    simp [gQuad, SStrict0]; norm_num
  fin_cases a <;> fin_cases b <;> simp_all

lemma SStrict0_nondegenerate : det2 (SStrict0 1 - SStrict0 0) (SStrict0 2 - SStrict0 0) ≠ 0 := by
  simp [det2, SStrict0]

/-- Because `fStrict` and `gQuad` induce the EXACT same preorder on `ℝ²`, every Algorithm 2
    step/sequence for `fStrict` is identically an Algorithm 2 step/sequence for `gQuad`! -/
lemma isAlg2Seq_fStrict_to_gQuad {S : ℕ → Fin 3 → R2} (hseq : IsAlg2Seq fStrict S) :
    IsAlg2Seq gQuad S := by
  have hsort_iff : ∀ x : Fin 3 → R2, IsSorted fStrict x ↔ IsSorted gQuad x := fun x =>
    ⟨fun hs a b hab => (fStrict_le_iff_gQuad_le _ _).mp (hs hab),
     fun hs a b hab => (fStrict_le_iff_gQuad_le _ _).mpr (hs hab)⟩
  have hins_iff : ∀ (x : Fin 3 → R2) (v : R2) (x' : Fin 3 → R2),
      IsInserted fStrict x v x' → IsInserted gQuad x v x' := by
    rintro x v x' ⟨j, hle, hlt, hdef⟩
    exact ⟨j, fun i hi => (fStrict_le_iff_gQuad_le _ _).mp (hle i hi),
      (fStrict_lt_iff_gQuad_lt _ _).mp hlt, hdef⟩
  have hshr_iff : ∀ (x x' : Fin 3 → R2), IsAlg2Shrink fStrict x x' → IsAlg2Shrink gQuad x x' := by
    rintro x x' ⟨σ, hx', hs, hkeep⟩
    exact ⟨σ, hx', (hsort_iff x').mp hs, fun h => hkeep (fun i => (fStrict_le_iff_gQuad_le _ _).mpr (h i))⟩
  refine ⟨(hsort_iff _).mp hseq.1, fun k => ?_⟩
  have hst := hseq.2 k
  dsimp only [IsAlg2Step] at hst ⊢
  rcases hst with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨(fStrict_le_iff_gQuad_le _ _).mp h1, (fStrict_lt_iff_gQuad_lt _ _).mp h2, hins_iff _ _ _ h3⟩
  · exact Or.inr (Or.inl ⟨(fStrict_lt_iff_gQuad_lt _ _).mp h1, (fStrict_lt_iff_gQuad_lt _ _).mp h2, hins_iff _ _ _ h3⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨(fStrict_lt_iff_gQuad_lt _ _).mp h1, (fStrict_le_iff_gQuad_le _ _).mp h2, hins_iff _ _ _ h3⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨(fStrict_le_iff_gQuad_le _ _).mp h1, (fStrict_lt_iff_gQuad_lt _ _).mp h2, (fStrict_le_iff_gQuad_le _ _).mp h3, hins_iff _ _ _ h4⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(fStrict_le_iff_gQuad_le _ _).mp h1, (fStrict_lt_iff_gQuad_lt _ _).mp h2, hins_iff _ _ _ h3⟩))))
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨?_, hshr_iff _ _ h2⟩))))
    rcases h1 with ⟨ha, hb, hc⟩ | ⟨ha, hb⟩
    · exact Or.inl ⟨(fStrict_le_iff_gQuad_le _ _).mp ha, (fStrict_lt_iff_gQuad_lt _ _).mp hb, (fStrict_lt_iff_gQuad_lt _ _).mp hc⟩
    · exact Or.inr ⟨(fStrict_le_iff_gQuad_le _ _).mp ha, (fStrict_le_iff_gQuad_le _ _).mp hb⟩

/-- Identically, every Algorithm 1 sequence for `fStrict` is an Algorithm 1 sequence for `gQuad`. -/
lemma isAlg1Seq_fStrict_to_gQuad {S : ℕ → Fin 3 → R2} (hseq : IsAlg1Seq fStrict S) :
    IsAlg1Seq gQuad S := by
  intro k
  rcases hseq k with ⟨ℓ, m, h, hmh, hmin, hmax, hm, hbr⟩
  refine ⟨ℓ, m, h, hmh,
    fun i => (fStrict_le_iff_gQuad_le _ _).mp (hmin i),
    fun i => (fStrict_le_iff_gQuad_le _ _).mp (hmax i),
    fun i hi => (fStrict_le_iff_gQuad_le _ _).mp (hm i hi), ?_⟩
  rcases hbr with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨(fStrict_le_iff_gQuad_le _ _).mp h1, (fStrict_lt_iff_gQuad_lt _ _).mp h2, h3⟩
  · exact Or.inr (Or.inl ⟨(fStrict_lt_iff_gQuad_lt _ _).mp h1, (fStrict_lt_iff_gQuad_lt _ _).mp h2, h3⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨(fStrict_lt_iff_gQuad_lt _ _).mp h1, (fStrict_le_iff_gQuad_le _ _).mp h2, h3⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨(fStrict_le_iff_gQuad_le _ _).mp h1, (fStrict_lt_iff_gQuad_lt _ _).mp h2, (fStrict_le_iff_gQuad_le _ _).mp h3, h4⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(fStrict_le_iff_gQuad_le _ _).mp h1, (fStrict_lt_iff_gQuad_lt _ _).mp h2, h3⟩))))
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨?_, h2⟩))))
    rcases h1 with ⟨ha, hb, hc⟩ | ⟨ha, hb⟩
    · exact Or.inl ⟨(fStrict_le_iff_gQuad_le _ _).mp ha, (fStrict_lt_iff_gQuad_lt _ _).mp hb, (fStrict_lt_iff_gQuad_lt _ _).mp hc⟩
    · exact Or.inr ⟨(fStrict_le_iff_gQuad_le _ _).mp ha, (fStrict_le_iff_gQuad_le _ _).mp hb⟩

/-- Determinant transformation rules for 2-simplex Nelder–Mead operations with `x 0 = 0`. -/
lemma det2_nmLine_ne_zero {u v : R2} (hdet : det2 u v ≠ 0) {α : ℝ} (hα : α ≠ 0) :
    det2 u (((1 + α) / 2 : ℝ) • u - α • v) ≠ 0 ∧
    det2 (((1 + α) / 2 : ℝ) • u - α • v) u ≠ 0 := by
  have h1 : det2 u (((1 + α) / 2 : ℝ) • u - α • v) = -α * det2 u v := by
    unfold det2; simp; ring
  have h2 : det2 (((1 + α) / 2 : ℝ) • u - α • v) u = α * det2 u v := by
    unfold det2; simp; ring
  rw [h1, h2]
  exact ⟨mul_ne_zero (neg_ne_zero.mpr hα) hdet, mul_ne_zero hα hdet⟩

lemma det2_half_ne_zero {u v : R2} (hdet : det2 u v ≠ 0) :
    det2 ((1 / 2 : ℝ) • u) ((1 / 2 : ℝ) • v) ≠ 0 ∧
    det2 ((1 / 2 : ℝ) • v) ((1 / 2 : ℝ) • u) ≠ 0 := by
  have h1 : det2 ((1 / 2 : ℝ) • u) ((1 / 2 : ℝ) • v) = (1 / 4 : ℝ) * det2 u v := by
    unfold det2; simp; ring
  have h2 : det2 ((1 / 2 : ℝ) • v) ((1 / 2 : ℝ) • u) = -(1 / 4 : ℝ) * det2 u v := by
    unfold det2; simp; ring
  rw [h1, h2]
  exact ⟨mul_ne_zero (by norm_num) hdet, mul_ne_zero (by norm_num) hdet⟩

/-- **Counterexample 2 (Algorithm 2 & Algorithm 1)**:
    `fStrict` is strictly quasiconvex, lower semicontinuous, coercive (compact sublevel sets),
    has unique global minimizer `0`, and starting from the non-degenerate simplex `SStrict0`:
    1. Valid Algorithm 2 and Algorithm 1 trajectories exist;
    2. For EVERY Algorithm 2 trajectory `S` with `S 0 = SStrict0`,
       `fStrict (S k 0) → 0`, `fStrict (S k 1) → 1`, `fStrict (S k 2) → 1`;
    3. For EVERY Algorithm 1 trajectory `S` with `S 0 = SStrict0`,
       `fStrict (S k 0) → 0`, `fStrict (S k 1) → 1`, `fStrict (S k 2) → 1`. -/
theorem counterexample_strictly_quasiconvex :
    (∀ x y : R2, x ≠ y → ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
      fStrict (a • x + b • y) < max (fStrict x) (fStrict y)) ∧
    LowerSemicontinuous fStrict ∧
    (∀ c, IsCompact {x : R2 | fStrict x ≤ c}) ∧
    (∀ x : R2, x ≠ 0 → fStrict 0 < fStrict x) ∧
    det2 (SStrict0 1 - SStrict0 0) (SStrict0 2 - SStrict0 0) ≠ 0 ∧
    (∃ S, S 0 = SStrict0 ∧ IsAlg2Seq fStrict S) ∧
    (∃ S, S 0 = SStrict0 ∧ IsAlg1Seq fStrict S) ∧
    (∀ S, S 0 = SStrict0 → IsAlg2Seq fStrict S →
      Tendsto (fun k => fStrict (S k 0)) atTop (nhds 0) ∧
      Tendsto (fun k => fStrict (S k 1)) atTop (nhds 1) ∧
      Tendsto (fun k => fStrict (S k 2)) atTop (nhds 1) ∧
      (⨅ k, fStrict (S k 0)) = 0 ∧ (⨅ k, fStrict (S k 1)) = 1 ∧ (⨅ k, fStrict (S k 2)) = 1) ∧
    (∀ S, S 0 = SStrict0 → IsAlg1Seq fStrict S →
      Tendsto (fun k => fStrict (S k 0)) atTop (nhds 0) ∧
      Tendsto (fun k => fStrict (S k 1)) atTop (nhds 1) ∧
      Tendsto (fun k => fStrict (S k 2)) atTop (nhds 1) ∧
      (⨅ k, fStrict (S k 0)) = 0 ∧ (⨅ k, fStrict (S k 1)) = 1 ∧ (⨅ k, fStrict (S k 2)) = 1) := by
  refine ⟨fStrict_strictly_quasiconvex, fStrict_lsc, fStrict_compact_sublevel, fStrict_unique_min,
    SStrict0_nondegenerate, alg2_seq_exists fStrict SStrict0 fStrict_quasiconvex SStrict0_sorted,
    alg1_seq_exists fStrict SStrict0, ?_, ?_⟩
  · -- Part A: Universal result for Algorithm 2 trajectories starting at `SStrict0`.
    intro S hS0 hseq
    have hinv : ∀ k, S k 0 = 0 ∧ det2 (S k 1) (S k 2) ≠ 0 := by
      intro k
      induction k with
      | zero => rw [hS0]; exact ⟨rfl, by simp [det2, SStrict0]⟩
      | succ k ih =>
        rcases ih with ⟨h0k, hdet⟩
        have hst := hseq.2 k
        have hlast2 : Fin.last (1 + 1) = (2 : Fin 3) := rfl
        have hmid1 : (Fin.last 1).castSucc = (1 : Fin 3) := rfl
        dsimp only [IsAlg2Step] at hst
        rw [hlast2, hmid1] at hst
        have hline : ∀ α : ℝ, nmLine (S k) 2 α = ((1 + α) / 2 : ℝ) • S k 1 - α • S k 2 := by
          intro α
          rw [nmLine_dim2 (S k) 0 1 2 (by decide) (by decide) (by decide) α, h0k]
          simp
        have hline_ins : ∀ α : ℝ, α ≠ 0 → IsInserted fStrict (S k) (nmLine (S k) 2 α) (S (k + 1)) →
            S (k + 1) 0 = 0 ∧ det2 (S (k + 1) 1) (S (k + 1) 2) ≠ 0 := by
          intro α hα ⟨j, _, hfv_lt, hdef⟩
          have hj0 : j ≠ 0 := by
            intro hjeq
            rw [hjeq, h0k] at hfv_lt
            have hf0_eq : fStrict 0 = 0 := by simp [fStrict]
            have hnn := fStrict_nonneg (nmLine (S k) 2 α)
            linarith
          have h0_new : S (k + 1) 0 = 0 := by
            have h0lt : (0 : Fin 3) < j := Fin.pos_iff_ne_zero.mpr hj0
            simpa [h0lt, h0k] using hdef 0
          refine ⟨h0_new, ?_⟩
          fin_cases j
          · exact (hj0 rfl).elim
          · have h1 : S (k + 1) 1 = nmLine (S k) 2 α := by simpa using hdef 1
            have h2 : S (k + 1) 2 = S k 1 := by simpa using hdef 2
            rw [h1, h2, hline α]
            exact (det2_nmLine_ne_zero hdet hα).2
          · have h1 : S (k + 1) 1 = S k 1 := by simpa using hdef 1
            have h2 : S (k + 1) 2 = nmLine (S k) 2 α := by simpa using hdef 2
            rw [h1, h2, hline α]
            exact (det2_nmLine_ne_zero hdet hα).1
        rcases hst with ⟨_, _, hins⟩ | ⟨_, _, hins⟩ | ⟨_, _, hins⟩ | ⟨_, _, _, hins⟩ | ⟨_, _, hins⟩ | ⟨_, hshr⟩
        · exact hline_ins 1 (by norm_num) hins
        · exact hline_ins 2 (by norm_num) hins
        · exact hline_ins 1 (by norm_num) hins
        · exact hline_ins (1 / 2) (by norm_num) hins
        · exact hline_ins (-(1 / 2)) (by norm_num) hins
        · rcases hshr with ⟨σ, hx', hsort', hkeep⟩
          have h0_new : S (k + 1) 0 = 0 := by
            rw [← h0k]; apply hkeep; intro i
            rw [h0k]
            have hf0_eq : fStrict 0 = 0 := by simp [fStrict]
            rw [hf0_eq]
            exact fStrict_nonneg _
          have hσ0 : σ 0 = 0 := by
            by_contra hne0
            have hne_z : S k (σ 0) ≠ 0 := by
              have hcases : σ 0 = 1 ∨ σ 0 = 2 := by
                have hlem : ∀ a : Fin 3, a ≠ 0 → a = 1 ∨ a = 2 := by decide
                exact hlem (σ 0) hne0
              rcases hcases with h1 | h2
              · rw [h1]; exact det2_ne_zero_fst_ne_zero hdet
              · rw [h2]; exact det2_ne_zero_snd_ne_zero hdet
            have hz0 : S (k + 1) 0 = (1 / 2 : ℝ) • S k (σ 0) := by
              rw [hx' 0, h0k, zero_add]
            rw [h0_new] at hz0
            exact hne_z (by
              have := congrArg (fun v : R2 => (2 : ℝ) • v) hz0.symm
              simpa [smul_smul] using this)
          have h12_cases : (σ 1 = 1 ∧ σ 2 = 2) ∨ (σ 1 = 2 ∧ σ 2 = 1) := by
            have h1ne : σ 1 ≠ 0 := fun h => absurd (σ.injective (h.trans hσ0.symm)) (by decide)
            have h2ne : σ 2 ≠ 0 := fun h => absurd (σ.injective (h.trans hσ0.symm)) (by decide)
            have h12ne : σ 1 ≠ σ 2 := fun h => absurd (σ.injective h) (by decide)
            have hlem : ∀ a b : Fin 3, a ≠ 0 → b ≠ 0 → a ≠ b → (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) := by decide
            exact hlem (σ 1) (σ 2) h1ne h2ne h12ne
          refine ⟨h0_new, ?_⟩
          rcases h12_cases with ⟨hσ1, hσ2⟩ | ⟨hσ1, hσ2⟩
          · rw [hx' 1, hx' 2, h0k, hσ1, hσ2, zero_add, zero_add]
            exact (det2_half_ne_zero hdet).1
          · rw [hx' 1, hx' 2, h0k, hσ1, hσ2, zero_add, zero_add]
            exact (det2_half_ne_zero hdet).2
    -- Transfer to `gQuad` and apply Theorem B1!
    have hseq_g : IsAlg2Seq gQuad S := isAlg2Seq_fStrict_to_gQuad hseq
    have hbdd_g : BddBelow (Set.range gQuad) := ⟨0, by rintro _ ⟨x, rfl⟩; exact gQuad_nonneg x⟩
    have ⟨hg01, hg12⟩ := alg2_converges_R2_continuous gQuad_quasiconvex gQuad_continuous hbdd_g hseq_g
    have hg0 : (⨅ k, gQuad (S k 0)) = 0 := by simp [fun k => (hinv k).1, gQuad]
    have hg1 : (⨅ k, gQuad (S k 1)) = 0 := hg01.symm.trans hg0
    have hg2 : (⨅ k, gQuad (S k 2)) = 0 := hg12.symm.trans hg1
    have hf0 : (⨅ k, fStrict (S k 0)) = 0 := by simp [fun k => (hinv k).1, fStrict]
    have hf1_eq : ∀ k, fStrict (S k 1) = 1 + gQuad (S k 1) := fun k => by
      have hne := det2_ne_zero_fst_ne_zero (hinv k).2
      simp only [fStrict, hne, ↓reduceIte]
    have hf2_eq : ∀ k, fStrict (S k 2) = 1 + gQuad (S k 2) := fun k => by
      have hne := det2_ne_zero_snd_ne_zero (hinv k).2
      simp only [fStrict, hne, ↓reduceIte]
    have hbdd_g1 : BddBelow (Set.range (fun k => gQuad (S k 1))) :=
      ⟨0, by rintro _ ⟨k, rfl⟩; exact gQuad_nonneg _⟩
    have hbdd_g2 : BddBelow (Set.range (fun k => gQuad (S k 2))) :=
      ⟨0, by rintro _ ⟨k, rfl⟩; exact gQuad_nonneg _⟩
    have hf1 : (⨅ k, fStrict (S k 1)) = 1 := by
      simp_rw [hf1_eq]; rw [ciInf_const_add 1 hbdd_g1, hg1, add_zero]
    have hf2 : (⨅ k, fStrict (S k 2)) = 1 := by
      simp_rw [hf2_eq]; rw [ciInf_const_add 1 hbdd_g2, hg2, add_zero]
    have hbdd_f : BddBelow (Set.range fStrict) := ⟨0, by rintro _ ⟨x, rfl⟩; exact fStrict_nonneg x⟩
    have hlim_f := (alg2_tendsto_limits fStrict_quasiconvex hbdd_f hseq).1
    exact ⟨hf0 ▸ hlim_f 0, hf1 ▸ hlim_f 1, hf2 ▸ hlim_f 2, hf0, hf1, hf2⟩
  · -- Part B: Universal result for Algorithm 1 trajectories starting at `SStrict0`.
    intro S hS0 hseq
    have hinv : ∀ k, S k 0 = 0 ∧ det2 (S k 1) (S k 2) ≠ 0 := by
      intro k
      induction k with
      | zero => rw [hS0]; exact ⟨rfl, by simp [det2, SStrict0]⟩
      | succ k ih =>
        rcases ih with ⟨h0k, hdet⟩
        rcases hseq k with ⟨ℓ, m, h, hmh, hmin, hmax, hm, hbr⟩
        have hℓ0 : ℓ = 0 := by
          by_contra hne0
          have hcases : ℓ = 1 ∨ ℓ = 2 := by
            have hlem : ∀ a : Fin 3, a ≠ 0 → a = 1 ∨ a = 2 := by decide
            exact hlem ℓ hne0
          have hne_x : S k ℓ ≠ 0 := by
            rcases hcases with h1 | h2
            · rw [h1]; exact det2_ne_zero_fst_ne_zero hdet
            · rw [h2]; exact det2_ne_zero_snd_ne_zero hdet
          have hlt := fStrict_unique_min (S k ℓ) hne_x
          have hle := hmin 0
          rw [h0k] at hle
          linarith
        subst hℓ0
        have hℓh : (0 : Fin 3) ≠ h := by
          intro hEq
          have hlt := fStrict_unique_min (S k 1) (det2_ne_zero_fst_ne_zero hdet)
          have hle := hmax 1
          rw [← hEq, h0k] at hle
          linarith
        have hℓm : (0 : Fin 3) ≠ m := by
          intro hEq
          by_cases hh1 : h = 1
          · have hlt := fStrict_unique_min (S k 2) (det2_ne_zero_snd_ne_zero hdet)
            have hle := hm 2 (by rw [hh1]; decide)
            rw [← hEq, h0k] at hle
            linarith
          · have hlt := fStrict_unique_min (S k 1) (det2_ne_zero_fst_ne_zero hdet)
            have hle := hm 1 (Ne.symm hh1)
            rw [← hEq, h0k] at hle
            linarith
        have hmh_cases : (m = 1 ∧ h = 2) ∨ (m = 2 ∧ h = 1) := by
          have hlem : ∀ a b : Fin 3, 0 ≠ b → a ≠ b → 0 ≠ a → (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) := by decide
          exact hlem m h hℓh hmh hℓm
        have hupd : ∀ α : ℝ, α ≠ 0 → S (k + 1) = Function.update (S k) h (nmLine (S k) h α) →
            S (k + 1) 0 = 0 ∧ det2 (S (k + 1) 1) (S (k + 1) 2) ≠ 0 := by
          intro α hα hup
          refine ⟨by rw [hup, Function.update_of_ne hℓh, h0k], ?_⟩
          rcases hmh_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have hline : nmLine (S k) 2 α = ((1 + α) / 2 : ℝ) • S k 1 - α • S k 2 := by
              rw [nmLine_dim2 (S k) 0 1 2 (by decide) (by decide) (by decide) α, h0k]; simp
            rw [hup, Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2), Function.update_self, hline]
            exact (det2_nmLine_ne_zero hdet hα).1
          · have hline : nmLine (S k) 1 α = ((1 + α) / 2 : ℝ) • S k 2 - α • S k 1 := by
              rw [nmLine_dim2 (S k) 0 2 1 (by decide) (by decide) (by decide) α, h0k]; simp
            have hdet_swap : det2 (S k 2) (S k 1) ≠ 0 := by
              have : det2 (S k 2) (S k 1) = -det2 (S k 1) (S k 2) := by unfold det2; ring
              rw [this]; exact neg_ne_zero.mpr hdet
            rw [hup, Function.update_self, Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1), hline]
            exact (det2_nmLine_ne_zero hdet_swap hα).2
        rcases hbr with ⟨_, _, hup⟩ | ⟨_, _, hup⟩ | ⟨_, _, hup⟩ | ⟨_, _, _, hup⟩ | ⟨_, _, hup⟩ | ⟨_, hshr⟩
        · exact hupd 1 (by norm_num) hup
        · exact hupd 2 (by norm_num) hup
        · exact hupd 1 (by norm_num) hup
        · exact hupd (1 / 2) (by norm_num) hup
        · exact hupd (-(1 / 2)) (by norm_num) hup
        · refine ⟨by rw [hshr 0, h0k]; simp, ?_⟩
          rw [hshr 1, hshr 2, h0k, add_zero, add_zero]
          exact (det2_half_ne_zero hdet).1
    have hseq_g : IsAlg1Seq gQuad S := isAlg1Seq_fStrict_to_gQuad hseq
    have hbdd_g : BddBelow (Set.range gQuad) := ⟨0, by rintro _ ⟨x, rfl⟩; exact gQuad_nonneg x⟩
    have ⟨hg01, hg12⟩ := alg1_converges_R2_continuous gQuad_quasiconvex gQuad_continuous hbdd_g hseq_g
    have hg0 : (⨅ k, gQuad (S k 0)) = 0 := by simp [fun k => (hinv k).1, gQuad]
    have hg1 : (⨅ k, gQuad (S k 1)) = 0 := hg01.symm.trans hg0
    have hg2 : (⨅ k, gQuad (S k 2)) = 0 := hg12.symm.trans hg1
    have hf0 : (⨅ k, fStrict (S k 0)) = 0 := by simp [fun k => (hinv k).1, fStrict]
    have hf1_eq : ∀ k, fStrict (S k 1) = 1 + gQuad (S k 1) := fun k => by
      have hne := det2_ne_zero_fst_ne_zero (hinv k).2
      simp only [fStrict, hne, ↓reduceIte]
    have hf2_eq : ∀ k, fStrict (S k 2) = 1 + gQuad (S k 2) := fun k => by
      have hne := det2_ne_zero_snd_ne_zero (hinv k).2
      simp only [fStrict, hne, ↓reduceIte]
    have hbdd_g1 : BddBelow (Set.range (fun k => gQuad (S k 1))) :=
      ⟨0, by rintro _ ⟨k, rfl⟩; exact gQuad_nonneg _⟩
    have hbdd_g2 : BddBelow (Set.range (fun k => gQuad (S k 2))) :=
      ⟨0, by rintro _ ⟨k, rfl⟩; exact gQuad_nonneg _⟩
    have hf1 : (⨅ k, fStrict (S k 1)) = 1 := by
      simp_rw [hf1_eq]; rw [ciInf_const_add 1 hbdd_g1, hg1, add_zero]
    have hf2 : (⨅ k, fStrict (S k 2)) = 1 := by
      simp_rw [hf2_eq]; rw [ciInf_const_add 1 hbdd_g2, hg2, add_zero]
    have hbdd_f : BddBelow (Set.range fStrict) := ⟨0, by rintro _ ⟨x, rfl⟩; exact fStrict_nonneg x⟩
    have hlim_f := alg1_tendsto_limits fStrict_quasiconvex hbdd_f hseq
    exact ⟨hf0 ▸ hlim_f 0, hf1 ▸ hlim_f 1, hf2 ▸ hlim_f 2, hf0, hf1, hf2⟩

end Counterexamples

end NelderMeadQuasiconvex

