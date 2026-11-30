import Mathlib

/-!
# FORM-20310: Open Problem 6 of Yang-Li on Banks' theorem for non-autonomous systems (Wu-Chen, Example 9)

Source: X. Wu, G. Chen, "Answering two open problems on Banks theorem for non-autonomous dynamical
systems", arXiv:1910.00934, Example 9 (answer to Open Problem 6 = [Yang-Li, Open Problem 4.2]).
PARTIAL: Example 7 (answer to Open Problem 5) is not formalized.

The space is the full shift `Σ = {0,1}^ℕ` (here `ℕ → Bool`, product topology), driven by the
sequence of maps `g_i = σ^(1 + t_i)` where `t` is the Thue-Morse sequence.
-/

open Set

namespace Form20310

/-! ### Non-autonomous dynamical systems -/

section NADS
variable {X : Type*}

/-- `f^{(n)} = f_{n-1} ∘ ... ∘ f_0` (the paper indexes from 1). -/
def comp (f : ℕ → X → X) : ℕ → X → X
  | 0 => id
  | n + 1 => f n ∘ comp f n

/-- Orbit of `x`. -/
def orbit (f : ℕ → X → X) (x : X) : Set X := range fun n => comp f n x

/-- Topologically transitive. -/
def Transitive [TopologicalSpace X] (f : ℕ → X → X) : Prop :=
  ∀ U V : Set X, IsOpen U → IsOpen V → U.Nonempty → V.Nonempty → ∃ n, (comp f n '' U ∩ V).Nonempty

/-- Topologically mixing. -/
def Mixing [TopologicalSpace X] (f : ℕ → X → X) : Prop :=
  ∀ U V : Set X, IsOpen U → IsOpen V → U.Nonempty → V.Nonempty →
    ∃ N, ∀ n, N ≤ n → (comp f n '' U ∩ V).Nonempty

/-- Periodic point: `f^{(nk)} x = x` for all `k ≥ 0`, for some `n ≥ 1`. -/
def IsPeriodicPt (f : ℕ → X → X) (x : X) : Prop := ∃ n, 0 < n ∧ ∀ k, comp f (n * k) x = x

/-- Invariant periodic point: periodic with orbit invariant under every `f_i`. -/
def IsInvPeriodicPt (f : ℕ → X → X) (x : X) : Prop :=
  IsPeriodicPt f x ∧ ∀ i n, ∃ m, f i (comp f n x) = comp f m x

end NADS

/-! ### Thue-Morse sequence -/

/-- Thue-Morse: `t 0 = 0`, `t (2i) = t i`, `t (2i+1) = 1 - t i`. -/
def tm (n : ℕ) : ℕ :=
  if n = 0 then 0 else if n % 2 = 0 then tm (n / 2) else 1 - tm (n / 2)
termination_by n
decreasing_by all_goals omega

lemma tm_zero : tm 0 = 0 := by
  rw [tm]
  simp

lemma tm_two_mul (i : ℕ) : tm (2 * i) = tm i := by
  by_cases hi : i = 0
  · subst hi
    simp [tm_zero]
  · have h1 : 2 * i ≠ 0 := by omega
    have h2 : (2 * i) % 2 = 0 := by omega
    have h3 : 2 * i / 2 = i := by omega
    rw [tm]
    simp only [h1, h2, h3, if_false, if_true]

lemma tm_le_one : ∀ n, tm n ≤ 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [tm]
    by_cases h0 : n = 0
    · simp [h0]
    · by_cases h2 : n % 2 = 0
      · simp only [h0, h2, if_false, if_true]
        exact ih (n / 2) (by omega)
      · simp only [h0, h2, if_false]
        omega

lemma tm_two_mul_add_one (i : ℕ) : tm (2 * i + 1) = 1 - tm i := by
  have h1 : 2 * i + 1 ≠ 0 := by omega
  have h2 : ¬ ((2 * i + 1) % 2 = 0) := by omega
  have h3 : (2 * i + 1) / 2 = i := by omega
  rw [tm]
  simp only [h1, h2, h3, if_false]

/-- Pairs `t(2s+2j) + t(2s+2j+1) = 1`, so a block of length `2M` starting at an even position has `M` ones. -/
lemma sum_tm_block (s : ℕ) : ∀ M, ∑ i ∈ Finset.range (2 * M), tm (2 * s + i) = M := by
  intro M
  induction M with
  | zero => simp
  | succ M ih =>
    have e : 2 * (M + 1) = 2 * M + 1 + 1 := by ring
    rw [e, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have h1 : 2 * s + 2 * M = 2 * (s + M) := by ring
    have h2 : 2 * s + (2 * M + 1) = 2 * (s + M) + 1 := by ring
    have h1' : 2 * s + 2 * M = 2 * (s + M) := h1
    rw [show 2 * s + 2 * M = 2 * (s + M) from h1', show 2 * s + (2 * M + 1) = 2 * (s + M) + 1 from h2,
      tm_two_mul, tm_two_mul_add_one]
    have := tm_le_one (s + M)
    omega

/-- A Thue-Morse sequence is not periodic. -/
lemma tm_no_period : ∀ p : ℕ, 0 < p → ¬ ∀ i, tm (i + p) = tm i := by
  intro p
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    intro hp hper
    by_cases hev : p % 2 = 0
    · -- p even: p/2 is a period
      apply ih (p / 2) (by omega) (by omega)
      intro i
      have := hper (2 * i)
      rw [show 2 * i + p = 2 * (i + p / 2) by omega, tm_two_mul, tm_two_mul] at this
      exact this
    · by_cases hp1 : p = 1
      · subst hp1
        have t1 : tm 1 = 1 := by
          have := tm_two_mul_add_one 0
          simpa [tm_zero] using this
        have h0 := hper 0
        simp [tm_zero] at h0
        omega
      · -- p odd, p ≥ 3: p - 1 is a period
        apply ih (p - 1) (by omega) (by omega)
        intro i
        have key : ∀ j, tm (j + (p - 1) / 2) = 1 - tm j := by
          intro j
          have a := hper (2 * j)
          rw [show 2 * j + p = 2 * (j + (p - 1) / 2) + 1 by omega, tm_two_mul_add_one, tm_two_mul] at a
          have := tm_le_one (j + (p - 1) / 2)
          have := tm_le_one j
          omega
        have k1 := key i
        have k2 := key (i + (p - 1) / 2)
        have := tm_le_one i
        have := tm_le_one (i + (p - 1) / 2)
        rw [show i + (p - 1) / 2 + (p - 1) / 2 = i + (p - 1) by omega] at k2
        omega


/-! ### The full shift and the Thue-Morse driven system -/

/-- The full shift `Σ = {0,1}^ℕ` with the product topology. -/
abbrev Sig := ℕ → Bool

/-- `sh k = σ^k`. -/
def sh (k : ℕ) (x : Sig) : Sig := fun j => x (j + k)

lemma sh_add (a b : ℕ) (x : Sig) : sh a (sh b x) = sh (a + b) x := by
  funext j
  simp only [sh]
  congr 1
  ring

/-- `g_i = f_{ξ_i}` with `f_0 = σ`, `f_1 = σ²` and `ξ` the Thue-Morse sequence. -/
def g (i : ℕ) : Sig → Sig := sh (1 + tm i)

/-- `e n = Σ_{i<n} (1 + t_i)`: the total shift after `n` steps. -/
def e (n : ℕ) : ℕ := ∑ i ∈ Finset.range n, (1 + tm i)

lemma comp_g (n : ℕ) (x : Sig) : comp g n x = sh (e n) x := by
  induction n with
  | zero =>
    funext j
    simp [comp, e, sh]
  | succ n ih =>
    simp only [comp, Function.comp, ih, g, sh_add, e, Finset.sum_range_succ]
    congr 1
    ring

lemma le_e (n : ℕ) : n ≤ e n := by
  unfold e
  calc n = ∑ i ∈ Finset.range n, 1 := by simp
    _ ≤ ∑ i ∈ Finset.range n, (1 + tm i) := Finset.sum_le_sum (fun i _ => by omega)

lemma e_double (M : ℕ) : e (2 * M) = 3 * M := by
  unfold e
  rw [Finset.sum_add_distrib]
  have := sum_tm_block 0 M
  simp only [mul_zero, zero_add] at this
  rw [this]
  simp
  ring

/-! ### Topology of the shift -/

lemma cyl {U : Set Sig} (hU : IsOpen U) {x : Sig} (hx : x ∈ U) :
    ∃ N, ∀ y : Sig, (∀ i, i < N → y i = x i) → y ∈ U := by
  rw [isOpen_pi_iff] at hU
  obtain ⟨I, u, hu, hsub⟩ := hU x hx
  refine ⟨I.sup id + 1, fun y hy => hsub ?_⟩
  intro i hi
  have hiN : i < I.sup id + 1 := by
    have := Finset.le_sup (f := id) hi
    simp only [id] at this
    omega
  have := hy i hiN
  rw [this]
  exact (hu i hi).2

lemma not_isolated (x : Sig) : ¬ IsOpen ({x} : Set Sig) := by
  intro h
  obtain ⟨N, hN⟩ := cyl h (Set.mem_singleton x)
  have hy : (fun i => if i = N then !x N else x i) ∈ ({x} : Set Sig) := by
    apply hN
    intro i hi
    have : i ≠ N := by omega
    simp [this]
  have := congrFun (Set.mem_singleton_iff.1 hy) N
  simp at this

/-- The system is topologically mixing (hence transitive). -/
theorem g_mixing : Mixing g := by
  intro U V hU hV ⟨x, hx⟩ ⟨y, hy⟩
  obtain ⟨N, hN⟩ := cyl hU hx
  refine ⟨N, fun n hn => ?_⟩
  let z : Sig := fun j => if j < e n then x j else y (j - e n)
  have hz : z ∈ U := by
    apply hN
    intro i hi
    have : i < e n := lt_of_lt_of_le hi (hn.trans (le_e n))
    simp [z, this]
  have hzy : sh (e n) z = y := by
    funext j
    simp [sh, z]
  exact ⟨sh (e n) z, ⟨z, hz, by rw [comp_g]⟩, by rw [hzy]; exact hy⟩

theorem g_transitive : Transitive g := by
  intro U V hU hV hUn hVn
  obtain ⟨N, hN⟩ := g_mixing U V hU hV hUn hVn
  exact ⟨N, hN N le_rfl⟩

/-- Periodic points are dense. -/
theorem periodic_dense {U : Set Sig} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ η ∈ U, IsPeriodicPt g η := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨N, hN⟩ := cyl hU hx
  let L := N + 1
  let η : Sig := fun j => x (j % (3 * L))
  have hηU : η ∈ U := by
    apply hN
    intro i hi
    have : i < 3 * L := by omega
    simp [η, Nat.mod_eq_of_lt this]
  have hsh : ∀ k, sh (3 * L * k) η = η := by
    intro k
    funext j
    simp only [sh, η]
    congr 1
    rw [Nat.add_mul_mod_self_left]
  refine ⟨η, hηU, 2 * L, by omega, fun k => ?_⟩
  rw [comp_g, show 2 * L * k = 2 * (L * k) by ring, e_double]
  rw [show 3 * (L * k) = 3 * L * k by ring]
  exact hsh k

/-- `g` takes only the two values `σ` and `σ²`. -/
theorem g_range_finite : (Set.range g).Finite := by
  apply Set.Finite.subset (Set.toFinite ({sh 1, sh 2} : Set (Sig → Sig)))
  rintro _ ⟨i, rfl⟩
  have := tm_le_one i
  have h : 1 + tm i = 1 ∨ 1 + tm i = 2 := by omega
  rcases h with h | h
  · left; simp [g, h]
  · right; simp [g, h]

lemma sh_injective_exp {a b : ℕ} (h : sh a = sh b) : a = b := by
  by_contra hne
  have : ∀ x : Sig, sh a x = sh b x := fun x => congrFun h x
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have := congrFun (this (fun j => decide (j = b))) 0
    simp [sh] at this
    omega
  · have := congrFun (this (fun j => decide (j = a))) 0
    simp [sh] at this
    omega

/-- The sequence of maps `g` is not periodic. -/
theorem g_not_periodic : ∀ p : ℕ, 0 < p → ¬ ∀ i, g (i + p) = g i := by
  intro p hp h
  apply tm_no_period p hp
  intro i
  have := sh_injective_exp (h i)
  have := tm_le_one i
  omega

/-- Constant points are invariant periodic points. -/
theorem const_invperiodic (c : Bool) : IsInvPeriodicPt g (fun _ => c) := by
  have hc : ∀ n, comp g n (fun _ => c) = fun _ => c := by
    intro n
    rw [comp_g]
    rfl
  refine ⟨⟨1, one_pos, fun k => by rw [hc]⟩, fun i n => ⟨n, ?_⟩⟩
  rw [hc]
  rfl

theorem const_orbits_disjoint :
    orbit g (fun _ => false) ∩ orbit g (fun _ => true) = ∅ := by
  ext z
  simp only [orbit, Set.mem_inter_iff, Set.mem_range, Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨n, hn⟩, ⟨m, hm⟩⟩
  have h1 : comp g n (fun _ => false) = fun _ => false := by
    rw [comp_g]; rfl
  have h2 : comp g m (fun _ => true) = fun _ => true := by
    rw [comp_g]; rfl
  rw [h1] at hn
  rw [h2] at hm
  have := congrFun (hn.trans hm.symm) 0
  simp at this

/-- **Open Problem 6 (answer, Wu-Chen Example 9).** On the Cantor space `{0,1}^ℕ` (no isolated points) the
non-autonomous system generated by the finitely many maps `σ, σ²`, driven by the (non-periodic)
Thue-Morse sequence, is topologically mixing (so transitive), has dense periodic points, and has two
invariant periodic points with disjoint orbits. -/
theorem open_problem_6 :
    (∀ x : Sig, ¬ IsOpen ({x} : Set Sig)) ∧ (Set.range g).Finite ∧
      (∀ p : ℕ, 0 < p → ¬ ∀ i, g (i + p) = g i) ∧ Mixing g ∧ Transitive g ∧
      (∀ U : Set Sig, IsOpen U → U.Nonempty → ∃ η ∈ U, IsPeriodicPt g η) ∧
      (∃ x y : Sig, IsInvPeriodicPt g x ∧ IsInvPeriodicPt g y ∧ orbit g x ∩ orbit g y = ∅) :=
  ⟨not_isolated, g_range_finite, g_not_periodic, g_mixing, g_transitive,
    fun U hU hn => periodic_dense hU hn,
    ⟨fun _ => false, fun _ => true, const_invperiodic false, const_invperiodic true,
      const_orbits_disjoint⟩⟩

end Form20310
