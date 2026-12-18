import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Tactic

noncomputable section
open scoped ENNReal BigOperators Topology
open Filter

namespace SparseCritical

def expectation {α : Type*} (p : PMF α) (f : α → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' a, p a * f a

lemma expectation_mono {α : Type*} (p : PMF α) {f g : α → ℝ≥0∞}
    (h : ∀ a, f a ≤ g a) : expectation p f ≤ expectation p g :=
  tsum_le_tsum fun a => mul_le_mul_right (h a) _

lemma expectation_add {α : Type*} (p : PMF α) (f g : α → ℝ≥0∞) :
    expectation p (fun a => f a + g a) = expectation p f + expectation p g := by
  simp only [expectation, mul_add, tsum_add]

lemma expectation_scale {α : Type*} (p : PMF α) (f : α → ℝ≥0∞) (u : ℝ≥0∞) :
    expectation p (fun a => u * f a) = u * expectation p f := by
  unfold expectation
  simp_rw [mul_left_comm, ENNReal.tsum_mul_left]

lemma expectation_const {α : Type*} (p : PMF α) (u : ℝ≥0∞) :
    expectation p (fun _ => u) = u := by
  simp [expectation, ENNReal.tsum_mul_right, p.tsum_coe]

lemma expectation_bind {α β : Type*} (p : PMF α) (q : α → PMF β) (f : β → ℝ≥0∞) :
    expectation (p.bind q) f = expectation p (fun a => expectation (q a) f) := by
  unfold expectation
  simp only [PMF.bind_apply]
  simp_rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, mul_assoc]
  exact tsum_comm

lemma expectation_pure {α : Type*} (a : α) (f : α → ℝ≥0∞) :
    expectation (PMF.pure a) f = f a := by
  classical
  simp [expectation, PMF.pure_apply, ite_mul, eq_comm]

lemma expectation_map {α β : Type*} (p : PMF α) (g : α → β) (f : β → ℝ≥0∞) :
    expectation (p.map g) f = expectation p (fun a => f (g a)) := by
  simp only [← PMF.bind_pure_comp, expectation_bind, Function.comp_apply, expectation_pure]

def step (p : PMF ℕ) : PMF ℕ := p.bind fun x => p.map fun y => x+y-1

def generation (p : PMF ℕ) : ℕ → PMF ℕ
  | 0 => p
  | n+1 => step (generation p n)

lemma expectation_step (p : PMF ℕ) (f : ℕ → ℝ≥0∞) :
    expectation (step p) f = expectation p (fun x => expectation p (fun y => f (x+y-1))) := by
  simp [step, expectation_bind, expectation_map]

/-- A coupling upper bound for every observable taking values in [0, 1]. -/
def Approximates (p q : PMF ℕ) (ε : ℝ≥0∞) : Prop :=
  ∀ f : ℕ → ℝ≥0∞, (∀ x, f x ≤ 1) → expectation p f ≤ expectation q f + ε

lemma approximates_step {p q : PMF ℕ} {ε : ℝ≥0∞} (h : Approximates p q ε) :
    Approximates (step p) (step q) (2*ε) := by
  intro f hf
  simp only [expectation_step]
  calc
    _ ≤ expectation p (fun x => expectation q (fun y => f (x+y-1)) + ε) :=
      expectation_mono p fun x => h _ (fun y => hf _)
    _ = expectation p (fun x => expectation q (fun y => f (x+y-1))) + ε := by
      rw [expectation_add, expectation_const]
    _ ≤ (expectation q (fun x => expectation q (fun y => f (x+y-1))) + ε) + ε := by
      apply add_le_add_left
      apply h
      intro x
      calc
        _ ≤ expectation q (fun _ => 1) := expectation_mono q (fun y => hf _)
        _ = 1 := expectation_const q 1
    _ = _ := by rw [two_mul, add_assoc]

lemma approximates_generation {p q : PMF ℕ} {ε : ℝ≥0∞}
    (h : Approximates p q ε) (n : ℕ) :
    Approximates (generation p n) (generation q n) (2^n*ε) := by
  induction n with
  | zero => simpa [generation] using h
  | succ n ih => simpa [generation, pow_succ', mul_assoc] using approximates_step ih

def survivor (k : ℕ) : ℝ≥0∞ := if k = 0 then 0 else 1
def survival (p : PMF ℕ) : ℝ≥0∞ := expectation p survivor
def gain (k : ℕ) : ℝ≥0∞ := survivor k + ((k-1 : ℕ) : ℝ≥0∞) * 2^k
def mgf (p : PMF ℕ) : ℝ≥0∞ := expectation p fun k => 2^k
def weightedFirst (p : PMF ℕ) : ℝ≥0∞ := expectation p fun k => k * 2^k

lemma survivor_le (k : ℕ) : survivor k ≤ 1 := by
  unfold survivor
  split <;> simp

lemma gain_zero : gain 0 = 0 := by simp [gain, survivor]

lemma moment_identity (k : ℕ) :
    (k : ℝ≥0∞) * 2^k + 1 = 2^k + gain k := by
  cases k with
  | zero => simp [gain, survivor]
  | succ k =>
    simp [gain, survivor, Nat.cast_succ, add_mul, add_comm, add_left_comm]

lemma critical_identity (p : PMF ℕ) :
    weightedFirst p + 1 = mgf p + expectation p gain := by
  unfold weightedFirst mgf
  rw [← expectation_const p 1, ← expectation_add]
  conv_lhs => arg 2; ext k; rw [moment_identity]
  rw [expectation_add]

lemma gain_pos {k : ℕ} (hk : 2 ≤ k) : 0 < gain k := by
  simp [gain, survivor, show k ≠ 0 by omega]

lemma gain_ne_top (k : ℕ) : gain k ≠ ∞ := by
  unfold gain survivor
  split <;> finiteness

lemma pow_le_gain (k : ℕ) (hk : 2 ≤ k) : (2 : ℝ≥0∞)^k ≤ gain k := by
  unfold gain
  have h : (1 : ℝ≥0∞) ≤ ((k-1 : ℕ) : ℝ≥0∞) := by exact_mod_cast (show 1 ≤ k-1 by omega)
  calc
    _ = 1 * (2 : ℝ≥0∞)^k := (one_mul _).symm
    _ ≤ ((k-1 : ℕ) : ℝ≥0∞) * 2^k := mul_le_mul_left h _
    _ ≤ _ := le_add_self

def atomProb (k : ℕ) : ℝ≥0∞ := (gain k)⁻¹

lemma atomProb_le_inv_pow {k K : ℕ} (hk : 2 ≤ k) (hK : K ≤ k) :
    atomProb k ≤ ((2 : ℝ≥0∞)^K)⁻¹ := by
  apply ENNReal.inv_le_inv.mpr
  exact (pow_le_pow_right' (by norm_num : (1 : ℝ≥0∞) ≤ 2) hK).trans (pow_le_gain k hk)

lemma atomProb_le_one {k : ℕ} (hk : 2 ≤ k) : atomProb k ≤ 1 := by
  simpa using atomProb_le_inv_pow hk (show 0 ≤ k by omega)

def trial (p : ℝ≥0∞) (h : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b => if b then p else 1-p) (by
    simpa [add_comm] using tsub_add_cancel_of_le h)

def atom (k : ℕ) (hk : 2 ≤ k) : PMF ℕ :=
  (trial (atomProb k) (atomProb_le_one hk)).map fun b => if b then k else 0

lemma expectation_atom (k : ℕ) (hk : 2 ≤ k) (f : ℕ → ℝ≥0∞) :
    expectation (atom k hk) f = (1-atomProb k)*f 0 + atomProb k *f k := by
  rw [atom, expectation_map]
  simp [trial, expectation, tsum_fintype, add_comm]

lemma expected_gain_atom (k : ℕ) (hk : 2 ≤ k) :
    expectation (atom k hk) gain = 1 := by
  simp only [expectation_atom, gain_zero, mul_zero, zero_add, atomProb]
  exact ENNReal.inv_mul_cancel (gain_pos hk).ne' (gain_ne_top k)

def budget : PMF ℕ :=
  ⟨fun j => (2 : ℝ≥0∞)⁻¹^(j+1), CompleteLattice.summable.hasSum_iff.mpr (by
    rw [ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv]
    exact ENNReal.inv_mul_cancel (by norm_num) (by finiteness))⟩

lemma budget_apply (j : ℕ) : budget j = (2 : ℝ≥0∞)⁻¹^(j+1) := rfl

lemma budget_pos (j : ℕ) : 0 < budget j := by
  rw [budget_apply]
  exact pos_iff_ne_zero.mpr (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (by finiteness)))

def seed (k : ℕ → ℕ) (hk : ∀ i, 2 ≤ k i) : PMF ℕ :=
  budget.bind fun i => atom (k i) (hk i)

def truncation (k : ℕ → ℕ) (hk : ∀ i, 2 ≤ k i) (j : ℕ) : PMF ℕ :=
  budget.bind fun i => if i ≤ j then atom (k i) (hk i) else PMF.pure 0

lemma expected_gain_seed (k : ℕ → ℕ) (hk : ∀ i, 2 ≤ k i) :
    expectation (seed k hk) gain = 1 := by
  simp [seed, expectation_bind, expected_gain_atom, expectation_const]

lemma expected_gain_prefix (k : ℕ → ℕ) (hk : ∀ i, 2 ≤ k i) (j : ℕ) :
    expectation (truncation k hk j) gain < 1 := by
  rw [truncation, expectation_bind]
  have hg (i : ℕ) :
      expectation (if i ≤ j then atom (k i) (hk i) else PMF.pure 0) gain =
        if i ≤ j then 1 else 0 := by
    split <;> simp [expected_gain_atom, expectation_pure, gain_zero]
  simp_rw [hg]
  have hsum : expectation budget (fun i => (if i ≤ j then 1 else 0) +
      (if i = j+1 then 1 else 0)) ≤ 1 := by
    calc
      _ ≤ expectation budget (fun _ => 1) := by
        apply expectation_mono
        intro i
        split <;> split <;> simp_all
      _ = _ := expectation_const budget 1
  rw [expectation_add] at hsum
  have hpos : 0 < expectation budget (fun i => if i = j+1 then 1 else 0) := by
    rw [expectation]
    refine lt_of_lt_of_le ?_ (le_tsum _ (j+1))
    simpa using budget_pos (j+1)
  exact lt_of_lt_of_le (ENNReal.lt_add_right (ne_top_of_le_ne_top ENNReal.one_ne_top
    ((le_self_add : _ ≤ _) |>.trans hsum)) hpos.ne') hsum

lemma prefix_support_finite (k : ℕ → ℕ) (hk : ∀ i, 2 ≤ k i) (j : ℕ) :
    (truncation k hk j).support.Finite := by
  have h : (truncation k hk j).support ⊆
      ({0} : Set ℕ) ∪ (k '' Set.Iic j) := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := (PMF.mem_support_bind_iff _ _ _).mp hx
    split at hxi
    · obtain ⟨b, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hxi
      cases b <;> simp_all
      exact Or.inr ⟨i, by assumption, rfl⟩
    · exact Or.inl (by simpa using hxi)
  exact (Set.finite_singleton 0 |>.union ((Set.finite_Iic j).image k)).subset h

lemma truncation_congr {k l : ℕ → ℕ} {hk : ∀ i, 2 ≤ k i} {hl : ∀ i, 2 ≤ l i}
    {j : ℕ} (h : ∀ i ≤ j, k i = l i) : truncation k hk j = truncation l hl j := by
  unfold truncation
  congr 1
  funext i
  by_cases hi : i ≤ j
  · simp only [ite_eq_left hi]
    congr 1
    exact h i hi
  · simp [hi]

lemma approximates_truncation (k : ℕ → ℕ) (hk : ∀ i, 2 ≤ k i) (j K : ℕ)
    (hK : ∀ i, j < i → K ≤ k i) :
    Approximates (seed k hk) (truncation k hk j) (((2 : ℝ≥0∞)^K)⁻¹) := by
  intro f hf
  rw [seed, truncation, expectation_bind, expectation_bind,
    ← expectation_const budget (((2 : ℝ≥0∞)^K)⁻¹), ← expectation_add]
  apply expectation_mono
  intro i
  by_cases hi : i ≤ j
  · simpa only [ite_eq_left hi] using
      (le_self_add : expectation (atom (k i) (hk i)) f ≤ _)
  · simp only [ite_eq_right hi, expectation_atom, expectation_pure]
    apply add_le_add
    · simpa using mul_le_mul_left (tsub_le_self : 1-atomProb (k i) ≤ 1) (f 0)
    · calc
        _ ≤ atomProb (k i) * 1 := mul_le_mul_right (hf (k i)) _
        _ = atomProb (k i) := mul_one _
        _ ≤ _ := atomProb_le_inv_pow (hk i) (hK i (lt_of_not_ge hi))

lemma mgf_seed_le (k : ℕ → ℕ) (hk : ∀ i, 2 ≤ k i) :
    mgf (seed k hk) ≤ 2 := by
  rw [mgf, seed, expectation_bind]
  calc
    _ ≤ expectation budget (fun _ => 2) := ?_
    _ = _ := expectation_const budget 2
  apply expectation_mono
  intro i
  rw [expectation_atom]
  have h : atomProb (k i) * (2 : ℝ≥0∞)^(k i) ≤ 1 := calc
    _ ≤ atomProb (k i) * gain (k i) := mul_le_mul_right (pow_le_gain (k i) (hk i)) _
    _ = 1 := ENNReal.inv_mul_cancel (gain_pos (hk i)).ne' (gain_ne_top (k i))
  simpa only [pow_zero, mul_one, one_add_one_eq_two] using
    add_le_add (tsub_le_self : 1-atomProb (k i) ≤ 1) h

lemma seed_critical (k : ℕ → ℕ) (hk : ∀ i, 2 ≤ k i) :
    weightedFirst (seed k hk) = mgf (seed k hk) ∧ mgf (seed k hk) ≠ ∞ := by
  refine ⟨?_, ne_top_of_le_ne_top (by finiteness) (mgf_seed_le k hk)⟩
  apply (ENNReal.add_left_inj (by finiteness : (1:ℝ≥0∞) ≠ ∞)).mp
  simpa only [expected_gain_seed] using critical_identity (seed k hk)

/-- This is the bounded strictly subcritical decay input proved from
the polynomial pgf identity in the accompanying manuscript. -/
def SubcriticalDecay : Prop :=
  ∀ p : PMF ℕ, p.support.Finite → expectation p gain < 1 → ∀ N : ℕ,
    ∃ n ≥ N, (n : ℝ≥0∞)^2 * survival (generation p n) ≤ 2⁻¹

def Stage := { k : ℕ → ℕ // ∀ i, 2 ≤ k i } × ℕ

def trunc (s : Stage) (j : ℕ) : PMF ℕ := truncation s.1.1 s.1.2 j

def time (hd : SubcriticalDecay) (s : Stage) (j : ℕ) : ℕ :=
  (hd (trunc s j) (prefix_support_finite _ _ _) (expected_gain_prefix _ _ _) (s.2+1)).choose

lemma time_spec (hd : SubcriticalDecay) (s : Stage) (j : ℕ) :
    s.2+1 ≤ time hd s j ∧
      (time hd s j : ℝ≥0∞)^2 * survival (generation (trunc s j) (time hd s j)) ≤ 2⁻¹ :=
  (hd (trunc s j) (prefix_support_finite _ _ _) (expected_gain_prefix _ _ _) (s.2+1)).choose_spec

def levels (hd : SubcriticalDecay) : ℕ → Stage
  | 0 => (⟨fun _ => 2, fun _ => le_refl _⟩, 1)
  | j+1 =>
    let s := levels hd j
    let n := time hd s j
    (⟨fun i => if i = j+1 then max (s.1.1 j + 1) (3*n+1) else s.1.1 i,
      fun i => by
        dsimp
        split
        · have := s.1.2 j
          omega
        · exact s.1.2 i⟩, n)

def finalLevel (hd : SubcriticalDecay) (i : ℕ) : ℕ := (levels hd i).1.1 i

lemma finalLevel_ge_two (hd : SubcriticalDecay) (i : ℕ) : 2 ≤ finalLevel hd i :=
  (levels hd i).1.2 i

lemma levels_agree (hd : SubcriticalDecay) (j i : ℕ) (hi : i ≤ j) :
    (levels hd j).1.1 i = finalLevel hd i := by
  induction j with
  | zero =>
    obtain rfl : i = 0 := by omega
    rfl
  | succ j ih =>
    by_cases h : i = j+1
    · subst i
      rfl
    · simpa only [levels, ite_eq_right h] using ih (by omega)

lemma finalLevel_succ (hd : SubcriticalDecay) (j : ℕ) :
    finalLevel hd (j+1) =
      max (finalLevel hd j+1) (3*time hd (levels hd j) j +1) := by
  simp [finalLevel, levels]

lemma finalLevel_large (hd : SubcriticalDecay) (j i : ℕ) (h : j < i) :
    3*time hd (levels hd j) j+1 ≤ finalLevel hd i := by
  apply le_trans _ (monotone_nat_of_le_succ (show ∀ n,
    finalLevel hd n ≤ finalLevel hd (n+1) from fun n => by
      rw [finalLevel_succ]
      omega) (show j+1 ≤ i by omega))
  rw [finalLevel_succ]
  exact le_max_right _ _

lemma n_le_two_pow (n : ℕ) : n ≤ 2^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have : 0 < 2^n := by positivity
    omega

lemma loss_bound (n : ℕ) :
    (n : ℝ≥0∞)^2 * (2^n * (((2 : ℝ≥0∞)^(3*n+1))⁻¹)) ≤ (2 : ℝ≥0∞)⁻¹ := by
  have hn : (n : ℝ≥0∞) ≤ 2^n := by exact_mod_cast n_le_two_pow n
  calc
    _ ≤ ((2 : ℝ≥0∞)^n)^2 * (2^n * (((2 : ℝ≥0∞)^(3*n+1))⁻¹)) :=
      mul_le_mul_left (pow_le_pow_left' hn 2) _
    _ = 2⁻¹ := by
      rw [← mul_assoc, ← pow_mul, ← pow_add]
      rw [show n * 2 + n = 3*n by omega, pow_succ, ENNReal.mul_inv,
        ← mul_assoc, ENNReal.mul_inv_cancel (by positivity) (by finiteness), one_mul] <;>
        exact Or.inr (by finiteness)

lemma sparse_times (hd : SubcriticalDecay) (j : ℕ) :
    (j+1) ≤ time hd (levels hd j) j := by
  induction j with
  | zero => exact le_trans (by simp [levels]) (time_spec hd (levels hd 0) 0).1
  | succ j ih =>
    apply le_trans (Nat.succ_le_succ ih)
    exact (time_spec hd (levels hd (j+1)) (j+1)).1

lemma normalized_survival_bound (hd : SubcriticalDecay) (j : ℕ) :
    let k := finalLevel hd
    let p := seed k (finalLevel_ge_two hd)
    let n := time hd (levels hd j) j
    (n : ℝ≥0∞)^2 * survival (generation p n) ≤ 1 := by
  dsimp only
  let n := time hd (levels hd j) j
  let p := seed (finalLevel hd) (finalLevel_ge_two hd)
  let q := trunc (levels hd j) j
  have heq : truncation (finalLevel hd) (finalLevel_ge_two hd) j = q := by
    unfold q trunc
    exact truncation_congr fun i hi => (levels_agree hd j i hi).symm
  have h := approximates_truncation (finalLevel hd) (finalLevel_ge_two hd) j
    (3*n+1) (finalLevel_large hd j)
  rw [heq] at h
  have happ := approximates_generation h n survivor survivor_le
  change survival (generation p n) ≤
    survival (generation q n) + 2^n * (((2 : ℝ≥0∞)^(3*n+1))⁻¹) at happ
  change (n : ℝ≥0∞)^2 * survival (generation p n) ≤ 1
  calc
    _ ≤ (n : ℝ≥0∞)^2 * (survival (generation q n) + 2^n * (((2 : ℝ≥0∞)^(3*n+1))⁻¹)) :=
      mul_le_mul_right happ _
    _ ≤ 2⁻¹ + 2⁻¹ := by
      rw [mul_add]
      exact add_le_add (time_spec hd (levels hd j) j).2 (loss_bound n)
    _ = 1 := by simpa [div_eq_mul_inv] using ENNReal.add_halves (1 : ℝ≥0∞)

lemma seed_nondegenerate (k : ℕ → ℕ) (hk : ∀ i, 2 ≤ k i) :
    0 ∈ (seed k hk).support ∧ k 0 ∈ (seed k hk).support := by
  have hbudget : 0 ∈ budget.support := by
    rw [PMF.mem_support_iff]
    exact (budget_pos 0).ne'
  have hatom0 : (1 : ℝ≥0∞) - atomProb (k 0) ≠ 0 := by
    apply ne_of_gt
    exact tsub_pos_of_lt (lt_of_le_of_lt
      (atomProb_le_inv_pow (hk 0) (hk 0)) (by norm_num))
  have hatom1 : atomProb (k 0) ≠ 0 := ENNReal.inv_ne_zero.mpr (gain_ne_top _)
  constructor
  · apply (PMF.mem_support_bind_iff _ _ _).mpr
    use 0, hbudget
    apply (PMF.mem_support_map_iff _ _ _).mpr
    exact ⟨false, by simpa [PMF.mem_support_iff, trial] using hatom0, rfl⟩
  · apply (PMF.mem_support_bind_iff _ _ _).mpr
    use 0, hbudget
    apply (PMF.mem_support_map_iff _ _ _).mpr
    exact ⟨true, by simpa [PMF.mem_support_iff, trial] using hatom1, rfl⟩

/-- Counterexample to the binary survival conjecture as printed under (4).
The sole analytical input is exponential decay for a law with bounded,
strictly subcritical support, derived in the accompanying manuscript. -/
theorem printed_conjecture_one_counterexample (hd : SubcriticalDecay) :
    ∃ p : PMF ℕ, weightedFirst p = mgf p ∧ mgf p ≠ ∞ ∧
      0 ∈ p.support ∧ (∃ k > 0, k ∈ p.support) ∧
      ¬ Tendsto (fun n : ℕ => (n : ℝ)^2 * (survival (generation p n)).toReal) atTop (𝓝 4) := by
  let k := finalLevel hd
  let p := seed k (finalLevel_ge_two hd)
  have hc := seed_critical k (finalLevel_ge_two hd)
  have hn := seed_nondegenerate k (finalLevel_ge_two hd)
  refine ⟨p, hc.1, hc.2, hn.1, ⟨k 0, lt_of_lt_of_le (by decide : 0 < 2) (finalLevel_ge_two hd 0), hn.2⟩, ?_⟩
  intro ht
  have hev : ∀ᶠ n : ℕ in atTop, (2 : ℝ) < (n : ℝ)^2 * (survival (generation p n)).toReal :=
    (tendsto_order.mp ht).1 2 (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  let n := time hd (levels hd N) N
  have hlarge : N ≤ n := (Nat.le_succ _).trans (sparse_times hd N)
  have hsmall := normalized_survival_bound hd N
  have hreal := ENNReal.toReal_mono ENNReal.one_ne_top hsmall
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast,
    ENNReal.toReal_one] at hreal
  linarith [hN n hlarge]

def zeroIndicator (k : ℕ) : ℝ≥0∞ := if k = 0 then 1 else 0
def zeroMass (p : PMF ℕ) : ℝ≥0∞ := expectation p zeroIndicator
lemma zeroMass_add_survival (p : PMF ℕ) : zeroMass p + survival p = 1 := by
  rw [zeroMass, survival, ← expectation_add]
  have h : (fun x => zeroIndicator x + survivor x) = (fun _ : ℕ => (1 : ℝ≥0∞)) := by
    funext x; by_cases hx : x = 0 <;> simp [zeroIndicator, survivor, hx]
  rw [h, expectation_const]
lemma survival_le_one (p : PMF ℕ) : survival p ≤ 1 :=
  (le_add_self : survival p ≤ zeroMass p + survival p).trans_eq (zeroMass_add_survival p)
lemma zeroMass_le_one (p : PMF ℕ) : zeroMass p ≤ 1 :=
  (le_self_add : zeroMass p ≤ zeroMass p + survival p).trans_eq (zeroMass_add_survival p)

lemma expectation_product (p : PMF ℕ) (f g : ℕ → ℝ≥0∞) :
    expectation p (fun x => expectation p (fun y => f x * g y)) =
    expectation p f * expectation p g := by
  simp_rw [expectation_scale, mul_comm (_ : ℝ≥0∞) (expectation p g), expectation_scale]

lemma zero_pair_indicator (x y : ℕ) :
    zeroIndicator (x+y) = zeroIndicator x * zeroIndicator y := by
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [zeroIndicator, hx, hy]

lemma mgf_pair_identity (x y : ℕ) :
    (2 : ℝ≥0∞) * 2^(x+y-1) = 2^x * 2^y + zeroIndicator x * zeroIndicator y := by
  rw [← zero_pair_indicator, ← pow_add]
  cases h : x+y with
  | zero => simp [zeroIndicator, ← two_mul]
  | succ k => simp [zeroIndicator, pow_succ']

lemma weighted_pair_identity (x y : ℕ) :
    (2 : ℝ≥0∞) * ((x+y-1 : ℕ) : ℝ≥0∞) * 2^(x+y-1) + 2^(x+y) =
      ((x+y : ℕ) : ℝ≥0∞) * 2^(x+y) + zeroIndicator x * zeroIndicator y := by
  rw [← zero_pair_indicator]
  cases h : x+y with
  | zero => simp [zeroIndicator]
  | succ k =>
    simp only [Nat.add_one_sub_one, Nat.cast_succ, zeroIndicator, Nat.succ_ne_zero,
      pow_succ', add_mul, one_mul]
    ac_rfl

lemma expectation_step_scale (p : PMF ℕ) (u : ℝ≥0∞) (f : ℕ → ℝ≥0∞) :
    u * expectation (step p) f =
      expectation p (fun x => expectation p (fun y => u * f (x+y-1))) := by
  simp only [expectation_step, expectation_scale]

lemma double_expectation_add (p : PMF ℕ) (f g : ℕ → ℕ → ℝ≥0∞) :
    expectation p (fun x => expectation p (fun y => f x y + g x y)) =
      expectation p (fun x => expectation p (f x)) +
      expectation p (fun x => expectation p (g x)) := by
  simp only [expectation_add]

lemma mgf_step (p : PMF ℕ) :
    (2 : ℝ≥0∞)*mgf (step p) = mgf p * mgf p + zeroMass p * zeroMass p := by
  unfold mgf zeroMass
  rw [expectation_step_scale]
  simp_rw [mgf_pair_identity]
  rw [double_expectation_add, expectation_product, expectation_product]

lemma weightedFirst_step (p : PMF ℕ) :
    (2 : ℝ≥0∞)*weightedFirst (step p) + mgf p * mgf p =
      weightedFirst p * mgf p + mgf p * weightedFirst p + zeroMass p * zeroMass p := by
  unfold weightedFirst mgf zeroMass
  rw [expectation_step_scale, ← expectation_product p (fun x => 2^x),
    ← double_expectation_add]
  have h (x y : ℕ) :
      (2 : ℝ≥0∞) * (↑(x + y - 1) * 2 ^ (x+y-1)) + 2^x * 2^y =
        (x * 2^x) * 2^y + 2^x * (y * 2^y) + zeroIndicator x * zeroIndicator y := by
    rw [← mul_assoc, ← pow_add, weighted_pair_identity, Nat.cast_add, add_mul, pow_add]
    ac_rfl
  simp_rw [h]
  rw [double_expectation_add, double_expectation_add]
  simp only [expectation_product]

lemma mgf_le_weightedFirst_add_one (p : PMF ℕ) : mgf p ≤ weightedFirst p + 1 := by
  rw [critical_identity]
  exact le_self_add

lemma finite_support_step {p : PMF ℕ} (hp : p.support.Finite) : (step p).support.Finite := by
  have hf : ((fun x : ℕ × ℕ => x.1+x.2-1) '' (p.support ×ˢ p.support)).Finite :=
    (hp.prod hp).image _
  apply hf.subset
  intro z hz
  obtain ⟨x, hx, hz⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
  exact ⟨(x,y), ⟨hx,hy⟩, rfl⟩

lemma finite_support_generation {p : PMF ℕ} (hp : p.support.Finite) (n : ℕ) :
    (generation p n).support.Finite := by
  induction n with
  | zero => exact hp
  | succ n ih => exact finite_support_step ih

lemma expectation_ne_top_of_finite {p : PMF ℕ} (hp : p.support.Finite) (f : ℕ → ℝ≥0∞)
    (hf : ∀ k, f k ≠ ∞) : expectation p f ≠ ∞ := by
  classical
  rw [expectation, tsum_eq_sum (s := hp.toFinset)]
  · exact ENNReal.sum_ne_top.mpr fun k hk => ENNReal.mul_ne_top (p.apply_ne_top k) (hf k)
  · intro k hk
    have hz : p k = 0 := by simpa [PMF.mem_support_iff] using hk
    simp [hz]

def gReal (p : PMF ℕ) : ℝ := (mgf p).toReal - 1
def survivalReal (p : PMF ℕ) : ℝ := (survival p).toReal
def defect (p : PMF ℕ) : ℝ := (mgf p).toReal - (weightedFirst p).toReal

lemma mgf_ne_top {p : PMF ℕ} (hp : p.support.Finite) : mgf p ≠ ∞ :=
  expectation_ne_top_of_finite hp _ fun _ => by finiteness

lemma weightedFirst_ne_top {p : PMF ℕ} (hp : p.support.Finite) : weightedFirst p ≠ ∞ :=
  expectation_ne_top_of_finite hp _ fun _ => by finiteness

lemma real_survival_range (p : PMF ℕ) : survivalReal p ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  simpa [survivalReal] using ENNReal.toReal_mono ENNReal.one_ne_top (survival_le_one p)

lemma real_survival_le_g {p : PMF ℕ} (hp : p.support.Finite) :
    survivalReal p ≤ gReal p := by
  have h : survival p + 1 ≤ mgf p := by
    rw [survival, mgf, ← expectation_const p 1, ← expectation_add]
    apply expectation_mono
    intro x
    rcases x with _ | x
    · simp [survivor]
    · simpa [survivor, one_add_one_eq_two] using pow_le_pow_right' (by norm_num : (1 : ℝ≥0∞) ≤ 2)
        (show 1 ≤ x+1 by omega)
  unfold survivalReal gReal
  have hz := ENNReal.toReal_mono (mgf_ne_top hp) h
  rw [ENNReal.toReal_add (ne_top_of_le_ne_top ENNReal.one_ne_top (survival_le_one p))
    ENNReal.one_ne_top, ENNReal.toReal_one] at hz
  linarith

lemma defect_formula {p : PMF ℕ} (hp : p.support.Finite) :
    defect p = 1 - (expectation p gain).toReal := by
  have h := congrArg ENNReal.toReal (critical_identity p)
  rw [ENNReal.toReal_add (weightedFirst_ne_top hp) ENNReal.one_ne_top, ENNReal.toReal_add
    (mgf_ne_top hp) (expectation_ne_top_of_finite hp gain gain_ne_top), ENNReal.toReal_one] at h
  unfold defect
  linarith

lemma defect_step {p : PMF ℕ} (hp : p.support.Finite) :
    defect (step p) = (1+gReal p) * defect p := by
  have hw := congrArg ENNReal.toReal (weightedFirst_step p)
  have hg := congrArg ENNReal.toReal (mgf_step p)
  have hz := ne_top_of_le_ne_top ENNReal.one_ne_top (zeroMass_le_one p)
  have hm := mgf_ne_top hp
  have hws := weightedFirst_ne_top (finite_support_step hp)
  have hw0 := weightedFirst_ne_top hp
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hw hg
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by finiteness) hws) (ENNReal.mul_ne_top hm hm),
      ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top hw0 hm,
          ENNReal.mul_ne_top hm hw0⟩) (ENNReal.mul_ne_top hz hz),
      ENNReal.toReal_add (ENNReal.mul_ne_top hw0 hm) (ENNReal.mul_ne_top hm hw0)] at hw
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hw
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top hm hm) (ENNReal.mul_ne_top hz hz)] at hg
  simp only [ENNReal.toReal_mul] at hg
  unfold defect gReal
  nlinarith

lemma survival_recurrence {p : PMF ℕ} (hp : p.support.Finite) :
    2 * gReal (step p) =
      2*gReal p + (gReal p)^2 - 2*survivalReal p + (survivalReal p)^2 := by
  have h := congrArg ENNReal.toReal (mgf_step p)
  have hz := ne_top_of_le_ne_top ENNReal.one_ne_top (zeroMass_le_one p)
  have hs := ne_top_of_le_ne_top ENNReal.one_ne_top (survival_le_one p)
  have hm := mgf_ne_top hp
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top hm hm) (ENNReal.mul_ne_top hz hz)] at h
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h
  have hsum := congrArg ENNReal.toReal (zeroMass_add_survival p)
  rw [ENNReal.toReal_add hz hs, ENNReal.toReal_one] at hsum
  unfold survivalReal gReal
  calc
    2 * ((mgf (step p)).toReal - 1) =
      (mgf p).toReal * (mgf p).toReal + (zeroMass p).toReal * (zeroMass p).toReal - 2 := by linarith
    _ = _ := by
      rw [show (zeroMass p).toReal = 1 - (survival p).toReal by linarith]
      ring

open Finset

lemma weighted_sum_telescopes (g : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ range N, (n:ℝ) * (g n-g (n+1))) =
      (∑ n ∈ range N, g n) - (N:ℝ) * g N - g 0 + g N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, sum_range_succ, ih, Nat.cast_succ]
    ring

lemma weighted_survival_summable {g s d : ℕ → ℝ}
    (hg : ∀ n, 0 ≤ g n) (hs : ∀ n, s n ∈ Set.Icc (0:ℝ) 1)
    (hd : ∀ n, d n ≤ 1) (hd0 : 0 < d 0)
    (hdr : ∀ n, d (n+1) = (1+g n) * d n)
    (hr : ∀ n, 2*g (n+1) = 2*g n + (g n)^2 - 2*s n + (s n)^2) :
    Summable (fun n : ℕ => (n:ℝ) * s n) := by
  have hdn : ∀ n, d 0 ≤ d n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [hdr]
      nlinarith [mul_nonneg (hg n) (hd0.le.trans ih)]
  have hpos (n : ℕ) : 0 < d n := hd0.trans_le (hdn n)
  have hsum (N : ℕ) : (∑ n ∈ range N, g n) ≤ 1 / d 0 := by
    apply (le_div_iff₀ hd0).mpr
    calc
      _ = ∑ n ∈ range N, g n * d 0 := by rw [sum_mul]
      _ ≤ ∑ n ∈ range N, (d (n+1) - d n) :=
        sum_le_sum fun n hn => by rw [hdr]; nlinarith [mul_nonneg (hg n) (sub_nonneg.mpr (hdn n))]
      _ = d N-d 0 := sum_range_sub d N
      _ ≤ _ := by linarith [hd N]
  have hratio : Antitone (fun n => g n / d n) := by
    apply antitone_nat_of_succ_le
    intro n
    apply (div_le_div_iff₀ (hpos (n+1)) (hpos n)).mpr
    rw [hdr, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (hpos n).le
    nlinarith [hr n, mul_nonneg (hs n).1 (sub_nonneg.mpr (hs n).2), sq_nonneg (g n)]
  have hbound (n : ℕ) : (n:ℝ) * g n ≤ (1 / d 0) / d 0 := by
    have hpoint (i : ℕ) (hi : i ∈ range n) : g n * d 0 ≤ g i := by
      have hle := (div_le_div_iff₀ (hpos n) (hpos i)).mp (hratio (Nat.le_of_lt (mem_range.mp hi)))
      calc
        _ ≤ g n * d i := mul_le_mul_of_nonneg_left (hdn i) (hg n)
        _ ≤ g i * d n := hle
        _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left (hd n) (hg i)
    apply (le_div_iff₀ hd0).mpr
    calc
      _ = ∑ i ∈ range n, g n * d 0 := by simp [mul_assoc]
      _ ≤ _ := sum_le_sum hpoint
      _ ≤ _ := hsum n
  have hpoint (n : ℕ) : (n:ℝ) * s n ≤ 2 * ((n:ℝ) * (g n-g (n+1))) + ((1 / d 0)/d 0)*g n := by
    have hle : s n ≤ 2*(g n-g (n+1))+(g n)^2 := by
      nlinarith [hr n, mul_nonneg (hs n).1 (sub_nonneg.mpr (hs n).2)]
    have h1 := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg n)
    have h2 := mul_le_mul_of_nonneg_right (hbound n) (hg n)
    nlinarith
  apply summable_of_sum_range_le (c := (2+(1/d 0)/d 0)*(1/d 0)) (fun n => mul_nonneg (Nat.cast_nonneg n) (hs n).1)
  intro N
  calc
    _ ≤ ∑ n ∈ range N, (2 * ((n:ℝ) * (g n-g (n+1))) + ((1 / d 0)/d 0)*g n) :=
      sum_le_sum fun n _ => hpoint n
    _ ≤ (2+(1/d 0)/d 0) * (∑ n ∈ range N, g n) := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, weighted_sum_telescopes]
      cases N with
      | zero => simp
      | succ N =>
        have h1 := mul_nonneg (show 0 ≤ ((N+1 : ℕ):ℝ)-1 by rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]; exact Nat.cast_nonneg N) (hg (N+1))
        linarith [hg 0]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hsum N) (by positivity)

lemma subcriticalDecay : SubcriticalDecay := by
  intro p hp hcrit N
  let f := generation p
  let g := fun n => gReal (f n)
  let s := fun n => survivalReal (f n)
  let d := fun n => defect (f n)
  have hf (n : ℕ) : (f n).support.Finite := finite_support_generation hp n
  have hsum : Summable (fun n : ℕ => (n:ℝ) * s n) := by
    apply weighted_survival_summable (g := g) (d := d)
    · intro n
      exact (real_survival_range (f n)).1.trans (real_survival_le_g (hf n))
    · intro n
      exact real_survival_range (f n)
    · intro n
      dsimp [d]
      rw [defect_formula (hf n)]
      exact sub_le_self _ ENNReal.toReal_nonneg
    · dsimp [d, f, generation]
      rw [defect_formula hp]
      have hh := (ENNReal.toReal_lt_toReal (ne_top_of_lt (hcrit.trans ENNReal.one_lt_top))
        ENNReal.one_ne_top).mpr hcrit
      simpa using sub_pos.mpr hh
    · intro n
      exact defect_step (hf n)
    · intro n
      exact survival_recurrence (hf n)
  by_contra! hbad
  have hn : ¬ Summable (fun n : ℕ => 1 / ((n+(N+1) : ℕ):ℝ)) :=
    fun h => Real.not_summable_one_div_natCast ((summable_nat_add_iff (N+1)).mp h)
  apply hn
  have htail := (summable_nat_add_iff (N+1)).mpr hsum
  refine (htail.mul_left 2).of_nonneg_of_le (fun n => by positivity) ?_
  intro n
  let k := n+(N+1)
  have hkle : N ≤ k := by dsimp [k]; omega
  have hkpos : 0 < (k:ℝ) := by dsimp [k]; positivity
  have hh := hbad k hkle
  have htop : (k : ℝ≥0∞)^2 * survival (f k) ≠ ∞ :=
    ENNReal.mul_ne_top (by finiteness) (ne_top_of_le_ne_top ENNReal.one_ne_top (survival_le_one _))
  have hh' := (ENNReal.toReal_lt_toReal (by finiteness : (2 : ℝ≥0∞)⁻¹ ≠ ∞) htop).mpr hh
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_natCast] at hh'
  change (2 : ℝ)⁻¹ < (k:ℝ)^2 * s k at hh'
  change 1 / (k:ℝ) ≤ 2 * ((k:ℝ) * s k)
  apply (div_le_iff₀ hkpos).mpr
  nlinarith

theorem printed_conjecture_one_is_false :
    ∃ p : PMF ℕ, weightedFirst p = mgf p ∧ mgf p ≠ ∞ ∧
      0 ∈ p.support ∧ (∃ k > 0, k ∈ p.support) ∧
      ¬ Tendsto (fun n : ℕ => (n : ℝ)^2 * (survival (generation p n)).toReal) atTop (𝓝 4) :=
  printed_conjecture_one_counterexample subcriticalDecay

end SparseCritical
