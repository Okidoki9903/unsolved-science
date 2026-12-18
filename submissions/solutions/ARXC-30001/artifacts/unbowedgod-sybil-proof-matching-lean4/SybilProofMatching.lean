import Mathlib

/-!
# Sybil-proof matching funds (quadratic funding with purchasable identities)

Source: "Open Problems in DAOs", arXiv:2310.19201v2, Section 3.7, question 1 ("What are the practical
limitations such as evasion through creating multiple identities akin to a Sybil attack?"), asked there
for quadratic voting and quadratic funding.

Model. A matching rule `S` pays a project, on top of the contributions it receives, a subsidy `S c`
that depends only on the multiset `c` of contributions. The owner of the project can add a multiset `s`
of contributions from identities he controls. Those contributions come back to him, and every identity
costs him `κ` (the price of a fake account, or of renting a real one).

Results.
* `sybilProof_iff`: no such attack is ever profitable iff one more identity never raises the subsidy by
  more than `κ`.
* `isGreatest_env`: below every rule `g` there is a largest Sybil-proof rule, the minimum over
  `d ≤ c` of `g d + κ * (card c - card d)`.
* `env_qf`: for quadratic funding that rule has the closed form "sort the contributions in increasing
  order and cap the marginal match of every contribution at `κ`".
* `qf_not_sybilProof`, `pairwise_not_sybilProof`: quadratic funding, and every pairwise-bounded variant,
  is not Sybil-proof for any identity price.
* `free_identities`: with free identities no rule can pay any match.
-/

namespace SybilMatching

open Multiset

/-- A matching rule: the subsidy paid for a multiset of contributions. -/
abbrev Rule := Multiset NNReal → ℝ

/-- What the project receives: the contributions and the subsidy. -/
noncomputable def received (S : Rule) (c : Multiset NNReal) : ℝ := ((c.sum : NNReal) : ℝ) + S c

/-- Net gain of the project owner from adding the contributions `s` of identities he controls, at a
price `κ` per identity, when the other contributions are `c`. -/
noncomputable def gain (S : Rule) (κ : ℝ) (c s : Multiset NNReal) : ℝ :=
  received S (c + s) - received S c - ((s.sum : NNReal) : ℝ) - κ * card s

/-- No Sybil attack is profitable, whatever the other contributions. -/
def SybilProof (κ : ℝ) (S : Rule) : Prop := ∀ c s, gain S κ c s ≤ 0

theorem gain_eq (S : Rule) (κ : ℝ) (c s : Multiset NNReal) :
    gain S κ c s = S (c + s) - S c - κ * card s := by
  simp only [gain, received, Multiset.sum_add, NNReal.coe_add]; ring

theorem sybilProof_iff' (κ : ℝ) (S : Rule) :
    SybilProof κ S ↔ ∀ c s, S (c + s) ≤ S c + κ * card s := by
  constructor
  · intro h c s; have := h c s; rw [gain_eq] at this; linarith
  · intro h c s; have := h c s; rw [gain_eq]; linarith

/-- **Characterization.** A rule is Sybil-proof at identity price `κ` iff one more identity never
raises the subsidy by more than `κ`. -/
theorem sybilProof_iff (κ : ℝ) (S : Rule) :
    SybilProof κ S ↔ ∀ x c, S (x ::ₘ c) ≤ S c + κ := by
  rw [sybilProof_iff']
  constructor
  · intro h x c
    have := h c {x}
    rw [add_comm, Multiset.singleton_add, Multiset.card_singleton] at this
    simpa using this
  · intro h c s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons x s ih =>
      have h1 := h x (c + s)
      rw [Multiset.add_cons, Multiset.card_cons]
      push_cast
      linarith

/-- The subsidy of a Sybil-proof rule is at most `κ` per contributor above the subsidy of nobody. -/
theorem subsidy_le {κ : ℝ} {S : Rule} (h : SybilProof κ S) (c : Multiset NNReal) :
    S c ≤ S 0 + κ * card c := by
  have := (sybilProof_iff' κ S).1 h 0 c
  simpa using this

/-- **Free identities.** If identities cost nothing, a Sybil-proof rule pays no match at all. -/
theorem free_identities {S : Rule} (h : SybilProof 0 S) (h0 : S 0 = 0) (c : Multiset NNReal) :
    S c ≤ 0 := by
  have := subsidy_le h c
  simpa [h0] using this

/-! ### The largest Sybil-proof rule below a given rule -/

open Classical in
/-- The Sybil-proof envelope of `g`. -/
noncomputable def env (κ : ℝ) (g : Rule) : Rule := fun c =>
  (c.powerset.toFinset).inf' ⟨c, by simp⟩ fun d => g d + κ * ((card c : ℝ) - card d)

theorem env_le_of_le (κ : ℝ) (g : Rule) {c d : Multiset NNReal} (h : d ≤ c) :
    env κ g c ≤ g d + κ * ((card c : ℝ) - card d) := by
  classical
  exact Finset.inf'_le (fun d => g d + κ * ((card c : ℝ) - card d)) (by simpa using h)

theorem exists_env_eq (κ : ℝ) (g : Rule) (c : Multiset NNReal) :
    ∃ d ≤ c, env κ g c = g d + κ * ((card c : ℝ) - card d) := by
  classical
  obtain ⟨d, hd, he⟩ := Finset.exists_mem_eq_inf' (s := c.powerset.toFinset) ⟨c, by simp⟩
    (fun d => g d + κ * ((card c : ℝ) - card d))
  exact ⟨d, by simpa using hd, he⟩

theorem env_le (κ : ℝ) (g : Rule) (c : Multiset NNReal) : env κ g c ≤ g c := by
  simpa using env_le_of_le κ g (le_refl c)

theorem sybilProof_env (κ : ℝ) (g : Rule) : SybilProof κ (env κ g) := by
  rw [sybilProof_iff]
  intro x c
  obtain ⟨d, hd, he⟩ := exists_env_eq κ g c
  have h := env_le_of_le κ g (hd.trans (Multiset.le_cons_self c x))
  rw [Multiset.card_cons] at h
  push_cast at h
  linarith

theorem le_env {κ : ℝ} {g S : Rule} (hS : SybilProof κ S) (hg : ∀ c, S c ≤ g c)
    (c : Multiset NNReal) : S c ≤ env κ g c := by
  obtain ⟨d, hd, he⟩ := exists_env_eq κ g c
  obtain ⟨s, rfl⟩ := Multiset.le_iff_exists_add.1 hd
  have h1 := (sybilProof_iff' κ S).1 hS d s
  have h2 := hg d
  rw [he, Multiset.card_add]
  push_cast
  linarith

/-- **Optimality.** `env κ g` is the pointwise largest Sybil-proof rule that never pays more than `g`. -/
theorem isGreatest_env (κ : ℝ) (g : Rule) :
    IsGreatest {S : Rule | SybilProof κ S ∧ S ≤ g} (env κ g) :=
  ⟨⟨sybilProof_env κ g, env_le κ g⟩, fun _ hS => le_env hS.1 hS.2⟩

/-- The envelope of a nonnegative rule is nonnegative. -/
theorem env_nonneg {κ : ℝ} (hκ : 0 ≤ κ) {g : Rule} (hg : ∀ c, 0 ≤ g c) (c : Multiset NNReal) :
    0 ≤ env κ g c := by
  obtain ⟨d, hd, he⟩ := exists_env_eq κ g c
  rw [he]
  have : (card d : ℝ) ≤ card c := by exact_mod_cast Multiset.card_le_card hd
  have := hg d
  have : 0 ≤ κ * ((card c : ℝ) - card d) := mul_nonneg hκ (by linarith)
  linarith

/-- Rules that are already Sybil-proof are not changed. -/
theorem env_eq_self {κ : ℝ} {g : Rule} (hg : SybilProof κ g) : env κ g = g :=
  le_antisymm (env_le κ g) (le_env hg fun _ => le_rfl)

/-! ### Quadratic funding -/

/-- The sum of the square roots of the contributions. -/
noncomputable def rootSum (c : Multiset NNReal) : ℝ := (c.map fun x : NNReal => Real.sqrt x).sum

/-- The subsidy of quadratic funding: `(∑ √x)² - ∑ x`. -/
noncomputable def qf : Rule := fun c => rootSum c ^ 2 - ((c.sum : NNReal) : ℝ)

/-- Marginal matches of a list, read from left to right, starting with root sum `a`. -/
noncomputable def marg : ℝ → List NNReal → ℝ
  | _, [] => 0
  | a, x :: l => 2 * a * Real.sqrt x + marg (a + Real.sqrt x) l

/-- The same sum with every marginal match capped at `κ`. -/
noncomputable def capMarg (κ : ℝ) : ℝ → List NNReal → ℝ
  | _, [] => 0
  | a, x :: l => min κ (2 * a * Real.sqrt x) + capMarg κ (a + Real.sqrt x) l

/-- **Sybil-capped quadratic funding**: sort the contributions increasingly and cap the marginal match
of each of them at the price `κ` of an identity. -/
noncomputable def cappedQF (κ : ℝ) : Rule := fun c => capMarg κ 0 (c.sort (· ≤ ·))

theorem marg_eq (l : List NNReal) (a : ℝ) :
    marg a l = (a + rootSum (l : Multiset NNReal)) ^ 2 - a ^ 2
      - (((l : Multiset NNReal).sum : NNReal) : ℝ) := by
  induction l generalizing a with
  | nil => simp [marg, rootSum]
  | cons x l ih =>
    have hx : Real.sqrt (x : ℝ) ^ 2 = x := Real.sq_sqrt x.2
    have h1 : rootSum ((x :: l : List NNReal) : Multiset NNReal)
        = Real.sqrt x + rootSum (l : Multiset NNReal) := by
      simp [rootSum]
    have h2 : ((((x :: l : List NNReal) : Multiset NNReal).sum : NNReal) : ℝ)
        = x + (((l : Multiset NNReal).sum : NNReal) : ℝ) := by
      simp
    rw [marg, ih, h1, h2]
    nlinarith [hx]

theorem qf_coe (l : List NNReal) : qf (l : Multiset NNReal) = marg 0 l := by
  rw [marg_eq, qf]; ring

/-- Marginal matches are monotone in the contributions. -/
theorem marg_mono {l m : List NNReal} (h : List.Forall₂ (· ≤ ·) l m) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) : marg a l ≤ marg b m := by
  induction h generalizing a b with
  | nil => simp [marg]
  | @cons x y l m hxy _ ih =>
    have hs : Real.sqrt (x : ℝ) ≤ Real.sqrt y := Real.sqrt_le_sqrt (by exact_mod_cast hxy)
    have h0 : 0 ≤ Real.sqrt (x : ℝ) := Real.sqrt_nonneg _
    have hi := ih (a := a + Real.sqrt x) (b := b + Real.sqrt y) (by linarith) (by linarith)
    have : a * Real.sqrt x ≤ b * Real.sqrt y := mul_le_mul hab hs h0 (by linarith)
    simp only [marg]
    linarith

/-- In a sorted list, any sublist dominates the initial segment of the same length. -/
theorem forall₂_take {d l : List NNReal} (h : d.Sublist l) (hl : l.Pairwise (· ≤ ·)) :
    List.Forall₂ (· ≤ ·) (l.take d.length) d := by
  induction h with
  | slnil => simp
  | @cons d l a hs ih =>
    rw [List.pairwise_cons] at hl
    have h1 := ih hl.2
    -- shifting a sorted list to the left only increases it
    have key : ∀ (k : ℕ) (a : NNReal) (l : List NNReal), (∀ b ∈ l, a ≤ b) → l.Pairwise (· ≤ ·) →
        k ≤ l.length → List.Forall₂ (· ≤ ·) ((a :: l).take k) (l.take k) := by
      intro k
      induction k with
      | zero => intros; simp
      | succ k ihk =>
        intro a l hal hp hk
        cases l with
        | nil => simp at hk
        | cons b l =>
          rw [List.pairwise_cons] at hp
          rw [List.take_succ_cons, List.take_succ_cons]
          refine List.Forall₂.cons (hal b (by simp)) (ihk b l hp.1 hp.2 ?_)
          simpa using hk
    have h2 := key d.length a l hl.1 hl.2 hs.length_le
    have trans : ∀ {x y z : List NNReal}, List.Forall₂ (· ≤ ·) x y → List.Forall₂ (· ≤ ·) y z →
        List.Forall₂ (· ≤ ·) x z := by
      intro x y z hxy
      induction hxy generalizing z with
      | nil => intro h; exact h
      | cons hab _ ih =>
        intro h
        cases h with
        | cons hbc h => exact List.Forall₂.cons (hab.trans hbc) (ih h)
    exact trans h2 h1
  | @cons_cons d l a hs ih =>
    rw [List.pairwise_cons] at hl
    simpa using ih hl.2

theorem capMarg_le (κ : ℝ) (k : ℕ) (a : ℝ) (l : List NNReal) (hk : k ≤ l.length) :
    capMarg κ a l ≤ marg a (l.take k) + κ * ((l.length : ℝ) - k) := by
  induction l generalizing a k with
  | nil =>
    have : k = 0 := by simpa using hk
    subst this; simp [capMarg, marg]
  | cons x l ih =>
    cases k with
    | zero =>
      have h := ih 0 (a + Real.sqrt x) (Nat.zero_le _)
      have := min_le_left κ (2 * a * Real.sqrt x)
      simp only [capMarg, List.take_zero, marg, List.length_cons] at h ⊢
      push_cast at h ⊢
      linarith
    | succ k =>
      have h := ih k (a + Real.sqrt x) (by simpa using hk)
      have := min_le_right κ (2 * a * Real.sqrt x)
      simp only [capMarg, List.take_succ_cons, marg, List.length_cons]
      push_cast
      linarith

/-- If the first marginal match of a sorted list reaches the cap, all of them do. -/
theorem capMarg_of_le (κ : ℝ) (l : List NNReal) (a : ℝ) (ha : 0 ≤ a) (hl : l.Pairwise (· ≤ ·))
    (h : ∀ x ∈ l, κ ≤ 2 * a * Real.sqrt x) : capMarg κ a l = κ * l.length := by
  induction l generalizing a with
  | nil => simp [capMarg]
  | cons x l ih =>
    rw [List.pairwise_cons] at hl
    have h0 : 0 ≤ Real.sqrt (x : ℝ) := Real.sqrt_nonneg _
    have hi := ih (a + Real.sqrt x) (by linarith) hl.2 (by
      intro y hy
      have h1 := h y (by simp [hy])
      have : 0 ≤ Real.sqrt (x : ℝ) * Real.sqrt y := mul_nonneg h0 (Real.sqrt_nonneg _)
      nlinarith)
    rw [capMarg, hi, min_eq_left (h x (by simp)), List.length_cons]
    push_cast; ring

theorem exists_capMarg_eq (κ : ℝ) (l : List NNReal) (a : ℝ) (ha : 0 ≤ a)
    (hl : l.Pairwise (· ≤ ·)) :
    ∃ k ≤ l.length, capMarg κ a l = marg a (l.take k) + κ * ((l.length : ℝ) - k) := by
  induction l generalizing a with
  | nil => exact ⟨0, by simp, by simp [capMarg, marg]⟩
  | cons x l ih =>
    by_cases hx : κ ≤ 2 * a * Real.sqrt x
    · refine ⟨0, by simp, ?_⟩
      have := capMarg_of_le κ (x :: l) a ha hl (by
        intro y hy
        refine hx.trans ?_
        have hxy : x ≤ y := by
          rcases List.mem_cons.1 hy with rfl | hy
          · exact le_rfl
          · exact (List.pairwise_cons.1 hl).1 y hy
        have hs : Real.sqrt (x : ℝ) ≤ Real.sqrt y := Real.sqrt_le_sqrt (by exact_mod_cast hxy)
        exact mul_le_mul_of_nonneg_left hs (by linarith))
      rw [this]; simp [marg]
    · push Not at hx
      rw [List.pairwise_cons] at hl
      have h0 : 0 ≤ Real.sqrt (x : ℝ) := Real.sqrt_nonneg _
      obtain ⟨k, hk, he⟩ := ih (a + Real.sqrt x) (by linarith) hl.2
      refine ⟨k + 1, by simpa using hk, ?_⟩
      rw [capMarg, min_eq_right hx.le, he, List.take_succ_cons, marg, List.length_cons]
      push_cast; ring

/-- **Closed form.** The largest Sybil-proof rule below quadratic funding is Sybil-capped quadratic
funding. -/
theorem env_qf (κ : ℝ) : env κ qf = cappedQF κ := by
  funext c
  set l := c.sort (· ≤ ·) with hl
  have hc : (l : Multiset NNReal) = c := Multiset.sort_eq c (· ≤ ·)
  have hp : l.Pairwise (· ≤ ·) := Multiset.pairwise_sort c (· ≤ ·)
  have hcard : card c = l.length := by rw [← hc, Multiset.coe_card]
  apply le_antisymm
  · obtain ⟨k, hk, he⟩ := exists_capMarg_eq κ l 0 le_rfl hp
    have hle : ((l.take k : List NNReal) : Multiset NNReal) ≤ c := by
      rw [← hc, Multiset.coe_le]
      exact (List.take_sublist k l).subperm
    have := env_le_of_le κ qf hle
    rw [qf_coe, Multiset.coe_card, List.length_take, min_eq_left hk, hcard, ← he] at this
    exact this
  · obtain ⟨d, hd, he⟩ := exists_env_eq κ qf c
    rw [he, hcard]
    rw [← hc] at hd
    obtain ⟨m, hm, hsub⟩ : ∃ m : List NNReal, (m : Multiset NNReal) = d ∧ m.Sublist l := by
      induction d using Quotient.inductionOn with
      | _ d =>
        obtain ⟨m, hperm, hsub⟩ := (Multiset.coe_le.1 hd : List.Subperm d l)
        exact ⟨m, Multiset.coe_eq_coe.2 hperm, hsub⟩
    subst hm
    rw [qf_coe, Multiset.coe_card]
    have h1 := capMarg_le κ m.length 0 l hsub.length_le
    have h2 := marg_mono (forall₂_take hsub hp) le_rfl (le_refl (0 : ℝ))
    change capMarg κ 0 l ≤ _
    linarith

/-- Sybil-capped quadratic funding is the pointwise largest Sybil-proof rule that never pays more than
quadratic funding. -/
theorem isGreatest_cappedQF (κ : ℝ) :
    IsGreatest {S : Rule | SybilProof κ S ∧ S ≤ qf} (cappedQF κ) :=
  env_qf κ ▸ isGreatest_env κ qf

theorem qf_nonneg (c : Multiset NNReal) : 0 ≤ qf c := by
  induction c using Quotient.inductionOn with
  | _ l =>
    have key : ∀ (l : List NNReal) (a : ℝ), 0 ≤ a → 0 ≤ marg a l := by
      intro l
      induction l with
      | nil => intro a _; simp [marg]
      | cons x l ih =>
        intro a ha
        have h0 : 0 ≤ Real.sqrt (x : ℝ) := Real.sqrt_nonneg _
        have := ih (a + Real.sqrt x) (by linarith)
        have : 0 ≤ 2 * a * Real.sqrt x := by positivity
        simp only [marg]; linarith
    change 0 ≤ qf (l : Multiset NNReal)
    rw [qf_coe]; exact key l 0 le_rfl

theorem cappedQF_nonneg {κ : ℝ} (hκ : 0 ≤ κ) (c : Multiset NNReal) : 0 ≤ cappedQF κ c := by
  rw [← env_qf]; exact env_nonneg hκ qf_nonneg c

/-- The total match is at most `κ` per contributor, the first one excepted. -/
theorem cappedQF_le {κ : ℝ} (c : Multiset NNReal) (hc : c ≠ 0) :
    cappedQF κ c ≤ κ * ((card c : ℝ) - 1) := by
  rw [← env_qf]
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hc
  have h := env_le_of_le κ qf (Multiset.singleton_le.2 hx)
  have h0 : qf {x} = 0 := by
    simp only [qf, rootSum, Multiset.map_singleton, Multiset.sum_singleton]
    rw [Real.sq_sqrt (NNReal.coe_nonneg x), sub_self]
  rw [h0, Multiset.card_singleton] at h
  simpa using h

/-- **No loss on broad support.** If every marginal match is at most `κ`, for instance in a round of
many small contributions, the capped rule pays the full quadratic match. -/
theorem cappedQF_eq_qf {κ : ℝ} (c : Multiset NNReal)
    (h : ∀ x ∈ c, 2 * rootSum c * Real.sqrt x ≤ κ) : cappedQF κ c = qf c := by
  set l := c.sort (· ≤ ·) with hl
  have hc : (l : Multiset NNReal) = c := Multiset.sort_eq c (· ≤ ·)
  have key : ∀ (m : List NNReal) (a : ℝ), 0 ≤ a → a + rootSum (m : Multiset NNReal) ≤ rootSum c →
      (∀ x ∈ m, x ∈ c) → capMarg κ a m = marg a m := by
    intro m
    induction m with
    | nil => intros; simp [capMarg, marg]
    | cons x m ih =>
      intro a ha hs hm
      have h0 : 0 ≤ Real.sqrt (x : ℝ) := Real.sqrt_nonneg _
      have h1 : rootSum ((x :: m : List NNReal) : Multiset NNReal)
          = Real.sqrt x + rootSum (m : Multiset NNReal) := by simp [rootSum]
      have h2 : 0 ≤ rootSum (m : Multiset NNReal) := by
        refine Multiset.sum_nonneg ?_
        intro y hy
        obtain ⟨z, _, rfl⟩ := Multiset.mem_map.1 hy
        exact Real.sqrt_nonneg _
      rw [h1] at hs
      have h3 : 2 * a * Real.sqrt x ≤ κ := by
        refine le_trans ?_ (h x (hm x (by simp)))
        have : a ≤ rootSum c := by linarith
        nlinarith
      rw [capMarg, marg, min_eq_right h3, ih (a + Real.sqrt x) (by linarith) (by linarith)
        (fun y hy => hm y (by simp [hy]))]
  have h4 := key l 0 le_rfl (by rw [hc]; simp) (by
    intro x hx; rw [← hc]; simpa using hx)
  change capMarg κ 0 l = qf c
  rw [h4, ← qf_coe, hc]

/-! ### Rules in use that are not Sybil-proof -/

theorem rootSum_replicate (n : ℕ) (b : NNReal) :
    rootSum (Multiset.replicate n b) = n * Real.sqrt b := by
  simp [rootSum, Multiset.map_replicate, Multiset.sum_replicate]

theorem qf_replicate (n : ℕ) (b : NNReal) :
    qf (Multiset.replicate n b) = n * (n - 1) * (b : ℝ) := by
  have hb : Real.sqrt (b : ℝ) ^ 2 = b := Real.sq_sqrt b.2
  rw [qf, rootSum_replicate, Multiset.sum_replicate]
  simp only [nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast]
  rw [mul_pow, hb]; ring

/-- **Exact attack value.** `n` identities that contribute `b` each to a project without other support
gain `n * ((n - 1) * b - κ)` under quadratic funding. -/
theorem qf_attack (κ : ℝ) (n : ℕ) (b : NNReal) :
    gain qf κ 0 (Multiset.replicate n b) = n * ((n - 1) * (b : ℝ) - κ) := by
  have h0 : qf 0 = 0 := by simp [qf, rootSum]
  rw [gain_eq, zero_add, qf_replicate, h0, Multiset.card_replicate]; ring

/-- **Quadratic funding is not Sybil-proof for any identity price**: two identities suffice. -/
theorem qf_not_sybilProof (κ : ℝ) : ¬ SybilProof κ qf := by
  intro h
  have hb : (((|κ| + 1).toNNReal : NNReal) : ℝ) = |κ| + 1 :=
    Real.coe_toNNReal _ (by positivity)
  have h1 := h 0 (Multiset.replicate 2 (|κ| + 1).toNNReal)
  rw [qf_attack, hb] at h1
  have : κ ≤ |κ| := le_abs_self κ
  have h2 : (0 : ℝ) < ((2 : ℕ) : ℝ) * ((((2 : ℕ) : ℝ) - 1) * (|κ| + 1) - κ) := by
    push_cast; linarith
  exact absurd h1 (not_le.2 h2)

/-- A pairwise rule: the subsidy is a sum over ordered pairs of distinct contributors of `w x y`.
Quadratic funding is `w x y = √x √y`; pairwise-bounded quadratic funding damps that weight by a bounded
coefficient such as `M / (M + √x √y)`. -/
noncomputable def pairwise (w : NNReal → NNReal → ℝ) : Rule := fun c =>
  (c.map fun x => (c.map fun y => w x y).sum).sum - (c.map fun x => w x x).sum

theorem pairwise_replicate (w : NNReal → NNReal → ℝ) (n : ℕ) (b : NNReal) :
    pairwise w (Multiset.replicate n b) = n * (n - 1) * w b b := by
  simp only [pairwise, Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul]
  ring

/-- **Bounding the pair coefficients does not help**: a pairwise rule that pays anything for two equal
contributions is not Sybil-proof for any identity price, because the match grows quadratically in the
number of identities and their cost only linearly. -/
theorem pairwise_not_sybilProof (w : NNReal → NNReal → ℝ) (b : NNReal) (hb : 0 < w b b) (κ : ℝ) :
    ¬ SybilProof κ (pairwise w) := by
  intro h
  obtain ⟨n, hn⟩ := exists_nat_gt (κ / w b b + 1)
  have h1 := h 0 (Multiset.replicate (n + 1) b)
  have h0 : pairwise w 0 = 0 := by simp [pairwise]
  rw [gain_eq, zero_add, pairwise_replicate, h0, Multiset.card_replicate] at h1
  have h2 : κ < n * w b b := by
    have : κ / w b b < n := by linarith
    rwa [div_lt_iff₀ hb] at this
  push_cast at h1
  have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  nlinarith

/-- Pairwise-bounded quadratic funding with parameter `M > 0`. -/
theorem pairwiseBounded_not_sybilProof {M : ℝ} (hM : 0 < M) (κ : ℝ) :
    ¬ SybilProof κ (pairwise fun x y =>
      Real.sqrt x * Real.sqrt y * (M / (M + Real.sqrt x * Real.sqrt y))) := by
  refine pairwise_not_sybilProof _ 1 ?_ κ
  have : (0 : ℝ) < M + 1 := by linarith
  simp only [NNReal.coe_one, Real.sqrt_one, mul_one, one_mul]
  positivity

end SybilMatching
