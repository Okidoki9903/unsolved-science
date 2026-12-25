/-
FORM-20444: O. Goldreich, "Open Problems in Property Testing of Graphs", ECCC TR21-088 (2021).

Open Problem 3.2 (from bounded degree to bounded arboricity), Section 3.2, p. 10:
"Suppose that property Π is testable within complexity Q(n, ε) > 0 in the bounded-degree graph model.
Provide an upper bound on the complexity of testing Π in the general graph model under the promise
that the tested graph has constant arboricity. For example, can the latter complexity be linear in
Q(n, ε), while permitting extra poly(log n) or 1/ε factors?"

Prior art: Eden, Levi and Ron (ICALP 2024, arXiv:2404.18126, Theorems 1 and 8) already answer the
"for example" question negatively, with C4-freeness and a lower bound of order n^(1/4).
This file proves that no bound in terms of Q exists at all: for every graph property P₀ and degree
bound d there is a graph property P with exactly the same testers as P₀ in the bounded-degree model,
but every tester for P in the general graph model, under the promise of arboricity at most 2, makes
at least n/189 queries (`no_transfer`, `counterexample`). The property P is artificial.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

open Finset

namespace PT

/-- A finite simple graph together with its incidence lists: `V` is the vertex set (a nonempty finite
set of names in `ℕ`) and `nbr v` lists the neighbours of `v` in arbitrary order. -/
structure Rep where
  V : Finset ℕ
  nbr : ℕ → List ℕ
  nonempty : V.Nonempty
  nodup : ∀ v, (nbr v).Nodup
  mem_V : ∀ {u v}, v ∈ nbr u → v ∈ V
  symm : ∀ {u v}, v ∈ nbr u → u ∈ nbr v
  irrefl : ∀ v, v ∉ nbr v

/-- Edge set, each edge listed once as `(u, v)` with `u < v`. -/
def Rep.E (R : Rep) : Finset (ℕ × ℕ) :=
  (R.V ×ˢ R.V).filter fun p => p.1 < p.2 ∧ p.2 ∈ R.nbr p.1

/-- Maximum degree at most `d`. -/
def Rep.MaxDeg (R : Rep) (d : ℕ) : Prop := ∀ v, (R.nbr v).length ≤ d

/-- Isomorphism (a bijection between finite sets of names extends to a permutation of `ℕ`). -/
def Iso (R R' : Rep) : Prop :=
  ∃ σ : ℕ ≃ ℕ, (∀ v, v ∈ R.V ↔ σ v ∈ R'.V) ∧
    ∀ u v, v ∈ R.nbr u ↔ σ v ∈ R'.nbr (σ u)

/-- A graph property: closed under isomorphism, and independent of the order of incidence lists. -/
def Invariant (P : Rep → Prop) : Prop := ∀ R R', Iso R R' → (P R ↔ P R')

/-- Adaptive randomized testers, as decision trees. `coin p l r` continues with `l` with probability
`p ∈ (0,1)` and with `r` otherwise; `samp` draws a uniform vertex; `nbrQ v j` asks for the `j`-th
neighbour of `v` (`none` if there is none); `adjQ u v` asks whether `uv` is an edge; `degQ v` asks for
the degree of `v` (not part of the model of the source; allowing it makes the lower bound stronger). -/
inductive Tester where
  | out (b : Bool) : Tester
  | coin (p : Set.Ioo (0 : ℝ) 1) (l r : Tester) : Tester
  | samp (k : ℕ → Tester) : Tester
  | nbrQ (v j : ℕ) (k : Option ℕ → Tester) : Tester
  | adjQ (u v : ℕ) (k : Bool → Tester) : Tester
  | degQ (v : ℕ) (k : ℕ → Tester) : Tester

namespace Tester

/-- Acceptance probability. -/
noncomputable def acc (R : Rep) : Tester → ℝ
  | out b => if b then 1 else 0
  | coin p l r => p.1 * acc R l + (1 - p.1) * acc R r
  | samp k => (∑ v ∈ R.V, acc R (k v)) / (R.V.card : ℝ)
  | nbrQ v j k => acc R (k ((R.nbr v)[j]?))
  | adjQ u v k => acc R (k (decide (v ∈ R.nbr u)))
  | degQ v k => acc R (k (R.nbr v).length)

/-- Worst-case number of queries on `R`; each vertex sample costs `s`. -/
def cost (s : ℕ) (R : Rep) : Tester → ℕ
  | out _ => 0
  | coin _ l r => max (cost s R l) (cost s R r)
  | samp k => s + R.V.sup fun v => cost s R (k v)
  | nbrQ v j k => 1 + cost s R (k ((R.nbr v)[j]?))
  | adjQ u v k => 1 + cost s R (k (decide (v ∈ R.nbr u)))
  | degQ v k => 1 + cost s R (k (R.nbr v).length)

end Tester

/-! ### k-wise independence fools few queries -/

section Fool

variable {E ι : Type*} [Fintype E] [DecidableEq E] [Fintype ι]

open Tester

/-- If the weighted family `X, w` has zero sum on every subcube of codimension `≤ k`, then a tester
making at most `k` queries has zero weighted acceptance probability. -/
theorem fool (G : (E → ZMod 2) → Rep) (V : Finset ℕ) (hV : ∀ x, (G x).V = V)
    (hn : ∀ v j : ℕ, ∃ e, ∀ x y : E → ZMod 2, x e = y e → ((G x).nbr v)[j]? = ((G y).nbr v)[j]?)
    (ha : ∀ u v : ℕ, ∃ e, ∀ x y : E → ZMod 2, x e = y e → (v ∈ (G x).nbr u ↔ v ∈ (G y).nbr u))
    (hd : ∀ v : ℕ, ∃ e, ∀ x y : E → ZMod 2, x e = y e →
      ((G x).nbr v).length = ((G y).nbr v).length)
    (X : ι → E → ZMod 2) (w : ι → ℝ) (k : ℕ)
    (hw : ∀ (S : Finset E) (y : E → ZMod 2), S.card ≤ k →
      ∑ i, (if ∀ e ∈ S, X i e = y e then w i else 0) = 0)
    (T : Tester) : ∀ (S : Finset E) (y : E → ZMod 2) (q : ℕ), S.card + q ≤ k →
      (∀ x : E → ZMod 2, (∀ e ∈ S, x e = y e) → cost 0 (G x) T ≤ q) →
      ∑ i, (if ∀ e ∈ S, X i e = y e then w i * acc (G (X i)) T else 0) = 0 := by
  -- one query whose answer depends on a single coordinate
  have key : ∀ {A : Type} (g : (E → ZMod 2) → A) (K : A → Tester),
      (∃ e, ∀ x y : E → ZMod 2, x e = y e → g x = g y) →
      (∀ a, ∀ (S : Finset E) (y : E → ZMod 2) (q : ℕ), S.card + q ≤ k →
        (∀ x : E → ZMod 2, (∀ e ∈ S, x e = y e) → cost 0 (G x) (K a) ≤ q) →
        ∑ i, (if ∀ e ∈ S, X i e = y e then w i * acc (G (X i)) (K a) else 0) = 0) →
      ∀ (S : Finset E) (y : E → ZMod 2) (q : ℕ), S.card + q ≤ k →
        (∀ x : E → ZMod 2, (∀ e ∈ S, x e = y e) → 1 + cost 0 (G x) (K (g x)) ≤ q) →
        ∑ i, (if ∀ e ∈ S, X i e = y e then w i * acc (G (X i)) (K (g (X i))) else 0) = 0 := by
    intro A g K ⟨e, he⟩ ih S y q hq hc
    have hq1 : 1 ≤ q := le_trans (Nat.le_add_right 1 _) (hc y fun _ _ => rfl)
    by_cases heS : e ∈ S
    · refine (Finset.sum_congr rfl fun i _ => ?_).trans (ih (g y) S y (q - 1) (by omega) ?_)
      · split_ifs with h
        · rw [he (X i) y (h e heS)]
        · rfl
      · intro x hx
        have := hc x hx
        rw [he x y (hx e heS)] at this
        omega
    · have hcard : (insert e S).card = S.card + 1 := Finset.card_insert_of_notMem heS
      have hagree : ∀ (b : ZMod 2) (x : E → ZMod 2),
          (∀ f ∈ insert e S, x f = Function.update y e b f) ↔
            (x e = b ∧ ∀ f ∈ S, x f = y f) := by
        intro b x
        rw [Finset.forall_mem_insert, Function.update_self]
        refine and_congr_right fun _ => forall₂_congr fun f hf => ?_
        rw [Function.update_of_ne (ne_of_mem_of_not_mem hf heS)]
      have hb : ∀ b : ZMod 2, ∑ i, (if ∀ f ∈ insert e S, X i f = Function.update y e b f then
          w i * acc (G (X i)) (K (g (X i))) else 0) = 0 := by
        intro b
        refine (Finset.sum_congr rfl fun i _ => ?_).trans
          (ih (g (Function.update y e b)) (insert e S) (Function.update y e b) (q - 1)
            (by omega) ?_)
        · split_ifs with h
          · rw [he (X i) (Function.update y e b) (h e (Finset.mem_insert_self _ _))]
          · rfl
        · intro x hx
          have h1 := hc x ((hagree b x).1 hx).2
          rw [he x (Function.update y e b) (hx e (Finset.mem_insert_self _ _))] at h1
          omega
      have h0 := hb 0
      have h1 := hb 1
      have hsum : ∑ i, (if ∀ e ∈ S, X i e = y e then w i * acc (G (X i)) (K (g (X i))) else 0) =
          ∑ i, (if ∀ f ∈ insert e S, X i f = Function.update y e 0 f then
            w i * acc (G (X i)) (K (g (X i))) else 0) +
          ∑ i, (if ∀ f ∈ insert e S, X i f = Function.update y e 1 f then
            w i * acc (G (X i)) (K (g (X i))) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h01 : X i e = 0 ∨ X i e = 1 := by
          generalize X i e = z
          revert z
          decide
        simp only [hagree]
        by_cases hS : ∀ f ∈ S, X i f = y f
        · rcases h01 with h | h <;> simp [h]
        · simp [hS]
      rw [hsum, h0, h1, add_zero]
  induction T with
  | out b =>
    intro S y q hq _
    have := hw S y (by omega)
    simp only [acc]
    calc ∑ i, (if ∀ e ∈ S, X i e = y e then w i * (if b = true then (1 : ℝ) else 0) else 0)
        = ∑ i, (if ∀ e ∈ S, X i e = y e then w i else 0) * (if b = true then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs <;> simp
      _ = 0 := by rw [← Finset.sum_mul, this, zero_mul]
  | coin p l r ihl ihr =>
    intro S y q hq hc
    have hl := ihl S y q hq fun x hx => le_trans (le_max_left _ _) (hc x hx)
    have hr := ihr S y q hq fun x hx => le_trans (le_max_right _ _) (hc x hx)
    have : ∑ i, (if ∀ e ∈ S, X i e = y e then w i * acc (G (X i)) (coin p l r) else 0) =
        p.1 * ∑ i, (if ∀ e ∈ S, X i e = y e then w i * acc (G (X i)) l else 0) +
        (1 - p.1) * ∑ i, (if ∀ e ∈ S, X i e = y e then w i * acc (G (X i)) r else 0) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [acc]
      split_ifs <;> ring
    rw [this, hl, hr]
    ring
  | samp K ih =>
    intro S y q hq hc
    have hv : ∀ v ∈ V, ∑ i, (if ∀ e ∈ S, X i e = y e then w i * acc (G (X i)) (K v) else 0) = 0 := by
      intro v hv
      refine ih v S y q hq fun x hx => le_trans ?_ (hc x hx)
      simp only [cost, zero_add, hV]
      exact Finset.le_sup (f := fun v => cost 0 (G x) (K v)) hv
    have : ∑ i, (if ∀ e ∈ S, X i e = y e then w i * acc (G (X i)) (samp K) else 0) =
        (∑ v ∈ V, ∑ i, (if ∀ e ∈ S, X i e = y e then w i * acc (G (X i)) (K v) else 0)) /
          (V.card : ℝ) := by
      rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [acc, hV]
      split_ifs
      · rw [← Finset.mul_sum, mul_div_assoc]
      · simp
    rw [this, Finset.sum_eq_zero hv, zero_div]
  | nbrQ v j K ih => exact key (fun x => ((G x).nbr v)[j]?) K (hn v j) ih
  | adjQ u v K ih =>
    refine key (fun x => decide (v ∈ (G x).nbr u)) K ?_ ih
    obtain ⟨e, he⟩ := ha u v
    exact ⟨e, fun x y h => decide_eq_decide.2 (he x y h)⟩
  | degQ v K ih => exact key (fun x => ((G x).nbr v).length) K (hd v) ih

end Fool

/-! ### Counting: Hamming balls, a code with large dual distance -/

theorem zmod2_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by
  revert z
  decide

section Code

variable {E : Type*} [Fintype E] [DecidableEq E]

theorem ball_card (z : E → ZMod 2) (t : ℕ) :
    ((univ : Finset (E → ZMod 2)).filter fun x => (univ.filter fun e => x e ≠ z e).card ≤ t).card
      * 8 ^ (Fintype.card E - t) ≤ 9 ^ Fintype.card E := by
  have htot : ∑ x : E → ZMod 2, ∏ e, (if x e = z e then 8 else 1) = 9 ^ Fintype.card E := by
    have h := Finset.prod_univ_sum (fun _ : E => (univ : Finset (ZMod 2)))
      (fun e b => if b = z e then (8 : ℕ) else 1)
    rw [Fintype.piFinset_univ] at h
    rw [← h]
    have : ∀ e : E, ∑ b : ZMod 2, (if b = z e then (8 : ℕ) else 1) = 9 := by
      intro e
      generalize z e = c
      revert c
      decide
    simp [this]
  rw [← htot, ← smul_eq_mul, ← Finset.sum_const]
  refine le_trans (Finset.sum_le_sum fun x hx => ?_)
    (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  refine Nat.pow_le_pow_right (by norm_num) ?_
  have h1 := Finset.card_filter_add_card_filter_not (s := (univ : Finset E)) fun e => x e = z e
  have h2 : (univ.filter fun e => ¬x e = z e).card ≤ t := (Finset.mem_filter.1 hx).2
  rw [Finset.card_univ] at h1
  omega

theorem exists_code (ρ k : ℕ)
    (h : 9 ^ Fintype.card E < 2 ^ ρ * 8 ^ (Fintype.card E - k)) :
    ∃ a : E → Fin ρ → ZMod 2, ∀ S : Finset E, S.Nonempty → S.card ≤ k → ∑ e ∈ S, a e ≠ 0 := by
  classical
  by_contra hno
  push Not at hno
  set 𝒮 : Finset (Finset E) := univ.filter fun S => S.Nonempty ∧ S.card ≤ k with h𝒮
  set M := Fintype.card (E → Fin ρ → ZMod 2) with hM
  have hV : Fintype.card (Fin ρ → ZMod 2) = 2 ^ ρ := by simp
  have hS : ∀ S ∈ 𝒮, ((univ : Finset (E → Fin ρ → ZMod 2)).filter
      fun a => ∑ e ∈ S, a e = 0).card * 2 ^ ρ ≤ M := by
    intro S hS
    obtain ⟨e₀, he₀⟩ := (Finset.mem_filter.1 hS).2.1
    rw [← hV, ← Finset.card_univ (α := Fin ρ → ZMod 2), ← Finset.card_product, hM,
      ← Finset.card_univ]
    refine Finset.card_le_card_of_injOn (fun p => p.1 + Pi.single e₀ p.2) (fun _ _ => by simp) ?_
    rintro ⟨a, v⟩ ha ⟨b, w⟩ hb hab
    have ha' : ∑ e ∈ S, a e = 0 := by simpa using ha
    have hb' : ∑ e ∈ S, b e = 0 := by simpa using hb
    have hsum : ∀ (c : E → Fin ρ → ZMod 2) (u : Fin ρ → ZMod 2),
        ∑ e ∈ S, (c + Pi.single e₀ u : E → Fin ρ → ZMod 2) e = ∑ e ∈ S, c e + u := by
      intro c u
      simp only [Pi.add_apply, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single_of_mem e₀ he₀ fun e _ he => by simp [he], Pi.single_eq_same]
    have hvw : v = w := by
      have := congrArg (fun c : E → Fin ρ → ZMod 2 => ∑ e ∈ S, c e) hab
      simp only [hsum, ha', hb', zero_add] at this
      exact this
    subst hvw
    have : a = b := add_right_cancel hab
    rw [this]
  have hcover : M ≤ ∑ S ∈ 𝒮, ((univ : Finset (E → Fin ρ → ZMod 2)).filter
      fun a => ∑ e ∈ S, a e = 0).card := by
    rw [hM, ← Finset.card_univ]
    refine le_trans (Finset.card_le_card fun a _ => ?_) Finset.card_biUnion_le
    obtain ⟨S, h1, h2, h3⟩ := hno a
    exact Finset.mem_biUnion.2 ⟨S, by simp [h𝒮, h1, h2], by simp [h3]⟩
  have hMpos : 0 < M := Fintype.card_pos
  have h1 : M * 2 ^ ρ ≤ M * 𝒮.card := by
    calc M * 2 ^ ρ ≤ (∑ S ∈ 𝒮, ((univ : Finset (E → Fin ρ → ZMod 2)).filter
          fun a => ∑ e ∈ S, a e = 0).card) * 2 ^ ρ := Nat.mul_le_mul_right _ hcover
      _ ≤ ∑ S ∈ 𝒮, M := by rw [Finset.sum_mul]; exact Finset.sum_le_sum hS
      _ = M * 𝒮.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have h2 : 2 ^ ρ ≤ 𝒮.card := Nat.le_of_mul_le_mul_left h1 hMpos
  have h3 : 𝒮.card ≤ ((univ : Finset (E → ZMod 2)).filter
      fun x => (univ.filter fun e => x e ≠ (0 : E → ZMod 2) e).card ≤ k).card := by
    refine Finset.card_le_card_of_injOn (fun S e => if e ∈ S then 1 else 0) ?_ ?_
    · intro S hS
      have := (Finset.mem_filter.1 hS).2.2
      simpa using this
    · intro S _ T _ hST
      ext e
      have := congrFun hST e
      by_cases h1 : e ∈ S <;> by_cases h2 : e ∈ T <;> simp_all
  have h4 := ball_card (0 : E → ZMod 2) k
  have h5 := Nat.mul_le_mul_right (8 ^ (Fintype.card E - k)) (h2.trans h3)
  omega

/-- The sign character of `ZMod 2`. -/
def sgn (b : ZMod 2) : ℝ := if b = 0 then 1 else -1

theorem sgn_zero : sgn 0 = 1 := by simp [sgn]

theorem sgn_one : sgn 1 = -1 := by simp [sgn]

theorem sgn_add (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  have h2 : (1 + 1 : ZMod 2) = 0 := by decide
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [sgn_zero, sgn_one, h2]

theorem sgn_sum {ι : Type*} (S : Finset ι) (f : ι → ZMod 2) :
    sgn (∑ e ∈ S, f e) = ∏ e ∈ S, sgn (f e) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [sgn_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, sgn_add, ih]

theorem sgn_ind (a b : ZMod 2) : (if a = b then (1 : ℝ) else 0) = 1 / 2 * (1 + sgn (a + b)) := by
  have h2 : (1 + 1 : ZMod 2) = 0 := by decide
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [sgn_zero, sgn_one, h2] <;> norm_num

theorem cyl_of_char {ι : Type*} [Fintype ι] (X : ι → E → ZMod 2) (w : ι → ℝ) (k : ℕ)
    (h : ∀ T : Finset E, T.card ≤ k → ∑ i, w i * sgn (∑ e ∈ T, X i e) = 0)
    (S : Finset E) (y : E → ZMod 2) (hS : S.card ≤ k) :
    ∑ i, (if ∀ e ∈ S, X i e = y e then w i else 0) = 0 := by
  have h1 : ∀ i, (if ∀ e ∈ S, X i e = y e then w i else 0) =
      ∑ T ∈ S.powerset, ((1 / 2 : ℝ) ^ S.card * sgn (∑ e ∈ T, y e)) *
        (w i * sgn (∑ e ∈ T, X i e)) := by
    intro i
    have h2 : (if ∀ e ∈ S, X i e = y e then w i else 0) =
        w i * ∏ e ∈ S, (if X i e = y e then (1 : ℝ) else 0) := by
      rw [Finset.prod_ite_zero]
      split_ifs <;> simp
    rw [h2]
    simp only [sgn_ind]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_one_add, Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [← sgn_sum, Finset.sum_add_distrib, sgn_add]
    ring
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun T hT => ?_
  rw [← Finset.mul_sum, h T (le_trans (Finset.card_le_card (Finset.mem_powerset.1 hT)) hS), mul_zero]

theorem char_sum_zero {G : Type*} [Fintype G] [AddCommGroup G] (f : G → ZMod 2)
    (g : G) (hg : ∀ x, f (x + g) = f x + 1) : ∑ x, sgn (f x) = 0 := by
  have h := Fintype.sum_equiv (Equiv.addRight g) (fun x => sgn (f (x + g))) (fun x => sgn (f x))
    fun x => rfl
  simp only [hg, sgn_add, sgn_one, mul_neg, mul_one, Finset.sum_neg_distrib] at h
  linarith

end Code

/-! ### The hard family -/

/-- Vertices: `2m` hubs, one `w` and one `p` vertex per pair in `Fin m × Fin m`,
and `r` isolated padding vertices. -/
abbrev Vx (m r : ℕ) := (Bool × Fin m) ⊕ ((Fin m × Fin m) × Bool) ⊕ Fin r

section Hard

variable {m r n : ℕ}

abbrev hub (h : Bool × Fin m) : Vx m r := Sum.inl h
abbrev wv (e : Fin m × Fin m) : Vx m r := Sum.inr (Sum.inl (e, false))
abbrev pv (e : Fin m × Fin m) : Vx m r := Sum.inr (Sum.inl (e, true))

/-- The `j`-th pair at hub `h`. -/
def mk (h : Bool × Fin m) (j : Fin m) : Fin m × Fin m := if h.1 then (j, h.2) else (h.2, j)

theorem mk_inj {h : Bool × Fin m} {i j : Fin m} (H : mk h i = mk h j) : i = j := by
  unfold mk at H
  split_ifs at H <;> simp_all

/-- Incidence lists of the hard graph attached to a word `x`. -/
def nb (x : Fin m × Fin m → ZMod 2) : Vx m r → List (Vx m r)
  | Sum.inl h => (List.finRange m).map fun j => wv (mk h j)
  | Sum.inr (Sum.inl (e, false)) =>
      hub (false, e.1) :: hub (true, e.2) :: (if x e = 1 then [pv e] else [])
  | Sum.inr (Sum.inl (e, true)) => if x e = 1 then [wv e] else []
  | Sum.inr (Sum.inr _) => []

theorem mem_nb_hub {x : Fin m × Fin m → ZMod 2} {h : Bool × Fin m} {b : Vx m r} :
    b ∈ nb x (hub h) ↔ ∃ j, wv (mk h j) = b := by
  simp [nb]

theorem mem_nb_w {x : Fin m × Fin m → ZMod 2} {e : Fin m × Fin m} {b : Vx m r} :
    b ∈ nb x (wv e) ↔ b = hub (false, e.1) ∨ b = hub (true, e.2) ∨ (x e = 1 ∧ b = pv e) := by
  by_cases h : x e = 1 <;> simp [nb, h]

theorem mem_nb_p {x : Fin m × Fin m → ZMod 2} {e : Fin m × Fin m} {b : Vx m r} :
    b ∈ nb x (pv e) ↔ x e = 1 ∧ b = wv e := by
  by_cases h : x e = 1 <;> simp [nb, h]

theorem hub_mem_w {x : Fin m × Fin m → ZMod 2} {h : Bool × Fin m} {e : Fin m × Fin m} :
    (hub h : Vx m r) ∈ nb x (wv e) ↔ ∃ j, mk h j = e := by
  rw [mem_nb_w]
  obtain ⟨s, i⟩ := h
  obtain ⟨a, b⟩ := e
  cases s <;> simp [mk, eq_comm]

theorem nb_symm {x : Fin m × Fin m → ZMod 2} {a b : Vx m r} (h : b ∈ nb x a) : a ∈ nb x b := by
  rcases a with h' | ⟨e, _ | _⟩ | i
  · obtain ⟨j, rfl⟩ := mem_nb_hub.1 h
    exact hub_mem_w.2 ⟨j, rfl⟩
  · rcases mem_nb_w.1 h with rfl | rfl | ⟨hx, rfl⟩
    · exact mem_nb_hub.2 ⟨e.2, by simp [mk]⟩
    · exact mem_nb_hub.2 ⟨e.1, by simp [mk]⟩
    · exact mem_nb_p.2 ⟨hx, rfl⟩
  · obtain ⟨hx, rfl⟩ := mem_nb_p.1 h
    exact mem_nb_w.2 (Or.inr (Or.inr ⟨hx, rfl⟩))
  · simp [nb] at h

theorem nb_irrefl (x : Fin m × Fin m → ZMod 2) (a : Vx m r) : a ∉ nb x a := by
  rcases a with h' | ⟨e, _ | _⟩ | i
  · simp [nb]
  · rw [mem_nb_w]; simp
  · rw [mem_nb_p]; simp
  · simp [nb]

theorem nb_nodup (x : Fin m × Fin m → ZMod 2) (a : Vx m r) : (nb x a).Nodup := by
  rcases a with h' | ⟨e, _ | _⟩ | i
  · refine List.Nodup.map ?_ (List.nodup_finRange m)
    intro i j hij
    simp only [wv, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, and_true] at hij
    exact mk_inj hij
  · by_cases h : x e = 1 <;> simp [nb, h]
  · by_cases h : x e = 1 <;> simp [nb, h]
  · simp [nb]

variable (enc : Vx m r ≃ Fin n)

/-- Name of a vertex. -/
def nm (a : Vx m r) : ℕ := (enc a : ℕ)

theorem nm_inj {a b : Vx m r} (h : nm enc a = nm enc b) : a = b :=
  enc.injective (Fin.ext h)

theorem nm_lt (a : Vx m r) : nm enc a < n := (enc a).2

def dec (v : ℕ) : Option (Vx m r) := if h : v < n then some (enc.symm ⟨v, h⟩) else none

theorem dec_nm (a : Vx m r) : dec enc (nm enc a) = some a := by
  simp [dec, nm]

theorem exists_nm {v : ℕ} (h : v < n) : ∃ a, nm enc a = v := ⟨enc.symm ⟨v, h⟩, by simp [nm]⟩

def lst (x : Fin m × Fin m → ZMod 2) (v : ℕ) : List ℕ :=
  (dec enc v).elim [] fun a => (nb x a).map (nm enc)

theorem mem_lst {x : Fin m × Fin m → ZMod 2} {u v : ℕ} :
    v ∈ lst enc x u ↔ ∃ a b, nm enc a = u ∧ nm enc b = v ∧ b ∈ nb x a := by
  by_cases hu : u < n
  · obtain ⟨a, rfl⟩ := exists_nm enc hu
    simp only [lst, dec_nm, Option.elim_some, List.mem_map]
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact ⟨a, b, rfl, rfl, hb⟩
    · rintro ⟨a', b, ha, hb, hab⟩
      rw [nm_inj enc ha] at hab
      exact ⟨b, hab, hb⟩
  · constructor
    · simp [lst, dec, hu]
    · rintro ⟨a, b, ha, -, -⟩
      exact absurd (ha ▸ nm_lt enc a) hu

/-- The hard graph on the vertex set `{0, …, n-1}`. -/
def G (hn : 0 < n) (x : Fin m × Fin m → ZMod 2) : Rep where
  V := range n
  nbr := lst enc x
  nonempty := ⟨0, Finset.mem_range.2 hn⟩
  nodup v := by
    unfold lst
    cases dec enc v with
    | none => simp
    | some a => exact (nb_nodup x a).map fun _ _ h => nm_inj enc h
  mem_V h := by
    obtain ⟨a, b, -, rfl, -⟩ := (mem_lst enc).1 h
    exact Finset.mem_range.2 (nm_lt enc b)
  symm h := by
    obtain ⟨a, b, ha, hb, hab⟩ := (mem_lst enc).1 h
    exact (mem_lst enc).2 ⟨b, a, hb, ha, nb_symm hab⟩
  irrefl v h := by
    obtain ⟨a, b, ha, hb, hab⟩ := (mem_lst enc).1 h
    rw [nm_inj enc (ha.trans hb.symm)] at hab
    exact nb_irrefl x b hab

theorem mem_G {hn : 0 < n} {x : Fin m × Fin m → ZMod 2} {a b : Vx m r} :
    nm enc b ∈ (G enc hn x).nbr (nm enc a) ↔ b ∈ nb x a := by
  constructor
  · intro h
    obtain ⟨a', b', ha, hb, hab⟩ := (mem_lst enc).1 h
    rwa [nm_inj enc ha, nm_inj enc hb] at hab
  · intro h
    exact (mem_lst enc).2 ⟨a, b, rfl, rfl, h⟩

/-- Each incidence list depends on one bit only. -/
theorem lst_one_bit (h0 : 0 < m) (v : ℕ) :
    ∃ e : Fin m × Fin m, ∀ x y : Fin m × Fin m → ZMod 2, x e = y e → lst enc x v = lst enc y v := by
  have e₀ : Fin m × Fin m := (⟨0, h0⟩, ⟨0, h0⟩)
  unfold lst
  cases dec enc v with
  | none => exact ⟨e₀, fun _ _ _ => rfl⟩
  | some a =>
    rcases a with h' | ⟨e, _ | _⟩ | i
    · exact ⟨e₀, fun _ _ _ => rfl⟩
    · exact ⟨e, fun x y h => by simp [nb, h]⟩
    · exact ⟨e, fun x y h => by simp [nb, h]⟩
    · exact ⟨e₀, fun _ _ _ => rfl⟩

/-! ### Distances -/

def up (u v : ℕ) : ℕ × ℕ := (min u v, max u v)

theorem up_inj {u v u' v' : ℕ} (h : up u v = up u' v') :
    (u = u' ∧ v = v') ∨ (u = v' ∧ v = u') := by
  simp only [up, Prod.mk.injEq] at h
  omega

theorem up_mem_E {R : Rep} {u v : ℕ} (h : u ≠ v) : up u v ∈ R.E ↔ v ∈ R.nbr u := by
  simp only [Rep.E, up, Finset.mem_filter, Finset.mem_product]
  rcases lt_or_gt_of_ne h with h | h
  · rw [min_eq_left h.le, max_eq_right h.le]
    exact ⟨fun H => H.2.2, fun H => ⟨⟨R.mem_V (R.symm H), R.mem_V H⟩, h, H⟩⟩
  · rw [min_eq_right h.le, max_eq_left h.le]
    exact ⟨fun H => R.symm H.2.2, fun H => ⟨⟨R.mem_V H, R.mem_V (R.symm H)⟩, h, R.symm H⟩⟩

theorem G_E_card (hn : 0 < n) (x : Fin m × Fin m → ZMod 2) :
    (G enc hn x).E.card ≤ 3 * (m * m) := by
  have hsub : (G enc hn x).E ⊆ (univ : Finset (Fin 3 × (Fin m × Fin m))).image fun q =>
      up (nm enc (wv q.2)) (nm enc (if q.1 = 0 then hub (false, q.2.1) else
        if q.1 = 1 then hub (true, q.2.2) else pv q.2)) := by
    intro q hq
    have hq' := (Finset.mem_filter.1 hq).2
    have hup : up q.1 q.2 = q := by
      simp only [up]
      rw [min_eq_left hq'.1.le, max_eq_right hq'.1.le]
    have hup' : up q.2 q.1 = q := by
      simp only [up]
      rw [min_eq_right hq'.1.le, max_eq_left hq'.1.le]
    have hw : ∀ (u v : ℕ) (e : Fin m × Fin m) (b : Vx m r), nm enc (wv e) = u → nm enc b = v →
        b ∈ nb x (wv e) → up u v = q → q ∈ (univ : Finset (Fin 3 × (Fin m × Fin m))).image
        fun q => up (nm enc (wv q.2)) (nm enc (if q.1 = 0 then hub (false, q.2.1) else
          if q.1 = 1 then hub (true, q.2.2) else pv q.2)) := by
      rintro u v e b rfl rfl hb rfl
      rcases mem_nb_w.1 hb with rfl | rfl | ⟨-, rfl⟩
      · exact Finset.mem_image.2 ⟨(0, e), Finset.mem_univ _, by simp⟩
      · exact Finset.mem_image.2 ⟨(1, e), Finset.mem_univ _, by simp⟩
      · exact Finset.mem_image.2 ⟨(2, e), Finset.mem_univ _, by simp⟩
    obtain ⟨a, b, ha, hb, hab⟩ := (mem_lst enc).1 hq'.2
    rcases a with h' | ⟨e, _ | _⟩ | i
    · obtain ⟨j, rfl⟩ := mem_nb_hub.1 hab
      exact hw _ _ _ _ hb ha (nb_symm hab) hup'
    · exact hw _ _ _ _ ha hb hab hup
    · obtain ⟨-, rfl⟩ := mem_nb_p.1 hab
      exact hw _ _ _ _ hb ha (nb_symm hab) hup'
    · simp [nb] at hab
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  simp

/-- Hubs whose degree in `R'` is at most `b` cost `m - b` edges each. -/
theorem hub_count (hn : 0 < n) (x : Fin m × Fin m → ZMod 2) (R' : Rep)
    (H : Finset (Bool × Fin m)) (b : ℕ)
    (hdeg : ∀ h ∈ H, (R'.nbr (nm enc (hub h))).length ≤ b) :
    H.card * (m - b) ≤ (symmDiff (G enc hn x).E R'.E).card := by
  classical
  set A : Bool × Fin m → Finset (Fin m) := fun h =>
    univ.filter fun j => nm enc (wv (mk h j)) ∉ R'.nbr (nm enc (hub h)) with hA
  have hAcard : ∀ h ∈ H, m - b ≤ (A h).card := by
    intro h hh
    have h1 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin m)))
      fun j => nm enc (wv (mk h j)) ∈ R'.nbr (nm enc (hub h))
    have h2 : (univ.filter fun j => nm enc (wv (mk h j)) ∈ R'.nbr (nm enc (hub h))).card ≤ b := by
      refine le_trans ?_ ((List.toFinset_card_le _).trans (hdeg h hh))
      refine Finset.card_le_card_of_injOn (fun j => nm enc (wv (mk h j))) ?_ ?_
      · intro j hj
        simpa using hj
      · intro i _ j _ hij
        have := nm_inj enc hij
        simp only [wv, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, and_true] at this
        exact mk_inj this
    have h3 : (A h).card = (univ.filter fun j =>
        ¬nm enc (wv (mk h j)) ∈ R'.nbr (nm enc (hub h))).card := rfl
    rw [Finset.card_univ, Fintype.card_fin] at h1
    omega
  calc H.card * (m - b) = ∑ h ∈ H, (m - b) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ h ∈ H, (A h).card := Finset.sum_le_sum hAcard
    _ = (H.sigma A).card := (Finset.card_sigma _ _).symm
    _ ≤ _ := by
      refine Finset.card_le_card_of_injOn
        (fun q => up (nm enc (hub q.1)) (nm enc (wv (mk q.1 q.2)))) ?_ ?_
      · rintro ⟨h, j⟩ hq
        have hq' := Finset.mem_sigma.1 (Finset.mem_coe.1 hq)
        have hne : nm enc (hub h) ≠ nm enc (wv (mk h j)) := fun H => by
          have := nm_inj enc H
          simp at this
        refine Finset.mem_coe.2 (Finset.mem_symmDiff.2 (Or.inl ⟨?_, ?_⟩))
        · exact (up_mem_E hne).2 ((mem_G enc).2 (mem_nb_hub.2 ⟨j, rfl⟩))
        · rw [up_mem_E hne]
          exact (Finset.mem_filter.1 hq'.2).2
      · rintro ⟨h, j⟩ - ⟨h', j'⟩ - hq
        rcases up_inj hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have h3 := nm_inj enc h1
          simp only [hub, Sum.inl.injEq] at h3
          subst h3
          have h4 := nm_inj enc h2
          simp only [wv, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, and_true] at h4
          rw [mk_inj h4]
        · have := nm_inj enc h1
          simp at this

end Hard

/-! ### Robust decoding -/

section Decode

variable {m r n : ℕ} (enc : Vx m r ≃ Fin n)

def decode (ρ : Bool × Fin m → Bool × Fin m) (c : Fin m × Fin m → ZMod 2) (e : Fin m × Fin m) :
    ZMod 2 :=
  if (ρ (false, e.1)).1 = false then c ((ρ (false, e.1)).2, (ρ (true, e.2)).2)
  else c ((ρ (true, e.2)).2, (ρ (false, e.1)).2)

theorem nb_length {c : Fin m × Fin m → ZMod 2} {a : Vx m r} (h : ¬∃ h', a = hub h') :
    (nb c a).length ≤ 3 := by
  rcases a with h' | ⟨e, _ | _⟩ | i
  · exact absurd ⟨h', rfl⟩ h
  · by_cases hc : c e = 1 <;> simp [nb, hc]
  · by_cases hc : c e = 1 <;> simp [nb, hc]
  · simp [nb]

theorem decode_bad (hn : 0 < n) (hm : 6 ≤ m) (x c : Fin m × Fin m → ZMod 2) (R' : Rep)
    (hiso : Iso R' (G enc hn c)) (hV : R'.V = range n) :
    ∃ ρ : Bool × Fin m → Bool × Fin m,
      (univ.filter fun e => x e ≠ decode ρ c e).card ≤
        6 * (symmDiff (G enc hn x).E R'.E).card := by
  classical
  obtain ⟨σ, hσV, hσ⟩ := hiso
  set D := symmDiff (G enc hn x).E R'.E with hD
  have hex : ∀ a : Vx m r, ∃ b : Vx m r, nm enc b = σ (nm enc a) := by
    intro a
    have h1 : nm enc a ∈ R'.V := by
      rw [hV]
      exact Finset.mem_range.2 (nm_lt enc a)
    exact exists_nm enc (Finset.mem_range.1 ((hσV _).1 h1))
  choose g hg using hex
  have ginj : Function.Injective g := fun a b h =>
    nm_inj enc (σ.injective (by rw [← hg, ← hg, h]))
  have gsurj : Function.Surjective g := Finite.surjective_of_injective ginj
  have hadj : ∀ a b, nm enc b ∈ R'.nbr (nm enc a) ↔ g b ∈ nb c (g a) := by
    intro a b
    rw [hσ, ← hg, ← hg, mem_G]
  set H : Finset (Bool × Fin m) := univ.filter fun h => ¬∃ h', g (hub h) = hub h' with hH
  have hHdeg : ∀ h ∈ H, (R'.nbr (nm enc (hub h))).length ≤ 3 := by
    intro h hh
    have h1 := (Finset.mem_filter.1 hh).2
    have hsub : (R'.nbr (nm enc (hub h))).map σ ⊆ (nb c (g (hub h))).map (nm enc) := by
      intro v hv
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
      have hun : u < n := by
        have := R'.mem_V hu
        rw [hV] at this
        exact Finset.mem_range.1 this
      obtain ⟨b, rfl⟩ := exists_nm enc hun
      exact List.mem_map.2 ⟨g b, (hadj _ _).1 hu, hg b⟩
    have h2 := (((R'.nodup _).map σ.injective).subperm hsub).length_le
    rw [List.length_map, List.length_map] at h2
    exact h2.trans (nb_length h1)
  have hHcard : H.card * (m - 3) ≤ D.card := hub_count enc hn x R' H 3 hHdeg
  set B1 : Finset (Fin m × Fin m) := univ.filter fun e =>
    ∃ q ∈ D, q.1 = nm enc (wv e) ∨ q.2 = nm enc (wv e) with hB1
  have hB1card : B1.card ≤ D.card + D.card := by
    refine le_trans ?_ (le_trans (Finset.card_union_le (D.image Prod.fst) (D.image Prod.snd))
      (Nat.add_le_add Finset.card_image_le Finset.card_image_le))
    refine Finset.card_le_card_of_injOn (fun e => nm enc (wv e)) ?_ ?_
    · intro e he
      obtain ⟨q, hq, h1 | h1⟩ := (Finset.mem_filter.1 (Finset.mem_coe.1 he)).2
      · exact Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_image.2 ⟨q, hq, h1⟩))
      · exact Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image.2 ⟨q, hq, h1⟩))
    · intro e _ e' _ h
      have := nm_inj enc h
      simpa using this
  set B2 : Finset (Fin m × Fin m) := (H ×ˢ univ).image fun q => mk q.1 q.2 with hB2
  have hB2card : B2.card ≤ H.card * m := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
  refine ⟨fun h => match g (hub h) with
    | Sum.inl h' => h'
    | _ => h, ?_⟩
  have hsub : (univ.filter fun e => x e ≠ decode (fun h => match g (hub h) with
      | Sum.inl h' => h'
      | _ => h) c e) ⊆ B1 ∪ B2 := by
    intro e he
    by_contra hcon
    rw [Finset.mem_union, not_or] at hcon
    obtain ⟨he1, he2⟩ := hcon
    apply (Finset.mem_filter.1 he).2
    have hgood : ∀ h j, mk h j = e → ∃ h', g (hub h) = hub h' := by
      intro h j hj
      by_contra hno
      exact he2 (Finset.mem_image.2 ⟨(h, j), Finset.mem_product.2
        ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hno⟩, Finset.mem_univ _⟩, hj⟩)
    have hunt : ∀ b, g b ∈ nb c (g (wv e)) ↔ b ∈ nb x (wv e) := by
      intro b
      rw [← hadj]
      by_cases hb : b = wv e
      · subst hb
        exact ⟨fun h => absurd h (R'.irrefl _), fun h => absurd h (nb_irrefl x _)⟩
      · have hne : nm enc (wv e) ≠ nm enc b := fun h => hb (nm_inj enc h).symm
        by_contra hdiff
        apply he1
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, up (nm enc (wv e)) (nm enc b), ?_, ?_⟩
        · rw [hD, Finset.mem_symmDiff, up_mem_E hne, up_mem_E hne, mem_G]
          tauto
        · simp only [up]
          omega
    obtain ⟨a, ha⟩ := hgood (false, e.1) e.2 (by simp [mk])
    obtain ⟨b, hb⟩ := hgood (true, e.2) e.1 (by simp [mk])
    have hab : a ≠ b := by
      rintro rfl
      have := ginj (ha.trans hb.symm)
      simp at this
    have ha' : hub a ∈ nb c (g (wv e)) := by
      rw [← ha, hunt]
      exact hub_mem_w.2 ⟨e.2, by simp [mk]⟩
    have hb' : hub b ∈ nb c (g (wv e)) := by
      rw [← hb, hunt]
      exact hub_mem_w.2 ⟨e.1, by simp [mk]⟩
    have hw : ∃ e', g (wv e) = wv e' := by
      rcases hgw : g (wv e) with h' | ⟨e', _ | _⟩ | i
      · rw [hgw] at ha'
        obtain ⟨j, hj⟩ := mem_nb_hub.1 ha'
        simp at hj
      · exact ⟨e', rfl⟩
      · rw [hgw] at ha'
        have := (mem_nb_p.1 ha').2
        simp at this
      · rw [hgw] at ha'
        simp [nb] at ha'
    obtain ⟨e', he'⟩ := hw
    rw [he'] at ha' hb'
    -- the two hubs at `w e'` are exactly `a` and `b`
    have hpair : (a = (false, e'.1) ∧ b = (true, e'.2)) ∨
        (a = (true, e'.2) ∧ b = (false, e'.1)) := by
      have h1 := mem_nb_w.1 ha'
      have h2 := mem_nb_w.1 hb'
      simp only [hub, pv, Sum.inl.injEq, reduceCtorEq, and_false, or_false] at h1 h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact absurd (h1.trans h2.symm) hab
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
      · exact absurd (h1.trans h2.symm) hab
    have hdec : decode (fun h => match g (hub h) with
        | Sum.inl h' => h'
        | _ => h) c e = c e' := by
      simp only [decode, ha, hb]
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    rw [hdec]
    have h01 : x e = 1 ↔ c e' = 1 := by
      constructor
      · intro hx
        have h1 : g (pv e) ∈ nb c (wv e') := by
          rw [← he', hunt]
          exact mem_nb_w.2 (Or.inr (Or.inr ⟨hx, rfl⟩))
        have hnot : ∀ h, g (pv e) ≠ g (hub h) := fun h hh => by
          have := ginj hh
          simp at this
        rcases mem_nb_w.1 h1 with h2 | h2 | h2
        · rcases hpair with ⟨h3, -⟩ | ⟨-, h3⟩
          · exact absurd (by rw [ha, h3]; exact h2) (hnot (false, e.1))
          · exact absurd (by rw [hb, h3]; exact h2) (hnot (true, e.2))
        · rcases hpair with ⟨-, h3⟩ | ⟨h3, -⟩
          · exact absurd (by rw [hb, h3]; exact h2) (hnot (true, e.2))
          · exact absurd (by rw [ha, h3]; exact h2) (hnot (false, e.1))
        · exact h2.1
      · intro hc
        obtain ⟨d, hd⟩ := gsurj (pv e')
        have h1 : g d ∈ nb c (g (wv e)) := by
          rw [he', hd]
          exact mem_nb_w.2 (Or.inr (Or.inr ⟨hc, rfl⟩))
        rcases mem_nb_w.1 ((hunt d).1 h1) with rfl | rfl | h2
        · rw [ha] at hd
          simp at hd
        · rw [hb] at hd
          simp at hd
        · exact h2.1
    rcases zmod2_cases (x e) with h1 | h1 <;> rcases zmod2_cases (c e') with h2 | h2
    · rw [h1, h2]
    · exact absurd (h01.2 h2) (by rw [h1]; decide)
    · exact absurd (h01.1 h1) (by rw [h2]; decide)
    · rw [h1, h2]
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  have h1 : H.card * m ≤ 2 * (H.card * (m - 3)) := by
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  omega

end Decode

/-! ### Forests and arboricity -/

/-- The graph of a parent function that strictly decreases a rank. -/
def forest (p rk : ℕ → ℕ) : SimpleGraph ℕ where
  Adj u v := (p u = v ∧ rk v < rk u) ∨ (p v = u ∧ rk u < rk v)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun v h => by rcases h with h | h <;> exact lt_irrefl _ h.2⟩

theorem forest_acyclic (p rk : ℕ → ℕ) : (forest p rk).IsAcyclic := by
  intro v c hc
  obtain ⟨w, hw, hmax⟩ := Finset.exists_max_image c.support.toFinset rk
    ⟨v, List.mem_toFinset.2 c.start_mem_support⟩
  have hw' : w ∈ c.support := List.mem_toFinset.1 hw
  have hc' : (c.rotate w hw').IsCycle := hc.rotate hw'
  have hnb : ∀ u, (forest p rk).Adj w u → u ∈ (c.rotate w hw').support → u = p w := by
    intro u hu hmem
    have h1 : u ∈ c.support := by
      rwa [SimpleGraph.Walk.mem_support_rotate_iff] at hmem
    have h2 := hmax u (List.mem_toFinset.2 h1)
    rcases hu with h | h
    · exact h.1.symm
    · exact absurd h.2 (not_lt.2 h2)
  have hnil := hc'.not_nil
  refine hc'.snd_ne_penultimate ?_
  rw [hnb _ (SimpleGraph.Walk.adj_snd hnil) (SimpleGraph.Walk.getVert_mem_support _ _),
    hnb _ (SimpleGraph.Walk.adj_penultimate hnil).symm
      (SimpleGraph.Walk.getVert_mem_support _ _)]

/-- Arboricity at most `a`: the edges are covered by `a` forests. -/
def ArbLE (a : ℕ) (R : Rep) : Prop :=
  ∃ F : Fin a → SimpleGraph ℕ, (∀ i, (F i).IsAcyclic) ∧
    ∀ u v, v ∈ R.nbr u → ∃ i, (F i).Adj u v

section Arb

variable {m r n : ℕ} (enc : Vx m r ≃ Fin n)

def rkV : Vx m r → ℕ
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl (_, false)) => 1
  | Sum.inr (Sum.inl (_, true)) => 2
  | Sum.inr (Sum.inr _) => 0

def parV (s : Bool) : Vx m r → Vx m r
  | Sum.inr (Sum.inl (e, false)) => if s then hub (true, e.2) else hub (false, e.1)
  | Sum.inr (Sum.inl (e, true)) => wv e
  | a => a

def rk (v : ℕ) : ℕ := (dec enc v).elim 0 rkV

def par (s : Bool) (v : ℕ) : ℕ := (dec enc v).elim 0 fun a => nm enc (parV s a)

theorem G_arb (hn : 0 < n) (x : Fin m × Fin m → ZMod 2) : ArbLE 2 (G enc hn x) := by
  refine ⟨fun i => forest (par enc (decide (i = 1))) (rk enc), fun i => forest_acyclic _ _, ?_⟩
  have hedge : ∀ (e : Fin m × Fin m) (b : Vx m r), b ∈ nb x (wv e) →
      ∃ i : Fin 2, (forest (par enc (decide (i = 1))) (rk enc)).Adj (nm enc (wv e)) (nm enc b) := by
    intro e b hb
    rcases mem_nb_w.1 hb with rfl | rfl | ⟨-, rfl⟩
    · exact ⟨0, Or.inl (by simp [par, rk, dec_nm, parV, rkV])⟩
    · exact ⟨1, Or.inl (by simp [par, rk, dec_nm, parV, rkV])⟩
    · exact ⟨0, Or.inr (by simp [par, rk, dec_nm, parV, rkV])⟩
  intro u v huv
  obtain ⟨a, b, rfl, rfl, hab⟩ := (mem_lst enc).1 huv
  rcases a with h' | ⟨e, _ | _⟩ | i
  · obtain ⟨j, rfl⟩ := mem_nb_hub.1 hab
    obtain ⟨i, hi⟩ := hedge _ _ (nb_symm hab)
    exact ⟨i, hi.symm⟩
  · exact hedge e b hab
  · obtain ⟨-, rfl⟩ := mem_nb_p.1 hab
    obtain ⟨i, hi⟩ := hedge _ _ (nb_symm hab)
    exact ⟨i, hi.symm⟩
  · simp [nb] at hab

end Arb

/-! ### Testers: the two models -/

open Tester

/-- The tester only queries vertices that it has sampled or received as an answer. -/
def Tester.Local : Finset ℕ → Tester → Prop
  | _, out _ => True
  | S, coin _ l r => Tester.Local S l ∧ Tester.Local S r
  | S, samp k => ∀ v, Tester.Local (insert v S) (k v)
  | S, nbrQ v _ k => v ∈ S ∧ ∀ a, Tester.Local (S ∪ a.toFinset) (k a)
  | S, adjQ u v k => u ∈ S ∧ v ∈ S ∧ ∀ b, Tester.Local S (k b)
  | S, degQ v k => v ∈ S ∧ ∀ a, Tester.Local S (k a)

/-- The tester uses only the queries of the bounded-degree model: `g(v, j)` with `j < d`. -/
def Tester.InBounded (d : ℕ) : Tester → Prop
  | out _ => True
  | coin _ l r => Tester.InBounded d l ∧ Tester.InBounded d r
  | samp k => ∀ v, Tester.InBounded d (k v)
  | nbrQ _ j k => j < d ∧ ∀ a, Tester.InBounded d (k a)
  | adjQ _ _ _ => False
  | degQ _ _ => False

/-- `ε`-far in the general graph model. -/
def FarGen (ε : ℝ) (P : Rep → Prop) (R : Rep) : Prop :=
  ∀ R' : Rep, R'.V = R.V → P R' →
    ε * (max (R.E.card : ℝ) R'.E.card + R.V.card) < ((symmDiff R.E R'.E).card : ℝ)

/-- `ε`-far in the bounded-degree model with degree bound `d`. -/
def FarB (d : ℕ) (ε : ℝ) (P : Rep → Prop) (R : Rep) : Prop :=
  ∀ R' : Rep, R'.V = R.V → R'.MaxDeg d → P R' →
    ε * (d * R.V.card) <
      (((R.V ×ˢ range d).filter fun q => (R.nbr q.1)[q.2]? ≠ (R'.nbr q.1)[q.2]?).card : ℝ)

/-- `T` is an `ε`-tester for `P` in the general graph model on `n`-vertex graphs, under a promise.
The vertex set is even known to be `{0, …, n-1}`. -/
def TestsGen (ε : ℝ) (P promise : Rep → Prop) (n : ℕ) (T : Tester) : Prop :=
  ∀ R : Rep, R.V = range n → promise R →
    (P R → 2 / 3 ≤ acc R T) ∧ (FarGen ε P R → acc R T ≤ 1 / 3)

/-- `T` is an `ε`-tester for `P` in the bounded-degree model, for all vertex counts in `N`:
`N = univ` is the size-oblivious version, `N = {n}` the standard one. -/
def TestsB (d : ℕ) (ε : ℝ) (P : Rep → Prop) (N : Set ℕ) (T : Tester) : Prop :=
  ∀ R : Rep, R.V.card ∈ N → R.MaxDeg d →
    (P R → 2 / 3 ≤ acc R T) ∧ (FarB d ε P R → acc R T ≤ 1 / 3)

theorem testsB_congr {d : ℕ} {P Q : Rep → Prop} (h : ∀ R : Rep, R.MaxDeg d → (P R ↔ Q R))
    (ε : ℝ) (N : Set ℕ) (T : Tester) : TestsB d ε P N T ↔ TestsB d ε Q N T := by
  have hfar : ∀ R, FarB d ε P R ↔ FarB d ε Q R := fun R =>
    forall_congr' fun R' => forall_congr' fun _ => forall_congr' fun hd => by rw [h R' hd]
  unfold TestsB
  refine forall_congr' fun R => forall_congr' fun _ => forall_congr' fun hd => ?_
  rw [h R hd, hfar R]

theorem acc_mem (R : Rep) (T : Tester) : 0 ≤ acc R T ∧ acc R T ≤ 1 := by
  induction T with
  | out b => cases b <;> simp [acc]
  | coin p l r ihl ihr =>
    have h1 := p.2.1
    have h2 := p.2.2
    simp only [acc]
    constructor <;> nlinarith
  | samp k ih =>
    have hV : (0 : ℝ) < R.V.card := by exact_mod_cast R.nonempty.card_pos
    simp only [acc]
    refine ⟨div_nonneg (Finset.sum_nonneg fun v _ => (ih v).1) hV.le, (div_le_one hV).2 ?_⟩
    calc ∑ v ∈ R.V, acc R (k v) ≤ ∑ v ∈ R.V, (1 : ℝ) := Finset.sum_le_sum fun v _ => (ih v).2
      _ = R.V.card := by simp
  | nbrQ v j k ih => exact ih _
  | adjQ u v k ih => exact ih _
  | degQ v k ih => exact ih _

/-! ### Isomorphism -/

theorem Iso.refl' {R R' : Rep} (hV : R.V = R'.V) (h : ∀ u v, v ∈ R.nbr u ↔ v ∈ R'.nbr u) :
    Iso R R' :=
  ⟨Equiv.refl ℕ, fun v => by rw [hV]; rfl, fun u v => h u v⟩

theorem Iso.symm {R R' : Rep} : Iso R R' → Iso R' R := by
  rintro ⟨σ, hV, h⟩
  refine ⟨σ.symm, fun v => ?_, fun u v => ?_⟩
  · rw [hV, σ.apply_symm_apply]
  · rw [h, σ.apply_symm_apply, σ.apply_symm_apply]

theorem Iso.trans {R R' R'' : Rep} : Iso R R' → Iso R' R'' → Iso R R'' := by
  rintro ⟨σ, hV, h⟩ ⟨τ, hV', h'⟩
  refine ⟨σ.trans τ, fun v => ?_, fun u v => ?_⟩
  · rw [hV, hV']; rfl
  · rw [h, h']; rfl

theorem Iso.card_le {R R' : Rep} : Iso R R' → R.V.card ≤ R'.V.card := by
  rintro ⟨σ, hV, -⟩
  exact Finset.card_le_card_of_injOn σ (fun v hv => Finset.mem_coe.2 ((hV v).1 hv))
    σ.injective.injOn

theorem Iso.card_eq {R R' : Rep} (h : Iso R R') : R.V.card = R'.V.card :=
  le_antisymm h.card_le h.symm.card_le

theorem Iso.maxDeg {R R' : Rep} {d : ℕ} (h : Iso R R') (hd : R'.MaxDeg d) : R.MaxDeg d := by
  obtain ⟨σ, -, h⟩ := h
  intro v
  have hsub : (R.nbr v).map σ ⊆ R'.nbr (σ v) := by
    intro w hw
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hw
    exact (h v u).1 hu
  have h2 := (((R.nodup v).map σ.injective).subperm hsub).length_le
  rw [List.length_map] at h2
  exact h2.trans (hd _)

/-! ### Parameters -/

def ell (n : ℕ) : ℕ := Nat.sqrt (n / 144)

theorem ell_sq (n : ℕ) : 144 * (ell n * ell n) ≤ n := by
  have := Nat.sqrt_le (n / 144)
  have h2 : 144 * (n / 144) ≤ n := Nat.mul_div_le n 144
  unfold ell
  omega

theorem lt_ell (n : ℕ) : n < 144 * ((ell n + 1) * (ell n + 1)) := by
  have := Nat.lt_succ_sqrt (n / 144)
  simp only [Nat.succ_eq_add_one] at this
  unfold ell
  omega

theorem le_ell {n a : ℕ} (h : 144 * (a * a) ≤ n) : a ≤ ell n := by
  unfold ell
  rw [Nat.le_sqrt]
  omega

theorem card_Vx (n : ℕ) : Fintype.card (Vx (8 * ell n)
    (n - (2 * (8 * ell n) + 8 * ell n * (8 * ell n) * 2))) = n := by
  have h1 := ell_sq n
  have h2 : ell n ≤ ell n * ell n := Nat.le_mul_self _
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  have h3 : 8 * ell n * (8 * ell n) * 2 = 128 * (ell n * ell n) := by ring
  omega

noncomputable def encN (n : ℕ) : Vx (8 * ell n)
    (n - (2 * (8 * ell n) + 8 * ell n * (8 * ell n) * 2)) ≃ Fin n :=
  Fintype.equivFinOfCardEq (card_Vx n)

theorem pow_bound : (9 : ℕ) ^ 64 ≤ 2 ^ 203 := by norm_num

theorem code_exists (l : ℕ) (hl : 1 ≤ l) :
    ∃ a : Fin (8 * l) × Fin (8 * l) → Fin (16 * (l * l)) → ZMod 2,
      ∀ S : Finset (Fin (8 * l) × Fin (8 * l)), S.Nonempty → S.card ≤ l * l → ∑ e ∈ S, a e ≠ 0 := by
  refine exists_code _ _ ?_
  have hN : Fintype.card (Fin (8 * l) × Fin (8 * l)) = 64 * (l * l) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    ring
  have hpos : l * l ≠ 0 := by positivity
  rw [hN, show 64 * (l * l) - l * l = 63 * (l * l) by omega, pow_mul 9, pow_mul 2, pow_mul 8, ← mul_pow]
  exact Nat.pow_lt_pow_left (lt_of_le_of_lt pow_bound (by norm_num)) hpos

/-- Generators of the code of block length `(8l)²`. -/
noncomputable def gen (l : ℕ) : Fin (8 * l) × Fin (8 * l) → Fin (16 * (l * l)) → ZMod 2 :=
  if h : 1 ≤ l then Classical.choose (code_exists l h) else 0

theorem gen_spec {l : ℕ} (hl : 1 ≤ l) (S : Finset (Fin (8 * l) × Fin (8 * l))) (hS : S.Nonempty)
    (hc : S.card ≤ l * l) : ∑ e ∈ S, gen l e ≠ 0 := by
  unfold gen
  rw [dite_eq_left hl]
  exact Classical.choose_spec (code_exists l hl) S hS hc

/-- Codewords. -/
noncomputable def word (l : ℕ) (u : Fin (16 * (l * l)) → ZMod 2) (e : Fin (8 * l) × Fin (8 * l)) :
    ZMod 2 := ∑ i, u i * gen l e i

/-- Isomorphic to the graph of a codeword. -/
def HardN (n : ℕ) (R : Rep) : Prop :=
  ∃ (hn : 0 < n) (u : Fin (16 * (ell n * ell n)) → ZMod 2),
    Iso R (G (encN n) hn (word (ell n) u))

/-- The property of the main theorem. -/
def Mix (n₀ : ℕ) (P₀ : Rep → Prop) (R : Rep) : Prop :=
  if R.V.card < n₀ then P₀ R
  else (P₀ R ∧ R.MaxDeg (4 * ell R.V.card)) ∨ HardN R.V.card R

theorem mix_invariant (n₀ : ℕ) {P₀ : Rep → Prop} (h₀ : Invariant P₀) : Invariant (Mix n₀ P₀) := by
  have key : ∀ R R', Iso R R' → Mix n₀ P₀ R → Mix n₀ P₀ R' := by
    intro R R' h hR
    unfold Mix at hR ⊢
    rw [← h.card_eq]
    split_ifs at hR ⊢ with hc
    · exact (h₀ R R' h).1 hR
    · rcases hR with ⟨h1, h2⟩ | ⟨hn, u, h1⟩
      · exact Or.inl ⟨(h₀ R R' h).1 h1, h.symm.maxDeg h2⟩
      · exact Or.inr ⟨hn, u, h.symm.trans h1⟩
  exact fun R R' h => ⟨key R R' h, key R' R h.symm⟩

theorem hardN_not_maxDeg {n d : ℕ} {R : Rep} (h : HardN n R) (h1 : 1 ≤ ell n)
    (hd : d ≤ 4 * ell n) : ¬R.MaxDeg d := by
  obtain ⟨hn, u, hiso⟩ := h
  intro hR
  have h2 := hiso.symm.maxDeg hR
  have h3 := h2 (nm (encN n) (hub (false, ⟨0, by omega⟩)))
  simp only [G, lst, dec_nm, Option.elim_some, List.length_map, nb, List.length_finRange] at h3
  omega

theorem mix_agree {n₀ d : ℕ} {P₀ : Rep → Prop} {R : Rep}
    (h : n₀ ≤ R.V.card → 1 ≤ ell R.V.card ∧ d ≤ 4 * ell R.V.card) (hR : R.MaxDeg d) :
    Mix n₀ P₀ R ↔ P₀ R := by
  unfold Mix
  split_ifs with hc
  · rfl
  · obtain ⟨h1, h2⟩ := h (not_lt.1 hc)
    constructor
    · rintro (h3 | h3)
      · exact h3.1
      · exact absurd hR (hardN_not_maxDeg h3 h1 h2)
    · exact fun h3 => Or.inl ⟨h3, fun v => (hR v).trans h2⟩

/-! ### The lower bound -/

theorem sixteen_mul_le (l : ℕ) (h : 7 ≤ l) : 16 * l ≤ 2 ^ l := by
  induction l, h using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ]
    omega

/-- Words that are within Hamming distance `6 l²` of some decoding of some codeword. -/
noncomputable def Bad (l : ℕ) : Finset (Fin (8 * l) × Fin (8 * l) → ZMod 2) :=
  (univ : Finset ((Fin (16 * (l * l)) → ZMod 2) × (Bool × Fin (8 * l) → Bool × Fin (8 * l)))).biUnion
    fun q => univ.filter fun x =>
      (univ.filter fun e => x e ≠ decode q.2 (word l q.1) e).card ≤ 6 * (l * l)

theorem bad_card (l : ℕ) (hl : 7 ≤ l) : 3 * (Bad l).card < 2 ^ (64 * (l * l)) := by
  have hN : Fintype.card (Fin (8 * l) × Fin (8 * l)) = 64 * (l * l) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    ring
  set B : ℕ := 8 ^ (58 * (l * l)) with hB
  have hBpos : 0 < B := by positivity
  have h1 : (Bad l).card * B ≤ (2 ^ (16 * (l * l)) * (16 * l) ^ (16 * l)) * 9 ^ (64 * (l * l)) := by
    calc (Bad l).card * B
        ≤ (∑ q : (Fin (16 * (l * l)) → ZMod 2) × (Bool × Fin (8 * l) → Bool × Fin (8 * l)),
            ((univ : Finset (Fin (8 * l) × Fin (8 * l) → ZMod 2)).filter fun x =>
              (univ.filter fun e => x e ≠ decode q.2 (word l q.1) e).card ≤ 6 * (l * l)).card) * B :=
          Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ ≤ ∑ q : (Fin (16 * (l * l)) → ZMod 2) × (Bool × Fin (8 * l) → Bool × Fin (8 * l)),
            9 ^ (64 * (l * l)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun q _ => ?_
          have := ball_card (decode q.2 (word l q.1)) (6 * (l * l))
          rwa [hN, show 64 * (l * l) - 6 * (l * l) = 58 * (l * l) by omega] at this
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_prod, Fintype.card_fun,
            Fintype.card_fun, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin,
            ZMod.card, show 2 * (8 * l) = 16 * l by ring]
  have h2 : (16 * l) ^ (16 * l) ≤ 2 ^ (16 * (l * l)) := by
    calc (16 * l) ^ (16 * l) ≤ (2 ^ l) ^ (16 * l) := Nat.pow_le_pow_left (sixteen_mul_le l hl) _
      _ = 2 ^ (16 * (l * l)) := by rw [← pow_mul]; congr 1; ring
  have h3 : (9 : ℕ) ^ (64 * (l * l)) ≤ 2 ^ (203 * (l * l)) := by
    rw [pow_mul, pow_mul 2]
    exact Nat.pow_le_pow_left pow_bound _
  have h4 : (Bad l).card * B ≤ 2 ^ (235 * (l * l)) := by
    refine h1.trans ((Nat.mul_le_mul (Nat.mul_le_mul_left _ h2) h3).trans (le_of_eq ?_))
    rw [← pow_add, ← pow_add]
    congr 1
    ring
  have h5 : 2 ^ (64 * (l * l)) * B = 2 ^ (3 * (l * l)) * 2 ^ (235 * (l * l)) := by
    rw [hB, show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul, ← pow_add, ← pow_add]
    congr 1
    ring
  have h6 : 3 < 2 ^ (3 * (l * l)) := by
    calc 3 < 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (3 * (l * l)) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  refine lt_of_mul_lt_mul_right (a := B) ?_ (Nat.zero_le _)
  rw [h5, mul_assoc]
  calc 3 * ((Bad l).card * B) ≤ 3 * 2 ^ (235 * (l * l)) := Nat.mul_le_mul_left _ h4
    _ < 2 ^ (3 * (l * l)) * 2 ^ (235 * (l * l)) := Nat.mul_lt_mul_of_pos_right h6 (by positivity)

theorem n_le {n : ℕ} (hl : 7 ≤ ell n) : n ≤ 189 * (ell n * ell n) := by
  have := lt_ell n
  nlinarith

/-- A word whose graph is not `1/400`-far from the property is bad. -/
theorem notFar_bad {n n₀ : ℕ} {P₀ : Rep → Prop} (hl : 7 ≤ ell n) (hn₀ : n₀ ≤ n) (hn : 0 < n)
    (x : Fin (8 * ell n) × Fin (8 * ell n) → ZMod 2)
    (h : ¬FarGen (1 / 400) (Mix n₀ P₀) (G (encN n) hn x)) : x ∈ Bad (ell n) := by
  unfold FarGen at h
  push Not at h
  obtain ⟨R', hV, hP, hle⟩ := h
  have hV' : R'.V = range n := hV
  have hcard : R'.V.card = n := by rw [hV', Finset.card_range]
  set D := symmDiff (G (encN n) hn x).E R'.E with hD
  have hE : (G (encN n) hn x).E.card ≤ 192 * (ell n * ell n) :=
    (G_E_card (encN n) hn x).trans (le_of_eq (by ring))
  have hE' : R'.E.card ≤ (G (encN n) hn x).E.card + D.card := by
    refine le_trans (Finset.card_le_card fun q hq => ?_) (Finset.card_union_le _ _)
    by_cases hq' : q ∈ (G (encN n) hn x).E
    · exact Finset.mem_union_left _ hq'
    · exact Finset.mem_union_right _ (Finset.mem_symmDiff.2 (Or.inr ⟨hq, hq'⟩))
  have hVc : ((G (encN n) hn x).V.card : ℝ) ≤ 189 * (ell n * ell n : ℕ) := by
    have : (G (encN n) hn x).V.card = n := Finset.card_range n
    rw [this]
    exact_mod_cast n_le hl
  have hDle : D.card ≤ ell n * ell n := by
    have h1 : max ((G (encN n) hn x).E.card : ℝ) R'.E.card ≤
        192 * (ell n * ell n : ℕ) + D.card := by
      refine max_le ?_ ?_
      · have : ((G (encN n) hn x).E.card : ℝ) ≤ 192 * (ell n * ell n : ℕ) := by exact_mod_cast hE
        have : (0 : ℝ) ≤ D.card := Nat.cast_nonneg _
        linarith
      · have : (R'.E.card : ℝ) ≤ 192 * (ell n * ell n : ℕ) + D.card := by
          exact_mod_cast hE'.trans (Nat.add_le_add_right hE _)
        exact this
    have h2 : (D.card : ℝ) ≤ (ell n * ell n : ℕ) := by
      have h3 : (0 : ℝ) ≤ (ell n * ell n : ℕ) := Nat.cast_nonneg _
      linarith
    exact_mod_cast h2
  unfold Mix at hP
  rw [hcard, ite_eq_right (not_lt.2 hn₀)] at hP
  rcases hP with ⟨-, hdeg⟩ | ⟨hn', u, hiso⟩
  · exfalso
    have h1 : _ ≤ D.card := hub_count (encN n) hn x R' univ (4 * ell n) fun h _ => hdeg _
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
      show 8 * ell n - 4 * ell n = 4 * ell n by omega] at h1
    have h2 : 2 * (8 * ell n) * (4 * ell n) = 64 * (ell n * ell n) := by ring
    have h3 : 0 < ell n * ell n := by positivity
    rw [h2] at h1
    omega
  · obtain ⟨ρ, hρ⟩ := decode_bad (encN n) hn (by omega) x (word (ell n) u) R' hiso hV'
    refine Finset.mem_biUnion.2 ⟨(u, ρ), Finset.mem_univ _, Finset.mem_filter.2
      ⟨Finset.mem_univ _, hρ.trans (Nat.mul_le_mul_left 6 hDle)⟩⟩

/-- The lower bound: `n/189` queries, with vertex samples free of charge. -/
theorem lower_bound {n n₀ : ℕ} {P₀ : Rep → Prop} (hl : 7 ≤ ell n) (hn₀ : n₀ ≤ n) (T : Tester)
    (hT : TestsGen (1 / 400) (Mix n₀ P₀) (ArbLE 2) n T) :
    ∃ R : Rep, R.V = range n ∧ ArbLE 2 R ∧ n ≤ 189 * cost 0 R T := by
  have hn : 0 < n := by
    have := ell_sq n
    nlinarith
  by_contra hno
  push Not at hno
  set l := ell n with hl'
  set Γ := G (encN n) hn with hΓ
  have hcost : ∀ x, cost 0 (Γ x) T ≤ l * l := by
    intro x
    have h1 := hno (Γ x) rfl (G_arb (encN n) hn x)
    have h2 : n ≤ 189 * (l * l) := n_le hl
    omega
  -- uniform codewords against uniform words
  have hfool := fool Γ (range n) (fun _ => rfl)
    (fun v j => by
      obtain ⟨e, he⟩ := lst_one_bit (encN n) (by omega) v
      exact ⟨e, fun x y h => by rw [show (Γ x).nbr v = (Γ y).nbr v from he x y h]⟩)
    (fun u v => by
      obtain ⟨e, he⟩ := lst_one_bit (encN n) (by omega) u
      exact ⟨e, fun x y h => by rw [show (Γ x).nbr u = (Γ y).nbr u from he x y h]⟩)
    (fun v => by
      obtain ⟨e, he⟩ := lst_one_bit (encN n) (by omega) v
      exact ⟨e, fun x y h => by rw [show (Γ x).nbr v = (Γ y).nbr v from he x y h]⟩)
    (Sum.elim (word l) id)
    (Sum.elim (fun _ => ((2 : ℝ) ^ (16 * (l * l)))⁻¹) (fun _ => -((2 : ℝ) ^ (64 * (l * l)))⁻¹))
    (l * l)
    (fun S y hS => cyl_of_char _ _ (l * l) (fun W hW => by
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, id]
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      rcases W.eq_empty_or_nonempty with rfl | hne
      · simp only [Finset.sum_empty, sgn_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          mul_one, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, ZMod.card]
        rw [show 8 * l * (8 * l) = 64 * (l * l) by ring]
        push_cast
        rw [inv_mul_cancel₀ (by positivity), neg_mul, inv_mul_cancel₀ (by positivity)]
        ring
      · have hA : ∑ u : Fin (16 * (l * l)) → ZMod 2, sgn (∑ e ∈ W, word l u e) = 0 := by
          have h1 := gen_spec (by omega) W hne hW
          obtain ⟨i, hi⟩ := Function.ne_iff.1 h1
          refine char_sum_zero _ (Pi.single i 1) fun u => ?_
          have h2 : ∀ u : Fin (16 * (l * l)) → ZMod 2,
              ∑ e ∈ W, word l u e = ∑ i, u i * (∑ e ∈ W, gen l e) i := by
            intro u
            simp only [word]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_apply, Finset.mul_sum]
          have h3 : (∑ e ∈ W, gen l e) i = 1 := by
            rcases zmod2_cases ((∑ e ∈ W, gen l e) i) with h | h
            · exact absurd h hi
            · exact h
          rw [h2, h2]
          simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
          simp [h3]
        have hB : ∑ x : Fin (8 * l) × Fin (8 * l) → ZMod 2, sgn (∑ e ∈ W, x e) = 0 := by
          obtain ⟨e₀, he₀⟩ := hne
          refine char_sum_zero _ (Pi.single e₀ 1) fun x => ?_
          simp only [Pi.add_apply, Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_eq_single_of_mem e₀ he₀ fun e _ he => by simp [he]]
          simp
        rw [hA, hB]
        ring) S y hS)
    T ∅ 0 (l * l) (by simp) (fun x _ => hcost x)
  rw [Fintype.sum_sum_type] at hfool
  simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, ite_true, Sum.elim_inl,
    Sum.elim_inr, id] at hfool
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hfool
  -- codeword graphs are accepted
  have hyes : ∀ u, 2 / 3 ≤ acc (Γ (word l u)) T := by
    intro u
    refine (hT (Γ (word l u)) rfl (G_arb (encN n) hn _)).1 ?_
    have hc : (Γ (word l u)).V.card = n := Finset.card_range n
    unfold Mix
    rw [hc, ite_eq_right (not_lt.2 hn₀)]
    exact Or.inr ⟨hn, u, Iso.refl' rfl fun _ _ => Iff.rfl⟩
  have hnoacc : ∀ x, acc (Γ x) T ≤ 1 / 3 + (if x ∈ Bad l then 2 / 3 else 0) := by
    intro x
    split_ifs with hx
    · have := (acc_mem (Γ x) T).2
      linarith
    · rw [add_zero]
      exact (hT (Γ x) rfl (G_arb (encN n) hn x)).2
        (by_contra fun h => hx (notFar_bad hl hn₀ hn x h))
  have hsum1 : (2 : ℝ) ^ (16 * (l * l)) * (2 / 3) ≤ ∑ u, acc (Γ (word l u)) T := by
    calc (2 : ℝ) ^ (16 * (l * l)) * (2 / 3)
        = ∑ _u : Fin (16 * (l * l)) → ZMod 2, (2 / 3 : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card,
            nsmul_eq_mul]
          push_cast
          ring
      _ ≤ _ := Finset.sum_le_sum fun u _ => hyes u
  have hsum2 : ∑ x, acc (Γ x) T ≤ (2 : ℝ) ^ (64 * (l * l)) * (1 / 3) + (Bad l).card * (2 / 3) := by
    refine (Finset.sum_le_sum fun x _ => hnoacc x).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_prod, Fintype.card_fin, ZMod.card, nsmul_eq_mul, Finset.sum_ite_mem,
      Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, show 8 * l * (8 * l) = 64 * (l * l) by ring]
    push_cast
    ring
  have hbad : 3 * ((Bad l).card : ℝ) < (2 : ℝ) ^ (64 * (l * l)) := by
    exact_mod_cast bad_card l hl
  set A : ℝ := (2 : ℝ) ^ (16 * (l * l)) with hA
  set C : ℝ := (2 : ℝ) ^ (64 * (l * l)) with hC
  have hApos : 0 < A := by positivity
  have hCpos : 0 < C := by positivity
  have h1 : 2 / 3 ≤ A⁻¹ * ∑ u, acc (Γ (word l u)) T := by
    rw [inv_mul_eq_div, le_div_iff₀ hApos]
    linarith
  have h2 : C⁻¹ * ∑ x, acc (Γ x) T < 2 / 3 := by
    rw [inv_mul_eq_div, div_lt_iff₀ hCpos]
    linarith
  linarith

/-! ### Main theorem -/

/-- **No transfer.** For every isomorphism-invariant graph property `P₀` and degree bound `d` there
is an isomorphism-invariant property `P` that agrees with `P₀` on every graph of maximum degree
`≤ d` (hence has the same testers in the bounded-degree model), agrees with `P₀` on all sufficiently
large graphs of maximum degree `≤ d'` for every `d'`, and needs at least `n/189` queries in the
general graph model under the promise that the arboricity is at most `2`. -/
theorem no_transfer (d : ℕ) (P₀ : Rep → Prop) (h₀ : Invariant P₀) :
    ∃ P : Rep → Prop, Invariant P ∧
      (∀ R : Rep, R.MaxDeg d → (P R ↔ P₀ R)) ∧
      (∀ ε N T, TestsB d ε P N T ↔ TestsB d ε P₀ N T) ∧
      (∀ d', ∃ n₁, ∀ R : Rep, n₁ ≤ R.V.card → R.MaxDeg d' → (P R ↔ P₀ R)) ∧
      ∃ n₀, ∀ n, n₀ ≤ n → ∀ T, TestsGen (1 / 400) P (ArbLE 2) n T →
        ∃ R : Rep, R.V = range n ∧ ArbLE 2 R ∧ n ≤ 189 * cost 0 R T := by
  set n₀ := 144 * ((d + 7) * (d + 7)) with hn₀
  have hell : ∀ n, n₀ ≤ n → d + 7 ≤ ell n := fun n h => le_ell h
  have hagree : ∀ R : Rep, R.MaxDeg d → (Mix n₀ P₀ R ↔ P₀ R) := fun R hR =>
    mix_agree (fun h => by have := hell _ h; omega) hR
  refine ⟨Mix n₀ P₀, mix_invariant n₀ h₀, hagree, fun ε N T => testsB_congr hagree ε N T, ?_,
    n₀, ?_⟩
  · intro d'
    refine ⟨144 * ((d' + 7) * (d' + 7)), fun R hR hd => mix_agree (fun h => ?_) hd⟩
    have := le_ell hR
    omega
  · intro n hn T hT
    exact lower_bound (by have := hell n hn; omega) hn T hT

/-! ### Non-vacuity: testers for the general model exist -/

/-- Read the adjacency predicate on all pairs of a list, then decide. -/
def readAll : List (ℕ × ℕ) → Finset (ℕ × ℕ) → (Finset (ℕ × ℕ) → Bool) → Tester
  | [], S, K => out (K S)
  | p :: l, S, K => adjQ p.1 p.2 fun b => readAll l (if b then insert p S else S) K

theorem acc_readAll (R : Rep) (K : Finset (ℕ × ℕ) → Bool) (l : List (ℕ × ℕ)) :
    ∀ S, acc R (readAll l S K) =
      if K (S ∪ l.toFinset.filter fun p => p.2 ∈ R.nbr p.1) then 1 else 0 := by
  induction l with
  | nil => intro S; simp [readAll, acc]
  | cons p l ih =>
    intro S
    simp only [readAll, acc, ih, decide_eq_true_eq]
    congr 3
    rw [List.toFinset_cons, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.union_insert, Finset.insert_union]
    · rfl

/-- Every isomorphism-invariant property has an `ε`-tester in the general model on `n`-vertex graphs
(it reads the whole graph), so the hypothesis of the lower bound is satisfiable. -/
theorem exists_tester (P promise : Rep → Prop) (hP : Invariant P) (ε : ℝ) (hε : 0 ≤ ε) (n : ℕ) :
    ∃ T, TestsGen ε P promise n T := by
  classical
  let adj : Rep → Finset (ℕ × ℕ) := fun R =>
    ((range n ×ˢ range n).toList).toFinset.filter fun p => p.2 ∈ R.nbr p.1
  refine ⟨readAll (range n ×ˢ range n).toList ∅
    fun A => decide (∃ R : Rep, R.V = range n ∧ P R ∧ adj R = A), ?_⟩
  intro R hV _
  rw [acc_readAll, Finset.empty_union]
  have hiff : (∃ R' : Rep, R'.V = range n ∧ P R' ∧ adj R' = adj R) ↔ P R := by
    constructor
    · rintro ⟨R', hV', hP', hadj⟩
      refine (hP R' R (Iso.refl' (hV'.trans hV.symm) fun u v => ?_)).1 hP'
      have hmem : ∀ Q : Rep, Q.V = range n → (v ∈ Q.nbr u ↔ (u, v) ∈ adj Q) := by
        intro Q hQ
        simp only [adj, Finset.toList_toFinset, Finset.mem_filter, Finset.mem_product]
        constructor
        · intro h
          have h1 := Q.mem_V h
          have h2 := Q.mem_V (Q.symm h)
          rw [hQ] at h1 h2
          exact ⟨⟨h2, h1⟩, h⟩
        · exact fun h => h.2
      rw [hmem R' hV', hmem R hV, hadj]
    · exact fun h => ⟨R, hV, h, rfl⟩
  constructor
  · intro h
    rw [ite_eq_left (decide_eq_true (hiff.2 h))]
    norm_num
  · intro hfar
    rw [ite_eq_right]
    · norm_num
    · intro h
      have h1 := hfar R rfl (hiff.1 (of_decide_eq_true h))
      rw [symmDiff_self, Finset.bot_eq_empty, Finset.card_empty, Nat.cast_zero] at h1
      have : (0 : ℝ) ≤ ε * (max (R.E.card : ℝ) R.E.card + R.V.card) := by positivity
      linarith

/-! ### A concrete instance: `P₀` = "no edges", with bounded-degree query complexity `O(1/ε)` -/

def Edgeless (R : Rep) : Prop := ∀ v, R.nbr v = []

theorem edgeless_invariant : Invariant Edgeless := by
  have key : ∀ R R', Iso R R' → Edgeless R → Edgeless R' := by
    intro R R' h hR v
    have h1 := h.symm.maxDeg (d := 0) (fun v => by rw [hR v]; rfl) v
    exact List.length_eq_zero_iff.1 (Nat.le_zero.1 h1)
  exact fun R R' h => ⟨key R R' h, key R' R h.symm⟩

/-- Sample `s` vertices and query the first neighbour of each. -/
def sampler : ℕ → Tester
  | 0 => out true
  | s + 1 => samp fun v => nbrQ v 0 fun a => if a = none then sampler s else out false

theorem acc_sampler (R : Rep) (s : ℕ) : acc R (sampler s) =
    (((R.V.filter fun v => R.nbr v = []).card : ℝ) / R.V.card) ^ s := by
  induction s with
  | zero => simp [sampler, acc]
  | succ s ih =>
    have h1 : ∀ v, acc R (nbrQ v 0 fun a => if a = none then sampler s else out false) =
        if R.nbr v = [] then acc R (sampler s) else 0 := by
      intro v
      rcases h : R.nbr v with _ | ⟨a, l⟩ <;> simp [acc, h]
    simp only [sampler]
    rw [acc]
    simp only [h1]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ih, pow_succ]
    ring

theorem cost_sampler (R : Rep) (s : ℕ) : cost 1 R (sampler s) ≤ 2 * s := by
  induction s with
  | zero => simp [sampler, cost]
  | succ s ih =>
    simp only [sampler]
    rw [cost]
    have : (R.V.sup fun v => cost 1 R (nbrQ v 0 fun a => if a = none then sampler s else out false))
        ≤ 1 + 2 * s := by
      refine Finset.sup_le fun v _ => ?_
      rw [cost]
      split_ifs
      · omega
      · simp [cost]
    omega

theorem sampler_local (s : ℕ) : ∀ S, Tester.Local S (sampler s) := by
  induction s with
  | zero => intro S; simp [sampler, Tester.Local]
  | succ s ih =>
    intro S v
    refine ⟨Finset.mem_insert_self _ _, fun a => ?_⟩
    beta_reduce
    split_ifs
    · exact ih _
    · simp [Tester.Local]

theorem sampler_inBounded {d : ℕ} (hd : 1 ≤ d) (s : ℕ) : Tester.InBounded d (sampler s) := by
  induction s with
  | zero => simp [sampler, Tester.InBounded]
  | succ s ih =>
    intro v
    refine ⟨hd, fun a => ?_⟩
    beta_reduce
    split_ifs
    · exact ih
    · simp [Tester.InBounded]

def emptyRep (V : Finset ℕ) (hV : V.Nonempty) : Rep where
  V := V
  nbr _ := []
  nonempty := hV
  nodup _ := List.nodup_nil
  mem_V h := by simp at h
  symm h := by simp at h
  irrefl _ h := by simp at h

theorem sampler_tests {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    TestsB d ε Edgeless Set.univ (sampler ⌈2 / ε⌉₊) := by
  intro R _ hdeg
  have hV : (0 : ℝ) < R.V.card := by exact_mod_cast R.nonempty.card_pos
  rw [acc_sampler]
  constructor
  · intro h
    rw [Finset.filter_true_of_mem fun v _ => h v, div_self hV.ne', one_pow]
    norm_num
  · intro hfar
    set q : ℝ := ((R.V.filter fun v => R.nbr v = []).card : ℝ) / R.V.card with hq
    have hq0 : 0 ≤ q := by positivity
    have h1 := hfar (emptyRep R.V R.nonempty) rfl (fun v => Nat.zero_le _) (fun v => rfl)
    have h2 : ((R.V ×ˢ range d).filter fun p =>
        (R.nbr p.1)[p.2]? ≠ ((emptyRep R.V R.nonempty).nbr p.1)[p.2]?).card ≤
        (R.V.filter fun v => ¬R.nbr v = []).card * d := by
      rw [← Finset.card_range d, ← Finset.card_product, Finset.card_range]
      refine Finset.card_le_card fun p hp => ?_
      rw [Finset.mem_filter, Finset.mem_product] at hp
      refine Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨hp.1.1, fun h => hp.2 ?_⟩, hp.1.2⟩
      rw [h]
      rfl
    have h3 := Finset.card_filter_add_card_filter_not (s := R.V) fun v => R.nbr v = []
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    have h4 : ε * R.V.card < ((R.V.filter fun v => ¬R.nbr v = []).card : ℝ) := by
      have h5 : ε * (d * R.V.card) < ((R.V.filter fun v => ¬R.nbr v = []).card : ℝ) * d :=
        h1.trans_le (by exact_mod_cast h2)
      have h6 : d * (ε * R.V.card) < d * ((R.V.filter fun v => ¬R.nbr v = []).card : ℝ) := by
        linarith
      exact lt_of_mul_lt_mul_left h6 hd'.le
    have h5 : ((R.V.filter fun v => R.nbr v = []).card : ℝ) +
        ((R.V.filter fun v => ¬R.nbr v = []).card : ℝ) = R.V.card := by exact_mod_cast h3
    have hq1 : q ≤ 1 - ε := by
      rw [hq, div_le_iff₀ hV]
      linarith
    set s := ⌈2 / ε⌉₊ with hs
    have h6 : 2 ≤ s * ε := by
      have := Nat.le_ceil (2 / ε)
      rwa [div_le_iff₀ hε] at this
    have h7 : 1 + (s : ℝ) * ε ≤ (1 + ε) ^ s := one_add_mul_le_pow (by linarith) s
    have h8 : q ^ s * (1 + ε) ^ s ≤ 1 := by
      rw [← mul_pow]
      refine pow_le_one₀ (by positivity) ?_
      nlinarith
    have h9 : 0 ≤ q ^ s := pow_nonneg hq0 s
    nlinarith

/-- With no graph queries at all, a tester cannot tell two graphs on the same vertex set apart. -/
theorem acc_of_cost_zero {R R' : Rep} (hV : R.V = R'.V) (T : Tester) (h : cost 0 R T = 0) :
    acc R T = acc R' T := by
  induction T with
  | out b => rfl
  | coin p l r ihl ihr =>
    simp only [cost, Nat.max_eq_zero_iff] at h
    simp only [acc, ihl h.1, ihr h.2]
  | samp k ih =>
    simp only [cost, zero_add] at h
    simp only [acc, ← hV]
    congr 1
    refine Finset.sum_congr rfl fun v hv => ih v ?_
    have h1 := Finset.le_sup (f := fun v => cost 0 R (k v)) hv
    rw [h] at h1
    exact Nat.le_zero.1 h1
  | nbrQ v j k ih => simp [cost] at h
  | adjQ u v k ih => simp [cost] at h
  | degQ v k ih => simp [cost] at h

/-- A near-perfect matching on `{0, …, n-1}`. -/
def matching (n : ℕ) (hn : 0 < n) : Rep where
  V := range n
  nbr v := if v % 2 = 0 then (if v + 1 < n then [v + 1] else []) else
    (if v < n then [v - 1] else [])
  nonempty := ⟨0, Finset.mem_range.2 hn⟩
  nodup v := by split_ifs <;> simp
  mem_V {u v} h := by
    rw [Finset.mem_range]
    split_ifs at h <;> simp at h <;> omega
  symm {u v} h := by
    split_ifs at h with h1 h2 h2
    · simp only [List.mem_singleton] at h
      subst h
      rw [ite_eq_right (by omega), ite_eq_left h2]
      simp
    · simp at h
    · simp only [List.mem_singleton] at h
      subst h
      rw [ite_eq_left (by omega), ite_eq_left (by omega)]
      simp only [List.mem_singleton]
      omega
    · simp at h
  irrefl v h := by
    split_ifs at h <;> simp at h
    omega

/-- The property "no edges" is not trivial in the bounded-degree model: every tester, on every
number `n ≥ 2` of vertices, makes at least one query. So `Q(n, ε) > 0`. -/
theorem edgeless_needs_query {d n : ℕ} (hd : 1 ≤ d) (hn : 2 ≤ n) (T : Tester)
    (hT : TestsB d (1 / (3 * d)) Edgeless {n} T) :
    ∃ R : Rep, R.V.card = n ∧ R.MaxDeg d ∧ 1 ≤ cost 0 R T := by
  by_contra hno
  push Not at hno
  set R₀ := emptyRep (range n) ⟨0, Finset.mem_range.2 (by omega)⟩ with hR₀
  set R₁ := matching n (by omega) with hR₁
  have hd0 : R₀.MaxDeg d := fun v => Nat.zero_le _
  have hd1 : R₁.MaxDeg d := by
    intro v
    refine le_trans ?_ hd
    simp only [hR₁, matching]
    split_ifs <;> simp
  have hc0 : R₀.V.card = n := Finset.card_range n
  have hc1 : R₁.V.card = n := Finset.card_range n
  have hzero : cost 0 R₀ T = 0 := by
    have := hno R₀ hc0 hd0
    omega
  have heq := acc_of_cost_zero (R := R₀) (R' := R₁) rfl T hzero
  have hyes := (hT R₀ hc0 hd0).1 fun v => rfl
  have hfar : FarB d (1 / (3 * d)) Edgeless R₁ := by
    intro R' _ _ hE
    have h1 : n - 1 ≤ ((R₁.V ×ˢ range d).filter fun q =>
        (R₁.nbr q.1)[q.2]? ≠ (R'.nbr q.1)[q.2]?).card := by
      rw [← Finset.card_range (n - 1)]
      refine Finset.card_le_card_of_injOn (fun v => (v, 0)) ?_ fun a _ b _ h => by simpa using h
      intro v hv
      rw [Finset.coe_range, Set.mem_Iio] at hv
      have hvn : v < n := by omega
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_product.2
        ⟨Finset.mem_range.2 hvn, Finset.mem_range.2 hd⟩, ?_⟩)
      simp only [hE v, hR₁, matching]
      split_ifs <;> first | omega | simp
    have h2 : ((n - 1 : ℕ) : ℝ) = n - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have h3 : ((n - 1 : ℕ) : ℝ) ≤ (((R₁.V ×ˢ range d).filter fun q =>
        (R₁.nbr q.1)[q.2]? ≠ (R'.nbr q.1)[q.2]?).card : ℝ) := by exact_mod_cast h1
    have h4 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    refine lt_of_lt_of_le ?_ h3
    rw [hc1, h2, one_div, inv_mul_eq_div, div_lt_iff₀ (by positivity)]
    nlinarith
  have hrej := (hT R₁ hc1 hd1).2 hfar
  linarith

/-- **Counterexample to a transfer from bounded degree to bounded arboricity.** For every degree
bound `d ≥ 1` there is a graph property `P` such that

* in the bounded-degree model `P` has a size-oblivious tester that makes at most `2⌈2/ε⌉` queries
  (samples included), and every tester needs at least one query when `n ≥ 2`;
* in the general graph model, under the promise of arboricity `≤ 2`, every `1/400`-tester makes at
  least `n/189` neighbour, adjacency or degree queries, even if samples are free, the size is known, and the
  vertex set is known to be `{0, …, n-1}`; and such testers do exist. -/
theorem counterexample (d : ℕ) (hd : 1 ≤ d) :
    ∃ P : Rep → Prop, Invariant P ∧
      (∀ ε : ℝ, 0 < ε → ∃ T, Tester.InBounded d T ∧ Tester.Local ∅ T ∧ TestsB d ε P Set.univ T ∧
        ∀ R, cost 1 R T ≤ 2 * ⌈2 / ε⌉₊) ∧
      (∀ n, 2 ≤ n → ∀ T, TestsB d (1 / (3 * d)) P {n} T →
        ∃ R : Rep, R.V.card = n ∧ R.MaxDeg d ∧ 1 ≤ cost 0 R T) ∧
      (∀ n, ∃ T, TestsGen (1 / 400) P (ArbLE 2) n T) ∧
      ∃ n₀, ∀ n, n₀ ≤ n → ∀ T, TestsGen (1 / 400) P (ArbLE 2) n T →
        ∃ R : Rep, R.V = range n ∧ ArbLE 2 R ∧ n ≤ 189 * cost 0 R T := by
  obtain ⟨P, hinv, -, htest, -, hlow⟩ := no_transfer d Edgeless edgeless_invariant
  refine ⟨P, hinv, fun ε hε => ⟨sampler ⌈2 / ε⌉₊, sampler_inBounded hd _, sampler_local _ _,
    (htest _ _ _).2 (sampler_tests hd hε), fun R => cost_sampler R _⟩,
    fun n hn T hT => edgeless_needs_query hd hn T ((htest _ _ _).1 hT),
    fun n => exists_tester P _ hinv _ (by norm_num) n, hlow⟩

end PT
