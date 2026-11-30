import Mathlib

/-!
# The Dinitz–Garg–Goemans cost conjecture is false (MATH-10519)

Dinitz, Garg and Goemans (1999) proved that in a single-source unsplittable-flow instance,
any fractional flow `f` meeting the demands can be turned into an unsplittable flow `g`
(each commodity routed on one source–terminal path) with `g(a) ≤ f(a) + d_max` on every arc.
The *cost* version, conjectured by Goemans, asks in addition for `cost(g) ≤ cost(f)` when arcs
carry nonnegative costs.

Dmitry Rybin announced a counterexample in July 2026 (found with GPT-5.6 Pro); it was checked
in Isabelle/HOL in the AFP entry `Dinitz_Garg_Goemans_Counterexample` (Freitas Ramos, Hulak,
de Queiroz). This file is an independent Lean check of that instance, stated against the
conjecture for arbitrary finite digraphs, real demands, costs and flows.

Instance (vertices `S U V W T₁ T₂ T₃`, demands 15, 10, 15 at `T₁ T₂ T₃`):

| arc | S→T₁ | S→T₂ | S→U | U→V | U→T₃ | V→T₁ | V→W | W→T₂ | W→T₃ |
|-----|------|------|-----|-----|------|------|-----|------|------|
| f   | 10   | 6    | 24  | 14  | 10   | 5    | 9   | 4    | 5    |
| cost| 2    | 3    | 0   | 0   | 2    | 0    | 0   | 0    | 0    |

`f` is a flow meeting the demands, of cost 58. Every unsplittable routing that keeps
`g(a) ≤ f(a) + 15` on every arc costs at least 60.
-/

namespace DGG

open Finset

variable {V A K : Type}

/-- `as` is a directed walk from `u` to `v` (arcs listed in order). -/
def IsPath (tail head : A → V) : V → List A → V → Prop
  | u, [], v => u = v
  | u, a :: as, v => tail a = u ∧ IsPath tail head (head a) as v

/-- Arc load of an unsplittable routing: commodity `k` puts its demand on every arc of `P k`. -/
def load [Fintype K] [DecidableEq A] (d : K → ℝ) (P : K → List A) (a : A) : ℝ :=
  ∑ k, if a ∈ P k then d k else 0

/-- `f` is a flow from `s` meeting the demands: net inflow at each vertex `v` equals the demand
of the terminals at `v`, minus the total demand if `v = s`. -/
def IsFlow [Fintype A] [Fintype K] [DecidableEq V] (tail head : A → V) (s : V) (t : K → V)
    (d : K → ℝ) (f : A → ℝ) : Prop :=
  (∀ a, 0 ≤ f a) ∧
  ∀ v, (∑ a, if head a = v then f a else 0) - (∑ a, if tail a = v then f a else 0) =
    (∑ k, if t k = v then d k else 0) - (if v = s then ∑ k, d k else 0)

/-- **The Dinitz–Garg–Goemans cost conjecture.** For every single-source instance with positive
demands and nonnegative arc costs and every fractional flow `f` meeting the demands, there is an
unsplittable routing `P` with `load P a ≤ f a + d_max` on every arc and cost at most the cost
of `f`. -/
def CostConjecture : Prop :=
  ∀ (V A K : Type) [Fintype A] [Fintype K] [DecidableEq V] [DecidableEq A]
    (tail head : A → V) (s : V) (t : K → V) (d : K → ℝ) (c : A → ℝ) (f : A → ℝ) (dmax : ℝ),
    (∀ k, 0 < d k) → (∀ a, 0 ≤ c a) → (∀ k, d k ≤ dmax) → (∃ k, d k = dmax) →
    IsFlow tail head s t d f →
    ∃ P : K → List A, (∀ k, IsPath tail head s (P k) (t k)) ∧
      (∀ a, load d P a ≤ f a + dmax) ∧ ∑ a, c a * load d P a ≤ ∑ a, c a * f a

/-! ## The instance

Vertices `Fin 7`: `0 = S, 1 = U, 2 = V, 3 = W, 4 = T₁, 5 = T₂, 6 = T₃`.
Arcs `Fin 9`: `S→T₁, S→T₂, S→U, U→V, U→T₃, V→T₁, V→W, W→T₂, W→T₃`. -/

def tl : Fin 9 → Fin 7 := ![0, 0, 0, 1, 1, 2, 2, 3, 3]
def hd : Fin 9 → Fin 7 := ![4, 5, 1, 2, 6, 4, 3, 5, 6]
def term : Fin 3 → Fin 7 := ![4, 5, 6]
def dem : Fin 3 → ℝ := ![15, 10, 15]
def cst : Fin 9 → ℝ := ![2, 3, 0, 0, 2, 0, 0, 0, 0]
def flw : Fin 9 → ℝ := ![10, 6, 24, 14, 10, 5, 9, 4, 5]

theorem flw_isFlow : IsFlow tl hd 0 term dem flw := by
  refine ⟨fun a => by fin_cases a <;> simp [flw], fun v => ?_⟩
  fin_cases v <;>
    simp [Fin.sum_univ_succ, tl, hd, term, dem, flw] <;> norm_num

theorem flw_cost : ∑ a, cst a * flw a = 58 := by
  simp [Fin.sum_univ_succ, cst, flw]; norm_num

/-! ## All paths -/

theorem path_terminal (x : Fin 7) (hx : x = 4 ∨ x = 5 ∨ x = 6) (as : List (Fin 9)) (v : Fin 7) :
    IsPath tl hd x as v → as = [] ∧ v = x := by
  cases as with
  | nil => intro h; exact ⟨rfl, h.symm⟩
  | cons a as =>
    rintro ⟨h, -⟩
    rcases hx with rfl | rfl | rfl <;> fin_cases a <;> simp [tl] at h

theorem path_W (as : List (Fin 9)) (v : Fin 7) (h : IsPath tl hd 3 as v) :
    (as = [] ∧ v = 3) ∨ (as = [7] ∧ v = 5) ∨ (as = [8] ∧ v = 6) := by
  cases as with
  | nil => exact Or.inl ⟨rfl, h.symm⟩
  | cons a as =>
    obtain ⟨ha, h⟩ := h
    fin_cases a <;> simp [tl] at ha
    · obtain ⟨rfl, rfl⟩ := path_terminal 5 (by simp) as v (by simpa [hd] using h); simp
    · obtain ⟨rfl, rfl⟩ := path_terminal 6 (by simp) as v (by simpa [hd] using h); simp

theorem path_V (as : List (Fin 9)) (v : Fin 7) (h : IsPath tl hd 2 as v) :
    (as = [] ∧ v = 2) ∨ (as = [5] ∧ v = 4) ∨ (as = [6] ∧ v = 3) ∨ (as = [6, 7] ∧ v = 5) ∨
      (as = [6, 8] ∧ v = 6) := by
  cases as with
  | nil => exact Or.inl ⟨rfl, h.symm⟩
  | cons a as =>
    obtain ⟨ha, h⟩ := h
    fin_cases a <;> simp [tl] at ha
    · obtain ⟨rfl, rfl⟩ := path_terminal 4 (by simp) as v (by simpa [hd] using h); simp
    · rcases path_W as v (by simpa [hd] using h) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp

theorem path_U (as : List (Fin 9)) (v : Fin 7) (h : IsPath tl hd 1 as v) :
    (as = [] ∧ v = 1) ∨ (as = [3] ∧ v = 2) ∨ (as = [4] ∧ v = 6) ∨ (as = [3, 5] ∧ v = 4) ∨
      (as = [3, 6] ∧ v = 3) ∨ (as = [3, 6, 7] ∧ v = 5) ∨ (as = [3, 6, 8] ∧ v = 6) := by
  cases as with
  | nil => exact Or.inl ⟨rfl, h.symm⟩
  | cons a as =>
    obtain ⟨ha, h⟩ := h
    fin_cases a <;> simp [tl] at ha
    · rcases path_V as v (by simpa [hd] using h) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · obtain ⟨rfl, rfl⟩ := path_terminal 6 (by simp) as v (by simpa [hd] using h); simp

/-- Each commodity has exactly two source–terminal paths: a direct "paid" one and a "free" one
through `U V (W)`. -/
theorem path_S (k : Fin 3) (as : List (Fin 9)) (h : IsPath tl hd 0 as (term k)) :
    as = ![[0], [1], [2, 4]] k ∨ as = ![[2, 3, 5], [2, 3, 6, 7], [2, 3, 6, 8]] k := by
  cases as with
  | nil => fin_cases k <;> simp [IsPath, term] at h
  | cons a as =>
    obtain ⟨ha, h⟩ := h
    fin_cases a <;> simp [tl] at ha
    · obtain ⟨rfl, hv⟩ := path_terminal 4 (by simp) as _ (by simpa [hd] using h)
      fin_cases k <;> simp [term] at hv ⊢
    · obtain ⟨rfl, hv⟩ := path_terminal 5 (by simp) as _ (by simpa [hd] using h)
      fin_cases k <;> simp [term] at hv ⊢
    · rcases path_U as _ (by simpa [hd] using h) with
        ⟨rfl, hv⟩ | ⟨rfl, hv⟩ | ⟨rfl, hv⟩ | ⟨rfl, hv⟩ | ⟨rfl, hv⟩ | ⟨rfl, hv⟩ | ⟨rfl, hv⟩ <;>
        fin_cases k <;> simp [term] at hv ⊢

/-! ## No bounded unsplittable routing is cheap enough -/

theorem no_rounding (P : Fin 3 → List (Fin 9)) (hP : ∀ k, IsPath tl hd 0 (P k) (term k))
    (hb : ∀ a, load dem P a ≤ flw a + 15) : 58 < ∑ a, cst a * load dem P a := by
  have h0 := path_S 0 (P 0) (hP 0)
  have h1 := path_S 1 (P 1) (hP 1)
  have h2 := path_S 2 (P 2) (hP 2)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
  have hb2 := hb 2
  have hb3 := hb 3
  have hb5 := hb 5
  have hb6 := hb 6
  have hb7 := hb 7
  have hb8 := hb 8
  simp only [load, Fin.sum_univ_three] at hb2 hb3 hb5 hb6 hb7 hb8 ⊢
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at *
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    simp [h0, h1, h2, dem, cst, flw] at hb2 hb3 hb5 hb6 hb7 hb8 ⊢
  all_goals norm_num at *

/-- **Answer to MATH-10519.** The Dinitz–Garg–Goemans cost conjecture is false. -/
theorem cost_conjecture_false : ¬ CostConjecture := by
  intro h
  obtain ⟨P, hP, hb, hc⟩ := h (Fin 7) (Fin 9) (Fin 3) tl hd 0 term dem cst flw 15
    (fun k => by fin_cases k <;> simp [dem])
    (fun a => by fin_cases a <;> simp [cst])
    (fun k => by fin_cases k <;> simp [dem]; norm_num)
    ⟨0, by simp [dem]⟩ flw_isFlow
  have := no_rounding P hP hb
  rw [flw_cost] at hc
  linarith

end DGG
