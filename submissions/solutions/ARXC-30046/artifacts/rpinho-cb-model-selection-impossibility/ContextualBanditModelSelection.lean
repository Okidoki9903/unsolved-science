/-
Formal Resolution of ARXC-30046 (arXiv:2006.10940v1):
"Open Problem: Model Selection for Contextual Bandits"
by Dylan J. Foster, Akshay Krishnamurthy, and Haipeng Luo (COLT 2020).

Prior-Art Attribution:
  The mathematical negative resolution of Open Problems 1a, 1b, and 2 of Foster, Krishnamurthy,
  & Luo (2020) was established by Teodor Vanislavov Marinov and Julian Zimmert,
  "The Pareto Frontier of Model Selection for General Contextual Bandits"
  (NeurIPS 2021, arXiv:2110.13282, Theorem 5 and Corollary 1).

Summary of Formalized Results (Lean 4.36.0 + Mathlib, zero `sorry`, standard axioms only):
  1. Verbatim formalization of the COLT 2020 contextual bandit model selection problem in the
     stochastic realizable (well-specified) setting with losses in `[0, 1]`, arbitrary finite
     context spaces, nested regression function classes `F_1 ⊂ F_2 ⊂ ... ⊂ F_M` and induced
     greedy policy classes `Pi_1 ⊂ Pi_2 ⊂ ... ⊂ Pi_M`, and completely general randomized
     online contextual bandit algorithms (both proper and improper, with arbitrary internal
     randomness and full chronological observation history).
  2. Self-contained finite-combinatorial proof replacing Marinov & Zimmert's Berry-Esseen
     normal-approximation argument with an exact Ingster chi-squared identity
       `∑ ws, (Q̄_M(ws) / U(ws) - 1)^2 * U(ws) = ((5/4)^|M| - 1) / k`
     and an involution-pairing subset factorization over unrevealed rounds.
  3. Complete machine-checked negative resolution of:
       - Open Problem 2 (`open_problem_2_impossible`) for ALL `α ∈ [1/2, 1)`,
       - Open Problem 1b, item 2 (`open_problem_1b_item2_impossible`) for ALL `α ∈ [1/2, 1)`,
       - Open Problem 1b, item 1 (`open_problem_1b_item1_impossible`),
       - Open Problem 1a (`open_problem_1a_impossible`).
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

open scoped BigOperators

namespace ContextualBanditModelSelection

noncomputable section

/-! ## Section 1: General Contextual Bandit Model Selection Framework (arXiv:2006.10940v1) -/

/-- Exact finite probability mass function over a finite sample space `Ω`. -/
structure FinitePMF (Ω : Type*) [Fintype Ω] where
  prob : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ prob ω
  sum_eq_one : ∑ ω : Ω, prob ω = 1

/-- Independent `T`-round product probability of a trajectory `ωs : Fin T → Ω`. -/
def trajProb {Ω : Type*} [Fintype Ω] (P : FinitePMF Ω) {T : ℕ} (ωs : Fin T → Ω) : ℝ :=
  ∏ t : Fin T, P.prob (ωs t)

lemma trajProb_nonneg {Ω : Type*} [Fintype Ω] (P : FinitePMF Ω) {T : ℕ} (ωs : Fin T → Ω) :
    0 ≤ trajProb P ωs :=
  Finset.prod_nonneg (fun t _ => P.nonneg (ωs t))

lemma sum_trajProb_eq_one {Ω : Type*} [Fintype Ω] (P : FinitePMF Ω) (T : ℕ) :
    ∑ ωs : Fin T → Ω, trajProb P ωs = 1 := by
  unfold trajProb
  rw [← Fintype.prod_sum]
  simp [P.sum_eq_one]

/-- Decomposition of `Fin (T + 1) → α` into head `ω0 : α` and tail `ω_tail : Fin T → α`. -/
def finConsEquiv (α : Type*) (T : ℕ) : (α × (Fin T → α)) ≃ (Fin (T + 1) → α) where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, Fin.tail f)
  left_inv p := by
    rcases p with ⟨x, xs⟩
    simp
  right_inv f := by
    ext i
    cases i using Fin.cases <;> simp [Fin.tail]

lemma trajProb_cons {Ω : Type*} [Fintype Ω] (P : FinitePMF Ω) {T : ℕ}
    (ω0 : Ω) (ωs : Fin T → Ω) :
    trajProb P (Fin.cons ω0 ωs) = P.prob ω0 * trajProb P ωs := by
  unfold trajProb
  rw [Fin.prod_univ_succ]
  rfl

lemma sum_fin_succ {Ω : Type*} [Fintype Ω] {T : ℕ} (F : (Fin (T + 1) → Ω) → ℝ) :
    (∑ ωs : Fin (T + 1) → Ω, F ωs) =
      ∑ ω0 : Ω, ∑ tail : Fin T → Ω, F (Fin.cons ω0 tail) := by
  rw [← (finConsEquiv Ω T).sum_comp]
  rw [Fintype.sum_prod_type]
  rfl

/-- Single-round bandit observation `(x_s, a_s, ℓ_s(a_s))`. -/
abbrev Obs (X : Type) (K : ℕ) := X × Fin K × ℝ

/-- Deterministic online contextual bandit algorithm (proper or improper): maps chronological
    past observations `[(x_0, a_0, ℓ_0(a_0)), ..., (x_{t-1}, a_{t-1}, ℓ_{t-1}(a_{t-1}))]` and
    current context `x_t` to an action `a_t ∈ Fin K`. -/
abbrev DetCBAlg (X : Type) (K : ℕ) := List (Obs X K) → X → Fin K

/-- General randomized online contextual bandit algorithm (proper or improper): draws an
    arbitrary random seed `r ~ pmf` from an arbitrary finite probability space `R_alg`
    (capturing per-round coin flips, improper distributions, EXP4, Corral, etc.) and runs
    `policy r`. -/
structure RandCBAlg (X : Type) (K : ℕ) where
  R_alg : Type
  [instFintypeR : Fintype R_alg]
  pmf : FinitePMF R_alg
  policy : R_alg → DetCBAlg X K

attribute [instance] RandCBAlg.instFintypeR

/-- Policy mapping contexts to actions (`Π ⊂ (X → A)` in arXiv:2006.10940v1). -/
abbrev Policy (X : Type) (K : ℕ) := X → Fin K

/-- Regression function `f : X × Fin K → ℝ` (`F ⊂ (X × A → [0, 1])` in arXiv:2006.10940v1). -/
abbrev RegFn (X : Type) (K : ℕ) := X → Fin K → ℝ

/-- `π` is a greedy loss-minimizing policy induced by `f`: `π(x) ∈ argmin_a f(x, a)`. -/
def IsGreedyPolicy {X : Type} {K : ℕ} (f : RegFn X K) (π : Policy X K) : Prop :=
  ∀ x : X, ∀ a : Fin K, f x (π x) ≤ f x a

/-- Canonical `[0, 1]`-boundedness of a regression function. -/
def ValidRegFn {X : Type} {K : ℕ} (f : RegFn X K) : Prop :=
  ∀ x a, 0 ≤ f x a ∧ f x a ≤ 1

/-- Stochastic realizable (well-specified) contextual bandit environment (Section 2, p. 4 of
    arXiv:2006.10940v1): i.i.d. draws `(x_t, ℓ_t)` with `ℓ_t(a) ∈ [0, 1]` satisfying
    `E[ℓ(a) | x] = f_star(x, a)` for all `x ∈ X, a ∈ Fin K`. -/
structure StochasticRealizableEnv (X : Type) [Fintype X] [DecidableEq X] (K : ℕ) where
  Ω : Type
  [instFintypeΩ : Fintype Ω]
  [instDecEqΩ : DecidableEq Ω]
  pmf : FinitePMF Ω
  ctx : Ω → X
  loss : Ω → Fin K → ℝ
  loss_in_unit : ∀ ω a, 0 ≤ loss ω a ∧ loss ω a ≤ 1
  f_star : RegFn X K
  f_star_valid : ValidRegFn f_star
  /-- Exact conditional expectation identity `E[ℓ(a) | x] = f_star(x, a)` for every `(x, a)`. -/
  realizable :
    ∀ (x : X) (a : Fin K),
      (∑ ω ∈ Finset.univ.filter (fun ω => ctx ω = x), pmf.prob ω * loss ω a) =
        f_star x a * (∑ ω ∈ Finset.univ.filter (fun ω => ctx ω = x), pmf.prob ω)

attribute [instance] StochasticRealizableEnv.instFintypeΩ
attribute [instance] StochasticRealizableEnv.instDecEqΩ

/-- Execute a deterministic online algorithm `alg` for `T` rounds on environment draws `ωs`. -/
def playActions {X Ω : Type} {K : ℕ}
    (ctx : Ω → X) (loss : Ω → Fin K → ℝ) :
    (T : ℕ) → DetCBAlg X K → (Fin T → Ω) → (Fin T → Fin K)
  | 0, _, _ => Fin.elim0
  | T + 1, alg, ωs =>
      let ω0 := ωs 0
      let x0 := ctx ω0
      let a0 := alg [] x0
      let obs0 : Obs X K := (x0, a0, loss ω0 a0)
      Fin.cons a0 (playActions ctx loss T (fun h x => alg (obs0 :: h) x) (Fin.tail ωs))

/-- Expected cumulative regret of a deterministic algorithm `alg` against policy `π` over `T` rounds. -/
def detRegret {X : Type} [Fintype X] [DecidableEq X] {K : ℕ}
    (env : StochasticRealizableEnv X K) (T : ℕ) (alg : DetCBAlg X K) (π : Policy X K) : ℝ :=
  ∑ ωs : Fin T → env.Ω, trajProb env.pmf ωs *
    ∑ t : Fin T,
      (env.loss (ωs t) (playActions env.ctx env.loss T alg ωs t) -
       env.loss (ωs t) (π (env.ctx (ωs t))))

/-- Expected cumulative regret of a general randomized algorithm `alg` against policy `π`:
    `E[∑_{t=1}^T ℓ_t(a_t) - ∑_{t=1}^T ℓ_t(π(x_t))]` (Eq. (1) & Eq. (4) of arXiv:2006.10940v1). -/
def randRegret {X : Type} [Fintype X] [DecidableEq X] {K : ℕ}
    (env : StochasticRealizableEnv X K) (T : ℕ) (alg : RandCBAlg X K) (π : Policy X K) : ℝ :=
  ∑ r : alg.R_alg, alg.pmf.prob r * detRegret env T (alg.policy r) π

/-- Single-round tower property: for any context-dependent action choice `g : X → Fin K`,
    `E[ℓ(g(x))] = E[f_star(x, g(x))]`. -/
lemma single_round_expected_loss_eq {X : Type} [Fintype X] [DecidableEq X] {K : ℕ}
    (env : StochasticRealizableEnv X K) (g : X → Fin K) :
    (∑ ω : env.Ω, env.pmf.prob ω * env.loss ω (g (env.ctx ω))) =
      ∑ ω : env.Ω, env.pmf.prob ω * env.f_star (env.ctx ω) (g (env.ctx ω)) := by
  have h1 : (∑ ω : env.Ω, env.pmf.prob ω * env.loss ω (g (env.ctx ω))) =
      ∑ x : X, ∑ ω ∈ Finset.univ.filter (fun ω => env.ctx ω = x),
        env.pmf.prob ω * env.loss ω (g (env.ctx ω)) := by
    symm
    exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
  have h2 : (∑ ω : env.Ω, env.pmf.prob ω * env.f_star (env.ctx ω) (g (env.ctx ω))) =
      ∑ x : X, ∑ ω ∈ Finset.univ.filter (fun ω => env.ctx ω = x),
        env.pmf.prob ω * env.f_star (env.ctx ω) (g (env.ctx ω)) := by
    symm
    exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
  rw [h1, h2]
  apply Finset.sum_congr rfl
  intro x _
  have hlhs :
      (∑ ω ∈ Finset.univ.filter (fun ω => env.ctx ω = x),
        env.pmf.prob ω * env.loss ω (g (env.ctx ω))) =
      ∑ ω ∈ Finset.univ.filter (fun ω => env.ctx ω = x),
        env.pmf.prob ω * env.loss ω (g x) := by
    apply Finset.sum_congr rfl
    intro ω hω
    rw [(Finset.mem_filter.mp hω).2]
  have hrhs :
      (∑ ω ∈ Finset.univ.filter (fun ω => env.ctx ω = x),
        env.pmf.prob ω * env.f_star (env.ctx ω) (g (env.ctx ω))) =
      env.f_star x (g x) *
        ∑ ω ∈ Finset.univ.filter (fun ω => env.ctx ω = x), env.pmf.prob ω := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ω hω
    rw [(Finset.mem_filter.mp hω).2]
    ring
  rw [hlhs, hrhs, env.realizable x (g x)]

/-- **Exact Multi-Round Conditional-Expectation Regret Theorem**:
    In any stochastic realizable environment `env`, for every horizon `T`, online algorithm `alg`,
    and comparator policy `π`, cumulative expected regret equals expected regression suboptimality:
      `detRegret env T alg π = E[∑_{t=1}^T (f_star(x_t, a_t) - f_star(x_t, π(x_t)))]`. -/
theorem detRegret_eq_expected_suboptimality {X : Type} [Fintype X] [DecidableEq X] {K : ℕ}
    (env : StochasticRealizableEnv X K) (T : ℕ) (alg : DetCBAlg X K) (π : Policy X K) :
    detRegret env T alg π =
      ∑ ωs : Fin T → env.Ω, trajProb env.pmf ωs *
        ∑ t : Fin T,
          (env.f_star (env.ctx (ωs t)) (playActions env.ctx env.loss T alg ωs t) -
           env.f_star (env.ctx (ωs t)) (π (env.ctx (ωs t)))) := by
  unfold detRegret
  induction T generalizing alg with
  | zero =>
      simp
  | succ T ih =>
      rw [sum_fin_succ, sum_fin_succ]
      have hhead :
          (∑ ω0 : env.Ω, ∑ tail : Fin T → env.Ω,
            trajProb env.pmf (Fin.cons ω0 tail) *
              (env.loss ω0 (alg [] (env.ctx ω0)) - env.loss ω0 (π (env.ctx ω0)))) =
          (∑ ω0 : env.Ω, ∑ tail : Fin T → env.Ω,
            trajProb env.pmf (Fin.cons ω0 tail) *
              (env.f_star (env.ctx ω0) (alg [] (env.ctx ω0)) -
               env.f_star (env.ctx ω0) (π (env.ctx ω0)))) := by
        simp_rw [trajProb_cons, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul,
          sum_trajProb_eq_one env.pmf T, one_mul, mul_sub, Finset.sum_sub_distrib]
        rw [single_round_expected_loss_eq env (alg []), single_round_expected_loss_eq env π]
      have htail : ∀ ω0 : env.Ω,
          (∑ tail : Fin T → env.Ω,
            trajProb env.pmf (Fin.cons ω0 tail) *
              ∑ s : Fin T,
                (env.loss (tail s)
                  (playActions env.ctx env.loss T
                    (fun h x => alg ((env.ctx ω0, alg [] (env.ctx ω0),
                      env.loss ω0 (alg [] (env.ctx ω0))) :: h) x) tail s) -
                 env.loss (tail s) (π (env.ctx (tail s))))) =
          (∑ tail : Fin T → env.Ω,
            trajProb env.pmf (Fin.cons ω0 tail) *
              ∑ s : Fin T,
                (env.f_star (env.ctx (tail s))
                  (playActions env.ctx env.loss T
                    (fun h x => alg ((env.ctx ω0, alg [] (env.ctx ω0),
                      env.loss ω0 (alg [] (env.ctx ω0))) :: h) x) tail s) -
                 env.f_star (env.ctx (tail s)) (π (env.ctx (tail s))))) := by
        intro ω0
        simp_rw [trajProb_cons, mul_assoc, ← Finset.mul_sum]
        rw [ih]
      have split_lhs :
          (∑ ω0 : env.Ω, ∑ tail : Fin T → env.Ω,
            trajProb env.pmf (Fin.cons ω0 tail) *
              ∑ t : Fin (T + 1),
                (env.loss ((Fin.cons ω0 tail : Fin (T + 1) → env.Ω) t)
                  (playActions env.ctx env.loss (T + 1) alg (Fin.cons ω0 tail) t) -
                 env.loss ((Fin.cons ω0 tail : Fin (T + 1) → env.Ω) t)
                  (π (env.ctx ((Fin.cons ω0 tail : Fin (T + 1) → env.Ω) t))))) =
          (∑ ω0 : env.Ω, ∑ tail : Fin T → env.Ω,
            trajProb env.pmf (Fin.cons ω0 tail) *
              (env.loss ω0 (alg [] (env.ctx ω0)) - env.loss ω0 (π (env.ctx ω0)))) +
          (∑ ω0 : env.Ω, ∑ tail : Fin T → env.Ω,
            trajProb env.pmf (Fin.cons ω0 tail) *
              ∑ s : Fin T,
                (env.loss (tail s)
                  (playActions env.ctx env.loss T
                    (fun h x => alg ((env.ctx ω0, alg [] (env.ctx ω0),
                      env.loss ω0 (alg [] (env.ctx ω0))) :: h) x) tail s) -
                 env.loss (tail s) (π (env.ctx (tail s))))) := by
        simp_rw [← Finset.sum_add_distrib, ← mul_add]
        refine Finset.sum_congr rfl (fun ω0 _ => Finset.sum_congr rfl (fun tail _ => ?_))
        congr 1
        rw [Fin.sum_univ_succ]
        simp [playActions]
      have split_rhs :
          (∑ ω0 : env.Ω, ∑ tail : Fin T → env.Ω,
            trajProb env.pmf (Fin.cons ω0 tail) *
              ∑ t : Fin (T + 1),
                (env.f_star (env.ctx ((Fin.cons ω0 tail : Fin (T + 1) → env.Ω) t))
                  (playActions env.ctx env.loss (T + 1) alg (Fin.cons ω0 tail) t) -
                 env.f_star (env.ctx ((Fin.cons ω0 tail : Fin (T + 1) → env.Ω) t))
                  (π (env.ctx ((Fin.cons ω0 tail : Fin (T + 1) → env.Ω) t))))) =
          (∑ ω0 : env.Ω, ∑ tail : Fin T → env.Ω,
            trajProb env.pmf (Fin.cons ω0 tail) *
              (env.f_star (env.ctx ω0) (alg [] (env.ctx ω0)) -
               env.f_star (env.ctx ω0) (π (env.ctx ω0)))) +
          (∑ ω0 : env.Ω, ∑ tail : Fin T → env.Ω,
            trajProb env.pmf (Fin.cons ω0 tail) *
              ∑ s : Fin T,
                (env.f_star (env.ctx (tail s))
                  (playActions env.ctx env.loss T
                    (fun h x => alg ((env.ctx ω0, alg [] (env.ctx ω0),
                      env.loss ω0 (alg [] (env.ctx ω0))) :: h) x) tail s) -
                 env.f_star (env.ctx (tail s)) (π (env.ctx (tail s))))) := by
        simp_rw [← Finset.sum_add_distrib, ← mul_add]
        refine Finset.sum_congr rfl (fun ω0 _ => Finset.sum_congr rfl (fun tail _ => ?_))
        congr 1
        rw [Fin.sum_univ_succ]
        simp [playActions]
      rw [split_lhs, split_rhs, hhead]
      congr 1
      exact Finset.sum_congr rfl (fun ω0 _ => htail ω0)

/-! ## Section 2: Hard Stochastic Realizable Instance Family (`K = 3, M = 2`) -/

/-- Binary hypercube context space `{false, true}^k`. -/
abbrev Ctx (k : ℕ) := Fin k → Bool

/-- Baseline policy `π_0` always selecting safe action `2`. -/
def pi0 (k : ℕ) : Policy (Ctx k) 3 := fun _ => 2

/-- Second policy in `Π_1` (ensuring `|Π_1| = |F_1| = 2` so `log|Π_1| = log|F_1| = log 2 > 0`). -/
def piConst0 (k : ℕ) : Policy (Ctx k) 3 := fun _ => 0

/-- Coordinate dictator policy `π_i(x) = if x_i then 1 else 0` (`i ∈ Fin k`). -/
def piCoord {k : ℕ} (i : Fin k) : Policy (Ctx k) 3 :=
  fun x => if x i then 1 else 0

/-- Regression function `f_0` for baseline environment `E_0` (gap `Δ = 1/2`, safe loss `3/8`). -/
def f0 (k : ℕ) : RegFn (Ctx k) 3 :=
  fun _ a => match a with
    | 0 => 1 / 2
    | 1 => 1 / 2
    | 2 => 3 / 8

/-- Companion regression function `f_const0` in `F_1` whose unique greedy policy is `piConst0`. -/
def fConst0 (k : ℕ) : RegFn (Ctx k) 3 :=
  fun _ a => match a with
    | 0 => 1 / 4
    | 1 => 3 / 4
    | 2 => 3 / 8

/-- Regression function `f_i` for coordinate environment `E_i` (`i ∈ Fin k`). -/
def fCoord {k : ℕ} (i : Fin k) : RegFn (Ctx k) 3 :=
  fun x a => match a with
    | 0 => if x i then 3 / 4 else 1 / 4
    | 1 => if x i then 1 / 4 else 3 / 4
    | 2 => 3 / 8

lemma f0_valid (k : ℕ) : ValidRegFn (f0 k) := by
  intro x a; fin_cases a <;> simp [f0] <;> norm_num

lemma fConst0_valid (k : ℕ) : ValidRegFn (fConst0 k) := by
  intro x a; fin_cases a <;> simp [fConst0] <;> norm_num

lemma fCoord_valid {k : ℕ} (i : Fin k) : ValidRegFn (fCoord i) := by
  intro x a; fin_cases a <;> cases hxi : x i <;> simp [fCoord, hxi] <;> norm_num

lemma pi0_greedy (k : ℕ) : IsGreedyPolicy (f0 k) (pi0 k) := by
  intro x a; fin_cases a <;> simp [f0, pi0] <;> norm_num

lemma piConst0_greedy (k : ℕ) : IsGreedyPolicy (fConst0 k) (piConst0 k) := by
  intro x a; fin_cases a <;> simp [fConst0, piConst0] <;> norm_num

lemma piCoord_greedy {k : ℕ} (i : Fin k) : IsGreedyPolicy (fCoord i) (piCoord i) := by
  intro x a; fin_cases a <;> cases hxi : x i <;> simp [fCoord, piCoord, hxi] <;> norm_num

/-- Strictly nested regression function classes `F_1 ⊂neq F_2` (noncomputable `Finset` over `RegFn`). -/
noncomputable def FClass1 (k : ℕ) : Finset (RegFn (Ctx k) 3) :=
  by classical exact {f0 k, fConst0 k}

noncomputable def FClass2 (k : ℕ) : Finset (RegFn (Ctx k) 3) :=
  by classical exact FClass1 k ∪ Finset.univ.image (fun i : Fin k => fCoord i)

/-- Induced policy classes `Π_1 ⊂neq Π_2`. -/
def PiClass1 (k : ℕ) : Finset (Policy (Ctx k) 3) :=
  {pi0 k, piConst0 k}

def PiClass2 (k : ℕ) : Finset (Policy (Ctx k) 3) :=
  PiClass1 k ∪ Finset.univ.image (fun i : Fin k => piCoord i)

lemma f0_ne_fConst0 (k : ℕ) : f0 k ≠ fConst0 k := by
  intro h
  have h0 := congr_fun (congr_fun h (fun _ => true)) 0
  dsimp [f0, fConst0] at h0
  norm_num at h0

lemma fCoord_injective (k : ℕ) : Function.Injective (fun i : Fin k => fCoord i) := by
  intro i j hij
  by_contra hne
  have hx := congr_fun (congr_fun hij (fun h => decide (h = i))) 1
  have hji : j ≠ i := Ne.symm hne
  simp [fCoord, hji] at hx
  norm_num at hx

lemma fCoord_not_mem_FClass1 {k : ℕ} (i : Fin k) : fCoord i ∉ FClass1 k := by
  classical
  simp only [FClass1, Finset.mem_insert, Finset.mem_singleton]
  rintro (h | h)
  · have hx := congr_fun (congr_fun h (fun _ => true)) 0
    dsimp [fCoord, f0] at hx
    norm_num at hx
  · have hx := congr_fun (congr_fun h (fun _ => true)) 0
    dsimp [fCoord, fConst0] at hx
    norm_num at hx

lemma card_FClass1 (k : ℕ) : (FClass1 k).card = 2 := by
  classical
  unfold FClass1
  rw [Finset.card_pair (f0_ne_fConst0 k)]

lemma card_FClass2 (k : ℕ) : (FClass2 k).card = k + 2 := by
  classical
  unfold FClass2
  have hdisj : Disjoint (FClass1 k) (Finset.univ.image (fun i : Fin k => fCoord i)) := by
    rw [Finset.disjoint_right]
    rintro f hf
    rcases Finset.mem_image.mp hf with ⟨i, _, rfl⟩
    exact fCoord_not_mem_FClass1 i
  rw [Finset.card_union_of_disjoint hdisj, card_FClass1 k,
    Finset.card_image_of_injective _ (fCoord_injective k), Finset.card_fin]
  omega

lemma FClass1_ssubset_FClass2 {k : ℕ} (hk : 1 ≤ k) : FClass1 k ⊂ FClass2 k := by
  classical
  refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, ?_⟩
  intro heq
  have hc := congr_arg Finset.card heq
  rw [card_FClass1, card_FClass2] at hc
  omega

lemma pi0_ne_piConst0 (k : ℕ) : pi0 k ≠ piConst0 k := by
  intro h
  have hx := congr_fun h (fun _ => false)
  simp [pi0, piConst0] at hx

lemma piCoord_injective (k : ℕ) : Function.Injective (fun i : Fin k => piCoord i) := by
  intro i j hij
  by_contra hne
  have hx := congr_fun hij (fun h => decide (h = i))
  simp [piCoord, hne, eq_comm] at hx

lemma piCoord_not_mem_PiClass1 {k : ℕ} (i : Fin k) : piCoord i ∉ PiClass1 k := by
  simp only [PiClass1, Finset.mem_insert, Finset.mem_singleton]
  rintro (h | h) <;> {
    have hx := congr_fun h (fun _ => true)
    simp [piCoord, pi0, piConst0] at hx
  }

lemma card_PiClass1 (k : ℕ) : (PiClass1 k).card = 2 := by
  unfold PiClass1
  rw [Finset.card_pair (pi0_ne_piConst0 k)]

lemma card_PiClass2 (k : ℕ) : (PiClass2 k).card = k + 2 := by
  unfold PiClass2
  have hdisj : Disjoint (PiClass1 k) (Finset.univ.image (fun i : Fin k => piCoord i)) := by
    rw [Finset.disjoint_right]
    rintro π hπ
    rcases Finset.mem_image.mp hπ with ⟨i, _, rfl⟩
    exact piCoord_not_mem_PiClass1 i
  rw [Finset.card_union_of_disjoint hdisj, card_PiClass1 k,
    Finset.card_image_of_injective _ (piCoord_injective k), Finset.card_fin]
  omega

lemma PiClass1_ssubset_PiClass2 {k : ℕ} (hk : 1 ≤ k) : PiClass1 k ⊂ PiClass2 k := by
  refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, ?_⟩
  intro heq
  have hc := congr_arg Finset.card heq
  rw [card_PiClass1, card_PiClass2] at hc
  omega

/-! ### Explicit Latent Generative Environments `env0` and `envCoord i` -/

/-- Latent single-round draw `(b, z) ∈ Bool × Ctx k`. -/
abbrev Latent (k : ℕ) := Bool × Ctx k

/-- Context map `x_h = b ⊕ z_h`. -/
def mkCtx {k : ℕ} (ω : Latent k) : Ctx k :=
  fun h => xor ω.1 (ω.2 h)

/-- Loss map depending only on `b = ω.1`: `ℓ(0) + ℓ(1) = 1` in `{0, 1}` and `ℓ(2) = 3/8`. -/
def obsLoss (b : Bool) : Fin 3 → ℝ
  | 0 => if b then 1 else 0
  | 1 => if b then 0 else 1
  | 2 => 3 / 8

def mkLoss {k : ℕ} (ω : Latent k) : Fin 3 → ℝ :=
  obsLoss ω.1

lemma mkLoss_in_unit {k : ℕ} (ω : Latent k) (a : Fin 3) :
    0 ≤ mkLoss ω a ∧ mkLoss ω a ≤ 1 := by
  rcases ω with ⟨b, z⟩
  fin_cases a <;> cases b <;> simp [mkLoss, obsLoss] <;> norm_num

/-- Uniform probability `(1/2)^k` on `Ctx k`. -/
def zProb0 {k : ℕ} (_z : Ctx k) : ℝ :=
  (1 / 2 : ℝ) ^ k

/-- Biased coordinate-`i` probability on `Ctx k`: `z_i = false` w.p. `3/4`, `true` w.p. `1/4`. -/
def zProbCoord {k : ℕ} (i : Fin k) (z : Ctx k) : ℝ :=
  (1 / 2 : ℝ) ^ k * (if z i then (1 / 2 : ℝ) else (3 / 2 : ℝ))

lemma sum_bool_const_half : (∑ _b : Bool, (1 / 2 : ℝ)) = 1 := by
  simp

lemma sum_zProb0_eq_one (k : ℕ) : (∑ z : Ctx k, zProb0 z) = 1 := by
  unfold zProb0
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
    Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [← mul_pow]
  norm_num

lemma sum_zProbCoord_eq_one {k : ℕ} (i : Fin k) : (∑ z : Ctx k, zProbCoord i z) = 1 := by
  unfold zProbCoord
  let g : Fin k → Bool → ℝ := fun h b =>
    if h = i then (if b then (1 / 4 : ℝ) else (3 / 4 : ℝ)) else (1 / 2 : ℝ)
  have hfactor : ∀ z : Ctx k,
      (1 / 2 : ℝ) ^ k * (if z i then (1 / 2 : ℝ) else (3 / 2 : ℝ)) =
      ∏ h : Fin k, g h (z h) := by
    intro z
    dsimp [g]
    have huniv : (Finset.univ : Finset (Fin k)) = insert i (Finset.univ.erase i) :=
      (Finset.insert_erase (Finset.mem_univ i)).symm
    conv_rhs => rw [huniv, Finset.prod_insert (by simp)]
    have herase :
        (∏ h ∈ Finset.univ.erase i,
          (if h = i then (if z h then (1 / 4 : ℝ) else (3 / 4 : ℝ)) else (1 / 2 : ℝ))) =
        (1 / 2 : ℝ) ^ (k - 1) := by
      have hcongr :
          (∏ h ∈ Finset.univ.erase i,
            (if h = i then (if z h then (1 / 4 : ℝ) else (3 / 4 : ℝ)) else (1 / 2 : ℝ))) =
          ∏ _h ∈ Finset.univ.erase i, (1 / 2 : ℝ) := by
        apply Finset.prod_congr rfl
        intro h hh
        rw [if_neg (Finset.mem_erase.mp hh).1]
      rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
    rw [herase]
    simp only [↓reduceIte]
    have hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel (by have := i.2; omega : 1 ≤ k)).symm
    conv_lhs => rw [hk1, pow_succ]
    cases z i <;> simp <;> ring
  simp_rw [hfactor]
  rw [← Fintype.prod_sum]
  apply Finset.prod_eq_one
  intro h _
  dsimp [g]
  by_cases hhi : h = i
  · subst hhi
    simp
    norm_num
  · simp [hhi]

/-- Flip all coordinates of `z : Ctx k` by `b : Bool`. -/
def xorCtx {k : ℕ} (b : Bool) (x : Ctx k) : Ctx k :=
  fun h => xor b (x h)

@[simp]
lemma xorCtx_false {k : ℕ} (x : Ctx k) : xorCtx false x = x := by
  ext h; simp [xorCtx]

lemma xorCtx_involutive {k : ℕ} (b : Bool) (x : Ctx k) :
    xorCtx b (xorCtx b x) = x := by
  ext h; dsimp [xorCtx]; cases b <;> cases x h <;> rfl

lemma mkCtx_eq_iff {k : ℕ} (b : Bool) (z x : Ctx k) :
    mkCtx (b, z) = x ↔ z = xorCtx b x := by
  constructor
  · rintro rfl
    ext h; dsimp [xorCtx, mkCtx]; cases b <;> cases z h <;> rfl
  · rintro rfl
    exact xorCtx_involutive b x

lemma fiber_filter_latent {k : ℕ} (x : Ctx k) (F : Latent k → ℝ) :
    (∑ ω ∈ Finset.univ.filter (fun ω : Latent k => mkCtx ω = x), F ω) =
      (1 : ℝ) * F (false, x) + (1 : ℝ) * F (true, xorCtx true x) := by
  have hset : Finset.univ.filter (fun ω : Latent k => mkCtx ω = x) =
      {(false, x), (true, xorCtx true x)} := by
    ext ⟨b, z⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq, mkCtx_eq_iff]
    cases b <;> simp [eq_comm]
  rw [hset, Finset.sum_pair]
  · ring
  · intro h
    injection h with hb _
    cases hb

/-- Baseline environment `E_0` (realized by `f0 k ∈ FClass1 k`). -/
def env0 (k : ℕ) : StochasticRealizableEnv (Ctx k) 3 where
  Ω := Latent k
  pmf :=
    { prob := fun ω => (1 / 2 : ℝ) * zProb0 ω.2
      nonneg := fun _ => by unfold zProb0; positivity
      sum_eq_one := by
        rw [Fintype.sum_prod_type]
        have hinner : (∑ y : Ctx k, (1 / 2 : ℝ) * zProb0 y) = (1 / 2 : ℝ) := by
          rw [← Finset.mul_sum, sum_zProb0_eq_one, mul_one]
        rw [Finset.sum_congr rfl (fun _ _ => hinner)]
        exact sum_bool_const_half }
  ctx := mkCtx
  loss := mkLoss
  loss_in_unit := mkLoss_in_unit
  f_star := f0 k
  f_star_valid := f0_valid k
  realizable := by
    intro x a
    rw [fiber_filter_latent, fiber_filter_latent]
    fin_cases a <;> simp [zProb0, mkLoss, obsLoss, f0] <;> ring

/-- Coordinate environment `E_i` (`i ∈ Fin k`, realized by `fCoord i ∈ FClass2 k`). -/
def envCoord {k : ℕ} (i : Fin k) : StochasticRealizableEnv (Ctx k) 3 where
  Ω := Latent k
  pmf :=
    { prob := fun ω => (1 / 2 : ℝ) * zProbCoord i ω.2
      nonneg := fun ω => by
        unfold zProbCoord
        cases ω.2 i <;> simp <;> positivity
      sum_eq_one := by
        rw [Fintype.sum_prod_type]
        have hinner : (∑ y : Ctx k, (1 / 2 : ℝ) * zProbCoord i y) = (1 / 2 : ℝ) := by
          rw [← Finset.mul_sum, sum_zProbCoord_eq_one i, mul_one]
        rw [Finset.sum_congr rfl (fun _ _ => hinner)]
        exact sum_bool_const_half }
  ctx := mkCtx
  loss := mkLoss
  loss_in_unit := mkLoss_in_unit
  f_star := fCoord i
  f_star_valid := fCoord_valid i
  realizable := by
    intro x a
    rw [fiber_filter_latent, fiber_filter_latent]
    fin_cases a <;> cases hxi : x i <;>
      simp [zProbCoord, xorCtx, hxi, mkLoss, obsLoss, fCoord] <;> ring

/-! ## Section 3: Stopping-Time Coupling & Involution Subset Factorization -/

/-- Action `a ∈ Fin 3` is a revealing action iff `a ≠ 2` (i.e. `a ∈ {0, 1}`). -/
def isReveal (a : Fin 3) : Bool :=
  decide (a ≠ 2)

lemma obsLoss_mask_unrevealed (b : Bool) (a : Fin 3) :
    obsLoss b a = obsLoss (if isReveal a then b else false) a := by
  fin_cases a <;> cases b <;> rfl

/-- Set of rounds `t ∈ Fin T` at which action trajectory `as` plays a revealing action. -/
def revSet {T : ℕ} (as : Fin T → Fin 3) : Finset (Fin T) :=
  Finset.univ.filter (fun t => isReveal (as t) = true)

/-- Total number of revealing actions played across `T` rounds. -/
def numReveals {T : ℕ} (as : Fin T → Fin 3) : ℕ :=
  (revSet as).card

lemma numReveals_cons {T : ℕ} (a0 : Fin 3) (as : Fin T → Fin 3) :
    numReveals (Fin.cons a0 as) = (if isReveal a0 then 1 else 0) + numReveals as := by
  unfold numReveals revSet
  have hbij :
      (Finset.univ.filter (fun t : Fin (T + 1) =>
        isReveal ((Fin.cons a0 as : Fin (T + 1) → Fin 3) t) = true)).card =
      (if isReveal a0 = true then 1 else 0) +
      (Finset.univ.filter (fun s : Fin T => isReveal (as s) = true)).card := by
    rw [Fin.card_filter_univ_succ']
    simp [add_comm]
  simpa using hbij

/-- Instantaneous regret in `E_0` against `pi0`: exactly `(1/8) * 1[isReveal a]`. -/
lemma f0_suboptimality {k : ℕ} (x : Ctx k) (a : Fin 3) :
    f0 k x a - f0 k x (pi0 k x) = if isReveal a then (1 / 8 : ℝ) else 0 := by
  fin_cases a <;> simp [f0, pi0, isReveal] <;> norm_num

/-- Instantaneous regret in `E_i` against `piCoord i` is always `≥ (1/8) * 1[!isReveal a]`. -/
lemma fCoord_suboptimality_ge {k : ℕ} (i : Fin k) (x : Ctx k) (a : Fin 3) :
    (if isReveal a then (0 : ℝ) else (1 / 8 : ℝ)) ≤
      fCoord i x a - fCoord i x (piCoord i x) := by
  fin_cases a <;> cases hxi : x i <;> simp [fCoord, piCoord, isReveal, hxi] <;> norm_num

/-- Regret in `env0` equals `(1/8)` times expected number of revealing actions. -/
lemma detRegret_env0_eq {k T : ℕ} (alg : DetCBAlg (Ctx k) 3) :
    detRegret (env0 k) T alg (pi0 k) =
      (1 / 8 : ℝ) * ∑ ωs : Fin T → Latent k, trajProb (env0 k).pmf ωs *
        (numReveals (playActions mkCtx mkLoss T alg ωs) : ℝ) := by
  rw [detRegret_eq_expected_suboptimality, Finset.mul_sum]
  dsimp only [env0]
  apply Finset.sum_congr rfl
  intro ωs _
  have hsum :
      (∑ t : Fin T,
        (f0 k (mkCtx (ωs t)) (playActions mkCtx mkLoss T alg ωs t) -
         f0 k (mkCtx (ωs t)) (pi0 k (mkCtx (ωs t))))) =
      (1 / 8 : ℝ) * (numReveals (playActions mkCtx mkLoss T alg ωs) : ℝ) := by
    simp_rw [f0_suboptimality, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    unfold numReveals revSet
    ring
  rw [hsum]
  ring

/-- Regret in `envCoord i` is at least `((T - N) / 8) * P_{E_i}(numReveals < N)` for `N ≤ T`. -/
lemma detRegret_envCoord_ge {k T N : ℕ} (hNT : N ≤ T) (i : Fin k) (alg : DetCBAlg (Ctx k) 3) :
    (((T - N : ℕ) : ℝ) / 8) *
      (∑ ωs : Fin T → Latent k,
        if numReveals (playActions mkCtx mkLoss T alg ωs) < N then
          trajProb (envCoord i).pmf ωs
        else 0) ≤
      detRegret (envCoord i) T alg (piCoord i) := by
  rw [detRegret_eq_expected_suboptimality, Finset.mul_sum]
  dsimp only [envCoord]
  apply Finset.sum_le_sum
  intro ωs _
  have hp : 0 ≤ trajProb (envCoord i).pmf ωs := trajProb_nonneg (envCoord i).pmf ωs
  by_cases hlt : numReveals (playActions mkCtx mkLoss T alg ωs) < N
  · rw [if_pos hlt]
    have hstep :
        (((T - N : ℕ) : ℝ) / 8) ≤
        ∑ t : Fin T,
          (fCoord i (mkCtx (ωs t)) (playActions mkCtx mkLoss T alg ωs t) -
           fCoord i (mkCtx (ωs t)) (piCoord i (mkCtx (ωs t)))) := by
      have h1 :
          (∑ t : Fin T,
            (if isReveal (playActions mkCtx mkLoss T alg ωs t) then (0 : ℝ) else (1 / 8 : ℝ))) ≤
          ∑ t : Fin T,
            (fCoord i (mkCtx (ωs t)) (playActions mkCtx mkLoss T alg ωs t) -
             fCoord i (mkCtx (ωs t)) (piCoord i (mkCtx (ωs t)))) :=
        Finset.sum_le_sum (fun t _ => fCoord_suboptimality_ge i _ _)
      have hcard_compl :
          T = numReveals (playActions mkCtx mkLoss T alg ωs) +
            (Finset.univ.filter (fun t : Fin T =>
              ¬ (isReveal (playActions mkCtx mkLoss T alg ωs t) = true))).card := by
        unfold numReveals revSet
        simpa [Finset.card_fin] using
          (Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin T)))
            (p := fun t : Fin T => isReveal (playActions mkCtx mkLoss T alg ωs t) = true)).symm
      have hsum_unrev :
          (∑ t : Fin T,
            (if isReveal (playActions mkCtx mkLoss T alg ωs t) then (0 : ℝ) else (1 / 8 : ℝ))) =
          (((Finset.univ.filter (fun t : Fin T =>
              ¬ (isReveal (playActions mkCtx mkLoss T alg ωs t) = true))).card : ℕ) : ℝ) *
            (1 / 8 : ℝ) := by
        have hite : ∀ t : Fin T,
            (if isReveal (playActions mkCtx mkLoss T alg ωs t) then (0 : ℝ) else (1 / 8 : ℝ)) =
            (if ¬ (isReveal (playActions mkCtx mkLoss T alg ωs t) = true) then (1 / 8 : ℝ) else 0) := by
          intro t; cases isReveal (playActions mkCtx mkLoss T alg ωs t) <;> simp
        simp_rw [hite, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hge_nat : T - N ≤ (Finset.univ.filter (fun t : Fin T =>
          ¬ (isReveal (playActions mkCtx mkLoss T alg ωs t) = true))).card := by
        omega
      have hge_real : ((T - N : ℕ) : ℝ) ≤
          (((Finset.univ.filter (fun t : Fin T =>
            ¬ (isReveal (playActions mkCtx mkLoss T alg ωs t) = true))).card : ℕ) : ℝ) := by
        exact_mod_cast hge_nat
      linarith
    calc (((T - N : ℕ) : ℝ) / 8) * trajProb (envCoord i).pmf ωs
        = trajProb (envCoord i).pmf ωs * (((T - N : ℕ) : ℝ) / 8) := mul_comm _ _
      _ ≤ trajProb (envCoord i).pmf ωs *
          ∑ t : Fin T,
            (fCoord i (mkCtx (ωs t)) (playActions mkCtx mkLoss T alg ωs t) -
             fCoord i (mkCtx (ωs t)) (piCoord i (mkCtx (ωs t)))) :=
          mul_le_mul_of_nonneg_left hstep hp
  · rw [if_neg hlt, mul_zero]
    refine mul_nonneg hp (Finset.sum_nonneg (fun t _ => ?_))
    have h0 := fCoord_suboptimality_ge i (mkCtx (ωs t)) (playActions mkCtx mkLoss T alg ωs t)
    have hnn : (0 : ℝ) ≤ if isReveal (playActions mkCtx mkLoss T alg ωs t) then 0 else 1 / 8 := by
      split_ifs <;> norm_num
    linarith

/-- Stopped algorithm `stopAfter N alg`: follows `alg` until `N` revealing actions have occurred,
    then commits to safe action `2`. -/
def stopAfter {X : Type} (N : ℕ) (alg : DetCBAlg X 3) : DetCBAlg X 3 :=
  fun hist x =>
    if (hist.filter (fun obs => isReveal obs.2.1)).length < N then
      alg hist x
    else
      2

lemma stopAfter_cons_unrev {X : Type} (N : ℕ) (alg : DetCBAlg X 3) (obs0 : Obs X 3)
    (h : isReveal obs0.2.1 = false) :
    (fun hist x => stopAfter N alg (obs0 :: hist) x) =
      stopAfter N (fun hist x => alg (obs0 :: hist) x) := by
  ext hist x
  simp [stopAfter, List.filter_cons, h]

lemma stopAfter_cons_rev {X : Type} (n : ℕ) (alg : DetCBAlg X 3) (obs0 : Obs X 3)
    (h : isReveal obs0.2.1 = true) :
    (fun hist x => stopAfter (n + 1) alg (obs0 :: hist) x) =
      stopAfter n (fun hist x => alg (obs0 :: hist) x) := by
  ext hist x
  simp [stopAfter, List.filter_cons, h, Nat.add_lt_add_iff_right]

lemma numReveals_stopAfter_zero {k T : ℕ} (alg : DetCBAlg (Ctx k) 3) (ωs : Fin T → Latent k) :
    numReveals (playActions mkCtx mkLoss T (stopAfter 0 alg) ωs) = 0 := by
  induction T generalizing alg with
  | zero => simp [numReveals, revSet]
  | succ T ih =>
      have ha0 : stopAfter 0 alg [] (mkCtx (ωs 0)) = 2 := by simp [stopAfter]
      have hrev2 : isReveal 2 = false := by decide
      simp only [playActions, ha0]
      rw [numReveals_cons, hrev2]
      simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
      rw [stopAfter_cons_unrev 0 alg _ hrev2]
      exact ih _ (Fin.tail ωs)

/-- **Stopping-Time Coupling Theorem**: `alg` plays `≥ N` revealing actions iff `stopAfter N alg`
    plays **exactly** `N` revealing actions. -/
theorem numReveals_ge_iff_stopAfter_eq {k T N : ℕ}
    (alg : DetCBAlg (Ctx k) 3) (ωs : Fin T → Latent k) :
    N ≤ numReveals (playActions mkCtx mkLoss T alg ωs) ↔
      numReveals (playActions mkCtx mkLoss T (stopAfter N alg) ωs) = N := by
  induction T generalizing N alg with
  | zero =>
      simp only [numReveals, revSet, Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty]
      omega
  | succ T ih =>
      cases N with
      | zero =>
          simp [numReveals_stopAfter_zero]
      | succ n =>
          have ha0 : stopAfter (n + 1) alg [] (mkCtx (ωs 0)) = alg [] (mkCtx (ωs 0)) := by
            simp [stopAfter]
          let a0 := alg [] (mkCtx (ωs 0))
          let obs0 : Obs (Ctx k) 3 := (mkCtx (ωs 0), a0, mkLoss (ωs 0) a0)
          simp only [playActions, ha0]
          rw [numReveals_cons, numReveals_cons]
          cases hrev : isReveal a0
          · -- a0 is not revealing
            simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
            have hobs : isReveal obs0.2.1 = false := hrev
            rw [stopAfter_cons_unrev (n + 1) alg obs0 hobs]
            exact ih _ (Fin.tail ωs)
          · -- a0 is revealing
            simp only [↓reduceIte]
            have hobs : isReveal obs0.2.1 = true := hrev
            rw [stopAfter_cons_rev n alg obs0 hobs]
            have htail := ih (N := n) (fun h x => alg (obs0 :: h) x) (Fin.tail ωs)
            dsimp only [obs0, a0] at htail ⊢
            omega

/-- **Non-Revealed Latent-Bit Invariance**:
    If `ωs` and `ωs'` produce identical contexts at all `T` rounds and agree on `ω.1` at every
    round in `revSet (... ωs)`, then `alg` plays the exact same action sequence on `ωs` and `ωs'`. -/
lemma playActions_eq_of_same_ctx_and_rev_bits {k T : ℕ}
    (alg : DetCBAlg (Ctx k) 3) (ωs ωs' : Fin T → Latent k)
    (hctx : ∀ t : Fin T, mkCtx (ωs t) = mkCtx (ωs' t))
    (hbits : ∀ t ∈ revSet (playActions mkCtx mkLoss T alg ωs), (ωs t).1 = (ωs' t).1) :
    playActions mkCtx mkLoss T alg ωs = playActions mkCtx mkLoss T alg ωs' := by
  induction T generalizing alg with
  | zero =>
      ext t; exact Fin.elim0 t
  | succ T ih =>
      have hx0 : mkCtx (ωs 0) = mkCtx (ωs' 0) := hctx 0
      let a0 := alg [] (mkCtx (ωs 0))
      have ha0 : alg [] (mkCtx (ωs' 0)) = a0 := by dsimp [a0]; rw [hx0]
      have hloss0 : mkLoss (ωs 0) a0 = mkLoss (ωs' 0) a0 := by
        unfold mkLoss
        rw [obsLoss_mask_unrevealed (ωs 0).1 a0, obsLoss_mask_unrevealed (ωs' 0).1 a0]
        cases hrev : isReveal a0
        · simp
        · have h0mem : (0 : Fin (T + 1)) ∈ revSet (playActions mkCtx mkLoss (T + 1) alg ωs) := by
            dsimp only [revSet, playActions]
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.cons_zero]
            exact hrev
          rw [hbits 0 h0mem]
      have hobs0 : (mkCtx (ωs 0), a0, mkLoss (ωs 0) a0) =
          (mkCtx (ωs' 0), alg [] (mkCtx (ωs' 0)), mkLoss (ωs' 0) (alg [] (mkCtx (ωs' 0)))) := by
        rw [ha0, hx0, hloss0]
      have htail_eq :
          playActions mkCtx mkLoss T
            (fun h x => alg ((mkCtx (ωs 0), a0, mkLoss (ωs 0) a0) :: h) x) (Fin.tail ωs) =
          playActions mkCtx mkLoss T
            (fun h x => alg ((mkCtx (ωs' 0), alg [] (mkCtx (ωs' 0)),
              mkLoss (ωs' 0) (alg [] (mkCtx (ωs' 0)))) :: h) x) (Fin.tail ωs') := by
        rw [← hobs0]
        apply ih _ (Fin.tail ωs) (Fin.tail ωs')
        · intro s
          exact hctx s.succ
        · intro s hs
          apply hbits s.succ
          simp only [revSet, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
          simpa [playActions, Fin.cons_succ, Fin.tail] using hs
      dsimp only [playActions]
      exact congrArg₂ (@Fin.cons T (fun _ => Fin 3)) ha0.symm htail_eq

lemma revSet_eq_iff_of_same_ctx_and_bits_on_M {k T : ℕ}
    (alg : DetCBAlg (Ctx k) 3) (M : Finset (Fin T))
    (ωs ωs' : Fin T → Latent k)
    (hctx : ∀ t : Fin T, mkCtx (ωs t) = mkCtx (ωs' t))
    (hbits : ∀ t ∈ M, (ωs t).1 = (ωs' t).1) :
    revSet (playActions mkCtx mkLoss T alg ωs) = M ↔
      revSet (playActions mkCtx mkLoss T alg ωs') = M := by
  constructor
  · intro hM
    have heq := playActions_eq_of_same_ctx_and_rev_bits alg ωs ωs' hctx
      (fun t ht => hbits t (hM ▸ ht))
    rw [← heq, hM]
  · intro hM'
    have heq := playActions_eq_of_same_ctx_and_rev_bits alg ωs' ωs
      (fun t => (hctx t).symm)
      (fun t ht => (hbits t (hM' ▸ ht)).symm)
    rw [← heq, hM']

/-! ### Subset Involution Bijection `phiMEquiv` and Unrevealed-Round Elimination -/

/-- Change of variables on latent trajectories for a fixed revealing round subset `M`:
    keeps `z_t = ws t` on `t ∈ M` and sets `z_t = bs t ⊕ ws t` (so `x_t = ws t`) on `t ∉ M`. -/
def phiM {k T : ℕ} (M : Finset (Fin T)) (bs : Fin T → Bool) (ws : Fin T → Ctx k) :
    Fin T → Latent k :=
  fun t => (bs t, if t ∈ M then ws t else xorCtx (bs t) (ws t))

def phiMEquiv {k T : ℕ} (M : Finset (Fin T)) :
    ((Fin T → Bool) × (Fin T → Ctx k)) ≃ (Fin T → Latent k) where
  toFun p := phiM M p.1 p.2
  invFun ωs := (fun t => (ωs t).1,
    fun t => if t ∈ M then (ωs t).2 else xorCtx (ωs t).1 (ωs t).2)
  left_inv p := by
    rcases p with ⟨bs, ws⟩
    refine Prod.ext rfl ?_
    ext t h
    by_cases ht : t ∈ M <;> simp [phiM, ht, xorCtx_involutive]
  right_inv ωs := by
    ext t
    · rfl
    · rename_i h
      by_cases ht : t ∈ M
      · simp [phiM, ht]
      · have hinv := congr_fun (xorCtx_involutive (ωs t).1 (ωs t).2) h
        simpa [phiM, ht] using hinv

/-- Indicator of `revSet (... (phiM M bs ws)) = M`. -/
def indM {k T : ℕ} (alg : DetCBAlg (Ctx k) 3) (M : Finset (Fin T))
    (bs : Fin T → Bool) (ws : Fin T → Ctx k) : ℝ :=
  if revSet (playActions mkCtx mkLoss T alg (phiM M bs ws)) = M then 1 else 0

lemma indM_eq_of_eq_on_M {k T : ℕ} (alg : DetCBAlg (Ctx k) 3) (M : Finset (Fin T))
    (bs bs' : Fin T → Bool) (ws : Fin T → Ctx k)
    (hM : ∀ t ∈ M, bs t = bs' t) :
    indM alg M bs ws = indM alg M bs' ws := by
  unfold indM
  have hiff :
      revSet (playActions mkCtx mkLoss T alg (phiM M bs ws)) = M ↔
        revSet (playActions mkCtx mkLoss T alg (phiM M bs' ws)) = M := by
    apply revSet_eq_iff_of_same_ctx_and_bits_on_M alg M
    · intro t
      by_cases ht : t ∈ M
      · simp [phiM, ht, mkCtx, hM t ht]
      · ext h
        simp only [phiM, ht, ↓reduceIte, mkCtx, xorCtx]
        cases bs t <;> cases bs' t <;> cases ws t h <;> rfl
    · intro t ht
      exact hM t ht
  by_cases h : revSet (playActions mkCtx mkLoss T alg (phiM M bs ws)) = M
  · rw [if_pos h, if_pos (hiff.mp h)]
  · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]

/-- Conditional acceptance weight `α_M(ws) ∈ [0, 1]` averaged over `bs : Fin T → Bool`. -/
def alphaM {k T : ℕ} (alg : DetCBAlg (Ctx k) 3) (M : Finset (Fin T))
    (ws : Fin T → Ctx k) : ℝ :=
  ∑ bs : Fin T → Bool, (1 / 2 : ℝ) ^ T * indM alg M bs ws

lemma alphaM_bounds {k T : ℕ} (alg : DetCBAlg (Ctx k) 3) (M : Finset (Fin T))
    (ws : Fin T → Ctx k) :
    0 ≤ alphaM alg M ws ∧ alphaM alg M ws ≤ 1 := by
  have hsum_half : (∑ _bs : Fin T → Bool, (1 / 2 : ℝ) ^ T) = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
      Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [← mul_pow]
    norm_num
  constructor
  · unfold alphaM
    refine Finset.sum_nonneg (fun bs _ => mul_nonneg (by positivity) ?_)
    unfold indM; split_ifs <;> norm_num
  · unfold alphaM
    calc (∑ bs : Fin T → Bool, (1 / 2 : ℝ) ^ T * indM alg M bs ws)
        ≤ ∑ _bs : Fin T → Bool, (1 / 2 : ℝ) ^ T * 1 := by
          refine Finset.sum_le_sum (fun bs _ => mul_le_mul_of_nonneg_left ?_ (by positivity))
          unfold indM; split_ifs <;> norm_num
      _ = 1 := by simp [hsum_half]

/-- Flip coordinate `t₀` of `bs : Fin T → Bool`. -/
def flipBitAt {T : ℕ} (t₀ : Fin T) : (Fin T → Bool) ≃ (Fin T → Bool) where
  toFun bs := Function.update bs t₀ (!bs t₀)
  invFun bs := Function.update bs t₀ (!bs t₀)
  left_inv bs := by
    ext t
    by_cases ht : t = t₀
    · subst ht; simp
    · simp [ht]
  right_inv bs := by
    ext t
    by_cases ht : t = t₀
    · subst ht; simp
    · simp [ht]

/-- **Subset Factorization Lemma**:
    For ANY single-round `z`-distribution `pz : Ctx k → ℝ` satisfying parity symmetry
    `(1/2) * pz y + (1/2) * pz (xorCtx true y) = (1/2)^k`, the probability that `alg` has
    exact revealing set `M` factors into `∑ ws, alphaM alg M ws * ∏ t, (if t ∈ M then pz (ws t) else (1/2)^k)`. -/
lemma prob_revSet_eq_masked_sum {k T : ℕ}
    (alg : DetCBAlg (Ctx k) 3) (M : Finset (Fin T))
    (pz : Ctx k → ℝ)
    (hsym : ∀ y : Ctx k, (1 / 2 : ℝ) * pz y + (1 / 2 : ℝ) * pz (xorCtx true y) = (1 / 2 : ℝ) ^ k) :
    (∑ ωs : Fin T → Latent k,
      if revSet (playActions mkCtx mkLoss T alg ωs) = M then
        ∏ t : Fin T, ((1 / 2 : ℝ) * pz (ωs t).2)
      else 0) =
    ∑ ws : Fin T → Ctx k, alphaM alg M ws *
      ∏ t : Fin T, (if t ∈ M then pz (ws t) else (1 / 2 : ℝ) ^ k) := by
  rw [← (phiMEquiv M).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ws _
  let G : Finset (Fin T) → ℝ := fun S =>
    ∑ bs : Fin T → Bool, indM alg M bs ws *
      ∏ t : Fin T, ((1 / 2 : ℝ) *
        (if t ∈ S then (1 / 2 : ℝ) ^ k else pz (if t ∈ M then ws t else xorCtx (bs t) (ws t))))
  have hG0 :
      (∑ bs : Fin T → Bool,
        if revSet (playActions mkCtx mkLoss T alg (phiMEquiv M (bs, ws))) = M then
          ∏ t : Fin T, ((1 / 2 : ℝ) * pz (phiMEquiv M (bs, ws) t).2)
        else 0) = G ∅ := by
    simp only [G, phiMEquiv, phiM, indM, Finset.notMem_empty, ↓reduceIte, Equiv.coe_fn_mk]
    apply Finset.sum_congr rfl
    intro bs _
    split_ifs <;> ring
  have hG_step : ∀ S : Finset (Fin T), Disjoint S M → G S = G ∅ := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; rfl
    | @insert t₀ S ht₀S ih =>
        intro hdisj
        have ht₀M : t₀ ∉ M := Finset.disjoint_left.mp hdisj (Finset.mem_insert_self t₀ S)
        have hdisjS : Disjoint S M := Disjoint.mono_left (Finset.subset_insert t₀ S) hdisj
        rw [← ih hdisjS]
        -- Show `G (insert t₀ S) = G S` by pairing `bs` with `flipBitAt t₀ bs`.
        have hdouble_S : 2 * G S =
            ∑ bs : Fin T → Bool,
              (indM alg M bs ws *
                ∏ t : Fin T, ((1 / 2 : ℝ) *
                  (if t ∈ S then (1 / 2 : ℝ) ^ k
                   else pz (if t ∈ M then ws t else xorCtx (bs t) (ws t)))) +
               indM alg M (flipBitAt t₀ bs) ws *
                ∏ t : Fin T, ((1 / 2 : ℝ) *
                  (if t ∈ S then (1 / 2 : ℝ) ^ k
                   else pz (if t ∈ M then ws t else xorCtx (flipBitAt t₀ bs t) (ws t))))) := by
          have h1 : G S = ∑ bs : Fin T → Bool,
              indM alg M (flipBitAt t₀ bs) ws *
                ∏ t : Fin T, ((1 / 2 : ℝ) *
                  (if t ∈ S then (1 / 2 : ℝ) ^ k
                   else pz (if t ∈ M then ws t else xorCtx (flipBitAt t₀ bs t) (ws t)))) := by
            simp only [G]
            exact ((flipBitAt t₀).sum_comp _).symm
          calc 2 * G S = G S + G S := two_mul _
            _ = G S + ∑ bs : Fin T → Bool,
                  indM alg M (flipBitAt t₀ bs) ws *
                    ∏ t : Fin T, ((1 / 2 : ℝ) *
                      (if t ∈ S then (1 / 2 : ℝ) ^ k
                       else pz (if t ∈ M then ws t else xorCtx (flipBitAt t₀ bs t) (ws t)))) := by
                rw [← h1]
            _ = _ := by
                simp only [G]
                rw [Finset.sum_add_distrib]
        have hpair : ∀ bs : Fin T → Bool,
            indM alg M bs ws *
              (∏ t : Fin T, ((1 / 2 : ℝ) *
                (if t ∈ S then (1 / 2 : ℝ) ^ k
                 else pz (if t ∈ M then ws t else xorCtx (bs t) (ws t))))) +
            indM alg M (flipBitAt t₀ bs) ws *
              (∏ t : Fin T, ((1 / 2 : ℝ) *
                (if t ∈ S then (1 / 2 : ℝ) ^ k
                 else pz (if t ∈ M then ws t else xorCtx (flipBitAt t₀ bs t) (ws t))))) =
            2 * (indM alg M bs ws *
              ∏ t : Fin T, ((1 / 2 : ℝ) *
                (if t ∈ insert t₀ S then (1 / 2 : ℝ) ^ k
                 else pz (if t ∈ M then ws t else xorCtx (bs t) (ws t))))) := by
          intro bs
          have hind_eq : indM alg M (flipBitAt t₀ bs) ws = indM alg M bs ws := by
            apply indM_eq_of_eq_on_M
            intro t ht
            have hne : t ≠ t₀ := fun heq => ht₀M (heq ▸ ht)
            simp [flipBitAt, hne]
          rw [hind_eq]
          have huniv : (Finset.univ : Finset (Fin T)) = insert t₀ (Finset.univ.erase t₀) :=
            (Finset.insert_erase (Finset.mem_univ t₀)).symm
          let rest := ∏ t ∈ Finset.univ.erase t₀, ((1 / 2 : ℝ) *
            (if t ∈ S then (1 / 2 : ℝ) ^ k
             else pz (if t ∈ M then ws t else xorCtx (bs t) (ws t))))
          have hp1 :
              (∏ t : Fin T, ((1 / 2 : ℝ) *
                (if t ∈ S then (1 / 2 : ℝ) ^ k
                 else pz (if t ∈ M then ws t else xorCtx (bs t) (ws t))))) =
              ((1 / 2 : ℝ) * pz (xorCtx (bs t₀) (ws t₀))) * rest := by
            conv_lhs => rw [huniv, Finset.prod_insert (by simp)]
            simp [ht₀S, ht₀M, rest]
          have hp2 :
              (∏ t : Fin T, ((1 / 2 : ℝ) *
                (if t ∈ S then (1 / 2 : ℝ) ^ k
                 else pz (if t ∈ M then ws t else xorCtx (flipBitAt t₀ bs t) (ws t))))) =
              ((1 / 2 : ℝ) * pz (xorCtx (!bs t₀) (ws t₀))) * rest := by
            conv_lhs => rw [huniv, Finset.prod_insert (by simp)]
            simp only [ht₀S, ht₀M, ↓reduceIte, flipBitAt, Equiv.coe_fn_mk, Function.update_self]
            congr 1
            apply Finset.prod_congr rfl
            intro t ht
            have hne : t ≠ t₀ := (Finset.mem_erase.mp ht).1
            simp [hne]
          have hp3 :
              (∏ t : Fin T, ((1 / 2 : ℝ) *
                (if t ∈ insert t₀ S then (1 / 2 : ℝ) ^ k
                 else pz (if t ∈ M then ws t else xorCtx (bs t) (ws t))))) =
              ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k) * rest := by
            conv_lhs => rw [huniv, Finset.prod_insert (by simp)]
            simp only [Finset.mem_insert_self, ↓reduceIte]
            congr 1
            apply Finset.prod_congr rfl
            intro t ht
            have hne : t ≠ t₀ := (Finset.mem_erase.mp ht).1
            simp [hne]
          rw [hp1, hp2, hp3]
          have hsum_b :
              (1 / 2 : ℝ) * pz (xorCtx (bs t₀) (ws t₀)) +
              (1 / 2 : ℝ) * pz (xorCtx (!bs t₀) (ws t₀)) = (1 / 2 : ℝ) ^ k := by
            cases bs t₀
            · simp only [Bool.not_false, xorCtx_false]
              exact hsym (ws t₀)
            · simp only [Bool.not_true, xorCtx_false]
              linarith [hsym (ws t₀)]
          calc indM alg M bs ws * ((1 / 2 : ℝ) * pz (xorCtx (bs t₀) (ws t₀)) * rest) +
               indM alg M bs ws * ((1 / 2 : ℝ) * pz (xorCtx (!bs t₀) (ws t₀)) * rest)
              = indM alg M bs ws * rest *
                ((1 / 2 : ℝ) * pz (xorCtx (bs t₀) (ws t₀)) +
                 (1 / 2 : ℝ) * pz (xorCtx (!bs t₀) (ws t₀))) := by ring
            _ = indM alg M bs ws * rest * (1 / 2 : ℝ) ^ k := by rw [hsum_b]
            _ = 2 * (indM alg M bs ws * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k * rest)) := by ring
        have h2eq : 2 * G S = 2 * G (insert t₀ S) := by
          rw [hdouble_S]
          simp only [G]
          simp_rw [hpair, ← Finset.mul_sum]
        linarith
  have hG_compl := hG_step (Finset.univ \ M) Finset.sdiff_disjoint
  rw [hG0, ← hG_compl]
  dsimp [G, alphaM]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro bs _
  have hprod :
      (∏ t : Fin T, ((1 / 2 : ℝ) *
        (if t ∈ Finset.univ \ M then (1 / 2 : ℝ) ^ k
         else pz (if t ∈ M then ws t else xorCtx (bs t) (ws t))))) =
      (1 / 2 : ℝ) ^ T * ∏ t : Fin T, (if t ∈ M then pz (ws t) else (1 / 2 : ℝ) ^ k) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
    congr 1
    apply Finset.prod_congr rfl
    intro t _
    by_cases ht : t ∈ M <;> simp [ht]
  rw [hprod]
  ring

lemma zProb0_parity_sym {k : ℕ} (y : Ctx k) :
    (1 / 2 : ℝ) * zProb0 y + (1 / 2 : ℝ) * zProb0 (xorCtx true y) = (1 / 2 : ℝ) ^ k := by
  unfold zProb0; ring

lemma zProbCoord_parity_sym {k : ℕ} (i : Fin k) (y : Ctx k) :
    (1 / 2 : ℝ) * zProbCoord i y + (1 / 2 : ℝ) * zProbCoord i (xorCtx true y) =
      (1 / 2 : ℝ) ^ k := by
  unfold zProbCoord xorCtx
  cases y i <;> simp <;> ring

/-! ## Section 4: Exact Ingster Chi-Squared Identity & Improper/Proper TV Bound -/

/-- Single-round likelihood ratio `P_i(z) / P_0(z) = if z i then 1/2 else 3/2`. -/
def ratioCoord {k : ℕ} (i : Fin k) (z : Ctx k) : ℝ :=
  if z i then (1 / 2 : ℝ) else (3 / 2 : ℝ)

lemma zProbCoord_eq_mul_ratio {k : ℕ} (i : Fin k) (z : Ctx k) :
    zProbCoord i z = (1 / 2 : ℝ) ^ k * ratioCoord i z := rfl

/-- Multi-round masked likelihood ratio `R_{M, i}(ws)` on `Fin T → Ctx k`. -/
def ratioMask {k T : ℕ} (M : Finset (Fin T)) (i : Fin k) (ws : Fin T → Ctx k) : ℝ :=
  ∏ t : Fin T, (if t ∈ M then ratioCoord i (ws t) else 1)

lemma masked_prod_zProbCoord_eq {k T : ℕ} (M : Finset (Fin T)) (i : Fin k)
    (ws : Fin T → Ctx k) :
    (∏ t : Fin T, (if t ∈ M then zProbCoord i (ws t) else (1 / 2 : ℝ) ^ k)) =
      (1 / 2 : ℝ) ^ (k * T) * ratioMask M i ws := by
  have hterm : ∀ t : Fin T,
      (if t ∈ M then zProbCoord i (ws t) else (1 / 2 : ℝ) ^ k) =
      (1 / 2 : ℝ) ^ k * (if t ∈ M then ratioCoord i (ws t) else 1) := by
    intro t
    by_cases ht : t ∈ M <;> simp [ht, zProbCoord_eq_mul_ratio]
  simp_rw [hterm]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, ← pow_mul]
  rfl

lemma sum_ratioCoord_eq_one {k : ℕ} (i : Fin k) :
    (∑ z : Ctx k, (1 / 2 : ℝ) ^ k * ratioCoord i z) = 1 :=
  sum_zProbCoord_eq_one i

/-- Exact single-round Ingster second-moment orthogonality:
    `E_{z ~ Unif}[ratioCoord i z * ratioCoord j z] = if i = j then 5/4 else 1`. -/
lemma sum_ratioCoord_mul {k : ℕ} (i j : Fin k) :
    (∑ z : Ctx k, (1 / 2 : ℝ) ^ k * (ratioCoord i z * ratioCoord j z)) =
      if i = j then (5 / 4 : ℝ) else 1 := by
  let g : Fin k → Bool → ℝ := fun h b =>
    (1 / 2 : ℝ) *
      (if h = i then (if b then (1 / 2 : ℝ) else (3 / 2 : ℝ)) else 1) *
      (if h = j then (if b then (1 / 2 : ℝ) else (3 / 2 : ℝ)) else 1)
  have hprod : ∀ z : Ctx k,
      (1 / 2 : ℝ) ^ k * (ratioCoord i z * ratioCoord j z) = ∏ h : Fin k, g h (z h) := by
    intro z
    dsimp [g]
    simp_rw [mul_assoc]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
    congr 1
    have hi : (∏ h : Fin k,
        (if h = i then (if z h then (1 / 2 : ℝ) else (3 / 2 : ℝ)) else 1)) = ratioCoord i z := by
      simp [ratioCoord]
    have hj : (∏ h : Fin k,
        (if h = j then (if z h then (1 / 2 : ℝ) else (3 / 2 : ℝ)) else 1)) = ratioCoord j z := by
      simp [ratioCoord]
    rw [hi, hj]
  simp_rw [hprod]
  rw [← Fintype.prod_sum]
  have hcoord : ∀ h : Fin k,
      (∑ b : Bool, g h b) = if (h = i ∧ i = j) then (5 / 4 : ℝ) else 1 := by
    intro h
    dsimp [g]
    by_cases hhi : h = i <;> by_cases hhj : h = j
    · subst hhi; simp [hhj, Fintype.sum_bool]; norm_num
    · subst hhi; simp [hhj, Fintype.sum_bool]; norm_num
    · subst hhj; simp [hhi, Fintype.sum_bool]; norm_num
    · simp [hhi, hhj, Fintype.sum_bool]
  simp_rw [hcoord]
  by_cases hij : i = j
  · subst hij
    simp
  · rw [if_neg hij]
    apply Finset.prod_eq_one
    intro h _
    simp [hij]

lemma sum_unif_traj_eq_one (k T : ℕ) :
    (∑ _ws : Fin T → Ctx k, (1 / 2 : ℝ) ^ (k * T)) = 1 := by
  let g : Fin T → Ctx k → ℝ := fun _ _ => (1 / 2 : ℝ) ^ k
  have hrew : ∀ ws : Fin T → Ctx k, (1 / 2 : ℝ) ^ (k * T) = ∏ t : Fin T, g t (ws t) := by
    intro ws
    dsimp [g]
    rw [Finset.prod_const, Finset.card_fin, ← pow_mul]
  rw [Finset.sum_congr rfl (fun ws _ => hrew ws), ← Fintype.prod_sum]
  apply Finset.prod_eq_one
  intro t _
  exact sum_zProb0_eq_one k

lemma sum_ratioMask_eq_one {k T : ℕ} (M : Finset (Fin T)) (i : Fin k) :
    (∑ ws : Fin T → Ctx k, (1 / 2 : ℝ) ^ (k * T) * ratioMask M i ws) = 1 := by
  let g : Fin T → Ctx k → ℝ := fun t z =>
    (1 / 2 : ℝ) ^ k * (if t ∈ M then ratioCoord i z else 1)
  have hfactor : ∀ ws : Fin T → Ctx k,
      (1 / 2 : ℝ) ^ (k * T) * ratioMask M i ws = ∏ t : Fin T, g t (ws t) := by
    intro ws
    dsimp [g]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, ← pow_mul]
    rfl
  simp_rw [hfactor]
  rw [← Fintype.prod_sum]
  apply Finset.prod_eq_one
  intro t _
  dsimp [g]
  by_cases ht : t ∈ M
  · simp only [ht, ↓reduceIte]
    exact sum_ratioCoord_eq_one i
  · simp only [ht, ↓reduceIte, mul_one]
    exact sum_zProb0_eq_one k

lemma sum_ratioMask_mul {k T : ℕ} (M : Finset (Fin T)) (i j : Fin k) :
    (∑ ws : Fin T → Ctx k,
      (1 / 2 : ℝ) ^ (k * T) * (ratioMask M i ws * ratioMask M j ws)) =
      if i = j then (5 / 4 : ℝ) ^ M.card else 1 := by
  let g : Fin T → Ctx k → ℝ := fun t z =>
    (1 / 2 : ℝ) ^ k *
      ((if t ∈ M then ratioCoord i z else 1) *
       (if t ∈ M then ratioCoord j z else 1))
  have hfactor : ∀ ws : Fin T → Ctx k,
      (1 / 2 : ℝ) ^ (k * T) * (ratioMask M i ws * ratioMask M j ws) =
      ∏ t : Fin T, g t (ws t) := by
    intro ws
    dsimp [g]
    unfold ratioMask
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, ← pow_mul,
      ← Finset.prod_mul_distrib]
  simp_rw [hfactor]
  rw [← Fintype.prod_sum]
  have ht_eval : ∀ t : Fin T,
      (∑ z : Ctx k, g t z) =
      if t ∈ M then (if i = j then (5 / 4 : ℝ) else 1) else 1 := by
    intro t
    dsimp [g]
    by_cases ht : t ∈ M
    · simp only [ht, ↓reduceIte]
      exact sum_ratioCoord_mul i j
    · simp only [ht, ↓reduceIte, mul_one]
      exact sum_zProb0_eq_one k
  simp_rw [ht_eval]
  by_cases hij : i = j
  · simp only [hij, ↓reduceIte, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    congr 2
    ext t
    simp
  · simp only [hij, ↓reduceIte, ite_self, Finset.prod_const_one]

/-- Uniform mixture likelihood ratio `(1 / k) * ∑ i : Fin k, ratioMask M i ws`. -/
def avgRatio {k T : ℕ} (M : Finset (Fin T)) (ws : Fin T → Ctx k) : ℝ :=
  (1 / (k : ℝ)) * ∑ i : Fin k, ratioMask M i ws

/-- **Exact Ingster Chi-Squared Mixture Identity**:
    `∑ ws, (1/2)^(k*T) * (avgRatio M ws - 1)^2 = ((5/4)^|M| - 1) / k`. -/
theorem chi_sq_mixture_identity {k T : ℕ} (hk : 1 ≤ k) (M : Finset (Fin T)) :
    (∑ ws : Fin T → Ctx k, (1 / 2 : ℝ) ^ (k * T) * (avgRatio M ws - 1) ^ 2) =
      ((5 / 4 : ℝ) ^ M.card - 1) / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
  have hunif : (∑ _ws : Fin T → Ctx k, (1 / 2 : ℝ) ^ (k * T)) = 1 :=
    sum_unif_traj_eq_one k T
  have hmean : (∑ ws : Fin T → Ctx k, (1 / 2 : ℝ) ^ (k * T) * avgRatio M ws) = 1 := by
    have h1 : ∀ ws : Fin T → Ctx k,
        (1 / 2 : ℝ) ^ (k * T) * avgRatio M ws =
        (1 / (k : ℝ)) * ∑ i : Fin k, (1 / 2 : ℝ) ^ (k * T) * ratioMask M i ws := by
      intro ws
      unfold avgRatio
      rw [← mul_assoc, mul_comm ((1 / 2 : ℝ) ^ (k * T)) (1 / (k : ℝ)), mul_assoc, Finset.mul_sum]
    rw [Finset.sum_congr rfl (fun ws _ => h1 ws), ← Finset.mul_sum, Finset.sum_comm]
    simp_rw [sum_ratioMask_eq_one M]
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
    exact one_div_mul_cancel hk_ne
  have hsq :
      (∑ ws : Fin T → Ctx k, (1 / 2 : ℝ) ^ (k * T) * (avgRatio M ws) ^ 2) =
      1 + ((5 / 4 : ℝ) ^ M.card - 1) / (k : ℝ) := by
    have hexp : ∀ ws : Fin T → Ctx k,
        (1 / 2 : ℝ) ^ (k * T) * (avgRatio M ws) ^ 2 =
        (1 / (k : ℝ)) ^ 2 *
          ∑ i : Fin k, ∑ j : Fin k,
            (1 / 2 : ℝ) ^ (k * T) * (ratioMask M i ws * ratioMask M j ws) := by
      intro ws
      unfold avgRatio
      rw [mul_pow, sq (∑ i : Fin k, ratioMask M i ws), Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [Finset.sum_congr rfl (fun ws _ => hexp ws), ← Finset.mul_sum, Finset.sum_comm]
    have hinner :
        (∑ i : Fin k, ∑ ws : Fin T → Ctx k, ∑ j : Fin k,
          (1 / 2 : ℝ) ^ (k * T) * (ratioMask M i ws * ratioMask M j ws)) =
        ∑ i : Fin k, ∑ j : Fin k, if i = j then (5 / 4 : ℝ) ^ M.card else 1 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      exact sum_ratioMask_mul M i j
    rw [hinner]
    have hdiag : ∀ i : Fin k,
        (∑ j : Fin k, if i = j then (5 / 4 : ℝ) ^ M.card else 1) =
        (5 / 4 : ℝ) ^ M.card + ((k : ℝ) - 1) := by
      intro i
      have huniv2 : (Finset.univ : Finset (Fin k)) = insert i (Finset.univ.erase i) :=
        (Finset.insert_erase (Finset.mem_univ i)).symm
      rw [huniv2, Finset.sum_insert (by simp)]
      simp only [↓reduceIte]
      have herase : (∑ j ∈ Finset.univ.erase i, if i = j then (5 / 4 : ℝ) ^ M.card else 1) =
          (k : ℝ) - 1 := by
        have hc : (∑ j ∈ Finset.univ.erase i, if i = j then (5 / 4 : ℝ) ^ M.card else 1) =
            ∑ _j ∈ Finset.univ.erase i, (1 : ℝ) := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [if_neg (Ne.symm (Finset.mem_erase.mp hj).1)]
        rw [hc, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin,
          nsmul_eq_mul, mul_one, Nat.cast_sub hk, Nat.cast_one]
      rw [herase]
    simp_rw [hdiag, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp [hk_ne]
    ring
  have hexpand :
      (∑ ws : Fin T → Ctx k, (1 / 2 : ℝ) ^ (k * T) * (avgRatio M ws - 1) ^ 2) =
      (∑ ws : Fin T → Ctx k, (1 / 2 : ℝ) ^ (k * T) * (avgRatio M ws) ^ 2) -
      2 * (∑ ws : Fin T → Ctx k, (1 / 2 : ℝ) ^ (k * T) * avgRatio M ws) +
      (∑ _ws : Fin T → Ctx k, (1 / 2 : ℝ) ^ (k * T)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro ws _
    ring
  rw [hexpand, hsq, hmean, hunif]
  ring

/-- Square-root-free AM-GM inequality `|x| ≤ ε / 2 + x^2 / (2 * ε)` for `ε > 0`. -/
lemma abs_le_am_gm (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    |x| ≤ ε / 2 + x ^ 2 / (2 * ε) := by
  have hsq : 0 ≤ (|x| - ε) ^ 2 := sq_nonneg (|x| - ε)
  have habs_sq : |x| ^ 2 = x ^ 2 := sq_abs x
  have h2ε : 0 < 2 * ε := by positivity
  have hmul : 2 * ε * |x| ≤ ε ^ 2 + x ^ 2 := by nlinarith
  have hdiv : |x| ≤ (ε ^ 2 + x ^ 2) / (2 * ε) := by
    rw [le_div_iff₀ h2ε]
    linarith
  have hsplit : (ε ^ 2 + x ^ 2) / (2 * ε) = ε / 2 + x ^ 2 / (2 * ε) := by
    field_simp [ne_of_gt hε]
  linarith

/-- Self-contained binomial bound `T.choose N ≤ T ^ N` for all `T, N : ℕ`. -/
lemma nat_choose_le_pow (T N : ℕ) : T.choose N ≤ T ^ N := by
  induction T generalizing N with
  | zero =>
      cases N <;> simp
  | succ T ih =>
      cases N with
      | zero => simp
      | succ n =>
          rw [Nat.choose_succ_succ, pow_succ]
          calc T.choose n + T.choose (n + 1)
              ≤ T ^ n + T ^ (n + 1) := Nat.add_le_add (ih n) (ih (n + 1))
            _ = T ^ n * T + T ^ n := by ring
            _ ≤ (T + 1) ^ n * T + (T + 1) ^ n :=
                Nat.add_le_add
                  (Nat.mul_le_mul_right T (Nat.pow_le_pow_left (by omega) n))
                  (Nat.pow_le_pow_left (by omega) n)
            _ = (T + 1) ^ n * (T + 1) := by ring

/-- Probability that deterministic algorithm `alg` plays `≥ N` revealing actions in `env`. -/
def detProbGeN {k : ℕ} (env : StochasticRealizableEnv (Ctx k) 3) (T : ℕ)
    (alg : DetCBAlg (Ctx k) 3) (N : ℕ) : ℝ :=
  ∑ ωs : Fin T → env.Ω,
    if N ≤ numReveals (playActions env.ctx env.loss T alg ωs) then
      trajProb env.pmf ωs
    else 0

/-- Probability that randomized algorithm `alg` plays `≥ N` revealing actions in `env`. -/
def randProbGeN {k : ℕ} (env : StochasticRealizableEnv (Ctx k) 3) (T : ℕ)
    (alg : RandCBAlg (Ctx k) 3) (N : ℕ) : ℝ :=
  ∑ r : alg.R_alg, alg.pmf.prob r * detProbGeN env T (alg.policy r) N

/-- **Core Improper/Proper Deterministic Reveal Total-Variation Bound (Replacing Lemma 3 of
    arXiv:2110.13282 without Berry-Esseen)**:
    For ANY deterministic improper/proper algorithm `alg`, `T ≥ 1`, `N ≤ T`, and
    `k ≥ 16 * T ^ (2 * N) * 2 ^ N`,
      `(1 / k) * ∑ i : Fin k, P_{E_i}(reveals ≥ N) - P_{E_0}(reveals ≥ N) ≤ 1 / 4`. -/
theorem det_improper_reveal_tv_bound {k T N : ℕ}
    (hT : 1 ≤ T) (_hNT : N ≤ T) (hk : 16 * T ^ (2 * N) * 2 ^ N ≤ k)
    (alg : DetCBAlg (Ctx k) 3) :
    ((1 / (k : ℝ)) * ∑ i : Fin k, detProbGeN (envCoord i) T alg N) -
      detProbGeN (env0 k) T alg N ≤ 1 / 4 := by
  have hk1 : 1 ≤ k := by
    have hpos : 1 ≤ 16 * T ^ (2 * N) * 2 ^ N := by
      have : 1 ≤ T ^ (2 * N) := Nat.one_le_pow _ _ hT
      have : 1 ≤ 2 ^ N := Nat.one_le_pow _ _ (by decide)
      nlinarith
    omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
  let algS := stopAfter N alg
  -- Rewrite `detProbGeN` via `stopAfter N alg` and partition by `M ∈ powersetCard N univ`.
  have hpart : ∀ (pz : Ctx k → ℝ),
      (∑ ωs : Fin T → Latent k,
        if N ≤ numReveals (playActions mkCtx mkLoss T alg ωs) then
          ∏ t : Fin T, ((1 / 2 : ℝ) * pz (ωs t).2)
        else 0) =
      ∑ M ∈ (Finset.univ : Finset (Fin T)).powersetCard N,
        ∑ ωs : Fin T → Latent k,
          if revSet (playActions mkCtx mkLoss T algS ωs) = M then
            ∏ t : Fin T, ((1 / 2 : ℝ) * pz (ωs t).2)
          else 0 := by
    intro pz
    simp_rw [numReveals_ge_iff_stopAfter_eq]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro ωs _
    by_cases hcard : numReveals (playActions mkCtx mkLoss T algS ωs) = N
    · rw [if_pos hcard]
      let M₀ := revSet (playActions mkCtx mkLoss T algS ωs)
      have hM₀ : M₀ ∈ (Finset.univ : Finset (Fin T)).powersetCard N := by
        rw [Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ M₀, hcard⟩
      rw [Finset.sum_eq_single M₀]
      · simp [M₀]
      · intro M _ hne
        exact if_neg (Ne.symm hne)
      · intro hnot; exact absurd hM₀ hnot
    · rw [if_neg hcard]
      symm
      apply Finset.sum_eq_zero
      intro M hM
      have hMc : M.card = N := (Finset.mem_powersetCard.mp hM).2
      rw [if_neg]
      intro heq
      apply hcard
      unfold numReveals
      rw [heq, hMc]
  have hp0 : detProbGeN (env0 k) T alg N =
      ∑ M ∈ (Finset.univ : Finset (Fin T)).powersetCard N,
        ∑ ws : Fin T → Ctx k, alphaM algS M ws * (1 / 2 : ℝ) ^ (k * T) := by
    unfold detProbGeN env0 trajProb
    dsimp only
    rw [hpart zProb0]
    apply Finset.sum_congr rfl
    intro M _
    rw [prob_revSet_eq_masked_sum algS M zProb0 zProb0_parity_sym]
    apply Finset.sum_congr rfl
    intro ws _
    congr 1
    have hconst : ∀ t : Fin T, (if t ∈ M then zProb0 (ws t) else (1 / 2 : ℝ) ^ k) =
        (1 / 2 : ℝ) ^ k := fun t => by unfold zProb0; split_ifs <;> rfl
    simp_rw [hconst, Finset.prod_const, Finset.card_fin, ← pow_mul]
  have hpi : ∀ i : Fin k, detProbGeN (envCoord i) T alg N =
      ∑ M ∈ (Finset.univ : Finset (Fin T)).powersetCard N,
        ∑ ws : Fin T → Ctx k, alphaM algS M ws *
          ((1 / 2 : ℝ) ^ (k * T) * ratioMask M i ws) := by
    intro i
    unfold detProbGeN envCoord trajProb
    dsimp only
    rw [hpart (zProbCoord i)]
    apply Finset.sum_congr rfl
    intro M _
    rw [prob_revSet_eq_masked_sum algS M (zProbCoord i) (zProbCoord_parity_sym i)]
    apply Finset.sum_congr rfl
    intro ws _
    rw [masked_prod_zProbCoord_eq]
  simp_rw [hpi, hp0]
  rw [Finset.sum_comm (s := Finset.univ), Finset.mul_sum, ← Finset.sum_sub_distrib]
  -- Bound each subset `M ∈ powersetCard N univ` by `1 / (4 * T^N)`.
  have hTN_pos : (0 : ℝ) < (T : ℝ) ^ N := by
    have : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
    positivity
  let ε : ℝ := 1 / (4 * (T : ℝ) ^ N)
  have hε_pos : 0 < ε := by positivity
  have hper_M : ∀ M ∈ (Finset.univ : Finset (Fin T)).powersetCard N,
      (1 / (k : ℝ)) *
        (∑ i : Fin k, ∑ ws : Fin T → Ctx k,
          alphaM algS M ws * ((1 / 2 : ℝ) ^ (k * T) * ratioMask M i ws)) -
        (∑ ws : Fin T → Ctx k, alphaM algS M ws * (1 / 2 : ℝ) ^ (k * T)) ≤
      1 / (4 * (T : ℝ) ^ N) := by
    intro M hM
    have hMc : M.card = N := (Finset.mem_powersetCard.mp hM).2
    have hrew :
        (1 / (k : ℝ)) *
          (∑ i : Fin k, ∑ ws : Fin T → Ctx k,
            alphaM algS M ws * ((1 / 2 : ℝ) ^ (k * T) * ratioMask M i ws)) -
          (∑ ws : Fin T → Ctx k, alphaM algS M ws * (1 / 2 : ℝ) ^ (k * T)) =
        ∑ ws : Fin T → Ctx k,
          alphaM algS M ws * ((1 / 2 : ℝ) ^ (k * T) * (avgRatio M ws - 1)) := by
      rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro ws _
      unfold avgRatio
      simp_rw [← Finset.mul_sum]
      ring
    rw [hrew]
    have hunif : (∑ _ws : Fin T → Ctx k, (1 / 2 : ℝ) ^ (k * T)) = 1 :=
      sum_unif_traj_eq_one k T
    have hstep1 :
        (∑ ws : Fin T → Ctx k,
          alphaM algS M ws * ((1 / 2 : ℝ) ^ (k * T) * (avgRatio M ws - 1))) ≤
        ∑ ws : Fin T → Ctx k,
          (1 / 2 : ℝ) ^ (k * T) * |avgRatio M ws - 1| := by
      apply Finset.sum_le_sum
      intro ws _
      obtain ⟨ha0, ha1⟩ := alphaM_bounds algS M ws
      have hu0 : 0 ≤ (1 / 2 : ℝ) ^ (k * T) := by positivity
      calc alphaM algS M ws * ((1 / 2 : ℝ) ^ (k * T) * (avgRatio M ws - 1))
          ≤ alphaM algS M ws * ((1 / 2 : ℝ) ^ (k * T) * |avgRatio M ws - 1|) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (le_abs_self _) hu0) ha0
        _ ≤ 1 * ((1 / 2 : ℝ) ^ (k * T) * |avgRatio M ws - 1|) :=
            mul_le_mul_of_nonneg_right ha1 (mul_nonneg hu0 (abs_nonneg _))
        _ = (1 / 2 : ℝ) ^ (k * T) * |avgRatio M ws - 1| := one_mul _
    have hstep2 :
        (∑ ws : Fin T → Ctx k, (1 / 2 : ℝ) ^ (k * T) * |avgRatio M ws - 1|) ≤
        ε / 2 + (((5 / 4 : ℝ) ^ N - 1) / (k : ℝ)) / (2 * ε) := by
      calc (∑ ws : Fin T → Ctx k, (1 / 2 : ℝ) ^ (k * T) * |avgRatio M ws - 1|)
          ≤ ∑ ws : Fin T → Ctx k,
              (1 / 2 : ℝ) ^ (k * T) * (ε / 2 + (avgRatio M ws - 1) ^ 2 / (2 * ε)) := by
            refine Finset.sum_le_sum (fun ws _ => mul_le_mul_of_nonneg_left ?_ (by positivity))
            exact abs_le_am_gm _ hε_pos
        _ = (∑ _ws : Fin T → Ctx k, (1 / 2 : ℝ) ^ (k * T)) * (ε / 2) +
            (∑ ws : Fin T → Ctx k, (1 / 2 : ℝ) ^ (k * T) * (avgRatio M ws - 1) ^ 2) / (2 * ε) := by
            rw [Finset.sum_mul, Finset.sum_div, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro ws _; ring
        _ = ε / 2 + (((5 / 4 : ℝ) ^ N - 1) / (k : ℝ)) / (2 * ε) := by
            rw [hunif, one_mul, chi_sq_mixture_identity hk1 M, hMc]
    have hpow54 : (5 / 4 : ℝ) ^ N ≤ (2 : ℝ) ^ N :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) N
    have hk_real : 16 * (T : ℝ) ^ (2 * N) * (2 : ℝ) ^ N ≤ (k : ℝ) := by
      exact_mod_cast hk
    have hterm2 : (((5 / 4 : ℝ) ^ N - 1) / (k : ℝ)) / (2 * ε) ≤ 1 / (8 * (T : ℝ) ^ N) := by
      have hnum : (5 / 4 : ℝ) ^ N - 1 ≤ (2 : ℝ) ^ N := by linarith
      have h2ε_eq : 2 * ε = 1 / (2 * (T : ℝ) ^ N) := by
        dsimp [ε]; field_simp [ne_of_gt hTN_pos]; ring
      rw [h2ε_eq]
      have hdiv1 : ((5 / 4 : ℝ) ^ N - 1) / (k : ℝ) ≤
          (2 : ℝ) ^ N / (16 * (T : ℝ) ^ (2 * N) * (2 : ℝ) ^ N) := by
        have h16pos : 0 < 16 * (T : ℝ) ^ (2 * N) * (2 : ℝ) ^ N := by positivity
        have h54_nn : 0 ≤ (5 / 4 : ℝ) ^ N - 1 := by
          have : (1 : ℝ) ≤ (5 / 4 : ℝ) ^ N := one_le_pow₀ (by norm_num)
          linarith
        calc ((5 / 4 : ℝ) ^ N - 1) / (k : ℝ)
            ≤ ((5 / 4 : ℝ) ^ N - 1) / (16 * (T : ℝ) ^ (2 * N) * (2 : ℝ) ^ N) :=
              div_le_div_of_nonneg_left h54_nn h16pos hk_real
          _ ≤ (2 : ℝ) ^ N / (16 * (T : ℝ) ^ (2 * N) * (2 : ℝ) ^ N) :=
              div_le_div_of_nonneg_right hnum (le_of_lt h16pos)
      have h2N_ne : (2 : ℝ) ^ N ≠ 0 := by positivity
      have hTN_ne : (T : ℝ) ^ N ≠ 0 := ne_of_gt hTN_pos
      have hdiv2 :
          ((2 : ℝ) ^ N / (16 * (T : ℝ) ^ (2 * N) * (2 : ℝ) ^ N)) / (1 / (2 * (T : ℝ) ^ N)) =
          1 / (8 * (T : ℝ) ^ N) := by
        rw [mul_comm 2 N, pow_mul (T : ℝ) N 2]
        field_simp [h2N_ne, hTN_ne]
        ring
      have hpos_d : 0 ≤ 1 / (2 * (T : ℝ) ^ N) := by positivity
      calc (((5 / 4 : ℝ) ^ N - 1) / (k : ℝ)) / (1 / (2 * (T : ℝ) ^ N))
          ≤ ((2 : ℝ) ^ N / (16 * (T : ℝ) ^ (2 * N) * (2 : ℝ) ^ N)) / (1 / (2 * (T : ℝ) ^ N)) :=
            div_le_div_of_nonneg_right hdiv1 hpos_d
        _ = 1 / (8 * (T : ℝ) ^ N) := hdiv2
    have hε2 : ε / 2 = 1 / (8 * (T : ℝ) ^ N) := by
      dsimp [ε]; field_simp [ne_of_gt hTN_pos]; ring
    linarith
  calc (∑ M ∈ (Finset.univ : Finset (Fin T)).powersetCard N,
        ((1 / (k : ℝ)) *
          (∑ i : Fin k, ∑ ws : Fin T → Ctx k,
            alphaM algS M ws * ((1 / 2 : ℝ) ^ (k * T) * ratioMask M i ws)) -
          (∑ ws : Fin T → Ctx k, alphaM algS M ws * (1 / 2 : ℝ) ^ (k * T))))
      ≤ ∑ _M ∈ (Finset.univ : Finset (Fin T)).powersetCard N, (1 / (4 * (T : ℝ) ^ N)) :=
        Finset.sum_le_sum hper_M
    _ = (((Finset.univ : Finset (Fin T)).powersetCard N).card : ℝ) * (1 / (4 * (T : ℝ) ^ N)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (T : ℝ) ^ N * (1 / (4 * (T : ℝ) ^ N)) := by
        rw [Finset.card_powersetCard, Finset.card_fin]
        have hch : ((T.choose N : ℕ) : ℝ) ≤ (T : ℝ) ^ N := by
          exact_mod_cast nat_choose_le_pow T N
        exact mul_le_mul_of_nonneg_right hch (by positivity)
    _ = 1 / 4 := by
        field_simp [ne_of_gt hTN_pos]

/-- **Randomized Improper/Proper Reveal TV Bound**:
    For ANY randomized contextual bandit algorithm `alg` (proper or improper), `T ≥ 1`, `N ≤ T`,
    and `k ≥ 16 * T ^ (2 * N) * 2 ^ N`, there exists an environment `i_star : Fin k` such that
      `randProbGeN (envCoord i_star) alg N ≤ randProbGeN (env0 k) alg N + 1 / 4`. -/
theorem rand_improper_reveal_tv_bound {k T N : ℕ}
    (hT : 1 ≤ T) (hNT : N ≤ T) (hk : 16 * T ^ (2 * N) * 2 ^ N ≤ k)
    (alg : RandCBAlg (Ctx k) 3) :
    ∃ i_star : Fin k,
      randProbGeN (envCoord i_star) T alg N ≤
        randProbGeN (env0 k) T alg N + 1 / 4 := by
  have hk1 : 1 ≤ k := by
    have : 1 ≤ T ^ (2 * N) := Nat.one_le_pow _ _ hT
    have : 1 ≤ 2 ^ N := Nat.one_le_pow _ _ (by decide)
    nlinarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
  have havg :
      ((1 / (k : ℝ)) * ∑ i : Fin k, randProbGeN (envCoord i) T alg N) -
        randProbGeN (env0 k) T alg N ≤ 1 / 4 := by
    unfold randProbGeN
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    calc (∑ r : alg.R_alg,
          ((∑ i : Fin k, (1 / (k : ℝ)) * (alg.pmf.prob r * detProbGeN (envCoord i) T (alg.policy r) N)) -
            alg.pmf.prob r * detProbGeN (env0 k) T (alg.policy r) N))
        = ∑ r : alg.R_alg, alg.pmf.prob r *
            (((1 / (k : ℝ)) * ∑ i : Fin k, detProbGeN (envCoord i) T (alg.policy r) N) -
              detProbGeN (env0 k) T (alg.policy r) N) := by
          apply Finset.sum_congr rfl
          intro r _
          simp_rw [← Finset.mul_sum]
          ring
      _ ≤ ∑ r : alg.R_alg, alg.pmf.prob r * (1 / 4 : ℝ) := by
          refine Finset.sum_le_sum (fun r _ => mul_le_mul_of_nonneg_left ?_ (alg.pmf.nonneg r))
          exact det_improper_reveal_tv_bound hT hNT hk (alg.policy r)
      _ = 1 / 4 := by
          rw [← Finset.sum_mul, alg.pmf.sum_eq_one, one_mul]
  by_contra h_all
  push_neg at h_all
  have hsum_gt :
      (k : ℝ) * (randProbGeN (env0 k) T alg N + 1 / 4) <
        ∑ i : Fin k, randProbGeN (envCoord i) T alg N := by
    have h0 : Finset.Nonempty (Finset.univ : Finset (Fin k)) := ⟨⟨0, hk1⟩, Finset.mem_univ _⟩
    calc (k : ℝ) * (randProbGeN (env0 k) T alg N + 1 / 4)
        = ∑ _i : Fin k, (randProbGeN (env0 k) T alg N + 1 / 4) := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      _ < ∑ i : Fin k, randProbGeN (envCoord i) T alg N :=
            Finset.sum_lt_sum_of_nonempty h0 (fun i _ => h_all i)
  have hdiv_gt :
      randProbGeN (env0 k) T alg N + 1 / 4 <
        (1 / (k : ℝ)) * ∑ i : Fin k, randProbGeN (envCoord i) T alg N := by
    have h1 := mul_lt_mul_of_pos_left hsum_gt (one_div_pos.mpr hk_pos)
    rwa [← mul_assoc, one_div_mul_cancel hk_ne, one_mul] at h1
  linarith

/-- **Regret Dichotomy Theorem**:
    For ANY randomized algorithm `alg`, if `1 ≤ N`, `2 * N ≤ T`, `k ≥ 16 * T^(2*N) * 2^N`,
    and `randRegret (env0 k) T alg (pi0 k) ≤ N / 16`, then there exists `i_star : Fin k` such that
      `randRegret (envCoord i_star) T alg (piCoord i_star) ≥ T / 64`. -/
theorem exists_env_large_regret_of_small_env0_regret {k T N : ℕ}
    (hN : 1 ≤ N) (h2NT : 2 * N ≤ T) (hk : 16 * T ^ (2 * N) * 2 ^ N ≤ k)
    (alg : RandCBAlg (Ctx k) 3)
    (hreg0 : randRegret (env0 k) T alg (pi0 k) ≤ (N : ℝ) / 16) :
    ∃ i_star : Fin k, (T : ℝ) / 64 ≤ randRegret (envCoord i_star) T alg (piCoord i_star) := by
  have hT : 1 ≤ T := by omega
  have hNT : N ≤ T := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  -- Step 1: Markov's inequality bounds `randProbGeN (env0 k) T alg N ≤ 1 / 2`.
  have hmarkov_det : ∀ dAlg : DetCBAlg (Ctx k) 3,
      (N : ℝ) * detProbGeN (env0 k) T dAlg N ≤ 8 * detRegret (env0 k) T dAlg (pi0 k) := by
    intro dAlg
    rw [detRegret_env0_eq, ← mul_assoc]
    norm_num
    unfold detProbGeN env0
    dsimp only
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro ωs _
    have hp : 0 ≤ trajProb (env0 k).pmf ωs := trajProb_nonneg (env0 k).pmf ωs
    by_cases hge : N ≤ numReveals (playActions mkCtx mkLoss T dAlg ωs)
    · rw [if_pos hge]
      have hge_r : (N : ℝ) ≤ (numReveals (playActions mkCtx mkLoss T dAlg ωs) : ℝ) := by
        exact_mod_cast hge
      calc (N : ℝ) * trajProb (env0 k).pmf ωs
          = trajProb (env0 k).pmf ωs * (N : ℝ) := mul_comm _ _
        _ ≤ trajProb (env0 k).pmf ωs *
            (numReveals (playActions mkCtx mkLoss T dAlg ωs) : ℝ) :=
            mul_le_mul_of_nonneg_left hge_r hp
    · rw [if_neg hge, mul_zero]
      exact mul_nonneg hp (Nat.cast_nonneg _)
  have hmarkov_rand :
      (N : ℝ) * randProbGeN (env0 k) T alg N ≤ 8 * randRegret (env0 k) T alg (pi0 k) := by
    unfold randProbGeN randRegret
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro r _
    have hdet := hmarkov_det (alg.policy r)
    have hp : 0 ≤ alg.pmf.prob r := alg.pmf.nonneg r
    calc (N : ℝ) * (alg.pmf.prob r * detProbGeN (env0 k) T (alg.policy r) N)
        = alg.pmf.prob r * ((N : ℝ) * detProbGeN (env0 k) T (alg.policy r) N) := by ring
      _ ≤ alg.pmf.prob r * (8 * detRegret (env0 k) T (alg.policy r) (pi0 k)) :=
          mul_le_mul_of_nonneg_left hdet hp
      _ = 8 * (alg.pmf.prob r * detRegret (env0 k) T (alg.policy r) (pi0 k)) := by ring
  have hp0_le_half : randProbGeN (env0 k) T alg N ≤ 1 / 2 := by
    have h1 : (N : ℝ) * randProbGeN (env0 k) T alg N ≤ (N : ℝ) * (1 / 2 : ℝ) := by
      linarith
    exact le_of_mul_le_mul_left h1 hN_pos
  -- Step 2: Obtain `i_star : Fin k` with `randProbGeN (envCoord i_star) T alg N ≤ 3 / 4`.
  obtain ⟨i_star, hi_star⟩ := rand_improper_reveal_tv_bound hT hNT hk alg
  have hpi_le : randProbGeN (envCoord i_star) T alg N ≤ 3 / 4 := by linarith
  refine ⟨i_star, ?_⟩
  -- Step 3: Lower-bound regret in `envCoord i_star` via complementary event `numReveals < N`.
  have hcomp_det : ∀ dAlg : DetCBAlg (Ctx k) 3,
      (((T - N : ℕ) : ℝ) / 8) * (1 - detProbGeN (envCoord i_star) T dAlg N) ≤
        detRegret (envCoord i_star) T dAlg (piCoord i_star) := by
    intro dAlg
    have hge := detRegret_envCoord_ge hNT i_star dAlg
    have hsum1 :
        (∑ ωs : Fin T → Latent k,
          if numReveals (playActions mkCtx mkLoss T dAlg ωs) < N then
            trajProb (envCoord i_star).pmf ωs
          else 0) =
        1 - detProbGeN (envCoord i_star) T dAlg N := by
      unfold detProbGeN
      change (∑ ωs : Fin T → Latent k,
          if numReveals (playActions mkCtx mkLoss T dAlg ωs) < N then
            trajProb (envCoord i_star).pmf ωs
          else 0) =
        1 - ∑ ωs : Fin T → Latent k,
          if N ≤ numReveals (playActions mkCtx mkLoss T dAlg ωs) then
            trajProb (envCoord i_star).pmf ωs
          else 0
      have htot : (∑ ωs : Fin T → Latent k, trajProb (envCoord i_star).pmf ωs) = 1 :=
        sum_trajProb_eq_one (envCoord i_star).pmf T
      have hpart_ω :
          (∑ ωs : Fin T → Latent k,
            if numReveals (playActions mkCtx mkLoss T dAlg ωs) < N then
              trajProb (envCoord i_star).pmf ωs
            else 0) +
          (∑ ωs : Fin T → Latent k,
            if N ≤ numReveals (playActions mkCtx mkLoss T dAlg ωs) then
              trajProb (envCoord i_star).pmf ωs
            else 0) = 1 := by
        rw [← Finset.sum_add_distrib, ← htot]
        apply Finset.sum_congr rfl
        intro ωs _
        by_cases hlt : numReveals (playActions mkCtx mkLoss T dAlg ωs) < N
        · rw [if_pos hlt, if_neg (not_le.mpr hlt), add_zero]
        · rw [if_neg hlt, if_pos (not_lt.mp hlt), zero_add]
      linarith
    rwa [hsum1] at hge
  have hreg_ge :
      (((T - N : ℕ) : ℝ) / 8) * (1 - randProbGeN (envCoord i_star) T alg N) ≤
        randRegret (envCoord i_star) T alg (piCoord i_star) := by
    unfold randRegret randProbGeN
    calc (((T - N : ℕ) : ℝ) / 8) *
          (1 - ∑ r : alg.R_alg, alg.pmf.prob r * detProbGeN (envCoord i_star) T (alg.policy r) N)
        = ∑ r : alg.R_alg, alg.pmf.prob r *
            ((((T - N : ℕ) : ℝ) / 8) *
              (1 - detProbGeN (envCoord i_star) T (alg.policy r) N)) := by
            conv_lhs => rw [← alg.pmf.sum_eq_one, ← Finset.sum_sub_distrib, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro r _; ring
      _ ≤ ∑ r : alg.R_alg, alg.pmf.prob r *
            detRegret (envCoord i_star) T (alg.policy r) (piCoord i_star) := by
            refine Finset.sum_le_sum (fun r _ => mul_le_mul_of_nonneg_left ?_ (alg.pmf.nonneg r))
            exact hcomp_det (alg.policy r)
  have hTN_half : (T : ℝ) / 2 ≤ ((T - N : ℕ) : ℝ) := by
    rw [Nat.cast_sub hNT]
    have : 2 * (N : ℝ) ≤ (T : ℝ) := by exact_mod_cast h2NT
    linarith
  have hprob_quarter : (1 / 4 : ℝ) ≤ 1 - randProbGeN (envCoord i_star) T alg N := by
    linarith
  calc (T : ℝ) / 64 = ((T : ℝ) / 2 / 8) * (1 / 4 : ℝ) := by ring
    _ ≤ (((T - N : ℕ) : ℝ) / 8) * (1 - randProbGeN (envCoord i_star) T alg N) := by
        apply mul_le_mul
        · linarith
        · exact hprob_quarter
        · norm_num
        · positivity
    _ ≤ randRegret (envCoord i_star) T alg (piCoord i_star) := hreg_ge

/-! ## Section 5: Complete Negative Resolution of Open Problems 2, 1b, and 1a -/

/-- Elementary logarithm upper bound `Real.log x ≤ x ^ δ / δ` for all `x ≥ 1, δ > 0`. -/
lemma log_le_rpow_div {x δ : ℝ} (hx : 1 ≤ x) (hδ : 0 < δ) :
    Real.log x ≤ x ^ δ / δ := by
  have hx0 : 0 < x := by linarith
  have hrpos : 0 < x ^ δ := Real.rpow_pos_of_pos hx0 δ
  have h1 := Real.log_le_sub_one_of_pos hrpos
  rw [Real.log_rpow hx0 δ] at h1
  rw [le_div_iff₀ hδ]
  linarith

/-- Archimedean power existence: for any `γ > 0` and `R : ℝ`, there exists `T : ℕ` (`T ≥ 4`)
    such that `R ≤ (T : ℝ) ^ γ`. -/
lemma exists_nat_rpow_ge {γ : ℝ} (hγ : 0 < γ) (R : ℝ) :
    ∃ T : ℕ, 4 ≤ T ∧ R ≤ (T : ℝ) ^ γ := by
  let B : ℝ := max 4 ((max 1 R) ^ (1 / γ))
  refine ⟨Nat.ceil B + 4, by omega, ?_⟩
  have hB_le_T : B ≤ ((Nat.ceil B + 4 : ℕ) : ℝ) := by
    push_cast
    linarith [Nat.le_ceil B]
  have hR_le_T : (max 1 R) ^ (1 / γ) ≤ ((Nat.ceil B + 4 : ℕ) : ℝ) :=
    le_trans (le_max_right _ _) hB_le_T
  have hrpow := Real.rpow_le_rpow (by positivity) hR_le_T (le_of_lt hγ)
  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (ne_of_gt hγ), Real.rpow_one] at hrpow
  exact le_trans (le_max_right 1 R) hrpow

/-- **Master Quantitative Impossibility Theorem (Stronger than Open Problem 2)**:
    For EVERY exponent `α ∈ [1/2, 1)`, constant `C > 0`, and polynomial degree `p : ℕ`,
    there exist horizon `T ≥ 4` and dimension `k ≥ 2` (defining `K = 3, M = 2`, strictly nested
    `FClass1 k ⊂ FClass2 k` of sizes `2` and `k + 2`) such that FOR EVERY randomized proper or
    improper algorithm `alg : RandCBAlg (Ctx k) 3` (even one tailored specifically to `(T, k)`!),
    EITHER:
      (1) in `env0 k` (`f_star = f0 k ∈ FClass1 k`), regret strictly exceeds
          `C * (3 + 2 + max 1 (log (log |FClass2 k|)))^p * T^α * (log |FClass1 k|)^(1 - α)`, OR
      (2) there exists `i_star : Fin k` such that in `envCoord i_star` (`f_star = fCoord i_star ∈ FClass2 k`),
          regret strictly exceeds
          `C * (3 + 2 + max 1 (log (log |FClass2 k|)))^p * T^α * (log |FClass2 k|)^(1 - α)`. -/
theorem exists_hard_realizable_instance_for_any_alg
    {α : ℝ} (_hα_lo : 1 / 2 ≤ α) (hα_hi : α < 1)
    {C : ℝ} (hC : 0 < C) (p : ℕ) :
    ∃ (T k : ℕ), 4 ≤ T ∧ 2 ≤ k ∧
      ∀ alg : RandCBAlg (Ctx k) 3,
        (C * (3 + 2 + max 1 (Real.log (Real.log ((FClass2 k).card : ℝ)))) ^ p *
            (T : ℝ) ^ α * (Real.log ((FClass1 k).card : ℝ)) ^ (1 - α) <
          randRegret (env0 k) T alg (pi0 k)) ∨
        (∃ i_star : Fin k,
          C * (3 + 2 + max 1 (Real.log (Real.log ((FClass2 k).card : ℝ)))) ^ p *
              (T : ℝ) ^ α * (Real.log ((FClass2 k).card : ℝ)) ^ (1 - α) <
            randRegret (envCoord i_star) T alg (piCoord i_star)) := by
  let ε : ℝ := (1 - α) / 4
  have hε : 0 < ε := by dsimp [ε]; linarith
  let β : ℝ := α + 2 * ε
  have hβ_pos : 0 < β := by dsimp [β]; linarith
  have h1_sub_β : 1 - β = 2 * ε := by dsimp [β, ε]; ring
  let γ : ℝ := min ε (4 * ε ^ 2)
  have hγ : 0 < γ := lt_min hε (by positivity)
  let δ : ℝ := γ / ((p : ℝ) + 2)
  have hδ : 0 < δ := div_pos hγ (by positivity)
  obtain ⟨M_poly, hM_poly_def⟩ : ∃ M_poly : ℝ, M_poly = C * (6 + 4 / δ) ^ p := ⟨_, rfl⟩
  have hM_poly_pos : 0 < M_poly := by rw [hM_poly_def]; positivity
  obtain ⟨K_big, hK_big_def⟩ :
      ∃ K_big : ℝ, K_big = max (max 16 (32 * M_poly + 1)) (64 * M_poly * (1 + 20 / δ) + 1) :=
    ⟨_, rfl⟩
  have h16_le_K : (16 : ℝ) ≤ K_big := by
    rw [hK_big_def]; exact le_trans (le_max_left 16 _) (le_max_left _ _)
  have h32M_le_K : 32 * M_poly + 1 ≤ K_big := by
    rw [hK_big_def]; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have h64M_le_K : 64 * M_poly * (1 + 20 / δ) + 1 ≤ K_big := by
    rw [hK_big_def]; exact le_max_right _ _
  clear hK_big_def
  obtain ⟨T, hT4, hT_rpow⟩ := exists_nat_rpow_ge hγ K_big
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast (by omega : 1 ≤ T)
  have hT_pos : (0 : ℝ) < (T : ℝ) := by linarith only [hT1]
  -- Verify `T^ε ≥ K_big` and `T^(4*ε^2) ≥ K_big` and `T^β ≥ 2` and `T^(2*ε) ≥ 4`.
  have hT_ε : K_big ≤ (T : ℝ) ^ ε :=
    le_trans hT_rpow (Real.rpow_le_rpow_of_exponent_le hT1 (min_le_left _ _))
  have hT_4ε2 : K_big ≤ (T : ℝ) ^ (4 * ε ^ 2) :=
    le_trans hT_rpow (Real.rpow_le_rpow_of_exponent_le hT1 (min_le_right _ _))
  have hT_2ε : 16 ≤ (T : ℝ) ^ (2 * ε) := by
    have hle : ε ≤ 2 * ε := by linarith only [hε]
    exact le_trans h16_le_K (le_trans hT_ε (Real.rpow_le_rpow_of_exponent_le hT1 hle))
  have hT_β_ge2 : 4 ≤ (T : ℝ) ^ β := by
    have h2ε_le_β : 2 * ε ≤ β := by dsimp [β]; linarith only [_hα_lo]
    have hle := Real.rpow_le_rpow_of_exponent_le hT1 h2ε_le_β
    linarith only [hT_2ε, hle]
  -- Choose `N = Nat.floor (T^β)` and `k = 16 * T^(2*N) * 2^N` opaquely so `isDefEq` never unfolds them.
  obtain ⟨N, hN_def⟩ : ∃ N : ℕ, N = Nat.floor ((T : ℝ) ^ β) := ⟨_, rfl⟩
  have hN_le_rpow : (N : ℝ) ≤ (T : ℝ) ^ β := by
    rw [hN_def]; exact Nat.floor_le (by positivity)
  have hrpow_lt_N1 : (T : ℝ) ^ β - 1 < (N : ℝ) := by
    rw [hN_def]
    have hfl := Nat.lt_floor_add_one ((T : ℝ) ^ β)
    linarith only [hfl]
  have hN1 : 1 ≤ N := by
    rw [hN_def]
    exact Nat.le_floor (by norm_num; linarith only [hT_β_ge2])
  clear hN_def
  have hN_ge_half_rpow : (1 / 2 : ℝ) * (T : ℝ) ^ β ≤ (N : ℝ) := by
    linarith only [hrpow_lt_N1, hT_β_ge2]
  have h2NT : 2 * N ≤ T := by
    have hsum_exp : β + 2 * ε = 1 := by dsimp [β, ε]; ring
    have hprod_T : (T : ℝ) ^ β * (T : ℝ) ^ (2 * ε) = (T : ℝ) := by
      rw [← Real.rpow_add hT_pos, hsum_exp, Real.rpow_one]
    have h2N_r : ((2 * N : ℕ) : ℝ) ≤ (T : ℝ) := by
      push_cast
      have hβ_nn : 0 ≤ (T : ℝ) ^ β := Real.rpow_nonneg (le_of_lt hT_pos) β
      calc 2 * (N : ℝ) ≤ 2 * (T : ℝ) ^ β := by linarith only [hN_le_rpow]
        _ ≤ (T : ℝ) ^ (2 * ε) * (T : ℝ) ^ β :=
            mul_le_mul_of_nonneg_right (by linarith only [hT_2ε]) hβ_nn
        _ = (T : ℝ) := by rw [mul_comm, hprod_T]
    exact Nat.cast_le.mp h2N_r
  obtain ⟨k, hk_def⟩ : ∃ k : ℕ, k = 16 * T ^ (2 * N) * 2 ^ N := ⟨_, rfl⟩
  have hk_ge_bound : 16 * T ^ (2 * N) * 2 ^ N ≤ k := le_of_eq hk_def.symm
  have hk_ge16 : 16 ≤ k := by
    have h1 : 1 ≤ T ^ (2 * N) := Nat.one_le_pow _ _ (by omega)
    have h2 : 1 ≤ 2 ^ N := Nat.one_le_pow _ _ (by decide)
    have hprod : 1 ≤ T ^ (2 * N) * 2 ^ N := Nat.mul_le_mul h1 h2
    rw [hk_def, mul_assoc]
    omega
  have hk2 : 2 ≤ k := by omega
  have hk_add2_le : k + 2 ≤ T ^ (6 * N) := by
    have h32_le_T3 : 32 ≤ T ^ 3 := by
      have : 4 ^ 3 ≤ T ^ 3 := Nat.pow_le_pow_left hT4 3
      omega
    have h2N_le_TN : 2 ^ N ≤ T ^ N := Nat.pow_le_pow_left (by omega) N
    calc k + 2 ≤ 2 * k := by omega
      _ = 32 * T ^ (2 * N) * 2 ^ N := by rw [hk_def]; ring
      _ ≤ T ^ 3 * T ^ (2 * N) * T ^ N :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ h32_le_T3) h2N_le_TN
      _ = T ^ (3 + 2 * N + N) := by rw [← pow_add, ← pow_add]
      _ ≤ T ^ (6 * N) := Nat.pow_le_pow_right (by omega) (by omega)
  clear hk_def
  refine ⟨T, k, hT4, hk2, ?_⟩
  have hcard2_pos : (0 : ℝ) < ((FClass2 k).card : ℝ) := by
    rw [card_FClass2]; exact_mod_cast (by omega : 0 < k + 2)
  have hlogF2_nn : 0 ≤ Real.log ((FClass2 k).card : ℝ) := by
    rw [card_FClass2]
    exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k + 2))
  have hlogF2_le_6N : Real.log ((FClass2 k).card : ℝ) ≤ 6 * (N : ℝ) * Real.log (T : ℝ) := by
    rw [card_FClass2]
    have hle_r : ((k + 2 : ℕ) : ℝ) ≤ ((T ^ (6 * N) : ℕ) : ℝ) := by exact_mod_cast hk_add2_le
    have hpos_k2 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
    have hlog := Real.log_le_log hpos_k2 hle_r
    rw [Nat.cast_pow, Real.log_pow] at hlog
    simpa [Nat.cast_mul] using hlog
  have hlogF2_le_T4 : Real.log ((FClass2 k).card : ℝ) ≤ (T : ℝ) ^ (4 : ℕ) := by
    have hNT_r : (N : ℝ) ≤ (T : ℝ) := by
      have : N ≤ T := by omega
      exact_mod_cast this
    have hlogT_le_T : Real.log (T : ℝ) ≤ (T : ℝ) := by
      have := Real.log_le_sub_one_of_pos hT_pos
      linarith
    have hlogT_nn : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg hT1
    have hT4_r : (4 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT4
    have hT2_ge16 : 16 ≤ (T : ℝ) ^ (2 : ℕ) := by nlinarith
    have hT4_sq : (T : ℝ) ^ (4 : ℕ) = (T : ℝ) ^ (2 : ℕ) * (T : ℝ) ^ (2 : ℕ) := by ring
    calc Real.log ((FClass2 k).card : ℝ)
        ≤ 6 * (N : ℝ) * Real.log (T : ℝ) := hlogF2_le_6N
      _ ≤ 6 * (T : ℝ) * (T : ℝ) := by nlinarith
      _ = 6 * (T : ℝ) ^ (2 : ℕ) := by ring
      _ ≤ (T : ℝ) ^ (2 : ℕ) * (T : ℝ) ^ (2 : ℕ) := by nlinarith
      _ = (T : ℝ) ^ (4 : ℕ) := hT4_sq.symm
  have hmax_loglog :
      max 1 (Real.log (Real.log ((FClass2 k).card : ℝ))) ≤ 1 + 4 * Real.log (T : ℝ) := by
    have hlogT_nn : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg hT1
    apply max_le
    · linarith
    · by_cases h1 : Real.log ((FClass2 k).card : ℝ) ≤ 1
      · by_cases h0 : Real.log ((FClass2 k).card : ℝ) ≤ 0
        · have heq0 : Real.log ((FClass2 k).card : ℝ) = 0 := le_antisymm h0 hlogF2_nn
          rw [heq0, Real.log_zero]
          linarith
        · push_neg at h0
          have := Real.log_nonpos (le_of_lt h0) h1
          linarith
      · push_neg at h1
        have hpos_l : 0 < Real.log ((FClass2 k).card : ℝ) := by linarith
        have hll := Real.log_le_log hpos_l hlogF2_le_T4
        rw [Real.log_pow] at hll
        push_cast at hll
        linarith
  have hbase_nn : 0 ≤ 3 + 2 + max 1 (Real.log (Real.log ((FClass2 k).card : ℝ))) := by
    have : (1 : ℝ) ≤ max 1 (Real.log (Real.log ((FClass2 k).card : ℝ))) := le_max_left _ _
    linarith
  have hprefactor_nn :
      0 ≤ C * (3 + 2 + max 1 (Real.log (Real.log ((FClass2 k).card : ℝ)))) ^ p * (T : ℝ) ^ α :=
    mul_nonneg (mul_nonneg (le_of_lt hC) (pow_nonneg hbase_nn p)) (Real.rpow_nonneg (le_of_lt hT_pos) α)
  have hprefactor :
      C * (3 + 2 + max 1 (Real.log (Real.log ((FClass2 k).card : ℝ)))) ^ p ≤
        M_poly * (T : ℝ) ^ ((p : ℝ) * δ) := by
    have h1_le_Tδ : 1 ≤ (T : ℝ) ^ δ := Real.one_le_rpow hT1 (le_of_lt hδ)
    have hlog_Tδ : Real.log (T : ℝ) ≤ (T : ℝ) ^ δ / δ := log_le_rpow_div hT1 hδ
    have hbase :
        3 + 2 + max 1 (Real.log (Real.log ((FClass2 k).card : ℝ))) ≤
          (6 + 4 / δ) * (T : ℝ) ^ δ := by
      have hdiv_eq : 4 * ((T : ℝ) ^ δ / δ) = (4 / δ) * (T : ℝ) ^ δ := by ring
      calc 3 + 2 + max 1 (Real.log (Real.log ((FClass2 k).card : ℝ)))
          ≤ 6 + 4 * Real.log (T : ℝ) := by linarith
        _ ≤ 6 * 1 + 4 * ((T : ℝ) ^ δ / δ) := by linarith
        _ ≤ 6 * (T : ℝ) ^ δ + (4 / δ) * (T : ℝ) ^ δ := by linarith
        _ = (6 + 4 / δ) * (T : ℝ) ^ δ := by ring
    have hpow := pow_le_pow_left₀ hbase_nn hbase p
    rw [mul_pow, ← Real.rpow_natCast ((T : ℝ) ^ δ) p, ← Real.rpow_mul (by positivity),
      mul_comm δ (p : ℝ)] at hpow
    calc C * (3 + 2 + max 1 (Real.log (Real.log ((FClass2 k).card : ℝ)))) ^ p
        ≤ C * ((6 + 4 / δ) ^ p * (T : ℝ) ^ ((p : ℝ) * δ)) :=
          mul_le_mul_of_nonneg_left hpow (le_of_lt hC)
      _ = M_poly * (T : ℝ) ^ ((p : ℝ) * δ) := by rw [hM_poly_def]; ring
  clear hM_poly_def
  intro alg
  by_cases hreg0 : randRegret (env0 k) T alg (pi0 k) ≤ (N : ℝ) / 16
  · -- Small regret on `env0 k` forces `≥ T / 64` regret on some `envCoord i_star`.
    right
    obtain ⟨i_star, hi_star⟩ :=
      exists_env_large_regret_of_small_env0_regret hN1 h2NT hk_ge_bound alg hreg0
    refine ⟨i_star, ?_⟩
    -- Upper-bound `log |FClass2 k| ≤ (6 / δ) * T^(β + δ)`.
    have hlogT_nn : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg hT1
    have hlogF2_rpow :
        Real.log ((FClass2 k).card : ℝ) ≤ (6 / δ) * (T : ℝ) ^ (β + δ) := by
      have hlog_Tδ : Real.log (T : ℝ) ≤ (T : ℝ) ^ δ / δ := log_le_rpow_div hT1 hδ
      calc Real.log ((FClass2 k).card : ℝ)
          ≤ 6 * (N : ℝ) * Real.log (T : ℝ) := hlogF2_le_6N
        _ ≤ 6 * (T : ℝ) ^ β * ((T : ℝ) ^ δ / δ) := by
            have h1 : 6 * (N : ℝ) ≤ 6 * (T : ℝ) ^ β := by linarith only [hN_le_rpow]
            exact mul_le_mul h1 hlog_Tδ hlogT_nn (by positivity)
        _ = (6 / δ) * ((T : ℝ) ^ β * (T : ℝ) ^ δ) := by ring
        _ = (6 / δ) * (T : ℝ) ^ (β + δ) := by rw [← Real.rpow_add hT_pos]
    have h1a_pos : 0 < 1 - α := by linarith only [hα_hi]
    have h1a_le1 : 1 - α ≤ 1 := by linarith only [_hα_lo]
    have hlog_pow_le :
        (Real.log ((FClass2 k).card : ℝ)) ^ (1 - α) ≤
          (1 + 20 / δ) * (T : ℝ) ^ ((β + δ) * (1 - α)) := by
      have h1 := Real.rpow_le_rpow hlogF2_nn hlogF2_rpow (le_of_lt h1a_pos)
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity)] at h1
      have hconst_le : (6 / δ) ^ (1 - α) ≤ 1 + 20 / δ := by
        have h14_pos : 0 < 14 / δ := by positivity
        have hle_base : 6 / δ ≤ 1 + 20 / δ := by
          have hsum : 6 / δ + 14 / δ = 20 / δ := by ring
          linarith only [h14_pos, hsum]
        have h20_pos : 0 < 20 / δ := by positivity
        have h1_base : 1 ≤ 1 + 20 / δ := by linarith only [h20_pos]
        calc (6 / δ) ^ (1 - α)
            ≤ (1 + 20 / δ) ^ (1 - α) := Real.rpow_le_rpow (by positivity) hle_base (le_of_lt h1a_pos)
          _ ≤ (1 + 20 / δ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1_base h1a_le1
          _ = 1 + 20 / δ := Real.rpow_one _
      calc (Real.log ((FClass2 k).card : ℝ)) ^ (1 - α)
          ≤ (6 / δ) ^ (1 - α) * (T : ℝ) ^ ((β + δ) * (1 - α)) := h1
        _ ≤ (1 + 20 / δ) * (T : ℝ) ^ ((β + δ) * (1 - α)) :=
            mul_le_mul_of_nonneg_right hconst_le (by positivity)
    have hexp_le :
        (p : ℝ) * δ + α + (β + δ) * (1 - α) ≤ 1 - 4 * ε ^ 2 := by
      have hp1_δ : ((p : ℝ) + 1) * δ ≤ γ := by
        dsimp [δ]
        have hp2_pos : (0 : ℝ) < (p : ℝ) + 2 := by positivity
        rw [mul_div_assoc', div_le_iff₀ hp2_pos]
        have hmul : γ * ((p : ℝ) + 2) = ((p : ℝ) + 1) * γ + γ := by ring
        linarith only [hmul, hγ]
      have hγ_le : γ ≤ 4 * ε ^ 2 := min_le_right _ _
      have hδ1a : δ * (1 - α) ≤ δ * 1 := mul_le_mul_of_nonneg_left h1a_le1 (le_of_lt hδ)
      have halg : α + β * (1 - α) = 1 - 8 * ε ^ 2 := by
        dsimp [β, ε]; ring
      have hexp_expand : (p : ℝ) * δ + α + (β + δ) * (1 - α) =
          (p : ℝ) * δ + δ * (1 - α) + (α + β * (1 - α)) := by ring
      have hp1_expand : ((p : ℝ) + 1) * δ = (p : ℝ) * δ + δ * 1 := by ring
      have h4ε2_pos : 0 ≤ 4 * ε ^ 2 := by positivity
      linarith only [hp1_δ, hγ_le, hδ1a, halg, hexp_expand, hp1_expand, h4ε2_pos]
    have hub_lt :
        C * (3 + 2 + max 1 (Real.log (Real.log ((FClass2 k).card : ℝ)))) ^ p *
            (T : ℝ) ^ α * (Real.log ((FClass2 k).card : ℝ)) ^ (1 - α) <
          (T : ℝ) / 64 := by
      have hprod1 :
          C * (3 + 2 + max 1 (Real.log (Real.log ((FClass2 k).card : ℝ)))) ^ p *
              (T : ℝ) ^ α * (Real.log ((FClass2 k).card : ℝ)) ^ (1 - α) ≤
            M_poly * (1 + 20 / δ) * (T : ℝ) ^ (1 - 4 * ε ^ 2) := by
        have hm1 :
            C * (3 + 2 + max 1 (Real.log (Real.log ((FClass2 k).card : ℝ)))) ^ p * (T : ℝ) ^ α ≤
              M_poly * (T : ℝ) ^ ((p : ℝ) * δ) * (T : ℝ) ^ α :=
          mul_le_mul_of_nonneg_right hprefactor (Real.rpow_nonneg (le_of_lt hT_pos) α)
        have hm2 :
            C * (3 + 2 + max 1 (Real.log (Real.log ((FClass2 k).card : ℝ)))) ^ p *
                (T : ℝ) ^ α * (Real.log ((FClass2 k).card : ℝ)) ^ (1 - α) ≤
              (M_poly * (T : ℝ) ^ ((p : ℝ) * δ) * (T : ℝ) ^ α) *
                ((1 + 20 / δ) * (T : ℝ) ^ ((β + δ) * (1 - α))) :=
          mul_le_mul hm1 hlog_pow_le (Real.rpow_nonneg hlogF2_nn _) (by positivity)
        have h_rearrange :
            (M_poly * (T : ℝ) ^ ((p : ℝ) * δ) * (T : ℝ) ^ α) *
              ((1 + 20 / δ) * (T : ℝ) ^ ((β + δ) * (1 - α))) =
            M_poly * (1 + 20 / δ) *
              ((T : ℝ) ^ ((p : ℝ) * δ) * (T : ℝ) ^ α * (T : ℝ) ^ ((β + δ) * (1 - α))) := by ring
        calc C * (3 + 2 + max 1 (Real.log (Real.log ((FClass2 k).card : ℝ)))) ^ p *
                (T : ℝ) ^ α * (Real.log ((FClass2 k).card : ℝ)) ^ (1 - α)
            ≤ M_poly * (1 + 20 / δ) *
                ((T : ℝ) ^ ((p : ℝ) * δ) * (T : ℝ) ^ α * (T : ℝ) ^ ((β + δ) * (1 - α))) := by
              linarith only [hm2, h_rearrange]
          _ = M_poly * (1 + 20 / δ) * (T : ℝ) ^ ((p : ℝ) * δ + α + (β + δ) * (1 - α)) := by
              rw [← Real.rpow_add hT_pos, ← Real.rpow_add hT_pos]
          _ ≤ M_poly * (1 + 20 / δ) * (T : ℝ) ^ (1 - 4 * ε ^ 2) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le hT1 hexp_le) (by positivity)
      have hK_strict : 64 * M_poly * (1 + 20 / δ) < (T : ℝ) ^ (4 * ε ^ 2) := by
        linarith only [h64M_le_K, hT_4ε2]
      have hT_split : (T : ℝ) ^ (4 * ε ^ 2) * (T : ℝ) ^ (1 - 4 * ε ^ 2) = (T : ℝ) := by
        rw [← Real.rpow_add hT_pos]
        ring_nf
        exact Real.rpow_one (T : ℝ)
      have hpos_rem : 0 < (T : ℝ) ^ (1 - 4 * ε ^ 2) := Real.rpow_pos_of_pos hT_pos _
      have hmul_strict := mul_lt_mul_of_pos_right hK_strict hpos_rem
      rw [hT_split] at hmul_strict
      have hassoc : 64 * M_poly * (1 + 20 / δ) * (T : ℝ) ^ (1 - 4 * ε ^ 2) =
          64 * (M_poly * (1 + 20 / δ) * (T : ℝ) ^ (1 - 4 * ε ^ 2)) := by ring
      linarith only [hprod1, hmul_strict, hassoc]
    exact lt_of_lt_of_le hub_lt hi_star
  · -- Large regret on `env0 k` directly violates the `FClass1 k` bound!
    left
    push_neg at hreg0
    have hlog2_le1 : (Real.log ((FClass1 k).card : ℝ)) ^ (1 - α) ≤ 1 := by
      rw [card_FClass1]
      push_cast
      have hl2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have hl2_le1 : Real.log 2 ≤ 1 := by
        have hsub := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        linarith only [hsub]
      calc (Real.log 2) ^ (1 - α)
          ≤ (1 : ℝ) ^ (1 - α) := Real.rpow_le_rpow hl2_nn hl2_le1 (by linarith only [hα_hi])
        _ = 1 := Real.one_rpow _
    have hpδ_le_ε : (p : ℝ) * δ ≤ ε := by
      have hpδ_le_γ : (p : ℝ) * δ ≤ γ := by
        dsimp [δ]
        have hp2_pos : (0 : ℝ) < (p : ℝ) + 2 := by positivity
        rw [mul_div_assoc', div_le_iff₀ hp2_pos]
        have hmul : γ * ((p : ℝ) + 2) = (p : ℝ) * γ + 2 * γ := by ring
        linarith only [hmul, hγ]
      exact le_trans hpδ_le_γ (min_le_left _ _)
    have h32M : 32 * M_poly < (T : ℝ) ^ ε := by
      linarith only [h32M_le_K, hT_ε]
    have hub_le_N16 :
        C * (3 + 2 + max 1 (Real.log (Real.log ((FClass2 k).card : ℝ)))) ^ p *
            (T : ℝ) ^ α * (Real.log ((FClass1 k).card : ℝ)) ^ (1 - α) ≤
          (N : ℝ) / 16 := by
      have hm1 :
          C * (3 + 2 + max 1 (Real.log (Real.log ((FClass2 k).card : ℝ)))) ^ p *
              (T : ℝ) ^ α * (Real.log ((FClass1 k).card : ℝ)) ^ (1 - α) ≤
            M_poly * (T : ℝ) ^ ((p : ℝ) * δ + α) := by
        calc C * (3 + 2 + max 1 (Real.log (Real.log ((FClass2 k).card : ℝ)))) ^ p *
                (T : ℝ) ^ α * (Real.log ((FClass1 k).card : ℝ)) ^ (1 - α)
            ≤ C * (3 + 2 + max 1 (Real.log (Real.log ((FClass2 k).card : ℝ)))) ^ p *
                (T : ℝ) ^ α * 1 :=
              mul_le_mul_of_nonneg_left hlog2_le1 hprefactor_nn
          _ ≤ M_poly * (T : ℝ) ^ ((p : ℝ) * δ) * (T : ℝ) ^ α := by
              rw [mul_one]
              exact mul_le_mul_of_nonneg_right hprefactor (Real.rpow_nonneg (le_of_lt hT_pos) α)
          _ = M_poly * ((T : ℝ) ^ ((p : ℝ) * δ) * (T : ℝ) ^ α) := by ring
          _ = M_poly * (T : ℝ) ^ ((p : ℝ) * δ + α) := by rw [← Real.rpow_add hT_pos]
      have hm2 : M_poly * (T : ℝ) ^ ((p : ℝ) * δ + α) ≤ M_poly * (T : ℝ) ^ (α + ε) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hT1 (by linarith only [hpδ_le_ε])) (le_of_lt hM_poly_pos)
      have hT_split : (T : ℝ) ^ ε * (T : ℝ) ^ (α + ε) = (T : ℝ) ^ β := by
        rw [← Real.rpow_add hT_pos]
        congr 1; dsimp [β]; ring
      have hm3 : 32 * (M_poly * (T : ℝ) ^ (α + ε)) ≤ (T : ℝ) ^ β := by
        have hpos_ae : 0 < (T : ℝ) ^ (α + ε) := Real.rpow_pos_of_pos hT_pos _
        have hlt_mul := mul_lt_mul_of_pos_right h32M hpos_ae
        rw [hT_split] at hlt_mul
        have hassoc : 32 * M_poly * (T : ℝ) ^ (α + ε) =
            32 * (M_poly * (T : ℝ) ^ (α + ε)) := by ring
        linarith only [hlt_mul, hassoc]
      calc C * (3 + 2 + max 1 (Real.log (Real.log ((FClass2 k).card : ℝ)))) ^ p *
              (T : ℝ) ^ α * (Real.log ((FClass1 k).card : ℝ)) ^ (1 - α)
          ≤ M_poly * (T : ℝ) ^ ((p : ℝ) * δ + α) := hm1
        _ ≤ M_poly * (T : ℝ) ^ (α + ε) := hm2
        _ ≤ (T : ℝ) ^ β / 32 := by
            rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 32)]
            simpa [mul_comm] using hm3
        _ ≤ (N : ℝ) / 16 := by linarith only [hN_ge_half_rpow]
    exact lt_of_le_of_lt hub_le_N16 hreg0

/-! ### Verbatim Statements & Negative Resolutions of Open Problems 2, 1b, and 1a -/

/-- General contextual bandit model selection master algorithm (proper or improper):
    given finite context space `X`, action count `K`, horizon `T`, class count `M`, nested
    regression function classes `F`, and induced greedy policy classes `PSeq`, outputs a
    randomized online contextual bandit algorithm `RandCBAlg X K`. -/
def MasterCBAlg : Type 1 :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (K T M : ℕ),
    (Fin M → Finset (RegFn X K)) → (Fin M → Finset (Policy X K)) → RandCBAlg X K

/-- Well-formedness predicate for a nested sequence of `[0, 1]`-valued regression classes
    `F_0 ⊂ F_1 ⊂ ... ⊂ F_{M-1}` with induced greedy policy classes `PSeq_0 ⊂ PSeq_1 ⊂ ... ⊂ PSeq_{M-1}`
    (Section 2, pp. 2-5 of Foster, Krishnamurthy, & Luo, COLT 2020, arXiv:2006.10940v1). -/
def ValidNestedModelSelectionInstance (X : Type) [Fintype X] [DecidableEq X]
    (K M : ℕ) (hM : 2 ≤ M)
    (F : Fin M → Finset (RegFn X K)) (PSeq : Fin M → Finset (Policy X K)) : Prop :=
  2 ≤ (F ⟨0, by omega⟩).card ∧
  2 ≤ (PSeq ⟨0, by omega⟩).card ∧
  (∀ i j : Fin M, i < j → F i ⊂ F j ∧ PSeq i ⊂ PSeq j) ∧
  (∀ m : Fin M, ∀ f ∈ F m, ValidRegFn f ∧ ∃ π ∈ PSeq m, IsGreedyPolicy f π) ∧
  (∀ m : Fin M, ∀ π ∈ PSeq m, ∃ f ∈ F m, IsGreedyPolicy f π)

/-- `master` satisfies the guarantee of **Open Problem 2** (Eq. (4) of arXiv:2006.10940v1)
    at exponent `α` with polynomial parameters `(C, p)`: for EVERY valid nested model-selection
    instance and EVERY stochastic realizable environment `env` with `env.f_star ∈ F m_star` and
    greedy policy `π_star ∈ PSeq m_star`, expected regret is at most
      `C * (K + M + max 1 (log log |F_{M-1}|))^p * T^α * (log |F_{m_star}|)^(1 - α)`. -/
def AchievesOpenProblem2 (master : MasterCBAlg) (α C : ℝ) (p : ℕ) : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (K T M : ℕ)
    (_hK : 2 ≤ K) (_hT : 1 ≤ T) (hM : 2 ≤ M)
    (F : Fin M → Finset (RegFn X K)) (PSeq : Fin M → Finset (Policy X K)),
    ValidNestedModelSelectionInstance X K M hM F PSeq →
    ∀ (env : StochasticRealizableEnv X K) (m_star : Fin M) (π_star : Policy X K),
      env.f_star ∈ F m_star →
      π_star ∈ PSeq m_star →
      IsGreedyPolicy env.f_star π_star →
      randRegret env T (master X K T M F PSeq) π_star ≤
        C * ((K : ℝ) + (M : ℝ) +
          max 1 (Real.log (Real.log ((F ⟨M - 1, by omega⟩).card : ℝ)))) ^ p *
          (T : ℝ) ^ α * (Real.log ((F m_star).card : ℝ)) ^ (1 - α)

/-- Helper packaging `(FClass1 k, FClass2 k)` and `(PiClass1 k, PiClass2 k)` as a valid `M = 2`
    nested model-selection instance for every `k ≥ 1`. -/
noncomputable def hardFSeq (k : ℕ) : Fin 2 → Finset (RegFn (Ctx k) 3)
  | ⟨0, _⟩ => FClass1 k
  | ⟨1, _⟩ => FClass2 k

def hardPiSeq (k : ℕ) : Fin 2 → Finset (Policy (Ctx k) 3)
  | ⟨0, _⟩ => PiClass1 k
  | ⟨1, _⟩ => PiClass2 k

lemma hardSeq_valid {k : ℕ} (hk : 1 ≤ k) :
    ValidNestedModelSelectionInstance (Ctx k) 3 2 (by decide) (hardFSeq k) (hardPiSeq k) := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [hardFSeq, card_FClass1]
  · simp [hardPiSeq, card_PiClass1]
  · intro i j hij
    fin_cases i <;> fin_cases j
    · simp at hij
    · exact ⟨FClass1_ssubset_FClass2 hk, PiClass1_ssubset_PiClass2 hk⟩
    · simp at hij
    · simp at hij
  · intro m f hf
    fin_cases m
    · simp only [hardFSeq, FClass1, Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl
      · exact ⟨f0_valid k, pi0 k, by simp [hardPiSeq, PiClass1], pi0_greedy k⟩
      · exact ⟨fConst0_valid k, piConst0 k, by simp [hardPiSeq, PiClass1], piConst0_greedy k⟩
    · simp only [hardFSeq, FClass2, FClass1, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and] at hf
      rcases hf with (rfl | rfl) | ⟨i, rfl⟩
      · exact ⟨f0_valid k, pi0 k, by simp [hardPiSeq, PiClass2, PiClass1], pi0_greedy k⟩
      · exact ⟨fConst0_valid k, piConst0 k, by simp [hardPiSeq, PiClass2, PiClass1], piConst0_greedy k⟩
      · exact ⟨fCoord_valid i, piCoord i, by simp [hardPiSeq, PiClass2], piCoord_greedy i⟩
  · intro m π hπ
    fin_cases m
    · simp only [hardPiSeq, PiClass1, Finset.mem_insert, Finset.mem_singleton] at hπ
      rcases hπ with rfl | rfl
      · exact ⟨f0 k, by simp [hardFSeq, FClass1], pi0_greedy k⟩
      · exact ⟨fConst0 k, by simp [hardFSeq, FClass1], piConst0_greedy k⟩
    · simp only [hardPiSeq, PiClass2, PiClass1, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and] at hπ
      rcases hπ with (rfl | rfl) | ⟨i, rfl⟩
      · exact ⟨f0 k, by simp [hardFSeq, FClass2, FClass1], pi0_greedy k⟩
      · exact ⟨fConst0 k, by simp [hardFSeq, FClass2, FClass1], piConst0_greedy k⟩
      · exact ⟨fCoord i, by simp [hardFSeq, FClass2], piCoord_greedy i⟩

/-- **Main Theorem 1 — Complete Negative Resolution of Open Problem 2 (`arXiv:2006.10940v1`)**:
    For EVERY exponent `α ∈ [1/2, 1)`, NO contextual bandit algorithm (proper or improper,
    randomized or deterministic) can achieve the realizable stochastic model-selection regret
    guarantee of Open Problem 2 (formalizing Theorem 5 of Marinov & Zimmert, arXiv:2110.13282). -/
theorem open_problem_2_impossible {α : ℝ} (hα_lo : 1 / 2 ≤ α) (hα_hi : α < 1) :
    ¬ ∃ (master : MasterCBAlg) (C : ℝ) (p : ℕ), 0 < C ∧ AchievesOpenProblem2 master α C p := by
  rintro ⟨master, C, p, hC, hAch⟩
  obtain ⟨T, k, hT4, hk2, hhard⟩ := exists_hard_realizable_instance_for_any_alg hα_lo hα_hi hC p
  have hvalid := hardSeq_valid (by omega : 1 ≤ k)
  let alg := master (Ctx k) 3 T 2 (hardFSeq k) (hardPiSeq k)
  rcases hhard alg with hfail0 | ⟨i_star, hfail_i⟩
  · have hbound0 := hAch (Ctx k) 3 T 2 (by decide) (by omega) (by decide)
      (hardFSeq k) (hardPiSeq k) hvalid (env0 k) 0 (pi0 k)
      (by classical simp [env0, hardFSeq, FClass1])
      (by simp [hardPiSeq, PiClass1])
      (pi0_greedy k)
    simp only [hardFSeq] at hbound0
    norm_num at hbound0 hfail0
    linarith
  · have hbound_i := hAch (Ctx k) 3 T 2 (by decide) (by omega) (by decide)
      (hardFSeq k) (hardPiSeq k) hvalid (envCoord i_star) 1 (piCoord i_star)
      (by classical simp [envCoord, hardFSeq, FClass2])
      (by simp [hardPiSeq, PiClass2])
      (piCoord_greedy i_star)
    simp only [hardFSeq] at hbound_i
    norm_num at hbound_i hfail_i
    linarith

/-- `master` satisfies **Open Problem 1b, item 2** (`arXiv:2006.10940v1`, p. 3):
    simultaneous regret `≤ C * (K + M + max 1 (log log |PSeq_{M-1}|))^p * T^α * (log |PSeq_m|)^(1 - α)`
    against ALL `π ∈ PSeq m` for all `m ∈ Fin M` on every valid environment. -/
def AchievesOpenProblem1bItem2 (master : MasterCBAlg) (α C : ℝ) (p : ℕ) : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (K T M : ℕ)
    (_hK : 2 ≤ K) (_hT : 1 ≤ T) (hM : 2 ≤ M)
    (F : Fin M → Finset (RegFn X K)) (PSeq : Fin M → Finset (Policy X K)),
    ValidNestedModelSelectionInstance X K M hM F PSeq →
    ∀ (env : StochasticRealizableEnv X K) (m : Fin M) (π : Policy X K),
      π ∈ PSeq m →
      randRegret env T (master X K T M F PSeq) π ≤
        C * ((K : ℝ) + (M : ℝ) +
          max 1 (Real.log (Real.log ((PSeq ⟨M - 1, by omega⟩).card : ℝ)))) ^ p *
          (T : ℝ) ^ α * (Real.log ((PSeq m).card : ℝ)) ^ (1 - α)

/-- **Main Theorem 2 — Complete Negative Resolution of Open Problem 1b, Item 2**:
    For EVERY `α ∈ [1/2, 1)`, NO contextual bandit algorithm can achieve item 2 of Open Problem 1b
    (even restricted to stochastic realizable environments). -/
theorem open_problem_1b_item2_impossible {α : ℝ} (hα_lo : 1 / 2 ≤ α) (hα_hi : α < 1) :
    ¬ ∃ (master : MasterCBAlg) (C : ℝ) (p : ℕ),
      0 < C ∧ AchievesOpenProblem1bItem2 master α C p := by
  rintro ⟨master, C, p, hC, hAch⟩
  obtain ⟨T, k, hT4, hk2, hhard⟩ := exists_hard_realizable_instance_for_any_alg hα_lo hα_hi hC p
  have hvalid := hardSeq_valid (by omega : 1 ≤ k)
  let alg := master (Ctx k) 3 T 2 (hardFSeq k) (hardPiSeq k)
  have hc1 : (PiClass1 k).card = (FClass1 k).card := by rw [card_PiClass1, card_FClass1]
  have hc2 : (PiClass2 k).card = (FClass2 k).card := by rw [card_PiClass2, card_FClass2]
  rcases hhard alg with hfail0 | ⟨i_star, hfail_i⟩
  · have hbound0 := hAch (Ctx k) 3 T 2 (by decide) (by omega) (by decide)
      (hardFSeq k) (hardPiSeq k) hvalid (env0 k) 0 (pi0 k)
      (by simp [hardPiSeq, PiClass1])
    have hlast : hardPiSeq k ⟨2 - 1, by omega⟩ = PiClass2 k := rfl
    have h0seq : hardPiSeq k 0 = PiClass1 k := rfl
    rw [hlast, h0seq, hc1, hc2] at hbound0
    norm_num at hbound0 hfail0
    linarith
  · have hbound_i := hAch (Ctx k) 3 T 2 (by decide) (by omega) (by decide)
      (hardFSeq k) (hardPiSeq k) hvalid (envCoord i_star) 1 (piCoord i_star)
      (by simp [hardPiSeq, PiClass2])
    have hlast : hardPiSeq k ⟨2 - 1, by omega⟩ = PiClass2 k := rfl
    have h1seq : hardPiSeq k 1 = PiClass2 k := rfl
    rw [hlast, h1seq, hc2] at hbound_i
    norm_num at hbound_i hfail_i
    linarith

/-- `master` satisfies **Open Problem 1b, item 1** (`arXiv:2006.10940v1`, p. 3):
    `Reg(PSeq_m) ≤ C * (K + M + max 1 (log log |PSeq_{M-1}|))^p * sqrt(T * log |PSeq_m|)`. -/
def AchievesOpenProblem1bItem1 (master : MasterCBAlg) (C : ℝ) (p : ℕ) : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (K T M : ℕ)
    (_hK : 2 ≤ K) (_hT : 1 ≤ T) (hM : 2 ≤ M)
    (F : Fin M → Finset (RegFn X K)) (PSeq : Fin M → Finset (Policy X K)),
    ValidNestedModelSelectionInstance X K M hM F PSeq →
    ∀ (env : StochasticRealizableEnv X K) (m : Fin M) (π : Policy X K),
      π ∈ PSeq m →
      randRegret env T (master X K T M F PSeq) π ≤
        C * ((K : ℝ) + (M : ℝ) +
          max 1 (Real.log (Real.log ((PSeq ⟨M - 1, by omega⟩).card : ℝ)))) ^ p *
          Real.sqrt ((T : ℝ) * Real.log ((PSeq m).card : ℝ))

/-- **Main Theorem 3 — Complete Negative Resolution of Open Problem 1b, Item 1**:
    NO contextual bandit algorithm can achieve item 1 of Open Problem 1b. -/
theorem open_problem_1b_item1_impossible :
    ¬ ∃ (master : MasterCBAlg) (C : ℝ) (p : ℕ), 0 < C ∧ AchievesOpenProblem1bItem1 master C p := by
  rintro ⟨master, C, p, hC, hAch⟩
  apply open_problem_1b_item2_impossible (α := 1 / 2) (le_refl _) (by norm_num)
  refine ⟨master, C, p, hC, ?_⟩
  intro X _ _ K T M hK hT hM F PSeq hvalid env m π hπ
  have hb := hAch X K T M hK hT hM F PSeq hvalid env m π hπ
  have hlog_nn : 0 ≤ Real.log ((PSeq m).card : ℝ) := by
    have hm_card : 2 ≤ (PSeq m).card := by
      by_cases hm0 : m = ⟨0, by omega⟩
      · subst hm0; exact hvalid.2.1
      · have hm_pos : 0 < m.1 := Nat.pos_of_ne_zero (fun h => hm0 (Fin.ext h))
        have hlt : (⟨0, by omega⟩ : Fin M) < m := hm_pos
        have hsub := (hvalid.2.2.1 _ _ hlt).2
        exact le_trans hvalid.2.1 (le_of_lt (Finset.card_lt_card hsub))
    exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ (PSeq m).card))
  have hsqrt :
      Real.sqrt ((T : ℝ) * Real.log ((PSeq m).card : ℝ)) =
        (T : ℝ) ^ (1 / 2 : ℝ) * (Real.log ((PSeq m).card : ℝ)) ^ ((1 : ℝ) - 1 / 2) := by
    rw [Real.sqrt_eq_rpow, Real.mul_rpow (Nat.cast_nonneg T) hlog_nn]
    norm_num
  rw [hsqrt, ← mul_assoc] at hb
  exact hb

/-- `master` satisfies **Open Problem 1a** (Eq. (2) of `arXiv:2006.10940v1`, p. 2):
    `Reg(PSeq_m) ≤ C * sqrt(K * T * (log |PSeq_m| + log (m + 1)))` for all `m ∈ Fin M`. -/
def AchievesOpenProblem1a (master : MasterCBAlg) (C : ℝ) : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (K T M : ℕ)
    (_hK : 2 ≤ K) (_hT : 1 ≤ T) (hM : 2 ≤ M)
    (F : Fin M → Finset (RegFn X K)) (PSeq : Fin M → Finset (Policy X K)),
    ValidNestedModelSelectionInstance X K M hM F PSeq →
    ∀ (env : StochasticRealizableEnv X K) (m : Fin M) (π : Policy X K),
      π ∈ PSeq m →
      randRegret env T (master X K T M F PSeq) π ≤
        C * Real.sqrt ((K : ℝ) * (T : ℝ) *
          (Real.log ((PSeq m).card : ℝ) + Real.log ((m.1 + 1 : ℕ) : ℝ)))

/-- **Main Theorem 4 — Complete Negative Resolution of Open Problem 1a (`arXiv:2006.10940v1`)**:
    NO contextual bandit algorithm can achieve the `O(sqrt(K * T * (log |PSeq_m| + log m)))`
    model-selection guarantee of Open Problem 1a. -/
theorem open_problem_1a_impossible :
    ¬ ∃ (master : MasterCBAlg) (C : ℝ), 0 < C ∧ AchievesOpenProblem1a master C := by
  rintro ⟨master, C, hC, hAch⟩
  obtain ⟨T, k, hT4, hk2, hhard⟩ :=
    exists_hard_realizable_instance_for_any_alg (α := 1 / 2) (le_refl _) (by norm_num)
      (C := C * 4) (by positivity) 0
  have hvalid := hardSeq_valid (by omega : 1 ≤ k)
  let alg := master (Ctx k) 3 T 2 (hardFSeq k) (hardPiSeq k)
  have hc1 : (PiClass1 k).card = (FClass1 k).card := by rw [card_PiClass1, card_FClass1]
  have hc2 : (PiClass2 k).card = (FClass2 k).card := by rw [card_PiClass2, card_FClass2]
  have hsqrt_le : ∀ (L : ℝ) (m_idx : ℕ), 0 ≤ L → Real.log 2 ≤ L → m_idx ≤ 2 →
      C * Real.sqrt (3 * (T : ℝ) * (L + Real.log (m_idx : ℝ))) ≤
        (C * 4) * 1 * (T : ℝ) ^ (1 / 2 : ℝ) * L ^ ((1 : ℝ) - 1 / 2) := by
    intro L m_idx hL0 hL2 hm2
    have hlogm : Real.log (m_idx : ℝ) ≤ L := by
      by_cases hm0 : m_idx = 0
      · subst hm0; simp [hL0]
      · have hpos : (0 : ℝ) < (m_idx : ℝ) := Nat.cast_pos.mpr (by omega)
        have hle2 : (m_idx : ℝ) ≤ 2 := by exact_mod_cast hm2
        exact le_trans (Real.log_le_log hpos hle2) hL2
    have h1 : 3 * (T : ℝ) * (L + Real.log (m_idx : ℝ)) ≤ 16 * ((T : ℝ) * L) := by
      have hT_nn : 0 ≤ (T : ℝ) := Nat.cast_nonneg T
      nlinarith
    have hsq1 : Real.sqrt (3 * (T : ℝ) * (L + Real.log (m_idx : ℝ))) ≤
        4 * ((T : ℝ) ^ (1 / 2 : ℝ) * L ^ ((1 : ℝ) - 1 / 2)) := by
      calc Real.sqrt (3 * (T : ℝ) * (L + Real.log (m_idx : ℝ)))
          ≤ Real.sqrt (16 * ((T : ℝ) * L)) := Real.sqrt_le_sqrt h1
        _ = Real.sqrt 16 * Real.sqrt ((T : ℝ) * L) := Real.sqrt_mul (by norm_num) _
        _ = 4 * ((T : ℝ) ^ (1 / 2 : ℝ) * L ^ ((1 : ℝ) - 1 / 2)) := by
            have h16 : Real.sqrt 16 = 4 := by
              rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
            rw [h16, Real.sqrt_eq_rpow, Real.mul_rpow (Nat.cast_nonneg T) hL0]
            norm_num
    calc C * Real.sqrt (3 * (T : ℝ) * (L + Real.log (m_idx : ℝ)))
        ≤ C * (4 * ((T : ℝ) ^ (1 / 2 : ℝ) * L ^ ((1 : ℝ) - 1 / 2))) :=
          mul_le_mul_of_nonneg_left hsq1 (le_of_lt hC)
      _ = (C * 4) * 1 * (T : ℝ) ^ (1 / 2 : ℝ) * L ^ ((1 : ℝ) - 1 / 2) := by ring
  rcases hhard alg with hfail0 | ⟨i_star, hfail_i⟩
  · have hb0 := hAch (Ctx k) 3 T 2 (by decide) (by omega) (by decide)
      (hardFSeq k) (hardPiSeq k) hvalid (env0 k) 0 (pi0 k) (by simp [hardPiSeq, PiClass1])
    simp only [hardPiSeq, hc1, card_FClass1, Nat.cast_ofNat] at hb0
    simp only [card_FClass1, Nat.cast_ofNat, pow_zero] at hfail0
    have hs0 := hsqrt_le (Real.log 2) 1 (Real.log_nonneg (by norm_num)) (le_refl _) (by decide)
    norm_num at hb0 hs0 hfail0
    linarith
  · have hbi := hAch (Ctx k) 3 T 2 (by decide) (by omega) (by decide)
      (hardFSeq k) (hardPiSeq k) hvalid (envCoord i_star) 1 (piCoord i_star)
      (by simp [hardPiSeq, PiClass2])
    simp only [hardPiSeq, hc2] at hbi
    simp only [pow_zero] at hfail_i
    have h2le : (2 : ℝ) ≤ ((FClass2 k).card : ℝ) := by
      rw [card_FClass2]; exact_mod_cast (by omega : 2 ≤ k + 2)
    have hlog2_le : Real.log 2 ≤ Real.log ((FClass2 k).card : ℝ) :=
      Real.log_le_log (by norm_num) h2le
    have hlog_nn : 0 ≤ Real.log ((FClass2 k).card : ℝ) :=
      le_trans (Real.log_nonneg (by norm_num)) hlog2_le
    have hsi := hsqrt_le (Real.log ((FClass2 k).card : ℝ)) 2 hlog_nn hlog2_le (by decide)
    norm_num at hbi hsi hfail_i
    linarith

end

end ContextualBanditModelSelection



