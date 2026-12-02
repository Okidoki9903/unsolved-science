import Mathlib

/-!
# The QAOA large loop conjecture is false

Source (FORM-22035): J. Wurtz, D. Lykov, Phys. Rev. A 104, 052419 (2021), which states the
"large loop conjecture": *the worst-case graphs for fixed p are bipartite and have no cycles less
than 2p+2*.

Main results (end of file):
* `LargeLoop.not_largeLoopConjecture`
* `LargeLoop.no_largeLoop_is_worst`
* `LargeLoop.no_fixed_angles`

At depth `p = 2` and degree `d = (2τ)^4`, `τ` large, there is a connected bipartite `d`-regular graph
whose *optimal* depth-2 QAOA approximation ratio is strictly below that of every `d`-regular
large-loop graph. The graph is a long cycle of levels of a point-line incidence graph. Most levels
have girth six, and a smaller number of levels carry groups of `t = 2τ` twins.

Structure of the proof.
* `corr_path`, `Blow.factor`: two-layer path sum and its factorisation over a 4-cycle-free
  neighbourhood structure with groups of twins.
* `corr_tree`: closed form of the edge correlation at a girth-six edge.
* `corr_blow`: in the twin region every term except the one-layer diagonal one is exponentially
  small, unless the angles are degenerate.
* `nd`: degenerate angles give the girth-six region at most (about) its one-layer value.
* `tree_lower`: two layers beat one layer on girth-six graphs.
-/


open Finset

namespace LargeLoop

/-! ## Uniform averages over finite product spaces and independence -/

section Average

variable {ι X : Type*}

open scoped Classical in
/-- Uniform average of `f` over all configurations `ι → X`. -/
noncomputable def ev [Fintype ι] [Fintype X] (f : (ι → X) → ℂ) : ℂ :=
  ((Fintype.card (ι → X) : ℂ))⁻¹ * ∑ z, f z

open scoped Classical in
/-- Take `c` on `S` and `z` elsewhere. -/
noncomputable def pw (S : Set ι) (c z : ι → X) : ι → X := fun i => if i ∈ S then c i else z i

theorem pw_mem {S : Set ι} {c z : ι → X} {i : ι} (h : i ∈ S) : pw S c z i = c i := by
  simp [pw, h]

theorem pw_not {S : Set ι} {c z : ι → X} {i : ι} (h : i ∉ S) : pw S c z i = z i := by
  simp [pw, h]

/-- `f` only looks at the coordinates in `S`. -/
def Dep (S : Set ι) (f : (ι → X) → ℂ) : Prop :=
  ∀ x y : ι → X, (∀ i ∈ S, x i = y i) → f x = f y

theorem Dep.mono {S T : Set ι} {f : (ι → X) → ℂ} (h : Dep S f) (hST : S ⊆ T) : Dep T f :=
  fun x y hxy => h x y fun i hi => hxy i (hST hi)

theorem Dep.mul {S : Set ι} {f g : (ι → X) → ℂ} (hf : Dep S f) (hg : Dep S g) :
    Dep S (fun z => f z * g z) := fun x y h => by
  simp only [hf x y h, hg x y h]

theorem Dep.prod {κ : Type*} {S : Set ι} (I : Finset κ) {f : κ → (ι → X) → ℂ}
    (hf : ∀ k ∈ I, Dep S (f k)) : Dep S (fun z => ∏ k ∈ I, f k z) := fun x y h =>
  Finset.prod_congr rfl fun k hk => hf k hk x y h

variable [Fintype ι] [Fintype X]

open scoped Classical in
theorem card_ne [Nonempty X] : (Fintype.card (ι → X) : ℂ) ≠ 0 := by
  have : 0 < Fintype.card (ι → X) := Fintype.card_pos
  exact_mod_cast this.ne'

theorem ev_const [Nonempty X] (c : ℂ) : ev (fun _ : ι → X => c) = c := by
  classical
  simp only [ev, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ card_ne, one_mul]

theorem ev_congr {f g : (ι → X) → ℂ} (h : ∀ z, f z = g z) : ev f = ev g := by
  rw [show f = g from funext h]

theorem ev_mul_left (c : ℂ) (f : (ι → X) → ℂ) : ev (fun z => c * f z) = c * ev f := by
  simp only [ev, ← Finset.mul_sum]; ring

theorem ev_sum {κ : Type*} (I : Finset κ) (f : κ → (ι → X) → ℂ) :
    ev (fun z => ∑ k ∈ I, f k z) = ∑ k ∈ I, ev (f k) := by
  simp only [ev]; rw [Finset.sum_comm, Finset.mul_sum]

theorem ev_add (f g : (ι → X) → ℂ) : ev (fun z => f z + g z) = ev f + ev g := by
  simp only [ev, Finset.sum_add_distrib, mul_add]

open scoped Classical in
/-- Swap trick: resampling the coordinates outside `S`. -/
theorem sum_piecewise (S : Set ι) (F : (ι → X) → (ι → X) → ℂ) :
    ∑ c : ι → X, ∑ z : ι → X, F (pw S c z) (pw S z c) = ∑ c, ∑ z, F c z := by
  rw [← Finset.sum_product', ← Finset.sum_product']
  refine Finset.sum_bij' (fun p _ => (pw S p.1 p.2, pw S p.2 p.1))
    (fun p _ => (pw S p.1 p.2, pw S p.2 p.1)) ?_ ?_ ?_ ?_ ?_
  · intros; simp
  · intros; simp
  · rintro ⟨a, b⟩ _
    ext i <;> by_cases h : i ∈ S <;> simp [pw, h]
  · rintro ⟨a, b⟩ _
    ext i <;> by_cases h : i ∈ S <;> simp [pw, h]
  · intros; rfl

open scoped Classical in
/-- Conditioning on the coordinates in `S`. -/
theorem ev_cond [Nonempty X] (S : Set ι) (f : (ι → X) → ℂ) :
    ev f = ev (fun c => ev (fun z => f (pw S c z))) := by
  have h := sum_piecewise S (fun c (_ : ι → X) => f c)
  simp only [ev, ← Finset.mul_sum]
  rw [h]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum, ← mul_assoc _ _ (∑ z, f z), inv_mul_cancel₀ card_ne, one_mul]

theorem ev_indep [Nonempty X] (S : Set ι) {f g : (ι → X) → ℂ} (hf : Dep S f) (hg : Dep Sᶜ g) :
    ev (fun z => f z * g z) = ev f * ev g := by
  classical
  have h := sum_piecewise S (fun c z => f c * g c)
  have e : ∀ c z : ι → X, f (pw S c z) * g (pw S c z) = f c * g z := by
    intro c z
    rw [hf (pw S c z) c (fun i hi => pw_mem hi),
      hg (pw S c z) z (fun i hi => pw_not hi)]
  simp only [e] at h
  rw [← Finset.sum_mul_sum] at h
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum] at h
  have hc := card_ne (ι := ι) (X := X)
  simp only [ev]
  rw [show ∀ a x b y : ℂ, a * x * (b * y) = a * b * (x * y) from fun _ _ _ _ => by ring, h]
  field_simp

theorem ev_prod_indep [Nonempty X] {κ : Type*} (I : Finset κ) (S : κ → Set ι)
    (f : κ → (ι → X) → ℂ) (hf : ∀ k ∈ I, Dep (S k) (f k))
    (hd : ∀ k ∈ I, ∀ l ∈ I, k ≠ l → Disjoint (S k) (S l)) :
    ev (fun z => ∏ k ∈ I, f k z) = ∏ k ∈ I, ev (f k) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using ev_const (1 : ℂ)
  | insert a I ha ih =>
    simp only [Finset.prod_insert ha]
    rw [ev_indep (S a) (hf a (by simp)), ih]
    · exact fun k hk => hf k (by simp [hk])
    · exact fun k hk l hl => hd k (by simp [hk]) l (by simp [hl])
    · apply Dep.prod
      intro k hk
      apply (hf k (by simp [hk])).mono
      have := hd k (by simp [hk]) a (by simp) (by rintro rfl; exact ha hk)
      exact this.subset_compl_right

open scoped Classical in
theorem ev_prod_univ [Nonempty X] (φ : ι → X → ℂ) :
    ev (fun z : ι → X => ∏ i, φ i (z i)) = ∏ i, ((Fintype.card X : ℂ)⁻¹ * ∑ a, φ i a) := by
  simp only [ev]
  rw [Finset.prod_mul_distrib, ← Fintype.prod_sum]
  simp

theorem ev_single [Nonempty X] (i : ι) (φ : X → ℂ) :
    ev (fun z : ι → X => φ (z i)) = (Fintype.card X : ℂ)⁻¹ * ∑ a, φ a := by
  classical
  have h := ev_prod_univ (ι := ι) (X := X) (fun j => if j = i then φ else fun _ => 1)
  have h1 : ∀ z : ι → X, ∏ j, (if j = i then φ else fun _ => (1 : ℂ)) (z j) = φ (z i) := by
    intro z
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · simp
  simp only [h1] at h
  rw [h, Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    have : (Fintype.card X : ℂ) ≠ 0 := by
      have : 0 < Fintype.card X := Fintype.card_pos
      exact_mod_cast this.ne'
    simp [hj, this]
  · simp

/-- Product over a subset of sites. -/
theorem ev_prod_sites [Nonempty X] (S : Finset ι) (φ : ι → X → ℂ) :
    ev (fun z : ι → X => ∏ i ∈ S, φ i (z i)) =
      ∏ i ∈ S, ((Fintype.card X : ℂ)⁻¹ * ∑ a, φ i a) := by
  rw [ev_prod_indep S (fun i => {i}) (fun i z => φ i (z i))]
  · exact Finset.prod_congr rfl fun i _ => ev_single i _
  · intro i _ x y h
    simp only [h i rfl]
  · intro k _ l _ hkl
    simpa using hkl

theorem norm_ev_le (f : (ι → X) → ℂ) (b : (ι → X) → ℝ) (h : ∀ z, ‖f z‖ ≤ b z) :
    ‖ev f‖ ≤ (ev (fun z => (b z : ℂ))).re := by
  classical
  simp only [ev]
  have : ((Fintype.card (ι → X) : ℂ))⁻¹ * ∑ z, (b z : ℂ) =
      (((Fintype.card (ι → X) : ℝ)⁻¹ * ∑ z, b z : ℝ) : ℂ) := by push_cast; rfl
  rw [this, Complex.ofReal_re, norm_mul, norm_inv]
  simp only [Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => h z)

end Average

end LargeLoop

open Finset
namespace LargeLoop

/-! ## QAOA for MaxCut -/

section Defs
open scoped Classical

variable {V : Type*} [Fintype V]

/-- Spin of a bit. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

/-- Number of edges cut by the bipartition `x` (each cut edge is counted once, from its `true` end). -/
noncomputable def cutVal (G : SimpleGraph V) (x : V → Bool) : ℕ :=
  (univ.filter fun e : V × V => G.Adj e.1 e.2 ∧ x e.1 = true ∧ x e.2 = false).card

/-- MaxCut value. -/
noncomputable def maxCut (G : SimpleGraph V) : ℕ := univ.sup fun x : V → Bool => cutVal G x

/-- The uniform superposition. -/
noncomputable def plusState (V : Type*) [Fintype V] : (V → Bool) → ℂ :=
  fun _ => (((Real.sqrt (2 ^ Fintype.card V))⁻¹ : ℝ) : ℂ)

/-- `exp(-i γ C)`, `C` the cut operator. -/
noncomputable def phase (G : SimpleGraph V) (γ : ℝ) (ψ : (V → Bool) → ℂ) : (V → Bool) → ℂ :=
  fun x => Complex.exp (-(Complex.I * γ * cutVal G x)) * ψ x

/-- Matrix entries of the one-qubit gate `exp(-i β X)`. -/
noncomputable def mixEntry (β : ℝ) (a b : Bool) : ℂ :=
  if a = b then (Real.cos β : ℂ) else -(Complex.I * Real.sin β)

/-- `exp(-i β ∑ X_v)`, the tensor power of `exp(-i β X)`. -/
noncomputable def mixer (β : ℝ) (ψ : (V → Bool) → ℂ) : (V → Bool) → ℂ :=
  fun x => ∑ y : V → Bool, (∏ v, mixEntry β (x v) (y v)) * ψ y

/-- The QAOA state; the list holds the layers `(γ, β)` in order of application. -/
noncomputable def qaoa (G : SimpleGraph V) (l : List (ℝ × ℝ)) : (V → Bool) → ℂ :=
  l.foldl (fun ψ a => mixer a.2 (phase G a.1 ψ)) (plusState V)

/-- Expected number of cut edges. -/
noncomputable def expCut (G : SimpleGraph V) (l : List (ℝ × ℝ)) : ℝ :=
  ∑ x : V → Bool, ‖qaoa G l x‖ ^ 2 * cutVal G x

/-- The depth-`p` QAOA approximation ratio `C_p(G)`: best expected cut over all angles, divided by
the MaxCut value. -/
noncomputable def perf (p : ℕ) (G : SimpleGraph V) : ℝ :=
  (⨆ θ : Fin p → ℝ × ℝ, expCut G (List.ofFn θ)) / maxCut G

/-- The correlation `⟨Z_u Z_v⟩`. -/
noncomputable def corr (G : SimpleGraph V) (l : List (ℝ × ℝ)) (u v : V) : ℝ :=
  ∑ x : V → Bool, ‖qaoa G l x‖ ^ 2 * (sgn (x u) * sgn (x v))

end Defs

section Basic
open scoped Classical
variable {V : Type*} [Fintype V]

theorem sgn_sq (b : Bool) : sgn b * sgn b = 1 := by cases b <;> simp [sgn]

/-- The cut value in terms of spins. -/
theorem cutVal_eq (G : SimpleGraph V) (x : V → Bool) :
    (cutVal G x : ℝ) =
      ∑ e ∈ univ.filter (fun e : V × V => G.Adj e.1 e.2), (1 - sgn (x e.1) * sgn (x e.2)) / 4 := by
  have h1 : (cutVal G x : ℝ) = ∑ e ∈ univ.filter (fun e : V × V => G.Adj e.1 e.2),
      (1 + sgn (x e.1)) * (1 - sgn (x e.2)) / 4 := by
    unfold cutVal
    rw [← Finset.filter_filter, Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun e _ => ?_
    cases x e.1 <;> cases x e.2 <;> norm_num [sgn]
  have h2 : ∑ e ∈ univ.filter (fun e : V × V => G.Adj e.1 e.2), sgn (x e.1) =
      ∑ e ∈ univ.filter (fun e : V × V => G.Adj e.1 e.2), sgn (x e.2) := by
    refine Finset.sum_bij' (fun e _ => (e.2, e.1)) (fun e _ => (e.2, e.1)) ?_ ?_ ?_ ?_ ?_
    · intro e he; simpa using (by simpa using he : G.Adj e.1 e.2).symm
    · intro e he; simpa using (by simpa using he : G.Adj e.1 e.2).symm
    · intros; rfl
    · intros; rfl
    · intros; rfl
  rw [h1]
  have h3 : ∀ e : V × V, (1 + sgn (x e.1)) * (1 - sgn (x e.2)) / 4 =
      (1 - sgn (x e.1) * sgn (x e.2)) / 4 + (sgn (x e.1) / 4 - sgn (x e.2) / 4) := fun e => by ring
  simp only [h3]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div _ (fun e : V × V => sgn (x e.1)),
    ← Finset.sum_div _ (fun e : V × V => sgn (x e.2)), h2, sub_self, add_zero]

/-- Gram matrix of one mixer layer with one-site weights. -/
theorem gram (β : ℝ) (f : V → Bool → ℂ) (y y' : V → Bool) :
    ∑ x : V → Bool, (∏ v, f v (x v)) * (∏ v, mixEntry β (x v) (y v)) *
        (∏ v, (starRingEnd ℂ) (mixEntry β (x v) (y' v))) =
      ∏ v, ∑ a, f v a * mixEntry β a (y v) * (starRingEnd ℂ) (mixEntry β a (y' v)) := by
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]

theorem gram_site (β : ℝ) (b b' : Bool) :
    ∑ a, mixEntry β a b * (starRingEnd ℂ) (mixEntry β a b') = if b = b' then 1 else 0 := by
  have h : (Real.cos β : ℂ) * Real.cos β + Real.sin β * Real.sin β = 1 := by
    norm_cast; nlinarith [Real.sin_sq_add_cos_sq β]
  cases b <;> cases b' <;> simp [mixEntry, -Complex.ofReal_cos, -Complex.ofReal_sin] <;>
    ring_nf <;> simp only [Complex.I_sq] <;> linear_combination h

/-- Expectation of a product observable after a mixer layer. -/
theorem mixer_expect (β : ℝ) (f : V → Bool → ℂ) (χ : (V → Bool) → ℂ) :
    ∑ x : V → Bool, (∏ v, f v (x v)) * (mixer β χ x * (starRingEnd ℂ) (mixer β χ x)) =
      ∑ y : V → Bool, ∑ y' : V → Bool, χ y * (starRingEnd ℂ) (χ y') *
        ∏ v, ∑ a, f v a * mixEntry β a (y v) * (starRingEnd ℂ) (mixEntry β a (y' v)) := by
  simp only [← gram, mixer, map_sum, map_mul, map_prod, Finset.mul_sum, Finset.sum_mul]
  symm
  rw [Finset.sum_comm]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y' _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  ring

theorem norm_mixer (β : ℝ) (χ : (V → Bool) → ℂ) :
    ∑ x, ‖mixer β χ x‖ ^ 2 = ∑ x, ‖χ x‖ ^ 2 := by
  have h := mixer_expect β (fun _ _ => 1) χ
  simp only [Finset.prod_const_one, one_mul, gram_site, Complex.mul_conj] at h
  have h2 : ∀ y y' : V → Bool, (∏ v, if y v = y' v then (1 : ℂ) else 0) = if y = y' then 1 else 0 := by
    intro y y'
    by_cases hy : y = y'
    · simp [hy]
    · simp only [hy, ite_false]
      obtain ⟨v, hv⟩ : ∃ v, y v ≠ y' v := by
        by_contra hcon; push Not at hcon; exact hy (funext hcon)
      exact Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv])
  simp only [h2, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Complex.mul_conj, Complex.normSq_eq_norm_sq] at h
  exact_mod_cast h

theorem norm_phase (G : SimpleGraph V) (γ : ℝ) (χ : (V → Bool) → ℂ) :
    ∑ x, ‖phase G γ χ x‖ ^ 2 = ∑ x, ‖χ x‖ ^ 2 := by
  refine Finset.sum_congr rfl fun x _ => ?_
  have : ‖Complex.exp (-(Complex.I * γ * cutVal G x))‖ = 1 := by
    rw [Complex.norm_exp]; simp
  simp [phase, this]

theorem norm_plus : ∑ x, ‖plusState V x‖ ^ 2 = 1 := by
  have h : (0 : ℝ) < 2 ^ Fintype.card V := by positivity
  simp only [plusState, Complex.norm_real, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Real.norm_of_nonneg (by positivity), inv_pow, Real.sq_sqrt h.le]
  simp

theorem norm_qaoa (G : SimpleGraph V) (l : List (ℝ × ℝ)) : ∑ x, ‖qaoa G l x‖ ^ 2 = 1 := by
  have : ∀ (l : List (ℝ × ℝ)) (χ : (V → Bool) → ℂ), ∑ x, ‖χ x‖ ^ 2 = 1 →
      ∑ x, ‖l.foldl (fun ψ a => mixer a.2 (phase G a.1 ψ)) χ x‖ ^ 2 = 1 := by
    intro l
    induction l with
    | nil => intro χ h; simpa using h
    | cons a l ih =>
      intro χ h
      rw [List.foldl_cons]
      exact ih _ (by rw [norm_mixer, norm_phase, h])
  exact this l _ norm_plus

/-- The expected cut is the sum over ordered adjacent pairs of `(1 - ⟨Z_u Z_v⟩)/4`. -/
theorem expCut_eq (G : SimpleGraph V) (l : List (ℝ × ℝ)) :
    expCut G l =
      ∑ e ∈ univ.filter (fun e : V × V => G.Adj e.1 e.2), (1 - corr G l e.1 e.2) / 4 := by
  unfold expCut corr
  simp only [cutVal_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  nth_rewrite 2 [← norm_qaoa G l]
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

theorem corr_abs_le (G : SimpleGraph V) (l : List (ℝ × ℝ)) (u v : V) : |corr G l u v| ≤ 1 := by
  rw [← norm_qaoa G l]
  unfold corr
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [abs_mul, abs_of_nonneg (by positivity)]
  have : |sgn (x u) * sgn (x v)| = 1 := by cases x u <;> cases x v <;> norm_num [sgn]
  rw [this, mul_one]

end Basic
end LargeLoop

open Finset
namespace LargeLoop

/-! ## Path-sum formula for two layers -/

section Path
open scoped Classical
variable {V : Type*} [Fintype V]

/-- Local state of a vertex in the doubled (ket, bra) path sum. -/
abbrev Pr := Bool × Bool

def en (p q : Pr) : ℝ := sgn p.1 * sgn q.1 - sgn p.2 * sgn q.2

/-- Doubled interaction, summed over ordered adjacent pairs. -/
noncomputable def dbl (G : SimpleGraph V) (Z : V → Pr) : ℝ :=
  ∑ w, ∑ x, if G.Adj w x then en (Z w) (Z x) else 0

/-- The pair weight `exp(i t en/2)`. -/
noncomputable def om (t : ℝ) (p q : Pr) : ℂ := Complex.exp (Complex.I * (t / 2 * en p q : ℝ))

noncomputable def mm (β : ℝ) (a p : Pr) : ℂ :=
  mixEntry β a.1 p.1 * (starRingEnd ℂ) (mixEntry β a.2 p.2)

/-- `e^{iβX} Z e^{-iβX}` as a matrix. -/
noncomputable def qz (β : ℝ) (p : Pr) : ℂ := ∑ a, (sgn a : ℂ) * mm β (a, a) p

/-- `2 e^{iβX} e^{i t κ Z/2} e^{-iβX}` as a matrix. -/
noncomputable def rho (β t κ : ℝ) (p : Pr) : ℂ :=
  2 * ∑ a, mm β (a, a) p * Complex.exp (Complex.I * (t / 2 * (sgn a * κ) : ℝ))

def jump (a : Pr) : ℝ := sgn a.1 - sgn a.2

noncomputable def kap (G : SimpleGraph V) (u v : V) (a b : Pr) (w : V) : ℝ :=
  (if G.Adj w u then jump a else 0) + (if G.Adj w v then jump b else 0)

noncomputable def site (G : SimpleGraph V) (γ₂ β₁ : ℝ) (u v : V) (a b : Pr) (w : V) (p : Pr) : ℂ :=
  if w = u then 2 * mm β₁ a p else if w = v then 2 * mm β₁ b p
  else rho β₁ γ₂ (kap G u v a b w) p

theorem en_comm (p q : Pr) : en p q = en q p := by unfold en; ring

theorem en_diag {p q : Pr} (hp : p.1 = p.2) (hq : q.1 = q.2) : en p q = 0 := by
  unfold en; rw [hp, hq]; ring

theorem en_diag_left {p : Pr} (hp : p.1 = p.2) (q : Pr) : en p q = sgn p.1 * jump q := by
  unfold en jump; rw [← hp]; ring

theorem sum_pair (F : (V → Bool) → (V → Bool) → ℂ) :
    ∑ y, ∑ y', F y y' = ∑ Z : V → Pr, F (fun v => (Z v).1) (fun v => (Z v).2) := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij' (fun p _ => fun v => (p.1 v, p.2 v))
    (fun Z _ => (fun v => (Z v).1, fun v => (Z v).2)) ?_ ?_ ?_ ?_ ?_ <;> intros <;> simp

theorem dbl_eq (G : SimpleGraph V) (Z : V → Pr) :
    dbl G Z = 4 * ((cutVal G fun v => (Z v).2 : ℝ) - cutVal G fun v => (Z v).1) := by
  rw [cutVal_eq, cutVal_eq, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_filter,
    ← Finset.univ_product_univ, Finset.sum_product, dbl]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun x _ => ?_
  by_cases h : G.Adj w x
  · simp only [h, ite_true]; unfold en; ring
  · simp [h]

theorem phase_mul (G : SimpleGraph V) (γ : ℝ) (χ : (V → Bool) → ℂ) (Z : V → Pr) :
    phase G γ χ (fun v => (Z v).1) * (starRingEnd ℂ) (phase G γ χ fun v => (Z v).2) =
      Complex.exp (Complex.I * (γ / 4 * dbl G Z : ℝ)) *
        (χ (fun v => (Z v).1) * (starRingEnd ℂ) (χ fun v => (Z v).2)) := by
  rw [dbl_eq]
  unfold phase
  rw [map_mul, ← Complex.exp_conj]
  rw [show ∀ a b c d : ℂ, a * b * (c * d) = a * c * (b * d) from fun _ _ _ _ => by ring,
    ← Complex.exp_add]
  congr 2
  simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_natCast]
  push_cast
  ring

/-- Splitting a symmetric double sum along a set of vertices. -/
theorem split_sum (K : Finset V) (T : V → V → ℝ) (hT : ∀ w x, T w x = T x w) :
    ∑ w, ∑ x, T w x = ∑ w ∈ K, ∑ x ∈ K, T w x + 2 * ∑ w ∈ Kᶜ, ∑ x ∈ K, T w x +
      ∑ w ∈ Kᶜ, ∑ x ∈ Kᶜ, T w x := by
  have h : ∀ w, ∑ x, T w x = ∑ x ∈ K, T w x + ∑ x ∈ Kᶜ, T w x := fun w =>
    (Finset.sum_add_sum_compl K _).symm
  rw [← Finset.sum_add_sum_compl K]
  simp only [h, Finset.sum_add_distrib]
  have : ∑ w ∈ K, ∑ x ∈ Kᶜ, T w x = ∑ w ∈ Kᶜ, ∑ x ∈ K, T w x := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun w _ => hT _ _
  rw [this]; ring

theorem dbl_two (G : SimpleGraph V) {u v : V} (huv : G.Adj u v) (Z : V → Pr)
    (hZ : ∀ w, w ≠ u → w ≠ v → (Z w).1 = (Z w).2) :
    dbl G Z = 2 * en (Z u) (Z v) +
      2 * ∑ w ∈ ({u, v} : Finset V)ᶜ, sgn (Z w).1 * kap G u v (Z u) (Z v) w := by
  have hne : u ≠ v := huv.ne
  unfold dbl
  rw [split_sum {u, v}]
  · have h1 : ∑ w ∈ ({u, v} : Finset V), ∑ x ∈ ({u, v} : Finset V),
        (if G.Adj w x then en (Z w) (Z x) else 0) = 2 * en (Z u) (Z v) := by
      simp only [Finset.sum_pair hne]
      simp only [G.irrefl, huv, huv.symm, ite_true, ite_false, en_comm (Z v) (Z u)]
      ring
    have h2 : ∑ w ∈ ({u, v} : Finset V)ᶜ, ∑ x ∈ ({u, v} : Finset V),
        (if G.Adj w x then en (Z w) (Z x) else 0) =
        ∑ w ∈ ({u, v} : Finset V)ᶜ, sgn (Z w).1 * kap G u v (Z u) (Z v) w := by
      refine Finset.sum_congr rfl fun w hw => ?_
      simp only [mem_compl, mem_insert, mem_singleton, not_or] at hw
      rw [Finset.sum_pair hne, en_diag_left (hZ w hw.1 hw.2), en_diag_left (hZ w hw.1 hw.2)]
      unfold kap
      split_ifs <;> ring
    have h3 : ∑ w ∈ ({u, v} : Finset V)ᶜ, ∑ x ∈ ({u, v} : Finset V)ᶜ,
        (if G.Adj w x then en (Z w) (Z x) else 0) = 0 := by
      refine Finset.sum_eq_zero fun w hw => Finset.sum_eq_zero fun x hx => ?_
      simp only [mem_compl, mem_insert, mem_singleton, not_or] at hw hx
      rw [en_diag (hZ w hw.1 hw.2) (hZ x hx.1 hx.2), ite_self]
    rw [h1, h2, h3, add_zero]
  · intro w x
    simp only [G.adj_comm w x, en_comm (Z w) (Z x)]

/-- Summing the middle layer. -/
theorem middle_sum (G : SimpleGraph V) {u v : V} (huv : G.Adj u v) (γ₂ β₁ β₂ : ℝ) (Z : V → Pr) :
    ∑ Y : V → Pr, Complex.exp (Complex.I * (γ₂ / 4 * dbl G Y : ℝ)) *
        ((∏ w, if w = u ∨ w = v then qz β₂ (Y w) else if (Y w).1 = (Y w).2 then 1 else 0) *
          ∏ w, mm β₁ (Y w) (Z w)) =
      ∑ a, ∑ b, qz β₂ a * qz β₂ b * om γ₂ a b *
        ((2 : ℂ) ^ Fintype.card V)⁻¹ * ∏ w, site G γ₂ β₁ u v a b w (Z w) := by
  have hne : u ≠ v := huv.ne
  -- localise the values at `u` and `v`
  have h1 : ∀ F : (V → Pr) → ℂ, ∑ Y, F Y =
      ∑ a, ∑ b, ∑ Y, if Y u = a ∧ Y v = b then F Y else 0 := by
    intro F
    have : ∀ Y : V → Pr, F Y = ∑ a, ∑ b, if Y u = a ∧ Y v = b then F Y else 0 := by
      intro Y
      rw [Finset.sum_eq_single (Y u), Finset.sum_eq_single (Y v)]
      · simp
      · intro b _ hb; simp [hb.symm]
      · simp
      · intro a _ ha; simp [ha.symm]
      · simp
    conv_lhs => rw [Finset.sum_congr rfl fun Y _ => this Y]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
  rw [h1]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  -- product form of each term
  let h : V → Pr → ℂ := fun w p =>
    if w = u then (if p = a then mm β₁ a (Z u) else 0)
    else if w = v then (if p = b then mm β₁ b (Z v) else 0)
    else if p.1 = p.2 then mm β₁ p (Z w) *
      Complex.exp (Complex.I * (γ₂ / 2 * (sgn p.1 * kap G u v a b w) : ℝ)) else 0
  have hmem : ∀ w, w ∈ ({u, v} : Finset V)ᶜ ↔ w ≠ u ∧ w ≠ v := by
    intro w; simp [not_or]
  have splitp : ∀ f : V → ℂ, ∏ w, f w = f u * f v * ∏ w ∈ ({u, v} : Finset V)ᶜ, f w := by
    intro f
    rw [← Finset.prod_mul_prod_compl ({u, v} : Finset V), Finset.prod_pair hne]
  have key : ∀ Y : V → Pr, (if Y u = a ∧ Y v = b then
      Complex.exp (Complex.I * (γ₂ / 4 * dbl G Y : ℝ)) *
        ((∏ w, if w = u ∨ w = v then qz β₂ (Y w) else if (Y w).1 = (Y w).2 then 1 else 0) *
          ∏ w, mm β₁ (Y w) (Z w)) else 0) =
      qz β₂ a * qz β₂ b * om γ₂ a b * ∏ w, h w (Y w) := by
    intro Y
    rw [splitp (fun w => h w (Y w))]
    have hhu : h u (Y u) = if Y u = a then mm β₁ a (Z u) else 0 := by simp [h]
    have hhv : h v (Y v) = if Y v = b then mm β₁ b (Z v) else 0 := by simp [h, hne.symm]
    rw [hhu, hhv]
    by_cases hab : Y u = a ∧ Y v = b
    · obtain ⟨ha, hb⟩ := hab
      simp only [ha, hb, and_self, ite_true]
      by_cases hd : ∀ w, w ≠ u → w ≠ v → (Y w).1 = (Y w).2
      · rw [dbl_two G huv Y hd, splitp, splitp, ha, hb]
        have e1 : ∏ w ∈ ({u, v} : Finset V)ᶜ,
            (if w = u ∨ w = v then qz β₂ (Y w) else if (Y w).1 = (Y w).2 then (1 : ℂ) else 0) = 1 := by
          refine Finset.prod_eq_one fun w hw => ?_
          obtain ⟨h1, h2⟩ := (hmem w).1 hw
          simp [h1, h2, hd w h1 h2]
        have e2 : ∏ w ∈ ({u, v} : Finset V)ᶜ, h w (Y w) =
            (∏ w ∈ ({u, v} : Finset V)ᶜ, mm β₁ (Y w) (Z w)) *
            Complex.exp (Complex.I * (γ₂ / 2 *
              ∑ w ∈ ({u, v} : Finset V)ᶜ, sgn (Y w).1 * kap G u v a b w : ℝ)) := by
          rw [Finset.mul_sum, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum,
            ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun w hw => ?_
          obtain ⟨h1, h2⟩ := (hmem w).1 hw
          simp [h, h1, h2, hd w h1 h2]
        have e3 : Complex.exp (Complex.I * (γ₂ / 4 * (2 * en a b +
              2 * ∑ w ∈ ({u, v} : Finset V)ᶜ, sgn (Y w).1 * kap G u v a b w) : ℝ)) =
            om γ₂ a b * Complex.exp (Complex.I * (γ₂ / 2 *
              ∑ w ∈ ({u, v} : Finset V)ᶜ, sgn (Y w).1 * kap G u v a b w : ℝ)) := by
          unfold om
          rw [← Complex.exp_add]
          congr 1
          push_cast
          ring
        rw [e1, e2, e3]
        simp only [true_or, or_true, ite_true]
        ring
      · push Not at hd
        obtain ⟨w, h1, h2, h3⟩ := hd
        rw [Finset.prod_eq_zero (Finset.mem_univ w) (by simp [h1, h2, h3]),
          Finset.prod_eq_zero ((hmem w).2 ⟨h1, h2⟩) (by simp [h, h1, h2, h3])]
        ring
    · rw [ite_eq_right hab]
      by_cases ha : Y u = a
      · have hb : Y v ≠ b := fun hb => hab ⟨ha, hb⟩
        simp [hb]
      · simp [ha]
  simp only [key]
  rw [← Finset.mul_sum, ← Fintype.prod_sum, mul_assoc (qz β₂ a * qz β₂ b * om γ₂ a b)]
  congr 1
  rw [splitp, splitp]
  have c2 : ((2 : ℂ) ^ Fintype.card V)⁻¹ =
      (1 / 2) * (1 / 2) * ∏ w ∈ ({u, v} : Finset V)ᶜ, (1 / 2 : ℂ) := by
    rw [← splitp (fun _ => (1 / 2 : ℂ))]
    simp
  have eu : ∑ p, h u p = mm β₁ a (Z u) := by simp [h]
  have ev' : ∑ p, h v p = mm β₁ b (Z v) := by simp [h, hne.symm]
  have eo : ∏ w ∈ ({u, v} : Finset V)ᶜ, ∑ p, h w p =
      (∏ w ∈ ({u, v} : Finset V)ᶜ, (1 / 2 : ℂ)) *
        ∏ w ∈ ({u, v} : Finset V)ᶜ, site G γ₂ β₁ u v a b w (Z w) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w hw => ?_
    obtain ⟨h1, h2⟩ := (hmem w).1 hw
    simp only [h, site, h1, h2, ite_false, rho]
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    simp
  have su : site G γ₂ β₁ u v a b u (Z u) = 2 * mm β₁ a (Z u) := by simp [site]
  have sv : site G γ₂ β₁ u v a b v (Z v) = 2 * mm β₁ b (Z v) := by simp [site, hne.symm]
  rw [eu, ev', eo, su, sv, c2]
  ring

/-- Two-layer path-sum formula for the edge correlation. -/
theorem corr_path (G : SimpleGraph V) {u v : V} (huv : G.Adj u v) (γ₁ β₁ γ₂ β₂ : ℝ) :
    (corr G [(γ₁, β₁), (γ₂, β₂)] u v : ℂ) =
      ∑ a, ∑ b, qz β₂ a * qz β₂ b * om γ₂ a b *
        ev (fun Z : V → Pr => Complex.exp (Complex.I * (γ₁ / 4 * dbl G Z : ℝ)) *
          ∏ w, site G γ₂ β₁ u v a b w (Z w)) := by
  have hne : u ≠ v := huv.ne
  set ξ := phase G γ₁ (plusState V) with hξ
  set χ := phase G γ₂ (mixer β₁ ξ) with hχ
  have hq : qaoa G [(γ₁, β₁), (γ₂, β₂)] = mixer β₂ χ := rfl
  let f : V → Bool → ℂ := fun w b => if w = u ∨ w = v then (sgn b : ℂ) else 1
  have hf : ∀ x : V → Bool, ∏ w, f w (x w) = (sgn (x u) : ℂ) * sgn (x v) := by
    intro x
    rw [← Finset.prod_subset (Finset.subset_univ ({u, v} : Finset V)), Finset.prod_pair hne]
    · simp [f]
    · intro w _ hw
      simp only [mem_insert, mem_singleton, not_or] at hw
      simp [f, hw.1, hw.2]
  have h0 : (corr G [(γ₁, β₁), (γ₂, β₂)] u v : ℂ) =
      ∑ x : V → Bool, (∏ w, f w (x w)) * (mixer β₂ χ x * (starRingEnd ℂ) (mixer β₂ χ x)) := by
    unfold corr
    rw [hq]
    push_cast
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hf, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    ring
  have hplus : ∀ Z : V → Pr, plusState V (fun w => (Z w).1) *
      (starRingEnd ℂ) (plusState V fun w => (Z w).2) = ((2 : ℂ) ^ Fintype.card V)⁻¹ := by
    intro Z
    unfold plusState
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by positivity)]
    push_cast
    rfl
  have hsite : ∀ (w : V) (p : Pr), (∑ a, f w a * mixEntry β₂ a p.1 *
      (starRingEnd ℂ) (mixEntry β₂ a p.2)) =
      if w = u ∨ w = v then qz β₂ p else if p.1 = p.2 then 1 else 0 := by
    intro w p
    by_cases hw : w = u ∨ w = v
    · simp only [f, hw, ite_true, qz, mm]
      exact Finset.sum_congr rfl fun a _ => by ring
    · simp only [f, hw, ite_false, one_mul]
      exact gram_site β₂ p.1 p.2
  rw [h0, mixer_expect, sum_pair]
  simp only [hsite]
  have hχ2 : ∀ Y : V → Pr, χ (fun w => (Y w).1) * (starRingEnd ℂ) (χ fun w => (Y w).2) =
      Complex.exp (Complex.I * (γ₂ / 4 * dbl G Y : ℝ)) *
        ∑ Z : V → Pr, Complex.exp (Complex.I * (γ₁ / 4 * dbl G Z : ℝ)) *
          ((2 : ℂ) ^ Fintype.card V)⁻¹ * ∏ w, mm β₁ (Y w) (Z w) := by
    intro Y
    rw [hχ, phase_mul]
    congr 1
    have := sum_pair (V := V) (fun z z' => (∏ w, mixEntry β₁ (Y w).1 (z w)) * ξ z *
      (starRingEnd ℂ) ((∏ w, mixEntry β₁ (Y w).2 (z' w)) * ξ z'))
    have lhs : mixer β₁ ξ (fun w => (Y w).1) * (starRingEnd ℂ) (mixer β₁ ξ fun w => (Y w).2) =
        ∑ z : V → Bool, ∑ z' : V → Bool, (∏ w, mixEntry β₁ (Y w).1 (z w)) * ξ z *
          (starRingEnd ℂ) ((∏ w, mixEntry β₁ (Y w).2 (z' w)) * ξ z') := by
      unfold mixer
      rw [map_sum, Finset.sum_mul_sum]
    rw [lhs, this]
    refine Finset.sum_congr rfl fun Z _ => ?_
    have hp := phase_mul G γ₁ (plusState V) Z
    rw [← hξ, hplus] at hp
    rw [← hp]
    unfold mm
    rw [Finset.prod_mul_distrib, map_mul, map_prod]
    ring
  simp only [hχ2]
  have swap : ∑ Y : V → Pr, (Complex.exp (Complex.I * (γ₂ / 4 * dbl G Y : ℝ)) *
        ∑ Z : V → Pr, Complex.exp (Complex.I * (γ₁ / 4 * dbl G Z : ℝ)) *
          ((2 : ℂ) ^ Fintype.card V)⁻¹ * ∏ w, mm β₁ (Y w) (Z w)) *
        (∏ w, if w = u ∨ w = v then qz β₂ (Y w) else if (Y w).1 = (Y w).2 then 1 else 0) =
      ∑ Z : V → Pr, Complex.exp (Complex.I * (γ₁ / 4 * dbl G Z : ℝ)) *
        ((2 : ℂ) ^ Fintype.card V)⁻¹ *
        ∑ Y : V → Pr, Complex.exp (Complex.I * (γ₂ / 4 * dbl G Y : ℝ)) *
        ((∏ w, if w = u ∨ w = v then qz β₂ (Y w) else if (Y w).1 = (Y w).2 then 1 else 0) *
          ∏ w, mm β₁ (Y w) (Z w)) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun Z _ => Finset.sum_congr rfl fun Y _ => ?_
    ring
  rw [swap]
  simp only [middle_sum G huv]
  simp only [ev, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun Z _ => ?_
  have hc : (Fintype.card (V → Pr) : ℂ)⁻¹ =
      ((2 : ℂ) ^ Fintype.card V)⁻¹ * ((2 : ℂ) ^ Fintype.card V)⁻¹ := by
    rw [← mul_inv, ← mul_pow]
    simp
    norm_num
  rw [hc]
  ring

end Path
end LargeLoop

open Finset
namespace LargeLoop

/-! ## Factorisation over a girth-six neighbourhood structure -/

section Fact
open scoped Classical
variable {V P : Type*} [Fintype V] [Fintype P]

/-- `G` is the blow-up of the bipartite, 4-cycle-free graph `H` along `π`. -/
structure Blow (G : SimpleGraph V) (H : SimpleGraph P) (π : V → P) : Prop where
  adj : ∀ u v, G.Adj u v ↔ H.Adj (π u) (π v)
  bip : ∃ col : P → Bool, ∀ x y, H.Adj x y → col x ≠ col y
  c4 : ∀ x y a b, x ≠ y → H.Adj x a → H.Adj y a → H.Adj x b → H.Adj y b → a = b

noncomputable def fib (π : V → P) (g : P) : Finset V := univ.filter fun w => π w = g

/-- Base vertices adjacent to the edge `x y`. -/
noncomputable def nbrs (H : SimpleGraph P) (x y : P) : Finset P :=
  univ.filter fun g => (H.Adj g y ∧ g ≠ x) ∨ (H.Adj g x ∧ g ≠ y)

noncomputable def par (H : SimpleGraph P) (x y g : P) : P := if H.Adj g y then y else x

noncomputable def out (H : SimpleGraph P) (π : V → P) (x y g : P) : Finset V :=
  univ.filter fun o => H.Adj g (π o) ∧ π o ≠ par H x y g

noncomputable def dg (p : Pr) : ℂ := if p.1 = p.2 then 2 else 0

/-- One-vertex average in the fields `h` (ket) and `h'` (bra). -/
noncomputable def lam (β t κ s h h' : ℝ) : ℂ :=
  (Fintype.card Pr : ℂ)⁻¹ * ∑ p, rho β t κ p *
    Complex.exp (Complex.I * (s / 2 * (sgn p.1 * h - sgn p.2 * h') : ℝ))

/-- Average over `|S|` free signs. -/
noncomputable def signAvg (S : Finset V) (f : ℝ → ℂ) : ℂ :=
  ev (fun Z : V → Pr => (∏ o ∈ S, dg (Z o)) * f (∑ o ∈ S, sgn (Z o).1))

noncomputable def core (G : SimpleGraph V) (π : V → P) (γ₁ γ₂ β₁ : ℝ) (u v : V) (a b : Pr)
    (c : V → Pr) : ℂ :=
  Complex.exp (Complex.I * (γ₁ / 4 * ∑ w ∈ fib π (π u) ∪ fib π (π v),
    ∑ j ∈ fib π (π u) ∪ fib π (π v), if G.Adj w j then en (c w) (c j) else 0 : ℝ)) *
  ∏ w ∈ fib π (π u) ∪ fib π (π v), site G γ₂ β₁ u v a b w (c w)

noncomputable def brK (H : SimpleGraph P) (x y : P) (a b : Pr) (g : P) : ℝ :=
  if H.Adj g y then jump b else jump a

noncomputable def branch (H : SimpleGraph P) (π : V → P) (γ₁ γ₂ β₁ : ℝ) (x y : P) (a b : Pr)
    (c : V → Pr) (g : P) : ℂ :=
  signAvg (out H π x y g) fun R =>
    lam β₁ γ₂ (brK H x y a b g) γ₁ ((∑ j ∈ fib π (par H x y g), sgn (c j).1) + R)
      ((∑ j ∈ fib π (par H x y g), sgn (c j).2) + R) ^ (fib π g).card

/-- Integrand of one branch. -/
noncomputable def brI (H : SimpleGraph P) (π : V → P) (γ₁ γ₂ β₁ : ℝ) (x y : P) (a b : Pr)
    (c Z : V → Pr) (g : P) : ℂ :=
  (∏ o ∈ out H π x y g, dg (Z o)) * ∏ w ∈ fib π g, rho β₁ γ₂ (brK H x y a b g) (Z w) *
    Complex.exp (Complex.I * (γ₁ / 2 * (∑ j ∈ fib π (par H x y g), en (Z w) (c j) +
      ∑ o ∈ out H π x y g, en (Z w) (Z o)) : ℝ))

theorem rho_zero (β t : ℝ) (p : Pr) : rho β t 0 p = dg p := by
  unfold rho dg
  simp only [mul_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one, mm]
  rw [gram_site]
  split_ifs <;> simp

theorem mem_fib {π : V → P} {g : P} {w : V} : w ∈ fib π g ↔ π w = g := by simp [fib]

variable {G : SimpleGraph V} {H : SimpleGraph P} {π : V → P}

theorem Blow.irr (B : Blow G H π) {x y z : P} (h1 : H.Adj x y) (h2 : H.Adj y z) : ¬ H.Adj x z := by
  obtain ⟨col, hc⟩ := B.bip
  intro h3
  have a := hc _ _ h1
  have b := hc _ _ h2
  have c := hc _ _ h3
  revert a b c
  cases col x <;> cases col y <;> cases col z <;> simp

theorem Blow.no5 (B : Blow G H π) {x y z w : P} (h1 : H.Adj x y) (h2 : H.Adj y z)
    (h3 : H.Adj z w) : x ≠ w := by
  obtain ⟨col, hc⟩ := B.bip
  rintro rfl
  have a := hc _ _ h1
  have b := hc _ _ h2
  have c := hc _ _ h3
  revert a b c
  cases col x <;> cases col y <;> cases col z <;> simp

theorem mem_nbrs {x y g : P} :
    g ∈ nbrs H x y ↔ (H.Adj g y ∧ g ≠ x) ∨ (H.Adj g x ∧ g ≠ y) := by simp [nbrs]

theorem Blow.par_adj (B : Blow G H π) {x y g : P} (hg : g ∈ nbrs H x y) :
    H.Adj g (par H x y g) := by
  rw [mem_nbrs] at hg
  unfold par
  split_ifs with h
  · exact h
  · rcases hg with hg | hg
    · exact absurd hg.1 h
    · exact hg.1

theorem Blow.only_par (B : Blow G H π) {x y g z : P} (hxy : H.Adj x y) (hg : g ∈ nbrs H x y)
    (hz : z = x ∨ z = y) (h : H.Adj g z) : z = par H x y g := by
  unfold par
  split_ifs with h2
  · rcases hz with rfl | rfl
    · exact absurd h2 (B.irr h hxy)
    · rfl
  · rcases hz with rfl | rfl
    · rfl
    · exact absurd h h2

theorem Blow.ne_core (B : Blow G H π) {x y g : P} (hxy : H.Adj x y) (hg : g ∈ nbrs H x y) :
    g ≠ x ∧ g ≠ y := by
  rw [mem_nbrs] at hg
  rcases hg with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨h2, h1.ne⟩
  · exact ⟨h1.ne, h2⟩

/-- No edges between branches. -/
theorem Blow.nbrs_indep (B : Blow G H π) {x y g h : P} (hxy : H.Adj x y) (hg : g ∈ nbrs H x y)
    (hh : h ∈ nbrs H x y) : ¬ H.Adj g h := by
  intro hgh
  have hg' := B.ne_core hxy hg
  have hh' := B.ne_core hxy hh
  rw [mem_nbrs] at hg hh
  rcases hg with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rcases hh with ⟨h2, _⟩ | ⟨h2, _⟩
  · exact B.irr hgh h2 h1
  · exact hh'.2 (B.c4 x g h y hg'.1.symm h2.symm hgh hxy h1)
  · exact hg'.2 (B.c4 x h g y hh'.1.symm h1.symm hgh.symm hxy h2)
  · exact B.irr hgh h2 h1

theorem mem_out {x y g : P} {o : V} :
    o ∈ out H π x y g ↔ H.Adj g (π o) ∧ π o ≠ par H x y g := by simp [out]

theorem Blow.out_core (B : Blow G H π) {x y g : P} {o : V} (hxy : H.Adj x y)
    (hg : g ∈ nbrs H x y) (ho : o ∈ out H π x y g) : π o ≠ x ∧ π o ≠ y := by
  rw [mem_out] at ho
  constructor <;> intro h
  · exact ho.2 (B.only_par hxy hg (Or.inl h) ho.1)
  · exact ho.2 (B.only_par hxy hg (Or.inr h) ho.1)

theorem Blow.out_nbrs (B : Blow G H π) {x y g : P} {o : V} (hxy : H.Adj x y)
    (hg : g ∈ nbrs H x y) (ho : o ∈ out H π x y g) : π o ∉ nbrs H x y := fun h =>
  B.nbrs_indep hxy hg h (mem_out.1 ho).1

theorem Blow.out_disj (B : Blow G H π) {x y g h : P} {o : V} (hxy : H.Adj x y)
    (hg : g ∈ nbrs H x y) (hh : h ∈ nbrs H x y) (hne : g ≠ h) (ho : o ∈ out H π x y g) :
    o ∉ out H π x y h := by
  intro ho'
  have pg := B.par_adj hg
  have ph := B.par_adj hh
  have c1 := B.out_core hxy hg ho
  rw [mem_out] at ho ho'
  by_cases hp : par H x y g = par H x y h
  · exact ho.2 (B.c4 g h _ _ hne ho.1 ho'.1 pg (hp ▸ ph))
  · -- different parents: odd closed walk
    have key : ∀ a b : P, H.Adj a b → H.Adj g a → H.Adj h b → H.Adj g (π o) → H.Adj h (π o) →
        False := by
      intro a b hab hga hhb hgo hho
      obtain ⟨col, hc⟩ := B.bip
      have e1 := hc _ _ hab
      have e2 := hc _ _ hga
      have e3 := hc _ _ hhb
      have e4 := hc _ _ hgo
      have e5 := hc _ _ hho
      revert e1 e2 e3 e4 e5
      cases col a <;> cases col b <;> cases col g <;> cases col h <;> cases col (π o) <;> simp
    have hpx : ∀ k, par H x y k = x ∨ par H x y k = y := by
      intro k; unfold par; split_ifs <;> simp
    rcases hpx g with e1 | e1 <;> rcases hpx h with e2 | e2
    · exact hp (e1.trans e2.symm)
    · exact key x y hxy (e1 ▸ pg) (e2 ▸ ph) ho.1 ho'.1
    · exact key y x hxy.symm (e1 ▸ pg) (e2 ▸ ph) ho.1 ho'.1
    · exact hp (e1.trans e2.symm)

theorem Blow.site_branch (B : Blow G H π) {u v w : V} {g : P} (huv : G.Adj u v) (γ₂ β₁ : ℝ)
    (a b p : Pr) (hg : g ∈ nbrs H (π u) (π v)) (hw : π w = g) :
    site G γ₂ β₁ u v a b w p = rho β₁ γ₂ (brK H (π u) (π v) a b g) p := by
  have hxy := (B.adj u v).1 huv
  have hne := B.ne_core hxy hg
  have h1 : w ≠ u := by rintro rfl; exact hne.1 hw.symm
  have h2 : w ≠ v := by rintro rfl; exact hne.2 hw.symm
  simp only [site, h1, h2, ite_false]
  congr 1
  unfold kap brK
  rw [B.adj, B.adj, hw]
  have hp := B.par_adj hg
  by_cases hy : H.Adj g (π v)
  · have : ¬ H.Adj g (π u) := fun h => B.irr h hxy hy
    simp [hy, this]
  · have : H.Adj g (π u) := by
      unfold par at hp; rwa [ite_eq_right hy] at hp
    simp [hy, this]

theorem Blow.site_rest (B : Blow G H π) {u v w : V} (huv : G.Adj u v) (γ₂ β₁ : ℝ)
    (a b p : Pr) (hx : π w ≠ π u) (hy : π w ≠ π v) (hg : π w ∉ nbrs H (π u) (π v)) :
    site G γ₂ β₁ u v a b w p = dg p := by
  have h1 : w ≠ u := by rintro rfl; exact hx rfl
  have h2 : w ≠ v := by rintro rfl; exact hy rfl
  simp only [site, h1, h2, ite_false]
  rw [mem_nbrs] at hg
  push Not at hg
  have k1 : ¬ G.Adj w u := fun h => hy (hg.2 ((B.adj _ _).1 h))
  have k2 : ¬ G.Adj w v := fun h => hx (hg.1 ((B.adj _ _).1 h))
  have : kap G u v a b w = 0 := by simp [kap, k1, k2]
  rw [this, rho_zero]

/-- Pointwise factorisation of the integrand. -/
theorem Blow.pointwise (B : Blow G H π) {u v : V} (huv : G.Adj u v) (γ₁ γ₂ β₁ : ℝ) (a b : Pr)
    (Z : V → Pr) :
    Complex.exp (Complex.I * (γ₁ / 4 * dbl G Z : ℝ)) * ∏ w, site G γ₂ β₁ u v a b w (Z w) =
      core G π γ₁ γ₂ β₁ u v a b Z *
        ((∏ g ∈ nbrs H (π u) (π v), brI H π γ₁ γ₂ β₁ (π u) (π v) a b Z Z g) *
        ∏ w ∈ univ.filter (fun w => π w ≠ π u ∧ π w ≠ π v ∧ π w ∉ nbrs H (π u) (π v) ∧
          ∀ g ∈ nbrs H (π u) (π v), w ∉ out H π (π u) (π v) g), dg (Z w)) := by
  have hxy := (B.adj u v).1 huv
  set x := π u with hx
  set y := π v with hy
  set I := nbrs H x y with hI
  set K := fib π x ∪ fib π y with hK
  set W := I.biUnion (fib π) with hW
  set O := I.biUnion (out H π x y) with hO
  set R := univ.filter (fun w => π w ≠ x ∧ π w ≠ y ∧ π w ∉ I ∧ ∀ g ∈ I, w ∉ out H π x y g) with hR
  have mK : ∀ w, w ∈ K ↔ π w = x ∨ π w = y := fun w => by simp [hK, mem_fib]
  have mW : ∀ w, w ∈ W ↔ π w ∈ I := fun w => by simp [hW, mem_fib]
  have mO : ∀ w, w ∈ O ↔ ∃ g ∈ I, w ∈ out H π x y g := fun w => by simp [hO]
  have mR : ∀ w, w ∈ R ↔ π w ≠ x ∧ π w ≠ y ∧ π w ∉ I ∧ ∀ g ∈ I, w ∉ out H π x y g :=
    fun w => by simp [hR]
  have dKW : Disjoint K W := Finset.disjoint_left.2 fun w h1 h2 => by
    rw [mK] at h1; rw [mW] at h2
    have := B.ne_core hxy h2
    tauto
  have dKO : Disjoint K O := Finset.disjoint_left.2 fun w h1 h2 => by
    rw [mK] at h1; rw [mO] at h2
    obtain ⟨g, hg, ho⟩ := h2
    have := B.out_core hxy hg ho
    tauto
  have dWO : Disjoint W O := Finset.disjoint_left.2 fun w h1 h2 => by
    rw [mW] at h1; rw [mO] at h2
    obtain ⟨g, hg, ho⟩ := h2
    exact B.out_nbrs hxy hg ho h1
  have dR : Disjoint (K ∪ W ∪ O) R := Finset.disjoint_left.2 fun w h1 h2 => by
    rw [mR] at h2
    simp only [mem_union, mK, mW, mO] at h1
    rcases h1 with (h1 | h1) | ⟨g, hg, ho⟩
    · tauto
    · exact h2.2.2.1 h1
    · exact h2.2.2.2 g hg ho
  have hcover : (univ : Finset V) = K ∪ W ∪ O ∪ R := by
    ext w
    simp only [mem_univ, mem_union, mK, mW, mO, mR, true_iff]
    by_cases h1 : π w = x
    · tauto
    by_cases h2 : π w = y
    · tauto
    by_cases h3 : π w ∈ I
    · tauto
    by_cases h4 : ∃ g ∈ I, w ∈ out H π x y g
    · exact Or.inl (Or.inr h4)
    · right
      push Not at h4
      exact ⟨h1, h2, h3, h4⟩
  have splitP : ∀ f : V → ℂ, ∏ w, f w =
      (∏ w ∈ K, f w) * ((∏ g ∈ I, ∏ w ∈ fib π g, f w) * (∏ g ∈ I, ∏ w ∈ out H π x y g, f w)) *
        ∏ w ∈ R, f w := by
    intro f
    rw [hcover, Finset.prod_union dR, Finset.prod_union (Finset.disjoint_union_left.2 ⟨dKO, dWO⟩),
      Finset.prod_union dKW, hW, hO, Finset.prod_biUnion, Finset.prod_biUnion]
    · ring
    · intro g hg h hh hne
      exact Finset.disjoint_left.2 fun w hw => B.out_disj hxy hg hh hne hw
    · intro g hg h hh hne
      refine Finset.disjoint_left.2 fun w h1 h2 => hne ?_
      rw [mem_fib] at h1 h2
      exact h1.symm.trans h2
  have e1 : ∏ g ∈ I, ∏ w ∈ fib π g, site G γ₂ β₁ u v a b w (Z w) =
      ∏ g ∈ I, ∏ w ∈ fib π g, rho β₁ γ₂ (brK H x y a b g) (Z w) :=
    Finset.prod_congr rfl fun g hg => Finset.prod_congr rfl fun w hw =>
      B.site_branch huv γ₂ β₁ a b _ hg (mem_fib.1 hw)
  have e2 : ∏ g ∈ I, ∏ w ∈ out H π x y g, site G γ₂ β₁ u v a b w (Z w) =
      ∏ g ∈ I, ∏ w ∈ out H π x y g, dg (Z w) :=
    Finset.prod_congr rfl fun g hg => Finset.prod_congr rfl fun w hw =>
      B.site_rest huv γ₂ β₁ a b _ (B.out_core hxy hg hw).1 (B.out_core hxy hg hw).2
        (B.out_nbrs hxy hg hw)
  have e3 : ∏ w ∈ R, site G γ₂ β₁ u v a b w (Z w) = ∏ w ∈ R, dg (Z w) :=
    Finset.prod_congr rfl fun w hw => by
      rw [mR] at hw
      exact B.site_rest huv γ₂ β₁ a b _ hw.1 hw.2.1 hw.2.2.1
  rw [splitP, e1, e2, e3]
  by_cases hd : ∀ w ∈ O ∪ R, (Z w).1 = (Z w).2
  · -- all outer vertices are diagonal
    have hen : dbl G Z = (∑ w ∈ K, ∑ j ∈ K, if G.Adj w j then en (Z w) (Z j) else 0) +
        2 * ∑ g ∈ I, ∑ w ∈ fib π g, (∑ j ∈ fib π (par H x y g), en (Z w) (Z j) +
          ∑ o ∈ out H π x y g, en (Z w) (Z o)) := by
      have sym : ∀ w x : V, (if G.Adj w x then en (Z w) (Z x) else 0) =
          if G.Adj x w then en (Z x) (Z w) else 0 := fun w x => by
        simp only [G.adj_comm w x, en_comm (Z w) (Z x)]
      have hKc : Kᶜ = W ∪ (O ∪ R) := by
        have : (univ : Finset V) = K ∪ (W ∪ (O ∪ R)) := by
          rw [hcover]; simp only [Finset.union_assoc]
        rw [Finset.compl_eq_univ_sdiff, this, Finset.union_sdiff_left,
          Finset.sdiff_eq_self_iff_disjoint]
        have := Finset.disjoint_union_left.1 (Finset.disjoint_union_left.1 dR).1
        simp only [Finset.disjoint_union_left]
        have d3 := (Finset.disjoint_union_left.1 (Finset.disjoint_union_left.1 dR).1).1
        exact ⟨dKW.symm, dKO.symm, d3.symm⟩
      have dWr : Disjoint W (O ∪ R) := Finset.disjoint_union_right.2
        ⟨dWO, (Finset.disjoint_union_left.1 (Finset.disjoint_union_left.1 dR).1).2⟩
      have mOR : ∀ w, w ∈ O ∪ R → π w ≠ x ∧ π w ≠ y ∧ π w ∉ I := by
        intro w hw
        rcases Finset.mem_union.1 hw with h | h
        · rw [mO] at h
          obtain ⟨g, hg, ho⟩ := h
          exact ⟨(B.out_core hxy hg ho).1, (B.out_core hxy hg ho).2, B.out_nbrs hxy hg ho⟩
        · rw [mR] at h; exact ⟨h.1, h.2.1, h.2.2.1⟩
      have bW : ∀ f : V → ℝ, ∑ w ∈ W, f w = ∑ g ∈ I, ∑ w ∈ fib π g, f w := by
        intro f
        rw [hW, Finset.sum_biUnion]
        intro g hg h hh hne
        refine Finset.disjoint_left.2 fun w h1 h2 => hne ?_
        rw [mem_fib] at h1 h2
        exact h1.symm.trans h2
      unfold dbl
      rw [split_sum K _ sym, hKc]
      have t1 : ∑ w ∈ W ∪ (O ∪ R), ∑ j ∈ K, (if G.Adj w j then en (Z w) (Z j) else 0) =
          ∑ g ∈ I, ∑ w ∈ fib π g, ∑ j ∈ fib π (par H x y g), en (Z w) (Z j) := by
        rw [Finset.sum_union dWr, bW]
        have z : ∑ w ∈ O ∪ R, ∑ j ∈ K, (if G.Adj w j then en (Z w) (Z j) else 0) = 0 := by
          refine Finset.sum_eq_zero fun w hw => Finset.sum_eq_zero fun j hj => ?_
          obtain ⟨h1, h2, h3⟩ := mOR w hw
          rw [mK] at hj
          rw [ite_eq_right]
          intro hadj
          rw [B.adj] at hadj
          apply h3
          rw [hI, mem_nbrs]
          rcases hj with hj | hj
          · exact Or.inr ⟨hj ▸ hadj, h2⟩
          · exact Or.inl ⟨hj ▸ hadj, h1⟩
        rw [z, add_zero]
        refine Finset.sum_congr rfl fun g hg => Finset.sum_congr rfl fun w hw => ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext j
        rw [mem_fib] at hw
        simp only [mem_filter, mK, mem_fib, B.adj, hw]
        constructor
        · rintro ⟨h1, h2⟩
          exact B.only_par hxy hg h1 h2
        · intro h
          refine ⟨?_, h ▸ B.par_adj hg⟩
          rw [h]; unfold par; split_ifs <;> simp
      have t2 : ∑ w ∈ W ∪ (O ∪ R), ∑ j ∈ W ∪ (O ∪ R), (if G.Adj w j then en (Z w) (Z j) else 0) =
          2 * ∑ g ∈ I, ∑ w ∈ fib π g, ∑ o ∈ out H π x y g, en (Z w) (Z o) := by
        have hWW : ∑ w ∈ W, ∑ j ∈ W, (if G.Adj w j then en (Z w) (Z j) else 0) = 0 := by
          refine Finset.sum_eq_zero fun w hw => Finset.sum_eq_zero fun j hj => ?_
          rw [mW] at hw hj
          rw [ite_eq_right]
          rw [B.adj]
          exact B.nbrs_indep hxy hw hj
        have hRR : ∑ w ∈ O ∪ R, ∑ j ∈ O ∪ R, (if G.Adj w j then en (Z w) (Z j) else 0) = 0 := by
          refine Finset.sum_eq_zero fun w hw => Finset.sum_eq_zero fun j hj => ?_
          rw [en_diag (hd w hw) (hd j hj), ite_self]
        have hWR : ∑ w ∈ W, ∑ j ∈ O ∪ R, (if G.Adj w j then en (Z w) (Z j) else 0) =
            ∑ g ∈ I, ∑ w ∈ fib π g, ∑ o ∈ out H π x y g, en (Z w) (Z o) := by
          rw [bW]
          refine Finset.sum_congr rfl fun g hg => Finset.sum_congr rfl fun w hw => ?_
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext j
          rw [mem_fib] at hw
          rw [mem_filter, B.adj, hw, mem_out]
          constructor
          · rintro ⟨h1, h2⟩
            refine ⟨h2, fun h => ?_⟩
            obtain ⟨k1, k2, _⟩ := mOR j h1
            have : par H x y g = x ∨ par H x y g = y := by unfold par; split_ifs <;> simp
            rcases this with e | e
            · exact k1 (h.trans e)
            · exact k2 (h.trans e)
          · rintro ⟨h1, h2⟩
            exact ⟨Finset.mem_union_left _ ((mO j).2 ⟨g, hg, mem_out.2 ⟨h1, h2⟩⟩), h1⟩
        have hRW : ∑ w ∈ O ∪ R, ∑ j ∈ W, (if G.Adj w j then en (Z w) (Z j) else 0) =
            ∑ w ∈ W, ∑ j ∈ O ∪ R, (if G.Adj w j then en (Z w) (Z j) else 0) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun j _ => sym _ _
        rw [Finset.sum_union dWr]
        simp only [Finset.sum_union dWr, Finset.sum_add_distrib]
        rw [hWW, hRR, hRW, hWR]
        ring
      rw [t1, t2]
      simp only [Finset.sum_add_distrib]
      ring
    rw [hen]
    have hexp : Complex.exp (Complex.I * (γ₁ / 4 *
          ((∑ w ∈ K, ∑ j ∈ K, if G.Adj w j then en (Z w) (Z j) else 0) +
        2 * ∑ g ∈ I, ∑ w ∈ fib π g, (∑ j ∈ fib π (par H x y g), en (Z w) (Z j) +
          ∑ o ∈ out H π x y g, en (Z w) (Z o))) : ℝ)) =
        Complex.exp (Complex.I * (γ₁ / 4 *
          ∑ w ∈ K, ∑ j ∈ K, if G.Adj w j then en (Z w) (Z j) else 0 : ℝ)) *
        ∏ g ∈ I, ∏ w ∈ fib π g, Complex.exp (Complex.I * (γ₁ / 2 *
          (∑ j ∈ fib π (par H x y g), en (Z w) (Z j) +
          ∑ o ∈ out H π x y g, en (Z w) (Z o)) : ℝ)) := by
      simp only [← Complex.exp_sum]
      rw [← Complex.exp_add]
      congr 1
      simp only [← Finset.mul_sum, ← Complex.ofReal_sum]
      push_cast
      ring
    rw [hexp]
    unfold core brI
    simp only [Finset.prod_mul_distrib]
    ring
  · push Not at hd
    obtain ⟨w, hw, hne⟩ := hd
    have hz : dg (Z w) = 0 := by simp [dg, hne]
    rcases Finset.mem_union.1 hw with h | h
    · rw [mO] at h
      obtain ⟨g, hg, ho⟩ := h
      have z1 : ∏ w ∈ out H π x y g, dg (Z w) = 0 := Finset.prod_eq_zero ho hz
      rw [Finset.prod_eq_zero (s := I) (f := fun g => ∏ w ∈ out H π x y g, dg (Z w)) hg z1,
        Finset.prod_eq_zero (s := I) (f := fun g => brI H π γ₁ γ₂ β₁ x y a b Z Z g) hg
          (by simp only [brI, z1, zero_mul])]
      ring
    · rw [Finset.prod_eq_zero h hz]
      ring

theorem signAvg_branch (S F : Finset V) (hSF : Disjoint S F) (β t κ s : ℝ) (T : Finset V)
    (c : V → Pr) :
    ev (fun Z : V → Pr => (∏ o ∈ S, dg (Z o)) * ∏ w ∈ F, rho β t κ (Z w) *
      Complex.exp (Complex.I * (s / 2 * (∑ j ∈ T, en (Z w) (c j) +
        ∑ o ∈ S, en (Z w) (Z o)) : ℝ))) =
    signAvg S fun R => lam β t κ s ((∑ j ∈ T, sgn (c j).1) + R)
      ((∑ j ∈ T, sgn (c j).2) + R) ^ F.card := by
  rw [ev_cond (S : Set V)]
  unfold signAvg
  apply ev_congr
  intro Y
  have hS : ∀ (Z : V → Pr) o, o ∈ S → pw (S : Set V) Y Z o = Y o := by
    intro Z o ho; exact pw_mem (by simpa using ho)
  have hF : ∀ (Z : V → Pr) w, w ∈ F → pw (S : Set V) Y Z w = Z w := by
    intro Z w hw
    have : w ∉ S := Finset.disjoint_right.1 hSF hw
    exact pw_not (by simpa using this)
  have e1 : ∀ Z : V → Pr, (∏ o ∈ S, dg (pw (S : Set V) Y Z o)) = ∏ o ∈ S, dg (Y o) :=
    fun Z => Finset.prod_congr rfl fun o ho => by rw [hS Z o ho]
  have e2 : ∀ Z : V → Pr, (∏ w ∈ F, rho β t κ (pw (S : Set V) Y Z w) *
      Complex.exp (Complex.I * (s / 2 * (∑ j ∈ T, en (pw (S : Set V) Y Z w) (c j) +
        ∑ o ∈ S, en (pw (S : Set V) Y Z w) (pw (S : Set V) Y Z o)) : ℝ))) =
      ∏ w ∈ F, (fun p : Pr => rho β t κ p *
      Complex.exp (Complex.I * (s / 2 * (∑ j ∈ T, en p (c j) +
        ∑ o ∈ S, en p (Y o)) : ℝ))) (Z w) := by
    intro Z
    refine Finset.prod_congr rfl fun w hw => ?_
    rw [hF Z w hw]
    have : ∑ o ∈ S, en (Z w) (pw (S : Set V) Y Z o) = ∑ o ∈ S, en (Z w) (Y o) :=
      Finset.sum_congr rfl fun o ho => by rw [hS Z o ho]
    rw [this]
  simp only [e1, e2]
  rw [ev_mul_left, ev_prod_sites F (fun _ => fun p : Pr => rho β t κ p *
      Complex.exp (Complex.I * (s / 2 * (∑ j ∈ T, en p (c j) + ∑ o ∈ S, en p (Y o)) : ℝ)))]
  by_cases hd : ∀ o ∈ S, (Y o).1 = (Y o).2
  · refine congrArg (fun t => (∏ o ∈ S, dg (Y o)) * t) ?_
    rw [Finset.prod_const]
    refine congrArg (fun t : ℂ => t ^ F.card) ?_
    unfold lam
    refine congrArg (fun t : ℂ => (Fintype.card Pr : ℂ)⁻¹ * t) ?_
    refine Finset.sum_congr rfl fun p _ => ?_
    have h1 : ∑ o ∈ S, en p (Y o) = sgn p.1 * ∑ o ∈ S, sgn (Y o).1 - sgn p.2 * ∑ o ∈ S, sgn (Y o).1 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun o ho => ?_
      unfold en; rw [← hd o ho]
    have h2 : ∑ j ∈ T, en p (c j) = sgn p.1 * ∑ j ∈ T, sgn (c j).1 - sgn p.2 * ∑ j ∈ T, sgn (c j).2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      rfl
    rw [h1, h2]
    refine congrArg (fun r : ℝ => rho β t κ p * Complex.exp (Complex.I * (r : ℂ))) ?_
    ring
  · push Not at hd
    obtain ⟨o, ho, hne⟩ := hd
    rw [Finset.prod_eq_zero ho (by simp [dg, hne])]
    ring

/-- The path-sum average factorises over the branches. -/
theorem Blow.factor (B : Blow G H π) {u v : V} (huv : G.Adj u v) (γ₁ γ₂ β₁ : ℝ) (a b : Pr) :
    ev (fun Z : V → Pr => Complex.exp (Complex.I * (γ₁ / 4 * dbl G Z : ℝ)) *
      ∏ w, site G γ₂ β₁ u v a b w (Z w)) =
    ev (fun c : V → Pr => core G π γ₁ γ₂ β₁ u v a b c *
      ∏ g ∈ nbrs H (π u) (π v), branch H π γ₁ γ₂ β₁ (π u) (π v) a b c g) := by
  have hxy := (B.adj u v).1 huv
  set x := π u with hx
  set y := π v with hy
  set I := nbrs H x y with hI
  set K := fib π x ∪ fib π y with hK
  set R := univ.filter (fun w => π w ≠ x ∧ π w ≠ y ∧ π w ∉ I ∧ ∀ g ∈ I, w ∉ out H π x y g) with hR
  have mK : ∀ w, w ∈ K ↔ π w = x ∨ π w = y := fun w => by simp [hK, mem_fib]
  rw [ev_congr (B.pointwise huv γ₁ γ₂ β₁ a b), ev_cond (K : Set V)]
  apply ev_congr
  intro c
  have hin : ∀ (Z : V → Pr) w, w ∈ K → pw (K : Set V) c Z w = c w := by
    intro Z w hw; exact pw_mem (by simpa using hw)
  have hout : ∀ (Z : V → Pr) w, w ∉ K → pw (K : Set V) c Z w = Z w := by
    intro Z w hw; exact pw_not (by simpa using hw)
  have ecore : ∀ Z, core G π γ₁ γ₂ β₁ u v a b (pw (K : Set V) c Z) =
      core G π γ₁ γ₂ β₁ u v a b c := by
    intro Z
    have h1 : ∑ w ∈ K, ∑ j ∈ K, (if G.Adj w j then en (pw (K : Set V) c Z w)
        (pw (K : Set V) c Z j) else 0) = ∑ w ∈ K, ∑ j ∈ K, if G.Adj w j then en (c w) (c j) else 0 :=
      Finset.sum_congr rfl fun w hw => Finset.sum_congr rfl fun j hj => by
        rw [hin Z w hw, hin Z j hj]
    have h2 : ∏ w ∈ K, site G γ₂ β₁ u v a b w (pw (K : Set V) c Z w) =
        ∏ w ∈ K, site G γ₂ β₁ u v a b w (c w) :=
      Finset.prod_congr rfl fun w hw => by rw [hin Z w hw]
    unfold core
    rw [← hx, ← hy, ← hK, h1, h2]
  have fibK : ∀ g ∈ I, ∀ w ∈ fib π g, w ∉ K := by
    intro g hg w hw hwK
    rw [mK, mem_fib.1 hw] at hwK
    have := B.ne_core hxy hg
    tauto
  have outK : ∀ g ∈ I, ∀ w ∈ out H π x y g, w ∉ K := by
    intro g hg w hw hwK
    rw [mK] at hwK
    have := B.out_core hxy hg hw
    tauto
  have parK : ∀ g, ∀ w ∈ fib π (par H x y g), w ∈ K := by
    intro g w hw
    rw [mK, mem_fib.1 hw]
    unfold par; split_ifs <;> simp
  have ebr : ∀ (Z : V → Pr), ∀ g ∈ I, brI H π γ₁ γ₂ β₁ x y a b (pw (K : Set V) c Z)
      (pw (K : Set V) c Z) g = brI H π γ₁ γ₂ β₁ x y a b c Z g := by
    intro Z g hg
    unfold brI
    refine congrArg₂ (fun s t : ℂ => s * t) ?_ ?_
    · exact Finset.prod_congr rfl fun o ho => by rw [hout Z o (outK g hg o ho)]
    · refine Finset.prod_congr rfl fun w hw => ?_
      have h1 : ∑ j ∈ fib π (par H x y g), en (Z w) (pw (K : Set V) c Z j) =
          ∑ j ∈ fib π (par H x y g), en (Z w) (c j) :=
        Finset.sum_congr rfl fun j hj => by rw [hin Z j (parK g j hj)]
      have h2 : ∑ o ∈ out H π x y g, en (Z w) (pw (K : Set V) c Z o) =
          ∑ o ∈ out H π x y g, en (Z w) (Z o) :=
        Finset.sum_congr rfl fun o ho => by rw [hout Z o (outK g hg o ho)]
      rw [hout Z w (fibK g hg w hw), h1, h2]
  have erest : ∀ (Z : V → Pr), ∏ w ∈ R, dg (pw (K : Set V) c Z w) = ∏ w ∈ R, dg (Z w) := by
    intro Z
    refine Finset.prod_congr rfl fun w hw => ?_
    rw [hout Z w]
    simp only [hR, mem_filter] at hw
    rw [mK]; tauto
  have e : ∀ Z : V → Pr, core G π γ₁ γ₂ β₁ u v a b (pw (K : Set V) c Z) *
        ((∏ g ∈ I, brI H π γ₁ γ₂ β₁ x y a b (pw (K : Set V) c Z)
          (pw (K : Set V) c Z) g) * ∏ w ∈ R, dg (pw (K : Set V) c Z w)) =
      core G π γ₁ γ₂ β₁ u v a b c *
        ((∏ g ∈ I, brI H π γ₁ γ₂ β₁ x y a b c Z g) * ∏ w ∈ R, dg (Z w)) := by
    intro Z
    rw [ecore, erest, Finset.prod_congr rfl (ebr Z)]
  rw [ev_congr e, ev_mul_left]
  refine congrArg (fun t : ℂ => core G π γ₁ γ₂ β₁ u v a b c * t) ?_
  let Br : P → Set V := fun g => {w | π w = g} ∪ (out H π x y g : Set V)
  have dBr : ∀ g ∈ I, Dep (Br g) (fun Z => brI H π γ₁ γ₂ β₁ x y a b c Z g) := by
    intro g hg Z Z' h
    have ho : ∀ o ∈ out H π x y g, Z o = Z' o := fun o ho => h o (Or.inr ho)
    have hw : ∀ w ∈ fib π g, Z w = Z' w := fun w hw => h w (Or.inl (mem_fib.1 hw))
    unfold brI
    refine congrArg₂ (fun s t : ℂ => s * t) ?_ ?_
    · exact Finset.prod_congr rfl fun o h' => by rw [ho o h']
    · refine Finset.prod_congr rfl fun w hw' => ?_
      have h2 : ∑ o ∈ out H π x y g, en (Z' w) (Z o) = ∑ o ∈ out H π x y g, en (Z' w) (Z' o) :=
        Finset.sum_congr rfl fun o h' => by rw [ho o h']
      rw [hw w hw', h2]
  rw [ev_indep ((R : Set V)ᶜ)]
  · rw [ev_prod_indep I Br _ dBr]
    · have hr : ev (fun Z : V → Pr => ∏ w ∈ R, dg (Z w)) = 1 := by
        rw [ev_prod_sites R (fun _ => dg)]
        refine Finset.prod_eq_one fun w _ => ?_
        rw [Fintype.sum_prod_type]
        simp [dg]
        norm_num
      rw [hr, mul_one]
      refine Finset.prod_congr rfl fun g hg => ?_
      unfold brI branch
      rw [signAvg_branch]
      refine Finset.disjoint_left.2 fun w h1 h2 => ?_
      rw [mem_fib] at h2
      rw [mem_out, h2] at h1
      exact H.irrefl h1.1
    · intro g hg h hh hne
      refine Set.disjoint_left.2 ?_
      rintro w (h1 | h1) (h2 | h2)
      · exact hne (h1.symm.trans h2)
      · have h1' : π w = g := h1
        exact B.out_nbrs hxy hh h2 (h1' ▸ hg)
      · have h2' : π w = h := h2
        exact B.out_nbrs hxy hg h1 (h2' ▸ hh)
      · exact B.out_disj hxy hg hh hne h1 h2
  · refine Dep.prod I fun g hg => (dBr g hg).mono ?_
    rintro w (h1 | h1) hw
    · have h1' : π w = g := h1
      have : w ∈ R := hw
      simp only [hR, mem_filter] at this
      exact this.2.2.2.1 (h1' ▸ hg)
    · have : w ∈ R := hw
      simp only [hR, mem_filter] at this
      exact this.2.2.2.2 g hg h1
  · rw [compl_compl]
    exact Dep.prod R fun w hw Z Z' h => by rw [h w hw]

end Fact
end LargeLoop

open Finset
namespace LargeLoop

/-! ## Closed forms -/

section Closed
open scoped Classical
variable {V P : Type*} [Fintype V] [Fintype P]

theorem cos2_eq (β : ℝ) : Real.cos (2 * β) = Real.cos β * Real.cos β - Real.sin β * Real.sin β := by
  rw [Real.cos_two_mul]; nlinarith [Real.sin_sq_add_cos_sq β]

theorem sin2_eq (β : ℝ) : Real.sin (2 * β) = 2 * Real.sin β * Real.cos β := Real.sin_two_mul β

theorem mm_dd (β : ℝ) (y z : Bool) :
    mm β (y, y) (z, z) = (((1 + sgn y * sgn z * Real.cos (2 * β)) / 2 : ℝ) : ℂ) := by
  have h := Real.sin_sq_add_cos_sq β
  have h' : (Real.cos β : ℂ) * Real.cos β = 1 - Real.sin β * Real.sin β := by
    norm_cast; nlinarith
  rw [cos2_eq]
  cases y <;> cases z <;>
    simp [mm, mixEntry, sgn, -Complex.ofReal_cos, -Complex.ofReal_sin] <;> ring_nf <;>
    (try simp only [Complex.I_sq]) <;> linear_combination (1/2 : ℂ) * h'

theorem mm_do (β : ℝ) (y z : Bool) :
    mm β (y, y) (z, !z) = Complex.I * ((sgn y * sgn z * Real.sin (2 * β) / 2 : ℝ) : ℂ) := by
  rw [sin2_eq]
  cases y <;> cases z <;>
    simp [mm, mixEntry, sgn, -Complex.ofReal_cos, -Complex.ofReal_sin] <;> ring

theorem mm_od (β : ℝ) (y z : Bool) :
    mm β (y, !y) (z, z) = Complex.I * ((sgn y * sgn z * Real.sin (2 * β) / 2 : ℝ) : ℂ) := by
  rw [sin2_eq]
  cases y <;> cases z <;>
    simp [mm, mixEntry, sgn, -Complex.ofReal_cos, -Complex.ofReal_sin] <;> ring

theorem mm_oo (β : ℝ) (y z : Bool) :
    mm β (y, !y) (z, !z) = (((1 + sgn y * sgn z * Real.cos (2 * β)) / 2 : ℝ) : ℂ) := by
  have h := Real.sin_sq_add_cos_sq β
  have h' : (Real.cos β : ℂ) * Real.cos β = 1 - Real.sin β * Real.sin β := by
    norm_cast; nlinarith
  rw [cos2_eq]
  cases y <;> cases z <;>
    simp [mm, mixEntry, sgn, -Complex.ofReal_cos, -Complex.ofReal_sin] <;> ring_nf <;>
    (try simp only [Complex.I_sq]) <;> linear_combination (1/2 : ℂ) * h'

theorem qz_d (β : ℝ) (z : Bool) : qz β (z, z) = ((sgn z * Real.cos (2 * β) : ℝ) : ℂ) := by
  unfold qz
  simp only [mm_dd, Fintype.sum_bool]
  cases z <;> simp [sgn] <;> ring

theorem qz_o (β : ℝ) (z : Bool) :
    qz β (z, !z) = Complex.I * ((sgn z * Real.sin (2 * β) : ℝ) : ℂ) := by
  unfold qz
  simp only [mm_do, Fintype.sum_bool]
  cases z <;> simp [sgn] <;> ring

theorem exp_I (x : ℝ) : Complex.exp (Complex.I * (x : ℂ)) = Real.cos x + Complex.I * Real.sin x := by
  rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]; ring

theorem rho_d (β t κ : ℝ) (z : Bool) : rho β t κ (z, z) =
    2 * (Real.cos (t * κ / 2) + Complex.I * (sgn z * Real.cos (2 * β) * Real.sin (t * κ / 2) : ℝ)) := by
  unfold rho
  simp only [mm_dd, Fintype.sum_bool, exp_I]
  have e1 : t / 2 * (sgn true * κ) = t * κ / 2 := by simp [sgn]; ring
  have e2 : t / 2 * (sgn false * κ) = -(t * κ / 2) := by simp [sgn]; ring
  rw [e1, e2, Real.cos_neg, Real.sin_neg]
  cases z <;> simp [sgn, -Complex.ofReal_cos, -Complex.ofReal_sin] <;> ring

theorem rho_o (β t κ : ℝ) (z : Bool) : rho β t κ (z, !z) =
    ((-2 * sgn z * Real.sin (2 * β) * Real.sin (t * κ / 2) : ℝ) : ℂ) := by
  unfold rho
  simp only [mm_do, Fintype.sum_bool, exp_I]
  have e1 : t / 2 * (sgn true * κ) = t * κ / 2 := by simp [sgn]; ring
  have e2 : t / 2 * (sgn false * κ) = -(t * κ / 2) := by simp [sgn]; ring
  rw [e1, e2, Real.cos_neg, Real.sin_neg]
  cases z <;> simp [sgn, -Complex.ofReal_cos, -Complex.ofReal_sin] <;> ring_nf <;>
    simp only [Complex.I_sq] <;> ring

theorem lam_eq (β t κ s h h' : ℝ) : lam β t κ s h h' =
    ((Real.cos (t * κ / 2) * Real.cos (s / 2 * (h - h')) -
      Real.cos (2 * β) * Real.sin (t * κ / 2) * Real.sin (s / 2 * (h - h')) : ℝ) : ℂ) +
    Complex.I * ((-(Real.sin (2 * β) * Real.sin (t * κ / 2)) * Real.sin (s / 2 * (h + h')) : ℝ) : ℂ) := by
  unfold lam
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  rw [show ((true, false) : Pr) = (true, !true) from rfl,
    show ((false, true) : Pr) = (false, !false) from rfl]
  simp only [rho_d, rho_o, exp_I]
  have c4 : (Fintype.card Pr : ℂ) = 4 := by norm_num [Pr]
  rw [c4]
  have e1 : s / 2 * (sgn true * h - sgn true * h') = s / 2 * (h - h') := by simp [sgn]
  have e2 : s / 2 * (sgn false * h - sgn false * h') = -(s / 2 * (h - h')) := by simp [sgn]; ring
  have e3 : s / 2 * (sgn true * h - sgn (!true) * h') = s / 2 * (h + h') := by simp [sgn]
  have e4 : s / 2 * (sgn false * h - sgn (!false) * h') = -(s / 2 * (h + h')) := by simp [sgn]; ring
  have e3' : s / 2 * (sgn true * h - sgn false * h') = s / 2 * (h + h') := e3
  have e4' : s / 2 * (sgn false * h - sgn true * h') = -(s / 2 * (h + h')) := e4
  simp only [e1, e2, e3, e4, e3', e4', Real.cos_neg, Real.sin_neg]
  generalize s / 2 * (h - h') = δ
  generalize s / 2 * (h + h') = σ
  push_cast [sgn]
  simp only [ite_true, Bool.false_eq_true, ite_false]
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

/-! ### Sign averages -/

theorem signAvg_add (S : Finset V) (f g : ℝ → ℂ) :
    signAvg S (fun R => f R + g R) = signAvg S f + signAvg S g := by
  unfold signAvg
  rw [← ev_add]
  exact ev_congr fun Z => by ring

theorem signAvg_mul (S : Finset V) (c : ℂ) (f : ℝ → ℂ) :
    signAvg S (fun R => c * f R) = c * signAvg S f := by
  unfold signAvg
  rw [← ev_mul_left]
  exact ev_congr fun Z => by ring

theorem signAvg_exp (S : Finset V) (s : ℝ) :
    signAvg S (fun R => Complex.exp (Complex.I * (s * R : ℝ))) = (Real.cos s : ℂ) ^ S.card := by
  unfold signAvg
  have : ∀ Z : V → Pr, (∏ o ∈ S, dg (Z o)) *
      Complex.exp (Complex.I * (s * ∑ o ∈ S, sgn (Z o).1 : ℝ)) =
      ∏ o ∈ S, (fun p : Pr => dg p * Complex.exp (Complex.I * (s * sgn p.1 : ℝ))) (Z o) := by
    intro Z
    rw [Finset.mul_sum, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum,
      ← Finset.prod_mul_distrib]
  rw [ev_congr this, ev_prod_sites S
    (fun _ => fun p : Pr => dg p * Complex.exp (Complex.I * (s * sgn p.1 : ℝ))), Finset.prod_const]
  congr 1
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, exp_I, dg, sgn]
  have c4 : (Fintype.card Pr : ℂ) = 4 := by norm_num [Pr]
  rw [c4]
  simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
  ring

theorem signAvg_const (S : Finset V) (c : ℂ) : signAvg S (fun _ => c) = c := by
  have h := signAvg_exp S 0
  simp only [zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, Real.cos_zero,
    Complex.ofReal_one, one_pow] at h
  have := signAvg_mul S c (fun _ => 1)
  simp only [mul_one, h] at this
  exact this

theorem signAvg_sin (S : Finset V) (x s : ℝ) :
    signAvg S (fun R => ((Real.sin (x + s * R) : ℝ) : ℂ)) =
      ((Real.sin x * Real.cos s ^ S.card : ℝ) : ℂ) := by
  have e : ∀ R : ℝ, ((Real.sin (x + s * R) : ℝ) : ℂ) =
      (-(Complex.I / 2) * Complex.exp (Complex.I * (x : ℂ))) * Complex.exp (Complex.I * (s * R : ℝ)) +
      (Complex.I / 2 * Complex.exp (Complex.I * ((-x : ℝ) : ℂ))) *
        Complex.exp (Complex.I * ((-s) * R : ℝ)) := by
    intro R
    simp only [exp_I, Real.sin_add, Real.cos_neg, Real.sin_neg, neg_mul]
    push_cast
    ring_nf
    simp only [Complex.I_sq, show Complex.I ^ 3 = -Complex.I from Complex.I_pow_three]
    ring
  simp only [e]
  rw [signAvg_add, signAvg_mul, signAvg_mul, signAvg_exp, signAvg_exp, Real.cos_neg]
  simp only [exp_I, Real.cos_neg, Real.sin_neg]
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem signAvg_cos (S : Finset V) (x s : ℝ) :
    signAvg S (fun R => ((Real.cos (x + s * R) : ℝ) : ℂ)) =
      ((Real.cos x * Real.cos s ^ S.card : ℝ) : ℂ) := by
  have := signAvg_sin S (x + Real.pi / 2) s
  have e : ∀ R : ℝ, Real.sin (x + Real.pi / 2 + s * R) = Real.cos (x + s * R) := by
    intro R
    rw [show x + Real.pi / 2 + s * R = (x + s * R) + Real.pi / 2 by ring, Real.sin_add_pi_div_two]
  simp only [e, Real.sin_add_pi_div_two] at this
  exact this

theorem ev_two {u v : V} (huv : u ≠ v) (F : Pr → Pr → ℂ) :
    ev (fun c : V → Pr => F (c u) (c v)) = (1 / 16 : ℂ) * ∑ p, ∑ q, F p q := by
  have e : ∀ c : V → Pr, F (c u) (c v) = ∑ p, ∑ q, F p q *
      ∏ w ∈ ({u, v} : Finset V), (fun r : Pr => if r = (if w = u then p else q) then (1 : ℂ) else 0) (c w) := by
    intro c
    simp only [Finset.prod_pair huv, huv.symm, ite_true, ite_false]
    rw [Finset.sum_eq_single (c u), Finset.sum_eq_single (c v)]
    · simp
    · intro q _ hq; simp [hq.symm]
    · simp
    · intro p _ hp; simp [hp.symm]
    · simp
  rw [ev_congr e, ev_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [ev_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [ev_mul_left, ev_prod_sites ({u, v} : Finset V)
    (fun w => fun r : Pr => if r = (if w = u then p else q) then (1 : ℂ) else 0),
    Finset.prod_pair huv]
  have c4 : (Fintype.card Pr : ℂ) = 4 := by norm_num [Pr]
  rw [c4]
  simp
  ring

/-! ### The per-neighbour factor on a tree-like neighbourhood -/

/-- Factor contributed by each further neighbour. -/
noncomputable def brT (γ₁ γ₂ β₁ : ℝ) (D : ℕ) (a p : Pr) : ℂ :=
  ((Real.cos (γ₂ * jump a / 2) * Real.cos (γ₁ / 2 * jump p) -
      Real.cos (2 * β₁) * Real.sin (γ₂ * jump a / 2) * Real.sin (γ₁ / 2 * jump p) : ℝ) : ℂ) +
    Complex.I * ((-(Real.sin (2 * β₁) * Real.sin (γ₂ * jump a / 2)) *
      (Real.sin (γ₁ / 2 * (sgn p.1 + sgn p.2)) * Real.cos γ₁ ^ D) : ℝ) : ℂ)

theorem signAvg_lam (S : Finset V) (γ₁ γ₂ β₁ : ℝ) (a p : Pr) :
    signAvg S (fun R => lam β₁ γ₂ (jump a) γ₁ (sgn p.1 + R) (sgn p.2 + R) ^ 1) =
      brT γ₁ γ₂ β₁ S.card a p := by
  simp only [pow_one, lam_eq]
  have e1 : ∀ R : ℝ, γ₁ / 2 * ((sgn p.1 + R) - (sgn p.2 + R)) = γ₁ / 2 * jump p := by
    intro R; unfold jump; ring
  have e2 : ∀ R : ℝ, γ₁ / 2 * ((sgn p.1 + R) + (sgn p.2 + R)) =
      γ₁ / 2 * (sgn p.1 + sgn p.2) + γ₁ * R := by intro R; ring
  simp only [e1, e2]
  rw [signAvg_add, signAvg_const, signAvg_mul]
  simp only [Complex.ofReal_mul (-(Real.sin (2 * β₁) * Real.sin (γ₂ * jump a / 2)))]
  rw [signAvg_mul, signAvg_sin]
  unfold brT
  push_cast
  ring

/-- Degree. -/
noncomputable def deg (G : SimpleGraph V) (v : V) : ℕ := (univ.filter fun w => G.Adj v w).card

theorem card_nbr_ne {G : SimpleGraph V} {v w : V} (h : G.Adj v w) :
    (univ.filter fun z => G.Adj v z ∧ z ≠ w).card = deg G v - 1 := by
  have : (univ.filter fun z => G.Adj v z ∧ z ≠ w) = (univ.filter fun z => G.Adj v z).erase w := by
    ext z; simp [and_comm]
  rw [this, Finset.card_erase_of_mem (by simpa using h)]
  rfl

/-- `S`-tensor. -/
noncomputable def sT (γ₁ γ₂ β₁ β₂ : ℝ) (D : ℕ) (a p : Pr) : ℂ :=
  qz β₂ a * mm β₁ a p * brT γ₁ γ₂ β₁ D a p ^ D

/-- Edge correlation on an edge with a tree-like neighbourhood (groups of size one), as a finite
sum. -/
theorem corr_tree_sum {G : SimpleGraph V} {H : SimpleGraph P} {π : V → P} (B : Blow G H π) (D : ℕ)
    {u v : V} (huv : G.Adj u v) (hfu : fib π (π u) = {u}) (hfv : fib π (π v) = {v})
    (hf : ∀ g ∈ nbrs H (π u) (π v), (fib π g).card = 1)
    (ho : ∀ g ∈ nbrs H (π u) (π v), (out H π (π u) (π v) g).card = D)
    (hmx : ((nbrs H (π u) (π v)).filter fun g => H.Adj g (π u)).card = D)
    (hmy : ((nbrs H (π u) (π v)).filter fun g => H.Adj g (π v)).card = D)
    (γ₁ β₁ γ₂ β₂ : ℝ) :
    (corr G [(γ₁, β₁), (γ₂, β₂)] u v : ℂ) = (1 / 4 : ℂ) * ∑ a, ∑ b, ∑ p, ∑ q,
      sT γ₁ γ₂ β₁ β₂ D a p * sT γ₁ γ₂ β₁ β₂ D b q * om γ₂ a b * om γ₁ p q := by
  rw [corr_path G huv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [B.factor huv]
  have hne : u ≠ v := huv.ne
  have hxy := (B.adj u v).1 huv
  have hcore : ∀ c : V → Pr, core G π γ₁ γ₂ β₁ u v a b c =
      om γ₁ (c u) (c v) * (4 * (mm β₁ a (c u) * mm β₁ b (c v))) := by
    intro c
    unfold core
    simp only [hfu, hfv]
    rw [show ({u} ∪ {v} : Finset V) = {u, v} from rfl]
    simp only [Finset.sum_pair hne, Finset.prod_pair hne]
    simp only [G.irrefl, huv, huv.symm, ite_true, ite_false, en_comm (c v) (c u), site, hne.symm]
    unfold om
    rw [show γ₁ / 4 * (0 + en (c u) (c v) + (en (c u) (c v) + 0)) = γ₁ / 2 * en (c u) (c v) by ring]
    ring
  have hI : ∀ c : V → Pr, ∏ g ∈ nbrs H (π u) (π v), branch H π γ₁ γ₂ β₁ (π u) (π v) a b c g =
      brT γ₁ γ₂ β₁ D a (c u) ^ D * brT γ₁ γ₂ β₁ D b (c v) ^ D := by
    intro c
    have hsp : nbrs H (π u) (π v) = ((nbrs H (π u) (π v)).filter fun g => H.Adj g (π u)) ∪
        ((nbrs H (π u) (π v)).filter fun g => H.Adj g (π v)) := by
      ext z
      simp only [nbrs, mem_filter, mem_univ, true_and, mem_union]
      tauto
    have hdj : Disjoint ((nbrs H (π u) (π v)).filter fun g => H.Adj g (π u))
        ((nbrs H (π u) (π v)).filter fun g => H.Adj g (π v)) := by
      refine Finset.disjoint_left.2 fun z h1 h2 => ?_
      rw [mem_filter] at h1 h2
      exact B.irr h1.2 hxy h2.2
    rw [hsp, Finset.prod_union hdj]
    have hu : ∀ g ∈ ((nbrs H (π u) (π v)).filter fun g => H.Adj g (π u)),
        branch H π γ₁ γ₂ β₁ (π u) (π v) a b c g = brT γ₁ γ₂ β₁ D a (c u) := by
      intro g hg
      rw [mem_filter] at hg
      have hnv : ¬ H.Adj g (π v) := fun h => B.irr hg.2 hxy h
      unfold branch
      rw [show par H (π u) (π v) g = π u by simp [par, hnv],
        show brK H (π u) (π v) a b g = jump a by simp [brK, hnv],
        hfu, hf g hg.1, Finset.sum_singleton, Finset.sum_singleton, signAvg_lam, ho g hg.1]
    have hv : ∀ g ∈ ((nbrs H (π u) (π v)).filter fun g => H.Adj g (π v)),
        branch H π γ₁ γ₂ β₁ (π u) (π v) a b c g = brT γ₁ γ₂ β₁ D b (c v) := by
      intro g hg
      rw [mem_filter] at hg
      unfold branch
      rw [show par H (π u) (π v) g = π v by simp [par, hg.2],
        show brK H (π u) (π v) a b g = jump b by simp [brK, hg.2],
        hfv, hf g hg.1, Finset.sum_singleton, Finset.sum_singleton, signAvg_lam, ho g hg.1]
    rw [Finset.prod_congr rfl hu, Finset.prod_congr rfl hv, Finset.prod_const, Finset.prod_const,
      hmx, hmy]
  simp only [hcore, hI]
  rw [ev_two hne (fun p q => om γ₁ p q * (4 * (mm β₁ a p * mm β₁ b q)) *
    (brT γ₁ γ₂ β₁ D a p ^ D * brT γ₁ γ₂ β₁ D b q ^ D))]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  unfold sT
  ring

end Closed
end LargeLoop

open Finset
namespace LargeLoop

section Tree
open scoped Classical
variable {V P : Type*} [Fintype V] [Fintype P]

/-- Complex factor `A`. -/
noncomputable def fA (γ₁ γ₂ β₁ : ℝ) (D : ℕ) (e : ℝ) : ℂ :=
  Real.cos γ₂ - Complex.I * ((Real.sin (2 * β₁) * Real.sin γ₂ * e *
    (Real.sin γ₁ * Real.cos γ₁ ^ D) : ℝ) : ℂ)

/-- Real factor `B`. -/
noncomputable def fB (γ₁ γ₂ β₁ : ℝ) (e : ℝ) : ℝ :=
  Real.cos γ₁ * Real.cos γ₂ - e * Real.cos (2 * β₁) * Real.sin γ₁ * Real.sin γ₂

theorem half_jump (γ : ℝ) (z : Bool) : γ / 2 * jump (z, !z) = sgn z * γ := by
  cases z <;> simp [jump, sgn] <;> ring
theorem half_jump' (γ : ℝ) (z : Bool) : γ * jump (z, !z) / 2 = sgn z * γ := by
  cases z <;> simp [jump, sgn] <;> ring
theorem jump_d (z : Bool) : jump (z, z) = 0 := by simp [jump]
theorem cos_sgn (z : Bool) (γ : ℝ) : Real.cos (sgn z * γ) = Real.cos γ := by
  cases z <;> simp [sgn]
theorem sin_sgn (z : Bool) (γ : ℝ) : Real.sin (sgn z * γ) = sgn z * Real.sin γ := by
  cases z <;> simp [sgn]

theorem brT_dd (γ₁ γ₂ β₁ : ℝ) (D : ℕ) (y z : Bool) : brT γ₁ γ₂ β₁ D (y, y) (z, z) = 1 := by
  simp [brT, jump_d]

theorem brT_do (γ₁ γ₂ β₁ : ℝ) (D : ℕ) (y z : Bool) :
    brT γ₁ γ₂ β₁ D (y, y) (z, !z) = (Real.cos γ₁ : ℂ) := by
  unfold brT
  rw [jump_d, half_jump, cos_sgn]
  simp [-Complex.ofReal_cos]

theorem brT_od (γ₁ γ₂ β₁ : ℝ) (D : ℕ) (y z : Bool) :
    brT γ₁ γ₂ β₁ D (y, !y) (z, z) = fA γ₁ γ₂ β₁ D (sgn y * sgn z) := by
  unfold brT fA
  rw [jump_d, half_jump', cos_sgn, sin_sgn]
  rw [show γ₁ / 2 * (sgn z + sgn z) = sgn z * γ₁ by ring, sin_sgn]
  simp only [mul_zero, Real.cos_zero, Real.sin_zero]
  push_cast
  ring

theorem brT_oo (γ₁ γ₂ β₁ : ℝ) (D : ℕ) (y z : Bool) :
    brT γ₁ γ₂ β₁ D (y, !y) (z, !z) = (fB γ₁ γ₂ β₁ (sgn y * sgn z) : ℂ) := by
  unfold brT fB
  rw [half_jump, half_jump', cos_sgn, sin_sgn, cos_sgn, sin_sgn]
  rw [show γ₁ / 2 * (sgn z + sgn !z) = 0 by cases z <;> simp [sgn]]
  simp only [Real.sin_zero]
  push_cast
  ring

theorem om_dd (t : ℝ) (y z : Bool) : om t (y, y) (z, z) = 1 := by
  simp [om, en]
theorem om_oo (t : ℝ) (y z : Bool) : om t (y, !y) (z, !z) = 1 := by
  have : en (y, !y) (z, !z) = 0 := by cases y <;> cases z <;> simp [en, sgn]
  simp [om, this]
theorem om_do (t : ℝ) (y z : Bool) : om t (y, y) (z, !z) =
    Real.cos t + Complex.I * ((sgn y * sgn z * Real.sin t : ℝ) : ℂ) := by
  have : t / 2 * en (y, y) (z, !z) = sgn y * (sgn z * t) := by
    cases y <;> cases z <;> simp [en, sgn] <;> ring
  unfold om
  rw [this, exp_I, cos_sgn, cos_sgn, sin_sgn, sin_sgn]
  push_cast; ring
theorem om_comm (t : ℝ) (p q : Pr) : om t p q = om t q p := by unfold om; rw [en_comm]

/-- Edge correlation of the girth-six graph. -/
noncomputable def treeE (D : ℕ) (γ₁ β₁ γ₂ β₂ : ℝ) : ℝ :=
  let κ := Real.sin γ₁ * Real.cos γ₁ ^ D
  let c₁ := Real.cos (2 * β₁)
  let s₁ := Real.sin (2 * β₁)
  let c₂ := Real.cos (2 * β₂)
  let s₂ := Real.sin (2 * β₂)
  let A := fA γ₁ γ₂ β₁ D 1 ^ D
  let Bp := fB γ₁ γ₂ β₁ 1 ^ D
  let Bm := fB γ₁ γ₂ β₁ (-1) ^ D
  let μ := ((1 + c₁) * Bp - (1 - c₁) * Bm) / 2
  let ν := ((1 + c₁) * Bp + (1 - c₁) * Bm) / 2
  c₂ ^ 2 * (-(2 * c₁ * s₁ * κ)) +
  2 * c₂ * s₂ * (s₁ * Real.sin γ₂ * A.im + s₁ ^ 2 * Real.cos γ₂ * A.re * κ -
    (c₁ * Real.sin γ₁ * Real.cos γ₂ * μ + Real.cos γ₁ * Real.sin γ₂ * ν)) +
  s₂ ^ 2 * (2 * s₁ * Real.sin γ₁ * A.re * μ)

theorem sum_Pr (F : Pr → ℂ) : ∑ p, F p = F (true, true) + F (false, false) +
    F (true, !true) + F (false, !false) := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Bool.not_true, Bool.not_false]
  ring

theorem corr_tree {G : SimpleGraph V} {H : SimpleGraph P} {π : V → P} (B : Blow G H π) (D : ℕ)
    {u v : V} (huv : G.Adj u v) (hfu : fib π (π u) = {u}) (hfv : fib π (π v) = {v})
    (hf : ∀ g ∈ nbrs H (π u) (π v), (fib π g).card = 1)
    (ho : ∀ g ∈ nbrs H (π u) (π v), (out H π (π u) (π v) g).card = D)
    (hmx : ((nbrs H (π u) (π v)).filter fun g => H.Adj g (π u)).card = D)
    (hmy : ((nbrs H (π u) (π v)).filter fun g => H.Adj g (π v)).card = D)
    (γ₁ β₁ γ₂ β₂ : ℝ) :
    corr G [(γ₁, β₁), (γ₂, β₂)] u v = treeE D γ₁ β₁ γ₂ β₂ := by
  have hmain := corr_tree_sum B D huv hfu hfv hf ho hmx hmy γ₁ β₁ γ₂ β₂
  have conjA : fA γ₁ γ₂ β₁ D (-1) = (starRingEnd ℂ) (fA γ₁ γ₂ β₁ D 1) := by
    unfold fA
    simp only [map_sub, map_mul, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    ring
  set A := fA γ₁ γ₂ β₁ D 1 ^ D with hA
  have hAm : fA γ₁ γ₂ β₁ D (-1) ^ D = A.re - A.im * Complex.I := by
    rw [conjA, ← map_pow, ← hA]
    apply Complex.ext <;> simp
  have hAp : fA γ₁ γ₂ β₁ D 1 ^ D = A.re + A.im * Complex.I := (Complex.re_add_im A).symm
  apply Complex.ofReal_injective
  rw [hmain]
  -- closed forms of the tensor
  have Sdd : ∀ y z : Bool, sT γ₁ γ₂ β₁ β₂ D (y, y) (z, z) =
      ((sgn y * Real.cos (2 * β₂) * ((1 + sgn y * sgn z * Real.cos (2 * β₁)) / 2) : ℝ) : ℂ) := by
    intro y z; unfold sT; rw [qz_d, mm_dd, brT_dd]; push_cast; ring
  have Sdo : ∀ y z : Bool, sT γ₁ γ₂ β₁ β₂ D (y, y) (z, !z) =
      Complex.I * ((sgn y * Real.cos (2 * β₂) * (sgn y * sgn z * Real.sin (2 * β₁) / 2) *
        Real.cos γ₁ ^ D : ℝ) : ℂ) := by
    intro y z; unfold sT; rw [qz_d, mm_do, brT_do]; push_cast; ring
  have Sod : ∀ y z : Bool, sT γ₁ γ₂ β₁ β₂ D (y, !y) (z, z) =
      Complex.I * Complex.I * ((sgn y * Real.sin (2 * β₂) *
        (sgn y * sgn z * Real.sin (2 * β₁) / 2) : ℝ) : ℂ) * fA γ₁ γ₂ β₁ D (sgn y * sgn z) ^ D := by
    intro y z; unfold sT; rw [qz_o, mm_od, brT_od]; push_cast; ring
  have Soo : ∀ y z : Bool, sT γ₁ γ₂ β₁ β₂ D (y, !y) (z, !z) =
      Complex.I * ((sgn y * Real.sin (2 * β₂) *
        ((1 + sgn y * sgn z * Real.cos (2 * β₁)) / 2) * fB γ₁ γ₂ β₁ (sgn y * sgn z) ^ D : ℝ) : ℂ) := by
    intro y z; unfold sT; rw [qz_o, mm_oo, brT_oo]; push_cast; ring
  have om_od : ∀ (t : ℝ) (y z : Bool), om t (y, !y) (z, z) =
      Real.cos t + Complex.I * ((sgn y * sgn z * Real.sin t : ℝ) : ℂ) := by
    intro t y z; rw [om_comm, om_do, mul_comm (sgn z)]
  unfold treeE
  rw [← hA]
  simp only [sum_Pr, Sdd, Sdo, Sod, Soo, om_dd, om_oo, om_do, om_od]
  have st : sgn true = 1 := rfl
  have sf : sgn false = -1 := rfl
  simp only [st, sf, one_mul, mul_one, mul_neg, neg_mul, neg_neg, hAm, hAp]
  generalize fB γ₁ γ₂ β₁ 1 ^ D = Bp
  generalize fB γ₁ γ₂ β₁ (-1) ^ D = Bm
  generalize Real.cos γ₁ ^ D = C
  generalize Real.cos (2 * β₁) = c1
  generalize Real.sin (2 * β₁) = s1
  generalize Real.cos (2 * β₂) = c2
  generalize Real.sin (2 * β₂) = s2
  generalize Real.cos γ₁ = cg1
  generalize Real.sin γ₁ = sg1
  generalize Real.cos γ₂ = cg2
  generalize Real.sin γ₂ = sg2
  generalize A.re = ar
  generalize A.im = ai
  push_cast
  have I4 : Complex.I ^ 4 = 1 := Complex.I_pow_four
  have I3 : Complex.I ^ 3 = -Complex.I := Complex.I_pow_three
  have I5 : Complex.I ^ 5 = Complex.I := by rw [pow_succ, I4, one_mul]
  have I6 : Complex.I ^ 6 = -1 := by rw [pow_succ, I5, Complex.I_mul_I]
  ring_nf
  simp only [Complex.I_sq, I3, I4, I5, I6]
  ring

end Tree
end LargeLoop

open Finset
namespace LargeLoop

/-! ## Real sign averages and the dephasing estimate -/

section Deph
open scoped Classical
variable {V : Type*} [Fintype V]

noncomputable def dgR (p : Pr) : ℝ := if p.1 = p.2 then 2 else 0

theorem dg_eq (p : Pr) : dg p = (dgR p : ℂ) := by unfold dg dgR; split_ifs <;> simp

theorem dgR_nonneg (p : Pr) : 0 ≤ dgR p := by unfold dgR; split_ifs <;> norm_num

/-- Real expectation over `|S|` free signs. -/
noncomputable def EE (S : Finset V) (X : ℝ → ℝ) : ℝ :=
  ∑ Z : V → Pr, (Fintype.card (V → Pr) : ℝ)⁻¹ * (∏ o ∈ S, dgR (Z o)) * X (∑ o ∈ S, sgn (Z o).1)

theorem signAvg_eq (S : Finset V) (f : ℝ → ℂ) :
    signAvg S f = (EE S (fun R => (f R).re) : ℂ) + Complex.I * (EE S (fun R => (f R).im) : ℂ) := by
  unfold signAvg EE ev
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun Z _ => ?_
  simp only [dg_eq]
  conv_lhs => rw [← Complex.re_add_im (f (∑ o ∈ S, sgn (Z o).1))]
  ring

theorem EE_ofReal (S : Finset V) (X : ℝ → ℝ) : signAvg S (fun R => (X R : ℂ)) = (EE S X : ℂ) := by
  rw [signAvg_eq]
  have : EE S (fun _ => (0 : ℝ)) = 0 := by simp [EE]
  simp [this]

theorem wt_nonneg (S : Finset V) (Z : V → Pr) :
    0 ≤ (Fintype.card (V → Pr) : ℝ)⁻¹ * (∏ o ∈ S, dgR (Z o)) :=
  mul_nonneg (by positivity) (Finset.prod_nonneg fun o _ => dgR_nonneg _)

theorem EE_mono (S : Finset V) {X Y : ℝ → ℝ} (h : ∀ R, X R ≤ Y R) : EE S X ≤ EE S Y :=
  Finset.sum_le_sum fun Z _ => mul_le_mul_of_nonneg_left (h _) (wt_nonneg S Z)

theorem EE_add (S : Finset V) (X Y : ℝ → ℝ) : EE S (fun R => X R + Y R) = EE S X + EE S Y := by
  unfold EE; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring

theorem EE_smul (S : Finset V) (c : ℝ) (X : ℝ → ℝ) : EE S (fun R => c * X R) = c * EE S X := by
  unfold EE; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

theorem EE_const (S : Finset V) (c : ℝ) : EE S (fun _ => c) = c := by
  have h := EE_ofReal S (fun _ => c)
  rw [signAvg_const] at h
  exact_mod_cast h.symm

theorem EE_sin (S : Finset V) (x s : ℝ) :
    EE S (fun R => Real.sin (x + s * R)) = Real.sin x * Real.cos s ^ S.card := by
  have h := EE_ofReal S (fun R => Real.sin (x + s * R))
  rw [signAvg_sin] at h
  exact_mod_cast h.symm

theorem EE_cos (S : Finset V) (x s : ℝ) :
    EE S (fun R => Real.cos (x + s * R)) = Real.cos x * Real.cos s ^ S.card := by
  have h := EE_ofReal S (fun R => Real.cos (x + s * R))
  rw [signAvg_cos] at h
  exact_mod_cast h.symm

/-- Jensen. -/
theorem EE_sq (S : Finset V) (X : ℝ → ℝ) : EE S X ^ 2 ≤ EE S (fun R => X R ^ 2) := by
  have h : 0 ≤ EE S (fun R => (X R - EE S X) ^ 2) := by
    have := EE_mono S (X := fun _ => 0) (Y := fun R => (X R - EE S X) ^ 2) fun R => sq_nonneg _
    rwa [EE_const] at this
  have e : ∀ R, (X R - EE S X) ^ 2 = X R ^ 2 + ((-2 * EE S X) * X R + EE S X ^ 2) := fun R => by ring
  simp only [e] at h
  rw [EE_add, EE_add, EE_smul, EE_const] at h
  nlinarith

theorem normSq_signAvg (S : Finset V) (f : ℝ → ℂ) :
    ‖signAvg S f‖ ^ 2 = EE S (fun R => (f R).re) ^ 2 + EE S (fun R => (f R).im) ^ 2 := by
  rw [signAvg_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp
  ring

theorem norm_signAvg_sq_le (S : Finset V) (f : ℝ → ℂ) (c : ℝ) (hf : ∀ R, ‖f R‖ ^ 2 ≤ c) :
    ‖signAvg S f‖ ^ 2 ≤ c := by
  rw [normSq_signAvg]
  have h1 := EE_sq S (fun R => (f R).re)
  have h2 := EE_sq S (fun R => (f R).im)
  have h3 := EE_mono S (X := fun R => (f R).re ^ 2 + (f R).im ^ 2) (Y := fun _ => c) fun R => by
    have := hf R
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at this
    nlinarith
  rw [EE_add, EE_const] at h3
  linarith

theorem norm_signAvg_le_one (S : Finset V) (f : ℝ → ℂ) (hf : ∀ R, ‖f R‖ ≤ 1) :
    ‖signAvg S f‖ ≤ 1 := by
  have := norm_signAvg_sq_le S f 1 fun R => by
    have := hf R; nlinarith [norm_nonneg (f R)]
  nlinarith [norm_nonneg (signAvg S f)]

theorem norm_signAvg_var (S : Finset V) (f : ℝ → ℂ) (hf : ∀ R, ‖f R‖ ≤ 1) :
    ‖signAvg S f‖ ^ 2 ≤ 1 - EE S (fun R => (f R).im ^ 2) + EE S (fun R => (f R).im) ^ 2 := by
  rw [normSq_signAvg]
  have h1 := EE_sq S (fun R => (f R).re)
  have h3 := EE_mono S (X := fun R => (f R).re ^ 2 + (f R).im ^ 2) (Y := fun _ => 1) fun R => by
    have h := hf R
    have : ‖f R‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (f R)]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at this
    nlinarith
  rw [EE_add, EE_const] at h3
  linarith

/-- First-order expansion of the imaginary part of a power. -/
theorem pow_expand (ρ x : ℝ) (h : ρ ^ 2 + x ^ 2 ≤ 1) (n : ℕ) :
    |(((ρ : ℂ) + Complex.I * x) ^ n).re - ρ ^ n| ≤ (n : ℝ) ^ 2 * x ^ 2 ∧
    |(((ρ : ℂ) + Complex.I * x) ^ n).im - n * ρ ^ (n - 1) * x| ≤ (n : ℝ) ^ 3 * |x| ^ 3 ∧
    |(((ρ : ℂ) + Complex.I * x) ^ n).im| ≤ n * |x| ∧
    |(((ρ : ℂ) + Complex.I * x) ^ n).re| ≤ 1 := by
  have hρ : |ρ| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg x])
  have hnorm : ∀ n : ℕ, ‖((ρ : ℂ) + Complex.I * x) ^ n‖ ≤ 1 := by
    intro n
    rw [norm_pow]
    apply pow_le_one₀ (norm_nonneg _)
    have : ‖(ρ : ℂ) + Complex.I * x‖ ^ 2 ≤ 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; nlinarith
    nlinarith [norm_nonneg ((ρ : ℂ) + Complex.I * x)]
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨i1, i2, i3, i4⟩ := ih
    have hre : (((ρ : ℂ) + Complex.I * x) ^ (n + 1)).re =
        ρ * (((ρ : ℂ) + Complex.I * x) ^ n).re - x * (((ρ : ℂ) + Complex.I * x) ^ n).im := by
      rw [pow_succ, Complex.mul_re]; simp; ring
    have him : (((ρ : ℂ) + Complex.I * x) ^ (n + 1)).im =
        ρ * (((ρ : ℂ) + Complex.I * x) ^ n).im + x * (((ρ : ℂ) + Complex.I * x) ^ n).re := by
      rw [pow_succ, Complex.mul_im]; simp; ring
    set a := (((ρ : ℂ) + Complex.I * x) ^ n).re
    set b := (((ρ : ℂ) + Complex.I * x) ^ n).im
    have hx0 := abs_nonneg x
    have hxx : |x| * |x| = x ^ 2 := by rw [← sq, sq_abs]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hre, show ρ * a - x * b - ρ ^ (n + 1) = ρ * (a - ρ ^ n) - x * b by ring]
      calc |ρ * (a - ρ ^ n) - x * b| ≤ |ρ * (a - ρ ^ n)| + |x * b| := abs_sub _ _
        _ ≤ 1 * ((n : ℝ) ^ 2 * x ^ 2) + |x| * (n * |x|) := by
          rw [abs_mul, abs_mul]
          exact add_le_add (mul_le_mul hρ i1 (abs_nonneg _) zero_le_one)
            (mul_le_mul_of_nonneg_left i3 hx0)
        _ ≤ _ := by
          push_cast
          nlinarith [mul_nonneg hn (sq_nonneg x), sq_nonneg x]
    · have key : ρ * b + x * a - ((n + 1 : ℕ) : ℝ) * ρ ^ (n + 1 - 1) * x =
          ρ * (b - n * ρ ^ (n - 1) * x) + x * (a - ρ ^ n) := by
        rcases Nat.eq_zero_or_pos n with h0 | h0
        · subst h0; simp; ring
        · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
          simp only [Nat.add_sub_cancel]
          push_cast
          ring
      rw [him, key]
      calc |ρ * (b - n * ρ ^ (n - 1) * x) + x * (a - ρ ^ n)|
          ≤ |ρ * (b - n * ρ ^ (n - 1) * x)| + |x * (a - ρ ^ n)| := abs_add_le _ _
        _ ≤ 1 * ((n : ℝ) ^ 3 * |x| ^ 3) + |x| * ((n : ℝ) ^ 2 * x ^ 2) := by
          rw [abs_mul, abs_mul]
          exact add_le_add (mul_le_mul hρ i2 (abs_nonneg _) zero_le_one)
            (mul_le_mul_of_nonneg_left i1 hx0)
        _ ≤ _ := by
          rw [← hxx]
          push_cast
          have h3 : 0 ≤ |x| ^ 3 := by positivity
          nlinarith [mul_nonneg (mul_nonneg hn hn) h3, mul_nonneg hn h3]
    · rw [him]
      calc |ρ * b + x * a| ≤ |ρ * b| + |x * a| := abs_add_le _ _
        _ ≤ 1 * (n * |x|) + |x| * 1 := by
          rw [abs_mul, abs_mul]
          exact add_le_add (mul_le_mul hρ i3 (abs_nonneg _) zero_le_one)
            (mul_le_mul_of_nonneg_left i4 hx0)
        _ ≤ _ := by push_cast; linarith
    · exact (Complex.abs_re_le_norm _).trans (hnorm (n + 1))

theorem pow_sub_le (n : ℕ) (A B : ℝ) (hB : 0 ≤ B) (hBA : B ≤ A) (hA : A ≤ 1) :
    A ^ n ≤ B ^ n + n * (A - B) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : A ^ n ≤ 1 := pow_le_one₀ (hB.trans hBA) hA
    have h0 : 0 ≤ A ^ n := pow_nonneg (hB.trans hBA) n
    have h2 : 0 ≤ B ^ n := pow_nonneg hB n
    push_cast
    rw [pow_succ, pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right ih hB, mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hBA),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sub_nonneg.2 hBA)]

theorem normSq_base (ρ x : ℝ) : ‖(ρ : ℂ) + Complex.I * (x : ℂ)‖ ^ 2 = ρ ^ 2 + x ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring

/-- The dephasing gain. -/
theorem gain (S : Finset V) (ρ w x s c e₁ : ℝ) (n : ℕ) (hn : 1 ≤ n) (hρ : ρ ^ 2 + w ^ 2 ≤ 1)
    (hτ : n * |w| ≤ 1 / 2) (he : |Real.sin x| ≤ e₁) (hc : c ≤ 1 / 4)
    (hmain : c ≤ (1 - |Real.cos (2 * s)| ^ S.card) / 8 - 2 * e₁ ^ 2 - 3 * (n * |w|) ^ 4) :
    ‖signAvg S (fun R => ((ρ : ℂ) + Complex.I * ((w * Real.sin (x + s * R) : ℝ) : ℂ)) ^ n)‖ ^ 2 ≤
      1 - c * (n * |w|) ^ 2 := by
  set f : ℝ → ℂ := fun R => ((ρ : ℂ) + Complex.I * ((w * Real.sin (x + s * R) : ℝ) : ℂ)) ^ n with hf
  set τ := n * |w| with hτd
  have hτ0 : 0 ≤ τ := by positivity
  have hsin : ∀ y, Real.sin y ^ 2 ≤ 1 := fun y => by nlinarith [Real.sin_sq_add_cos_sq y, sq_nonneg (Real.cos y)]
  have hρ' : ∀ R, ρ ^ 2 + (w * Real.sin (x + s * R)) ^ 2 ≤ 1 := fun R => by
    have := hsin (x + s * R)
    nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg w)]
  have hbase : ∀ R, ‖(ρ : ℂ) + Complex.I * ((w * Real.sin (x + s * R) : ℝ) : ℂ)‖ ^ 2 =
      ρ ^ 2 + (w * Real.sin (x + s * R)) ^ 2 := fun R => normSq_base _ _
  have hf1 : ∀ R, ‖f R‖ ≤ 1 := fun R => by
    simp only [hf, norm_pow]
    apply pow_le_one₀ (norm_nonneg _)
    apply abs_le_of_sq_le_sq' _ zero_le_one |>.2
    rw [hbase R, one_pow]
    exact hρ' R
  by_cases hcase : 1 / 2 ≤ (ρ ^ (n - 1)) ^ 2
  · have hvar := norm_signAvg_var S f hf1
    have hρn : (ρ ^ (n - 1)) ^ 2 ≤ 1 := by
      rw [← pow_mul, mul_comm, pow_mul]
      exact pow_le_one₀ (sq_nonneg _) (by nlinarith [sq_nonneg w])
    set L := (n : ℝ) * ρ ^ (n - 1) * w with hL
    have hL2 : L ^ 2 = τ ^ 2 * (ρ ^ (n - 1)) ^ 2 := by
      rw [hL, hτd, mul_pow, mul_pow, mul_pow, sq_abs]; ring
    have hexp : ∀ R, |(f R).im - L * Real.sin (x + s * R)| ≤ τ ^ 3 := by
      intro R
      have h := (pow_expand ρ (w * Real.sin (x + s * R)) (hρ' R) n).2.1
      have e : (n : ℝ) * ρ ^ (n - 1) * (w * Real.sin (x + s * R)) = L * Real.sin (x + s * R) := by
        rw [hL]; ring
      rw [e] at h
      refine h.trans ?_
      rw [hτd, mul_pow]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply pow_le_pow_left₀ (abs_nonneg _)
      rw [abs_mul]
      have := Real.abs_sin_le_one (x + s * R)
      nlinarith [abs_nonneg w]
    have h1 : τ ^ 2 * (1 - |Real.cos (2 * s)| ^ S.card) / 8 - τ ^ 6 ≤ EE S (fun R => (f R).im ^ 2) := by
      have hpt : ∀ R, L ^ 2 / 2 * Real.sin (x + s * R) ^ 2 + (-τ ^ 6) ≤ (f R).im ^ 2 := by
        intro R
        have h := hexp R
        have h2 : ((f R).im - L * Real.sin (x + s * R)) ^ 2 ≤ τ ^ 6 := by
          have := pow_le_pow_left₀ (abs_nonneg _) h 2
          rw [sq_abs] at this
          calc _ ≤ _ := this
            _ = _ := by ring
        have h3 : L ^ 2 / 2 * Real.sin (x + s * R) ^ 2 ≤
            (f R).im ^ 2 + ((f R).im - L * Real.sin (x + s * R)) ^ 2 := by
          have := sq_nonneg (2 * (f R).im - L * Real.sin (x + s * R))
          have e : (f R).im ^ 2 + ((f R).im - L * Real.sin (x + s * R)) ^ 2 -
              L ^ 2 / 2 * Real.sin (x + s * R) ^ 2 =
              (2 * (f R).im - L * Real.sin (x + s * R)) ^ 2 / 2 := by ring
          linarith
        linarith
      have hm := EE_mono S hpt
      rw [EE_add, EE_const, EE_smul] at hm
      have hs2 : EE S (fun R => Real.sin (x + s * R) ^ 2) =
          (1 - Real.cos (2 * x) * Real.cos (2 * s) ^ S.card) / 2 := by
        have e : ∀ R, Real.sin (x + s * R) ^ 2 = 1 / 2 + (-1 / 2) * Real.cos (2 * x + (2 * s) * R) := by
          intro R
          rw [show 2 * x + 2 * s * R = 2 * (x + s * R) by ring, Real.cos_two_mul]
          nlinarith [Real.sin_sq_add_cos_sq (x + s * R)]
        simp only [e]
        rw [EE_add, EE_const, EE_smul, EE_cos]
        ring
      have hs3 : (1 - |Real.cos (2 * s)| ^ S.card) / 2 ≤ EE S (fun R => Real.sin (x + s * R) ^ 2) := by
        rw [hs2]
        have : Real.cos (2 * x) * Real.cos (2 * s) ^ S.card ≤ |Real.cos (2 * s)| ^ S.card := by
          refine (le_abs_self _).trans ?_
          rw [abs_mul, abs_pow]
          exact mul_le_of_le_one_left (by positivity) (Real.abs_cos_le_one _)
        linarith
      have hq : 0 ≤ (1 - |Real.cos (2 * s)| ^ S.card) / 2 := by
        have : |Real.cos (2 * s)| ^ S.card ≤ 1 := pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _)
        linarith
      have hLl : τ ^ 2 / 4 ≤ L ^ 2 / 2 := by rw [hL2]; nlinarith [sq_nonneg τ]
      have h7 := mul_le_mul hLl hs3 hq (by positivity)
      have e7 : τ ^ 2 / 4 * ((1 - |Real.cos (2 * s)| ^ S.card) / 2) =
          τ ^ 2 * (1 - |Real.cos (2 * s)| ^ S.card) / 8 := by ring
      rw [e7] at h7
      linarith
    have h2 : EE S (fun R => (f R).im) ^ 2 ≤ 2 * τ ^ 2 * e₁ ^ 2 + 2 * τ ^ 6 := by
      have hup := EE_mono S (X := fun R => (f R).im) (Y := fun R => L * Real.sin (x + s * R) + τ ^ 3)
        fun R => by have := (abs_le.1 (hexp R)).2; linarith
      have hlo := EE_mono S (X := fun R => L * Real.sin (x + s * R) + (-τ ^ 3)) (Y := fun R => (f R).im)
        fun R => by have := (abs_le.1 (hexp R)).1; linarith
      rw [EE_add, EE_const, EE_smul, EE_sin] at hup hlo
      set y := L * (Real.sin x * Real.cos s ^ S.card) with hy
      have hy2 : y ^ 2 ≤ τ ^ 2 * e₁ ^ 2 := by
        have h3 : |y| ≤ τ * e₁ := by
          rw [hy, abs_mul L, abs_mul (Real.sin x), abs_pow]
          have hl : |L| ≤ τ := by
            refine abs_le_of_sq_le_sq ?_ hτ0
            rw [hL2]; exact mul_le_of_le_one_right (sq_nonneg τ) hρn
          have hc1 : |Real.cos s| ^ S.card ≤ 1 := pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _)
          have : |Real.sin x| * |Real.cos s| ^ S.card ≤ e₁ :=
            (mul_le_of_le_one_right (abs_nonneg _) hc1).trans he
          exact mul_le_mul hl this (by positivity) hτ0
        calc y ^ 2 = |y| ^ 2 := (sq_abs y).symm
          _ ≤ (τ * e₁) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h3 2
          _ = _ := by ring
      have hd : |EE S (fun R => (f R).im) - y| ≤ τ ^ 3 := abs_le.2 ⟨by linarith, by linarith⟩
      have hd2 : (EE S (fun R => (f R).im) - y) ^ 2 ≤ τ ^ 6 := by
        have := pow_le_pow_left₀ (abs_nonneg _) hd 2
        rw [sq_abs] at this
        calc _ ≤ _ := this
          _ = _ := by ring
      have h8 : EE S (fun R => (f R).im) ^ 2 ≤
          2 * y ^ 2 + 2 * (EE S (fun R => (f R).im) - y) ^ 2 := by
        have := sq_nonneg (EE S (fun R => (f R).im) - 2 * y)
        have e : 2 * y ^ 2 + 2 * (EE S (fun R => (f R).im) - y) ^ 2 -
            EE S (fun R => (f R).im) ^ 2 = (EE S (fun R => (f R).im) - 2 * y) ^ 2 := by ring
        linarith
      linarith
    have h3 := mul_le_mul_of_nonneg_left hmain (sq_nonneg τ)
    have e3 : τ ^ 2 * ((1 - |Real.cos (2 * s)| ^ S.card) / 8 - 2 * e₁ ^ 2 - 3 * τ ^ 4) =
        τ ^ 2 * (1 - |Real.cos (2 * s)| ^ S.card) / 8 - 2 * τ ^ 2 * e₁ ^ 2 - 3 * τ ^ 6 := by ring
    rw [e3] at h3
    linarith
  · push Not at hcase
    have hτw : (n : ℝ) * w ^ 2 ≤ 1 / 4 := by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have e1 : τ ^ 2 = n * (n * w ^ 2) := by rw [hτd, mul_pow, sq_abs]; ring
      have e2 : τ ^ 2 ≤ 1 / 4 := by nlinarith
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ n) (sq_nonneg w)]
    have hb : ∀ R, ‖f R‖ ^ 2 ≤ 3 / 4 := by
      intro R
      have e : ‖f R‖ ^ 2 = (ρ ^ 2 + (w * Real.sin (x + s * R)) ^ 2) ^ n := by
        simp only [hf, norm_pow]
        rw [← pow_mul, mul_comm n 2, pow_mul, hbase]
      rw [e]
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp only [Nat.add_sub_cancel] at hcase
      set A := ρ ^ 2 + (w * Real.sin (x + s * R)) ^ 2 with hA
      have hA1 : A ≤ 1 := hρ' R
      have hA0 : 0 ≤ A := by positivity
      have h1 : A ^ (m + 1) ≤ A ^ m := by
        rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hA0 m) hA1
      have h2 := pow_sub_le m A (ρ ^ 2) (sq_nonneg _) (by rw [hA]; nlinarith [sq_nonneg (w * Real.sin (x + s * R))]) hA1
      have h3 : A - ρ ^ 2 ≤ w ^ 2 := by
        rw [hA]
        nlinarith [mul_le_mul_of_nonneg_left (hsin (x + s * R)) (sq_nonneg w)]
      have h4 : (m : ℝ) * (A - ρ ^ 2) ≤ m * w ^ 2 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
      have h5 : (ρ ^ 2) ^ m < 1 / 2 := by rw [← pow_mul, mul_comm, pow_mul]; exact hcase
      push_cast at hτw
      nlinarith [sq_nonneg w]
    have := norm_signAvg_sq_le S f (3 / 4) hb
    nlinarith [sq_nonneg τ]

end Deph
end LargeLoop

open Finset
namespace LargeLoop

section Blowup
open scoped Classical
variable {V P : Type*} [Fintype V] [Fintype P]

theorem norm_om (t : ℝ) (p q : Pr) : ‖om t p q‖ = 1 := by
  unfold om; rw [Complex.norm_exp]; simp

theorem Pr_cases (p : Pr) : (∃ y, p = (y, y)) ∨ ∃ y, p = (y, !y) := by
  rcases p with ⟨a, b⟩
  cases a <;> cases b <;> simp

theorem sgn_abs (b : Bool) : |sgn b| = 1 := by cases b <;> simp [sgn]

theorem norm_qz (β : ℝ) (p : Pr) : ‖qz β p‖ ≤ 1 := by
  rcases Pr_cases p with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · rw [qz_d, Complex.norm_real, Real.norm_eq_abs, abs_mul, sgn_abs, one_mul]
    exact Real.abs_cos_le_one _
  · rw [qz_o, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      sgn_abs, one_mul]
    exact Real.abs_sin_le_one _

theorem norm_mix (β : ℝ) (a b : Bool) :
    ‖mixEntry β a b‖ = if a = b then |Real.cos β| else |Real.sin β| := by
  unfold mixEntry
  split_ifs
  · rw [Complex.norm_real, Real.norm_eq_abs]
  · rw [norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]

theorem avg_mm (β : ℝ) (a : Pr) : (1 / 4 : ℝ) * ∑ p, ‖2 * mm β a p‖ ≤ 1 := by
  have h : ∀ p, ‖2 * mm β a p‖ = 2 * (‖mixEntry β a.1 p.1‖ * ‖mixEntry β a.2 p.2‖) := by
    intro p
    unfold mm
    rw [norm_mul, norm_mul, RCLike.norm_conj]
    norm_num
  simp only [h, norm_mix]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  have hcs := Real.sin_sq_add_cos_sq β
  have h1 := sq_abs (Real.cos β)
  have h2 := sq_abs (Real.sin β)
  rcases a with ⟨x, y⟩
  cases x <;> cases y <;> simp <;> nlinarith [sq_nonneg (|Real.cos β| - |Real.sin β|)]

theorem avg_rho (β t κ : ℝ) : (1 / 4 : ℝ) * ∑ p, ‖rho β t κ p‖ ≤ 1 + |Real.sin (t * κ / 2)| := by
  have hd : ∀ z, ‖rho β t κ (z, z)‖ ≤ 2 := by
    intro z
    rw [rho_d, norm_mul]
    have : ‖(Real.cos (t * κ / 2) : ℂ) + Complex.I *
        ((sgn z * Real.cos (2 * β) * Real.sin (t * κ / 2) : ℝ) : ℂ)‖ ≤ 1 := by
      have h := normSq_base (Real.cos (t * κ / 2)) (sgn z * Real.cos (2 * β) * Real.sin (t * κ / 2))
      have hs : (sgn z) ^ 2 = 1 := by rw [sq, sgn_sq]
      have h2 : (sgn z * Real.cos (2 * β) * Real.sin (t * κ / 2)) ^ 2 ≤ Real.sin (t * κ / 2) ^ 2 := by
        rw [mul_pow, mul_pow, hs, one_mul]
        exact mul_le_of_le_one_left (sq_nonneg _) (by
          nlinarith [Real.sin_sq_add_cos_sq (2 * β), sq_nonneg (Real.sin (2 * β))])
      nlinarith [Real.sin_sq_add_cos_sq (t * κ / 2), norm_nonneg ((Real.cos (t * κ / 2) : ℂ) + Complex.I *
        ((sgn z * Real.cos (2 * β) * Real.sin (t * κ / 2) : ℝ) : ℂ))]
    norm_num at this ⊢
    linarith
  have ho : ∀ z, ‖rho β t κ (z, !z)‖ ≤ 2 * |Real.sin (t * κ / 2)| := by
    intro z
    rw [rho_o, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, sgn_abs]
    have := Real.abs_sin_le_one (2 * β)
    norm_num
    nlinarith [abs_nonneg (Real.sin (t * κ / 2))]
  rw [show ∑ p, ‖rho β t κ p‖ = ‖rho β t κ (true, true)‖ + ‖rho β t κ (false, false)‖ +
    ‖rho β t κ (true, !true)‖ + ‖rho β t κ (false, !false)‖ by
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, Bool.not_true, Bool.not_false]
      ring]
  linarith [hd true, hd false, ho true, ho false]

theorem rho_bound (c s c₁ s₁ δ : ℝ) (h : s ^ 2 + c ^ 2 = 1) (h₁ : s₁ ^ 2 + c₁ ^ 2 = 1) :
    (c * Real.cos δ - c₁ * s * Real.sin δ) ^ 2 + (s₁ * s) ^ 2 ≤ 1 := by
  have hd := Real.sin_sq_add_cos_sq δ
  have e : (c * Real.cos δ - c₁ * s * Real.sin δ) ^ 2 +
      (c * Real.sin δ + c₁ * s * Real.cos δ) ^ 2 =
      (c ^ 2 + (c₁ * s) ^ 2) * (Real.sin δ ^ 2 + Real.cos δ ^ 2) := by ring
  rw [hd, mul_one] at e
  have e2 : (c₁ * s) ^ 2 + (s₁ * s) ^ 2 = s ^ 2 := by
    rw [mul_pow, mul_pow, ← add_mul, add_comm (c₁ ^ 2), h₁, one_mul]
  linarith [sq_nonneg (c * Real.sin δ + c₁ * s * Real.cos δ)]

theorem norm_lam_le (β t κ s h h' : ℝ) : ‖lam β t κ s h h'‖ ≤ 1 := by
  rw [lam_eq]
  have e := normSq_base (Real.cos (t * κ / 2) * Real.cos (s / 2 * (h - h')) -
      Real.cos (2 * β) * Real.sin (t * κ / 2) * Real.sin (s / 2 * (h - h')))
      (-(Real.sin (2 * β) * Real.sin (t * κ / 2)) * Real.sin (s / 2 * (h + h')))
  have hb := rho_bound (Real.cos (t * κ / 2)) (Real.sin (t * κ / 2)) (Real.cos (2 * β))
    (Real.sin (2 * β)) (s / 2 * (h - h')) (Real.sin_sq_add_cos_sq _) (Real.sin_sq_add_cos_sq _)
  have h3 : Real.sin (s / 2 * (h + h')) ^ 2 ≤ 1 := by
    nlinarith [Real.sin_sq_add_cos_sq (s / 2 * (h + h')), sq_nonneg (Real.cos (s / 2 * (h + h')))]
  have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg (Real.sin (2 * β) * Real.sin (t * κ / 2)))
  have h5 := norm_nonneg (((Real.cos (t * κ / 2) * Real.cos (s / 2 * (h - h')) -
      Real.cos (2 * β) * Real.sin (t * κ / 2) * Real.sin (s / 2 * (h - h')) : ℝ) : ℂ) +
      Complex.I * ((-(Real.sin (2 * β) * Real.sin (t * κ / 2)) *
        Real.sin (s / 2 * (h + h')) : ℝ) : ℂ))
  nlinarith

end Blowup
end LargeLoop

open Finset
namespace LargeLoop

section BlowBound
open scoped Classical
variable {V P : Type*} [Fintype V] [Fintype P]

/-- The part of the path sum in which neither `u` nor `v` is flipped in the second layer. -/
theorem diag_part {G : SimpleGraph V} {u v : V} (huv : G.Adj u v)
    (hcn : ∀ w, G.Adj w u → ¬ G.Adj w v) (D : ℕ) (hu : deg G u = D + 1) (hv : deg G v = D + 1)
    (γ₁ γ₂ β₁ : ℝ) (y y' : Bool) :
    ev (fun Z : V → Pr => Complex.exp (Complex.I * (γ₁ / 4 * dbl G Z : ℝ)) *
      ∏ w, site G γ₂ β₁ u v (y, y) (y', y') w (Z w)) =
    (1 / 16 : ℂ) * ∑ p, ∑ q, om γ₁ p q * (4 * (mm β₁ (y, y) p * mm β₁ (y', y') q)) *
      ((Real.cos (γ₁ / 2 * jump p) ^ D * Real.cos (γ₁ / 2 * jump q) ^ D : ℝ) : ℂ) := by
  have hne : u ≠ v := huv.ne
  set K : Finset V := {u, v} with hK
  have hmem : ∀ w, w ∈ Kᶜ ↔ w ≠ u ∧ w ≠ v := by
    intro w; simp [hK, not_or]
  have splitp : ∀ f : V → ℂ, ∏ w, f w = f u * f v * ∏ w ∈ Kᶜ, f w := by
    intro f
    rw [← Finset.prod_mul_prod_compl K, hK, Finset.prod_pair hne]
  have hsite : ∀ w ∈ Kᶜ, ∀ p, site G γ₂ β₁ u v (y, y) (y', y') w p = dg p := by
    intro w hw p
    obtain ⟨h1, h2⟩ := (hmem w).1 hw
    simp only [site, h1, h2, ite_false]
    have : kap G u v (y, y) (y', y') w = 0 := by simp [kap, jump_d]
    rw [this, rho_zero]
  have key : ∀ Z : V → Pr, Complex.exp (Complex.I * (γ₁ / 4 * dbl G Z : ℝ)) *
      ∏ w, site G γ₂ β₁ u v (y, y) (y', y') w (Z w) =
      (om γ₁ (Z u) (Z v) * (4 * (mm β₁ (y, y) (Z u) * mm β₁ (y', y') (Z v)))) *
        ∏ w ∈ Kᶜ, (fun p : Pr => dg p * Complex.exp (Complex.I *
          (γ₁ / 2 * (sgn p.1 * kap G u v (Z u) (Z v) w) : ℝ))) (Z w) := by
    intro Z
    rw [splitp, Finset.prod_congr rfl fun w hw => hsite w hw (Z w)]
    have su : site G γ₂ β₁ u v (y, y) (y', y') u (Z u) = 2 * mm β₁ (y, y) (Z u) := by simp [site]
    have sv : site G γ₂ β₁ u v (y, y) (y', y') v (Z v) = 2 * mm β₁ (y', y') (Z v) := by
      simp [site, hne.symm]
    rw [su, sv]
    by_cases hd : ∀ w, w ≠ u → w ≠ v → (Z w).1 = (Z w).2
    · rw [dbl_two G huv Z hd, Finset.prod_mul_distrib]
      have e : Complex.exp (Complex.I * (γ₁ / 4 * (2 * en (Z u) (Z v) +
            2 * ∑ w ∈ Kᶜ, sgn (Z w).1 * kap G u v (Z u) (Z v) w) : ℝ)) =
          om γ₁ (Z u) (Z v) * ∏ w ∈ Kᶜ, Complex.exp (Complex.I *
            (γ₁ / 2 * (sgn (Z w).1 * kap G u v (Z u) (Z v) w) : ℝ)) := by
        rw [← Complex.exp_sum, ← Finset.mul_sum, ← Complex.ofReal_sum, ← Finset.mul_sum]
        unfold om
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [e]
      ring
    · push Not at hd
      obtain ⟨w, h1, h2, h3⟩ := hd
      have hw := (hmem w).2 ⟨h1, h2⟩
      rw [Finset.prod_eq_zero hw (by simp [dg, h3]), Finset.prod_eq_zero hw (by simp [dg, h3])]
      ring
  rw [ev_congr key, ev_cond (K : Set V)]
  have hin : ∀ c Z : V → Pr, pw (K : Set V) c Z u = c u ∧ pw (K : Set V) c Z v = c v := fun c Z =>
    ⟨pw_mem (by simp [hK]), pw_mem (by simp [hK])⟩
  have hinner : ∀ c : V → Pr, ev (fun Z => (om γ₁ (pw (K : Set V) c Z u) (pw (K : Set V) c Z v) *
      (4 * (mm β₁ (y, y) (pw (K : Set V) c Z u) * mm β₁ (y', y') (pw (K : Set V) c Z v)))) *
        ∏ w ∈ Kᶜ, (fun p : Pr => dg p * Complex.exp (Complex.I *
          (γ₁ / 2 * (sgn p.1 * kap G u v (pw (K : Set V) c Z u) (pw (K : Set V) c Z v) w) : ℝ)))
          (pw (K : Set V) c Z w)) =
      om γ₁ (c u) (c v) * (4 * (mm β₁ (y, y) (c u) * mm β₁ (y', y') (c v))) *
      ((Real.cos (γ₁ / 2 * jump (c u)) ^ D * Real.cos (γ₁ / 2 * jump (c v)) ^ D : ℝ) : ℂ) := by
    intro c
    have e : ∀ Z : V → Pr, (om γ₁ (pw (K : Set V) c Z u) (pw (K : Set V) c Z v) *
      (4 * (mm β₁ (y, y) (pw (K : Set V) c Z u) * mm β₁ (y', y') (pw (K : Set V) c Z v)))) *
        ∏ w ∈ Kᶜ, (fun p : Pr => dg p * Complex.exp (Complex.I *
          (γ₁ / 2 * (sgn p.1 * kap G u v (pw (K : Set V) c Z u) (pw (K : Set V) c Z v) w) : ℝ)))
          (pw (K : Set V) c Z w) =
        (om γ₁ (c u) (c v) * (4 * (mm β₁ (y, y) (c u) * mm β₁ (y', y') (c v)))) *
        ∏ w ∈ Kᶜ, (fun p : Pr => dg p * Complex.exp (Complex.I *
          (γ₁ / 2 * (sgn p.1 * kap G u v (c u) (c v) w) : ℝ))) (Z w) := by
      intro Z
      rw [(hin c Z).1, (hin c Z).2]
      refine congrArg (fun t : ℂ => (om γ₁ (c u) (c v) *
        (4 * (mm β₁ (y, y) (c u) * mm β₁ (y', y') (c v)))) * t) ?_
      refine Finset.prod_congr rfl fun w hw => ?_
      rw [pw_not (S := (K : Set V)) (by simpa using hw)]
    rw [ev_congr e, ev_mul_left, ev_prod_sites Kᶜ (fun w => fun p : Pr => dg p *
      Complex.exp (Complex.I * (γ₁ / 2 * (sgn p.1 * kap G u v (c u) (c v) w) : ℝ)))]
    refine congrArg (fun t : ℂ => (om γ₁ (c u) (c v) *
        (4 * (mm β₁ (y, y) (c u) * mm β₁ (y', y') (c v)))) * t) ?_
    have hone : ∀ w, (Fintype.card Pr : ℂ)⁻¹ * ∑ p : Pr, (dg p *
        Complex.exp (Complex.I * (γ₁ / 2 * (sgn p.1 * kap G u v (c u) (c v) w) : ℝ))) =
        ((Real.cos (γ₁ / 2 * kap G u v (c u) (c v) w) : ℝ) : ℂ) := by
      intro w
      have c4 : (Fintype.card Pr : ℂ) = 4 := by norm_num [Pr]
      rw [c4, Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, dg, exp_I]
      have e1 : γ₁ / 2 * (sgn true * kap G u v (c u) (c v) w) = γ₁ / 2 * kap G u v (c u) (c v) w := by
        simp [sgn]
      have e2 : γ₁ / 2 * (sgn false * kap G u v (c u) (c v) w) =
          -(γ₁ / 2 * kap G u v (c u) (c v) w) := by simp [sgn]
      simp only [e1, e2, Real.cos_neg, Real.sin_neg]
      push_cast
      simp
      ring
    simp only [hone]
    rw [← Complex.ofReal_prod]
    congr 1
    -- split the product over the two neighbourhoods
    set Nu := univ.filter fun z => G.Adj u z ∧ z ≠ v with hNu
    set Nv := univ.filter fun z => G.Adj v z ∧ z ≠ u with hNv
    have hsub : Nu ∪ Nv ⊆ Kᶜ := by
      intro z hz
      rw [hmem]
      simp only [hNu, hNv, mem_union, mem_filter, mem_univ, true_and] at hz
      rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1.ne', h2⟩
      · exact ⟨h2, h1.ne'⟩
    have hdj : Disjoint Nu Nv := Finset.disjoint_left.2 fun z h1 h2 => by
      simp only [hNu, hNv, mem_filter, mem_univ, true_and] at h1 h2
      exact hcn z h1.1.symm h2.1.symm
    rw [← Finset.prod_subset hsub, Finset.prod_union hdj]
    · have hu' : ∀ w ∈ Nu, Real.cos (γ₁ / 2 * kap G u v (c u) (c v) w) =
          Real.cos (γ₁ / 2 * jump (c u)) := by
        intro w hw
        simp only [hNu, mem_filter, mem_univ, true_and] at hw
        have h1 := hw.1.symm
        simp [kap, h1, hcn w h1]
      have hv' : ∀ w ∈ Nv, Real.cos (γ₁ / 2 * kap G u v (c u) (c v) w) =
          Real.cos (γ₁ / 2 * jump (c v)) := by
        intro w hw
        simp only [hNv, mem_filter, mem_univ, true_and] at hw
        have h1 := hw.1.symm
        have h2 : ¬ G.Adj w u := fun h => hcn w h h1
        simp [kap, h1, h2]
      rw [Finset.prod_congr rfl hu', Finset.prod_congr rfl hv', Finset.prod_const, Finset.prod_const,
        hNu, hNv, card_nbr_ne huv, card_nbr_ne huv.symm, hu, hv, Nat.add_sub_cancel]
    · intro w hw hw'
      obtain ⟨h1, h2⟩ := (hmem w).1 hw
      simp only [hNu, hNv, mem_union, mem_filter, mem_univ, true_and, not_or, not_and, not_not] at hw'
      have a1 : ¬ G.Adj w u := fun h => h2 (hw'.1 h.symm)
      have a2 : ¬ G.Adj w v := fun h => h1 (hw'.2 h.symm)
      simp [kap, a1, a2]
  simp only [hinner]
  exact ev_two hne (fun p q => om γ₁ p q * (4 * (mm β₁ (y, y) p * mm β₁ (y', y') q)) *
      ((Real.cos (γ₁ / 2 * jump p) ^ D * Real.cos (γ₁ / 2 * jump q) ^ D : ℝ) : ℂ))

/-- The diagonal contribution in closed form. -/
noncomputable def diagE (D : ℕ) (γ₁ β₁ β₂ : ℝ) : ℝ :=
  Real.cos (2 * β₂) ^ 2 *
    (-(2 * Real.cos (2 * β₁) * Real.sin (2 * β₁) * (Real.sin γ₁ * Real.cos γ₁ ^ D)))

theorem diag_sum (D : ℕ) (γ₁ γ₂ β₁ β₂ : ℝ) :
    ∑ y : Bool, ∑ y' : Bool, qz β₂ (y, y) * qz β₂ (y', y') * om γ₂ (y, y) (y', y') *
      ((1 / 16 : ℂ) * ∑ p, ∑ q, om γ₁ p q * (4 * (mm β₁ (y, y) p * mm β₁ (y', y') q)) *
      ((Real.cos (γ₁ / 2 * jump p) ^ D * Real.cos (γ₁ / 2 * jump q) ^ D : ℝ) : ℂ)) =
      (diagE D γ₁ β₁ β₂ : ℂ) := by
  have om_od : ∀ (t : ℝ) (y z : Bool), om t (y, !y) (z, z) =
      Real.cos t + Complex.I * ((sgn y * sgn z * Real.sin t : ℝ) : ℂ) := by
    intro t y z; rw [om_comm, om_do, mul_comm (sgn z)]
  unfold diagE
  simp only [sum_Pr, Fintype.sum_bool, qz_d, om_dd, om_oo, om_do, om_od, mm_dd, mm_do, jump_d,
    half_jump, cos_sgn, mul_zero, Real.cos_zero, one_pow]
  have st : sgn true = 1 := rfl
  have sf : sgn false = -1 := rfl
  simp only [st, sf, one_mul, mul_one, mul_neg, neg_mul, neg_neg]
  generalize Real.cos γ₁ ^ D = C
  generalize Real.cos (2 * β₁) = c1
  generalize Real.sin (2 * β₁) = s1
  generalize Real.cos (2 * β₂) = c2
  generalize Real.cos γ₁ = cg1
  generalize Real.sin γ₁ = sg1
  push_cast
  have I4 : Complex.I ^ 4 = 1 := Complex.I_pow_four
  have I3 : Complex.I ^ 3 = -Complex.I := Complex.I_pow_three
  ring_nf
  simp only [Complex.I_sq, I3, I4]
  ring

theorem norm_ev_mul_le (f : (V → Pr) → ℂ) (b : V → Pr → ℝ) (S : Finset V) (M : ℝ) (hM : 0 ≤ M)
    (A : ℝ) (hA : 0 ≤ A)
    (hb0 : ∀ w p, 0 ≤ b w p) (hbA : ∀ w ∈ S, (1 / 4 : ℝ) * ∑ p, b w p ≤ A)
    (h : ∀ Z, ‖f Z‖ ≤ (∏ w ∈ S, b w (Z w)) * M) : ‖ev f‖ ≤ A ^ S.card * M := by
  refine (norm_ev_le f _ h).trans ?_
  have e : ∀ Z : V → Pr, (((∏ w ∈ S, b w (Z w)) * M : ℝ) : ℂ) =
      (M : ℂ) * ∏ w ∈ S, (fun p : Pr => (b w p : ℂ)) (Z w) := by
    intro Z; push_cast; ring
  rw [ev_congr e, ev_mul_left, ev_prod_sites S (fun w => fun p : Pr => (b w p : ℂ))]
  have c4 : (Fintype.card Pr : ℂ) = 4 := by norm_num [Pr]
  have e2 : ∏ w ∈ S, ((Fintype.card Pr : ℂ)⁻¹ * ∑ p, (b w p : ℂ)) =
      ((∏ w ∈ S, ((1 / 4 : ℝ) * ∑ p, b w p) : ℝ) : ℂ) := by
    rw [c4]; push_cast
    exact Finset.prod_congr rfl fun w _ => by norm_num
  rw [e2, ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]
  apply mul_le_mul_of_nonneg_right _ hM
  refine (Finset.prod_le_prod₀ (fun w _ => ?_) hbA).trans ?_
  · exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun p _ => hb0 w p)
  · rw [Finset.prod_const]

theorem norm_branch_le {H : SimpleGraph P} {π : V → P} (γ₁ γ₂ β₁ : ℝ) (x y : P) (a b : Pr)
    (c : V → Pr) (g : P) : ‖branch H π γ₁ γ₂ β₁ x y a b c g‖ ≤ 1 := by
  unfold branch
  apply norm_signAvg_le_one
  intro R
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (norm_lam_le _ _ _ _ _ _)

theorem abs_sin_jump (t : ℝ) (p : Pr) : |Real.sin (t * jump p / 2)| ≤ |Real.sin t| := by
  rcases Pr_cases p with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · simp [jump_d]
  · rw [half_jump', sin_sgn, abs_mul, sgn_abs, one_mul]

/-- Bound for a path-sum term in terms of a bound `q` for the branches in a set `J`. -/
theorem term_bound {G : SimpleGraph V} {H : SimpleGraph P} {π : V → P} (B : Blow G H π) {u v : V}
    (huv : G.Adj u v) (γ₁ γ₂ β₁ : ℝ) (a b : Pr) (J : Finset P) (hJ : J ⊆ nbrs H (π u) (π v))
    (q : ℝ) (hq : 0 ≤ q)
    (hbr : ∀ c, ∀ g ∈ J, ‖branch H π γ₁ γ₂ β₁ (π u) (π v) a b c g‖ ≤ q) :
    ‖ev (fun Z : V → Pr => Complex.exp (Complex.I * (γ₁ / 4 * dbl G Z : ℝ)) *
      ∏ w, site G γ₂ β₁ u v a b w (Z w))‖ ≤
      (1 + |Real.sin γ₂|) ^ (fib π (π u) ∪ fib π (π v)).card * q ^ J.card := by
  have hxy := (B.adj u v).1 huv
  rw [B.factor huv]
  apply norm_ev_mul_le _ (fun w p => ‖site G γ₂ β₁ u v a b w p‖) _ _ (by positivity) _ (by positivity)
  · intro w p; exact norm_nonneg _
  · intro w hw
    by_cases h1 : w = u
    · simp only [site, h1, ite_true]
      exact (avg_mm β₁ a).trans (by linarith [abs_nonneg (Real.sin γ₂)])
    · by_cases h2 : w = v
      · simp only [site, h1, ite_false, h2, ite_true]
        have : v ≠ u := huv.ne'
        simp only [this, ite_false]
        exact (avg_mm β₁ b).trans (by linarith [abs_nonneg (Real.sin γ₂)])
      · simp only [site, h1, h2, ite_false]
        refine (avg_rho β₁ γ₂ _).trans ?_
        have : |Real.sin (γ₂ * kap G u v a b w / 2)| ≤ |Real.sin γ₂| := by
          unfold kap
          by_cases k1 : G.Adj w u
          · have k2 : ¬ G.Adj w v := fun k2 =>
              B.irr ((B.adj _ _).1 k1) hxy ((B.adj _ _).1 k2)
            simp only [k1, k2, ite_true, ite_false, add_zero]
            exact abs_sin_jump γ₂ a
          · by_cases k2 : G.Adj w v
            · simp only [k1, k2, ite_true, ite_false, zero_add]
              exact abs_sin_jump γ₂ b
            · simp [k1, k2]
        linarith
  · intro c
    rw [norm_mul]
    apply mul_le_mul _ _ (norm_nonneg _) (Finset.prod_nonneg fun w _ => norm_nonneg _)
    · unfold core
      rw [norm_mul, norm_prod, Complex.norm_exp]
      simp
    · rw [norm_prod, ← Finset.prod_sdiff hJ]
      have h1 : ∏ g ∈ nbrs H (π u) (π v) \ J, ‖branch H π γ₁ γ₂ β₁ (π u) (π v) a b c g‖ ≤ 1 :=
        Finset.prod_le_one₀ (fun g _ => norm_nonneg _) fun g _ => norm_branch_le _ _ _ _ _ _ _ _ _
      have h2 : ∏ g ∈ J, ‖branch H π γ₁ γ₂ β₁ (π u) (π v) a b c g‖ ≤ q ^ J.card := by
        refine (Finset.prod_le_prod₀ (fun g _ => norm_nonneg _) fun g hg => hbr c g hg).trans ?_
        rw [Finset.prod_const]
      calc _ ≤ 1 * q ^ J.card := mul_le_mul h1 h2
            (Finset.prod_nonneg fun g _ => norm_nonneg _) zero_le_one
        _ = _ := one_mul _

theorem abs_sin_int_mul (n : ℕ) (x : ℝ) : |Real.sin (n * x)| ≤ n * |Real.sin x| := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    rw [add_mul, one_mul, Real.sin_add]
    calc _ ≤ |Real.sin (n * x) * Real.cos x| + |Real.cos (n * x) * Real.sin x| := abs_add_le _ _
      _ ≤ n * |Real.sin x| * 1 + 1 * |Real.sin x| := by
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul ih (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _))
      _ = _ := by ring

theorem abs_sin_int_mul' (n : ℤ) (N : ℕ) (hn : |n| ≤ N) (x : ℝ) :
    |Real.sin (n * x)| ≤ N * |Real.sin x| := by
  have h : |Real.sin (n * x)| = |Real.sin ((n.natAbs : ℕ) * x)| := by
    rcases Int.natAbs_eq n with h | h
    · have e : (n : ℝ) = (n.natAbs : ℝ) := by
        conv_lhs => rw [h]
        rw [Int.cast_natCast]
      rw [e]
    · have e : (n : ℝ) = -(n.natAbs : ℝ) := by
        conv_lhs => rw [h]
        rw [Int.cast_neg, Int.cast_natCast]
      rw [e, neg_mul, Real.sin_neg, abs_neg]
  rw [h]
  refine (abs_sin_int_mul _ _).trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  have : n.natAbs ≤ N := by
    have h2 := Int.abs_eq_natAbs n
    rw [h2] at hn
    exact_mod_cast hn
  exact_mod_cast this

/-- The mean of the ket and bra fields of `T` is an integer of size at most `|T|`. -/
theorem half_field (T : Finset V) (c : V → Pr) : ∃ n : ℤ, |n| ≤ (T.card : ℤ) ∧
    (∑ j ∈ T, sgn (c j).1 + ∑ j ∈ T, sgn (c j).2) / 2 = n := by
  induction T using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | insert j T hj ih =>
    obtain ⟨n, hn, he⟩ := ih
    rw [Finset.sum_insert hj, Finset.sum_insert hj, Finset.card_insert_of_notMem hj]
    push_cast
    rcases c j with ⟨p, q⟩
    have key : ∃ e : ℤ, |e| ≤ 1 ∧ (sgn p + sgn q) / 2 = e := by
      cases p <;> cases q
      · exact ⟨-1, by simp, by simp [sgn]⟩
      · exact ⟨0, by simp, by simp [sgn]⟩
      · exact ⟨0, by simp, by simp [sgn]⟩
      · exact ⟨1, by simp, by simp [sgn]⟩
    obtain ⟨e, he1, he2⟩ := key
    refine ⟨n + e, (abs_add_le _ _).trans (by omega), ?_⟩
    push_cast
    rw [← he, ← he2]
    ring

/-- Dephasing bound for one branch. -/
theorem branch_gain {H : SimpleGraph P} {π : V → P} (γ₁ γ₂ β₁ : ℝ) (x y : P) (a b : Pr)
    (c : V → Pr) (g : P) (t N : ℕ) (ht : 1 ≤ t) (hg : (fib π g).card = t)
    (hp : (fib π (par H x y g)).card = t) (ho : (out H π x y g).card = N)
    (hk : brK H x y a b g = 2 ∨ brK H x y a b g = -2) (δ : ℝ) (hδ : δ ≤ 1 / 4)
    (hτ : t * |Real.sin (2 * β₁) * Real.sin γ₂| ≤ 1 / 2)
    (hmain : δ ≤ (1 - |Real.cos (2 * γ₁)| ^ N) / 8 - 2 * (t * |Real.sin γ₁|) ^ 2 -
      3 * (t * |Real.sin (2 * β₁) * Real.sin γ₂|) ^ 4) :
    ‖branch H π γ₁ γ₂ β₁ x y a b c g‖ ^ 2 ≤
      1 - δ * (t * |Real.sin (2 * β₁) * Real.sin γ₂|) ^ 2 := by
  have habs : |Real.sin (γ₂ * brK H x y a b g / 2)| = |Real.sin γ₂| := by
    rcases hk with h | h <;> rw [h]
    · rw [show γ₂ * 2 / 2 = γ₂ by ring]
    · rw [show γ₂ * -2 / 2 = -γ₂ by ring, Real.sin_neg, abs_neg]
  set θ := γ₂ * brK H x y a b g / 2 with hθ
  set h₁ := ∑ j ∈ fib π (par H x y g), sgn (c j).1 with hh1
  set h₂ := ∑ j ∈ fib π (par H x y g), sgn (c j).2 with hh2
  set w := -(Real.sin (2 * β₁) * Real.sin θ) with hw
  have hwabs : |w| = |Real.sin (2 * β₁) * Real.sin γ₂| := by
    rw [hw, abs_neg, abs_mul, abs_mul, habs]
  set ρ := Real.cos θ * Real.cos (γ₁ / 2 * (h₁ - h₂)) -
      Real.cos (2 * β₁) * Real.sin θ * Real.sin (γ₁ / 2 * (h₁ - h₂)) with hρ
  have hρw : ρ ^ 2 + w ^ 2 ≤ 1 := by
    rw [hw, neg_sq]
    exact rho_bound _ _ _ _ _ (Real.sin_sq_add_cos_sq _) (Real.sin_sq_add_cos_sq _)
  have e : branch H π γ₁ γ₂ β₁ x y a b c g = signAvg (out H π x y g) (fun R =>
      ((ρ : ℂ) + Complex.I * ((w * Real.sin (γ₁ / 2 * (h₁ + h₂) + γ₁ * R) : ℝ) : ℂ)) ^ t) := by
    unfold branch
    rw [hg]
    congr 1
    funext R
    rw [lam_eq, ← hh1, ← hh2, ← hθ]
    rw [show γ₁ / 2 * (h₁ + R - (h₂ + R)) = γ₁ / 2 * (h₁ - h₂) by ring,
      show γ₁ / 2 * (h₁ + R + (h₂ + R)) = γ₁ / 2 * (h₁ + h₂) + γ₁ * R by ring]
  rw [e, ← hwabs]
  apply gain _ ρ w _ γ₁ δ (t * |Real.sin γ₁|) t ht hρw
  · rw [hwabs]; exact hτ
  · obtain ⟨n, hn, he⟩ := half_field (fib π (par H x y g)) c
    rw [hp] at hn
    rw [show γ₁ / 2 * (h₁ + h₂) = (n : ℝ) * γ₁ by rw [← he]; ring]
    exact abs_sin_int_mul' n t hn γ₁
  · exact hδ
  · rw [ho, hwabs]; exact hmain

end BlowBound
end LargeLoop

open Finset
namespace LargeLoop

section BlowCorr
open scoped Classical
variable {V P : Type*} [Fintype V] [Fintype P]

/-- On a blow-up with groups of size `t`, the edge correlation is the diagonal part up to an
exponentially small error. -/
theorem corr_blow {G : SimpleGraph V} {H : SimpleGraph P} {π : V → P} (B : Blow G H π) {u v : V}
    (huv : G.Adj u v) (D t N m : ℕ) (ht : 1 ≤ t) (hu : deg G u = D + 1) (hv : deg G v = D + 1)
    (hf : ∀ g ∈ nbrs H (π u) (π v), (fib π g).card = t)
    (ho : ∀ g ∈ nbrs H (π u) (π v), (out H π (π u) (π v) g).card = N)
    (hx : (fib π (π u)).card = t) (hy : (fib π (π v)).card = t)
    (hmx : ((nbrs H (π u) (π v)).filter fun g => H.Adj g (π u)).card = m)
    (hmy : ((nbrs H (π u) (π v)).filter fun g => H.Adj g (π v)).card = m)
    (γ₁ β₁ γ₂ β₂ δ : ℝ) (hδ : δ ≤ 1 / 4) (hδ0 : 0 ≤ δ)
    (hτ : t * |Real.sin (2 * β₁) * Real.sin γ₂| ≤ 1 / 2)
    (hmain : δ ≤ (1 - |Real.cos (2 * γ₁)| ^ N) / 8 - 2 * (t * |Real.sin γ₁|) ^ 2 -
      3 * (t * |Real.sin (2 * β₁) * Real.sin γ₂|) ^ 4) :
    |corr G [(γ₁, β₁), (γ₂, β₂)] u v - diagE D γ₁ β₁ β₂| ≤
      16 * ((1 + |Real.sin γ₂|) ^ (2 * t) *
        Real.sqrt (1 - δ * (t * |Real.sin (2 * β₁) * Real.sin γ₂|) ^ 2) ^ m) := by
  have hxy := (B.adj u v).1 huv
  set τ := t * |Real.sin (2 * β₁) * Real.sin γ₂| with hτd
  set q := Real.sqrt (1 - δ * τ ^ 2) with hq
  set M := (1 + |Real.sin γ₂|) ^ (2 * t) * q ^ m with hM
  have hM0 : 0 ≤ M := by positivity
  have hcard : (fib π (π u) ∪ fib π (π v)).card = 2 * t := by
    rw [Finset.card_union_of_disjoint, hx, hy]
    · ring
    · refine Finset.disjoint_left.2 fun w h1 h2 => ?_
      rw [mem_fib] at h1 h2
      exact hxy.ne (h1.symm.trans h2)
  have hcn : ∀ w, G.Adj w u → ¬ G.Adj w v := fun w k1 k2 =>
    B.irr ((B.adj _ _).1 k1) hxy ((B.adj _ _).1 k2)
  have parcard : ∀ g, (fib π (par H (π u) (π v) g)).card = t := by
    intro g; unfold par; split_ifs
    · exact hy
    · exact hx
  have hjump : ∀ z : Bool, jump (z, !z) = 2 ∨ jump (z, !z) = -2 := by
    intro z; cases z <;> simp [jump, sgn] <;> norm_num
  have hgain : ∀ (a b : Pr) (c : V → Pr) (g : P), g ∈ nbrs H (π u) (π v) →
      (brK H (π u) (π v) a b g = 2 ∨ brK H (π u) (π v) a b g = -2) →
      ‖branch H π γ₁ γ₂ β₁ (π u) (π v) a b c g‖ ≤ q := by
    intro a b c g hg hk
    apply Real.le_sqrt_of_sq_le
    exact branch_gain γ₁ γ₂ β₁ _ _ a b c g t N ht (hf g hg) (parcard g) (ho g hg) hk δ hδ hτ hmain
  let T : Pr → Pr → ℂ := fun a b => ev (fun Z : V → Pr =>
    Complex.exp (Complex.I * (γ₁ / 4 * dbl G Z : ℝ)) * ∏ w, site G γ₂ β₁ u v a b w (Z w))
  have hoff : ∀ (a b : Pr), (∃ z, a = (z, !z)) ∨ (∃ z, b = (z, !z)) → ‖T a b‖ ≤ M := by
    intro a b hab
    rcases hab with ⟨z, hz⟩ | ⟨z, hz⟩
    · have := term_bound B huv γ₁ γ₂ β₁ a b
        ((nbrs H (π u) (π v)).filter fun g => H.Adj g (π u)) (Finset.filter_subset _ _) q
        (Real.sqrt_nonneg _) (fun c g hg => by
          rw [mem_filter] at hg
          apply hgain a b c g hg.1
          have : ¬ H.Adj g (π v) := fun h => B.irr hg.2 hxy h
          rw [brK, ite_eq_right this, hz]
          exact hjump z)
      rwa [hcard, hmx] at this
    · have := term_bound B huv γ₁ γ₂ β₁ a b
        ((nbrs H (π u) (π v)).filter fun g => H.Adj g (π v)) (Finset.filter_subset _ _) q
        (Real.sqrt_nonneg _) (fun c g hg => by
          rw [mem_filter] at hg
          apply hgain a b c g hg.1
          rw [brK, ite_eq_left hg.2, hz]
          exact hjump z)
      rwa [hcard, hmy] at this
  have hdiag : ∑ y : Bool, ∑ y' : Bool, qz β₂ (y, y) * qz β₂ (y', y') * om γ₂ (y, y) (y', y') *
      T (y, y) (y', y') = (diagE D γ₁ β₁ β₂ : ℂ) := by
    rw [← diag_sum D γ₁ γ₂ β₁ β₂]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
    rw [← diag_part huv hcn D hu hv γ₁ γ₂ β₁ y y']
  have hterm : ∀ a b, ‖qz β₂ a * qz β₂ b * om γ₂ a b * T a b‖ ≤ ‖T a b‖ := by
    intro a b
    rw [norm_mul, norm_mul, norm_mul, norm_om, mul_one]
    apply mul_le_of_le_one_left (norm_nonneg _)
    exact mul_le_one₀ (norm_qz _ _) (norm_nonneg _) (norm_qz _ _)
  have hcorr := corr_path G huv γ₁ β₁ γ₂ β₂
  have hdiff : ((corr G [(γ₁, β₁), (γ₂, β₂)] u v - diagE D γ₁ β₁ β₂ : ℝ) : ℂ) =
      ∑ y : Bool, ∑ y' : Bool, (qz β₂ (y, y) * qz β₂ (y', !y') * om γ₂ (y, y) (y', !y') *
          T (y, y) (y', !y') +
        qz β₂ (y, !y) * qz β₂ (y', y') * om γ₂ (y, !y) (y', y') * T (y, !y) (y', y') +
        qz β₂ (y, !y) * qz β₂ (y', !y') * om γ₂ (y, !y) (y', !y') * T (y, !y) (y', !y')) := by
    push_cast
    rw [hcorr, ← hdiag]
    simp only [sum_Pr, Fintype.sum_bool]
    ring
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hdiff]
  have hb : ∀ y y' : Bool, ‖qz β₂ (y, y) * qz β₂ (y', !y') * om γ₂ (y, y) (y', !y') *
          T (y, y) (y', !y') +
        qz β₂ (y, !y) * qz β₂ (y', y') * om γ₂ (y, !y) (y', y') * T (y, !y) (y', y') +
        qz β₂ (y, !y) * qz β₂ (y', !y') * om γ₂ (y, !y) (y', !y') * T (y, !y) (y', !y')‖ ≤
        M + M + M := by
    intro y y'
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · exact (hterm _ _).trans (hoff _ _ (Or.inr ⟨y', rfl⟩))
    · exact (hterm _ _).trans (hoff _ _ (Or.inl ⟨y, rfl⟩))
    · exact (hterm _ _).trans (hoff _ _ (Or.inl ⟨y, rfl⟩))
  simp only [Fintype.sum_bool]
  have b1 := hb true true
  have b2 := hb true false
  have b3 := hb false true
  have b4 := hb false false
  refine (norm_add_le _ _).trans ?_
  have e1 := norm_add_le (qz β₂ (true, true) * qz β₂ (true, !true) * om γ₂ (true, true) (true, !true) *
          T (true, true) (true, !true) +
        qz β₂ (true, !true) * qz β₂ (true, true) * om γ₂ (true, !true) (true, true) *
          T (true, !true) (true, true) +
        qz β₂ (true, !true) * qz β₂ (true, !true) * om γ₂ (true, !true) (true, !true) *
          T (true, !true) (true, !true))
        (qz β₂ (true, true) * qz β₂ (false, !false) * om γ₂ (true, true) (false, !false) *
          T (true, true) (false, !false) +
        qz β₂ (true, !true) * qz β₂ (false, false) * om γ₂ (true, !true) (false, false) *
          T (true, !true) (false, false) +
        qz β₂ (true, !true) * qz β₂ (false, !false) * om γ₂ (true, !true) (false, !false) *
          T (true, !true) (false, !false))
  have e2 := norm_add_le (qz β₂ (false, false) * qz β₂ (true, !true) *
          om γ₂ (false, false) (true, !true) * T (false, false) (true, !true) +
        qz β₂ (false, !false) * qz β₂ (true, true) * om γ₂ (false, !false) (true, true) *
          T (false, !false) (true, true) +
        qz β₂ (false, !false) * qz β₂ (true, !true) * om γ₂ (false, !false) (true, !true) *
          T (false, !false) (true, !true))
        (qz β₂ (false, false) * qz β₂ (false, !false) * om γ₂ (false, false) (false, !false) *
          T (false, false) (false, !false) +
        qz β₂ (false, !false) * qz β₂ (false, false) * om γ₂ (false, !false) (false, false) *
          T (false, !false) (false, false) +
        qz β₂ (false, !false) * qz β₂ (false, !false) * om γ₂ (false, !false) (false, !false) *
          T (false, !false) (false, !false))
  linarith

end BlowCorr
end LargeLoop

open Finset
namespace LargeLoop

/-! ## Non-degeneracy: near-optimal angles of the girth-six graph -/

section ND

theorem one_sub_pow_le (x : ℝ) (hx : x ≤ 1) (n : ℕ) : (1 - x) ^ n ≤ Real.exp (-(n * x)) := by
  have h := Real.add_one_le_exp (-x)
  calc (1 - x) ^ n ≤ Real.exp (-x) ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
    _ = _ := by rw [← Real.exp_nat_mul]; ring_nf

/-- `x A^n ≤ 1/(e a n)` when `0 ≤ A ≤ 1 - a x`. -/
theorem mul_pow_le (x A a : ℝ) (n : ℕ) (hA : 0 ≤ A) (hA1 : A ≤ 1 - a * x) (ha : 0 < a) (hn : 0 < n) :
    x * A ^ n ≤ 1 / (Real.exp 1 * a * n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  by_cases hx : x ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg hx (pow_nonneg hA n)).trans (by positivity)
  · push Not at hx
    have h1 : A ^ n ≤ Real.exp (-(n * (a * x))) :=
      (pow_le_pow_left₀ hA hA1 n).trans (one_sub_pow_le _ (by linarith) n)
    have h2 := Real.add_one_le_exp (n * (a * x) - 1)
    have h3 : x * Real.exp (-(n * (a * x))) ≤ 1 / (Real.exp 1 * a * n) := by
      rw [le_div_iff₀ (by positivity), Real.exp_neg]
      have h4 : Real.exp (n * (a * x) - 1) * Real.exp 1 = Real.exp (n * (a * x)) := by
        rw [← Real.exp_add]; ring_nf
      rw [show x * (Real.exp (n * (a * x)))⁻¹ * (Real.exp 1 * a * n) =
        (n * (a * x) * Real.exp 1) * (Real.exp (n * (a * x)))⁻¹ by ring]
      rw [mul_inv_le_iff₀ (Real.exp_pos _), one_mul, ← h4]
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    exact (mul_le_mul_of_nonneg_left h1 hx.le).trans h3

theorem abs_im_pow (z : ℂ) (n : ℕ) : |(z ^ n).im| ≤ n * |z.im| * ‖z‖ ^ (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Complex.mul_im]
    have h1 : |(z ^ n).re * z.im| ≤ ‖z‖ ^ n * |z.im| := by
      rw [abs_mul, ← norm_pow]
      exact mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (abs_nonneg _)
    have h2 : |(z ^ n).im * z.re| ≤ n * |z.im| * ‖z‖ ^ n := by
      rw [abs_mul]
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0; simp
      · calc _ ≤ n * |z.im| * ‖z‖ ^ (n - 1) * ‖z‖ :=
              mul_le_mul ih (Complex.abs_re_le_norm _) (abs_nonneg _) (by positivity)
          _ = n * |z.im| * ‖z‖ ^ n := by
              obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
              simp only [Nat.add_sub_cancel]; ring
    rw [Nat.add_sub_cancel]
    push_cast
    calc _ ≤ |(z ^ n).re * z.im| + |(z ^ n).im * z.re| := abs_add_le _ _
      _ ≤ _ := by linarith

theorem norm_pow_sub (z w : ℂ) (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) (n : ℕ) :
    ‖z ^ n - w ^ n‖ ≤ n * ‖z - w‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show z ^ (n + 1) - w ^ (n + 1) = z * (z ^ n - w ^ n) + (z - w) * w ^ n by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_pow]
    have h1 : ‖z‖ * ‖z ^ n - w ^ n‖ ≤ 1 * (n * ‖z - w‖) :=
      mul_le_mul hz ih (norm_nonneg _) zero_le_one
    have h2 : ‖z - w‖ * ‖w‖ ^ n ≤ ‖z - w‖ :=
      mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hw)
    push_cast
    linarith

theorem abs_pow_sub (x y : ℝ) (n : ℕ) :
    |x ^ n - y ^ n| ≤ n * |x - y| * (|x| ^ (n - 1) + |y| ^ (n - 1)) := by
  have key : ∀ L : ℝ, |x| ≤ L → |y| ≤ L → ∀ n : ℕ, |x ^ n - y ^ n| ≤ n * |x - y| * L ^ (n - 1) := by
    intro L hx hy n
    have hL : 0 ≤ L := (abs_nonneg x).trans hx
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show x ^ (n + 1) - y ^ (n + 1) = x * (x ^ n - y ^ n) + (x - y) * y ^ n by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_pow, Nat.add_sub_cancel]
      have h2 : |x - y| * |y| ^ n ≤ |x - y| * L ^ n :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hy n) (abs_nonneg _)
      have h1 : |x| * |x ^ n - y ^ n| ≤ n * |x - y| * L ^ n := by
        rcases Nat.eq_zero_or_pos n with h0 | h0
        · subst h0; simp
        · calc _ ≤ L * (n * |x - y| * L ^ (n - 1)) :=
                mul_le_mul hx ih (abs_nonneg _) hL
            _ = n * |x - y| * L ^ n := by
                obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
                simp only [Nat.add_sub_cancel]; ring
      push_cast
      linarith
  refine (key (max |x| |y|) (le_max_left _ _) (le_max_right _ _) n).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases max_cases |x| |y| with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith [pow_nonneg (abs_nonneg x) (n - 1), pow_nonneg (abs_nonneg y) (n - 1)]

/-- Tail bound. -/
theorem tail_bound (x r : ℝ) (D : ℕ) (hr : 0 < r) (hD : (D : ℝ) * r ^ 2 = 1) (k : ℝ) (hk : 1 ≤ k)
    (hx : k * r ≤ x) (hx1 : x ≤ 1) (A : ℝ) (hA : 0 ≤ A) (hA1 : A ≤ 1 - x ^ 2 / 4) :
    x * A ^ D ≤ 6144 / k ^ 6 * r ∧ A ^ D ≤ 4 / k ^ 2 := by
  set Y := (D : ℝ) * x ^ 2 with hY
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hY2 : Y * r ^ 2 = x ^ 2 := by rw [hY]; linear_combination x ^ 2 * hD
  have hkY : k ^ 2 ≤ Y := by
    have : (k * r) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by positivity) hx 2
    rw [← hY2, mul_pow] at this
    exact le_of_mul_le_mul_right this (by positivity)
  have hY0 : 0 < Y := lt_of_lt_of_le (by positivity) hkY
  have h1 : A ^ D ≤ Real.exp (-(Y / 4)) := by
    refine (pow_le_pow_left₀ hA hA1 D).trans ((one_sub_pow_le _ (by nlinarith) D).trans ?_)
    rw [hY]; apply le_of_eq; ring_nf
  have e1 : Y / 4 ≤ Real.exp (Y / 4) := by linarith [Real.add_one_le_exp (Y / 4)]
  have e4 : (Y / 4) ^ 4 / 24 ≤ Real.exp (Y / 4) := by
    have := Real.pow_div_factorial_le_exp (Y / 4) (by positivity) 4
    norm_num [Nat.factorial] at this ⊢
    linarith
  have hexp : Real.exp (-(Y / 4)) = (Real.exp (Y / 4))⁻¹ := Real.exp_neg _
  have hxY : x ≤ Y * r := by
    have hxr : r ≤ x := by nlinarith
    have : Y * r * r = x * x := by nlinarith
    have : x * r ≤ Y * r * r := by rw [this]; exact mul_le_mul_of_nonneg_left hxr hx0.le
    exact le_of_mul_le_mul_right this hr
  constructor
  · have h2 : Real.exp (-(Y / 4)) ≤ 6144 / Y ^ 4 := by
      rw [hexp, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
      refine le_trans ?_ e4
      rw [inv_div]
      apply le_of_eq; ring
    calc x * A ^ D ≤ (Y * r) * (6144 / Y ^ 4) :=
          mul_le_mul hxY (h1.trans h2) (pow_nonneg hA D) (by positivity)
      _ = 6144 / Y ^ 3 * r := by field_simp
      _ ≤ 6144 / k ^ 6 * r := by
          apply mul_le_mul_of_nonneg_right _ hr.le
          apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
          calc k ^ 6 = (k ^ 2) ^ 3 := by ring
            _ ≤ Y ^ 3 := pow_le_pow_left₀ (by positivity) hkY 3
  · refine h1.trans ?_
    rw [hexp, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
    linarith

/-- Quadratic-form bound used in all cases. -/
theorem combine (c s T₁ T₂ T₄ x y z : ℝ) (h : s ^ 2 + c ^ 2 = 1) (h1 : |T₁| ≤ x) (h2 : |T₂| ≤ y)
    (h4 : |T₄| ≤ z) : -(c ^ 2 * T₁ + 2 * c * s * T₂ + s ^ 2 * T₄) ≤ x + y + z := by
  have a1 := abs_le.1 h1
  have a4 := abs_le.1 h4
  have hx : 0 ≤ x := (abs_nonneg _).trans h1
  have hz : 0 ≤ z := (abs_nonneg _).trans h4
  have hcs : |2 * c * s| ≤ 1 := abs_le.2 ⟨by nlinarith [sq_nonneg (c + s)], by nlinarith [sq_nonneg (c - s)]⟩
  have h5 : |2 * c * s * T₂| ≤ y := by
    rw [abs_mul]; nlinarith [abs_nonneg T₂, abs_nonneg (2 * c * s)]
  have a5 := abs_le.1 h5
  have b1 : -(c ^ 2 * T₁) ≤ x := by nlinarith [sq_nonneg c, sq_nonneg s]
  have b4 : -(s ^ 2 * T₄) ≤ z := by nlinarith [sq_nonneg c, sq_nonneg s]
  linarith

end ND
end LargeLoop

open Finset
namespace LargeLoop

section ND2

/-- `T₂` and `T₄` terms of `treeE`, and the `B`-part `Q`. -/
noncomputable def qTerm (D : ℕ) (cg₁ sg₁ cg₂ sg₂ c₁ : ℝ) : ℝ :=
  ((1 + c₁) * ((sg₂ * cg₁ + c₁ * sg₁ * cg₂) * (cg₁ * cg₂ - c₁ * sg₁ * sg₂) ^ D) +
   (1 - c₁) * ((sg₂ * cg₁ - c₁ * sg₁ * cg₂) * (cg₁ * cg₂ + c₁ * sg₁ * sg₂) ^ D)) / 2

noncomputable def muTerm (D : ℕ) (cg₁ sg₁ cg₂ sg₂ c₁ : ℝ) : ℝ :=
  ((1 + c₁) * (cg₁ * cg₂ - c₁ * sg₁ * sg₂) ^ D - (1 - c₁) * (cg₁ * cg₂ + c₁ * sg₁ * sg₂) ^ D) / 2

theorem treeE_eq (D : ℕ) (γ₁ β₁ γ₂ β₂ : ℝ) : treeE D γ₁ β₁ γ₂ β₂ =
    Real.cos (2 * β₂) ^ 2 * (-(2 * Real.cos (2 * β₁) * Real.sin (2 * β₁) *
      (Real.sin γ₁ * Real.cos γ₁ ^ D))) +
    2 * Real.cos (2 * β₂) * Real.sin (2 * β₂) *
      (Real.sin (2 * β₁) * Real.sin γ₂ * (fA γ₁ γ₂ β₁ D 1 ^ D).im +
        Real.sin (2 * β₁) ^ 2 * Real.cos γ₂ * (fA γ₁ γ₂ β₁ D 1 ^ D).re *
          (Real.sin γ₁ * Real.cos γ₁ ^ D) -
        qTerm D (Real.cos γ₁) (Real.sin γ₁) (Real.cos γ₂) (Real.sin γ₂) (Real.cos (2 * β₁))) +
    Real.sin (2 * β₂) ^ 2 * (2 * Real.sin (2 * β₁) * Real.sin γ₁ * (fA γ₁ γ₂ β₁ D 1 ^ D).re *
      muTerm D (Real.cos γ₁) (Real.sin γ₁) (Real.cos γ₂) (Real.sin γ₂) (Real.cos (2 * β₁))) := by
  unfold treeE qTerm muTerm fB
  simp only [one_mul, neg_mul, sub_neg_eq_add]
  ring

theorem convex_abs (c x y m : ℝ) (hc : |c| ≤ 1) (hx : |x| ≤ m) (hy : |y| ≤ m) :
    |((1 + c) * x + (1 - c) * y) / 2| ≤ m := by
  have h1 := abs_le.1 hc
  have hx' := abs_le.1 hx
  have hy' := abs_le.1 hy
  exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

theorem convex_abs' (c x y m : ℝ) (hc : |c| ≤ 1) (hx : |x| ≤ m) (hy : |y| ≤ m) :
    |((1 + c) * x - (1 - c) * y) / 2| ≤ m := by
  have := convex_abs c x (-y) m hc hx (by rwa [abs_neg])
  rwa [mul_neg, ← sub_eq_add_neg] at this

/-- `sin`-type bound. -/
theorem sc_le (D : ℕ) (hD : 0 < D) (r M b B : ℝ) (hDr : (D : ℝ) * r ^ 2 = 1) (hM : 0 ≤ M)
    (hMr : M ^ 2 * Real.exp 1 = r ^ 2) (h : b ^ 2 + B ^ 2 ≤ 1) : |b| * |B| ^ D ≤ M := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have h1 := mul_pow_le (b ^ 2) (B ^ 2) 1 D (sq_nonneg _) (by linarith) one_pos hD
  have h2 : 1 / (Real.exp 1 * 1 * D) = M ^ 2 := by
    rw [div_eq_iff (by positivity)]
    calc (1 : ℝ) = D * r ^ 2 := hDr.symm
      _ = _ := by rw [← hMr]; ring
  rw [h2] at h1
  apply abs_le_of_sq_le_sq' _ hM |>.2
  calc (|b| * |B| ^ D) ^ 2 = b ^ 2 * (B ^ 2) ^ D := by
        rw [mul_pow, sq_abs, ← pow_mul, mul_comm D 2, pow_mul, sq_abs]
    _ ≤ M ^ 2 := h1

/-- Spherical triangle inequality. -/
theorem sphere (cg₁ sg₁ cg₂ sg₂ c : ℝ) (h1 : sg₁ ^ 2 + cg₁ ^ 2 = 1) (h2 : sg₂ ^ 2 + cg₂ ^ 2 = 1)
    (hc : |c| ≤ 1) : (|sg₁| - |sg₂|) ^ 2 + (cg₁ * cg₂ - c * sg₁ * sg₂) ^ 2 ≤ 1 ∧
    |cg₁ * cg₂ - c * sg₁ * sg₂| ≤ |cg₁| * |cg₂| + |sg₁| * |sg₂| := by
  have hB : |cg₁ * cg₂ - c * sg₁ * sg₂| ≤ |cg₁| * |cg₂| + |sg₁| * |sg₂| := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul]
    have := mul_le_mul_of_nonneg_right hc (mul_nonneg (abs_nonneg sg₁) (abs_nonneg sg₂))
    nlinarith
  refine ⟨?_, hB⟩
  have a1 := sq_abs sg₁
  have a2 := sq_abs sg₂
  have a3 := sq_abs cg₁
  have a4 := sq_abs cg₂
  have hsq : (cg₁ * cg₂ - c * sg₁ * sg₂) ^ 2 ≤ (|cg₁| * |cg₂| + |sg₁| * |sg₂|) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hB 2
  set x := |sg₁|
  set y := |sg₂|
  set p := |cg₁|
  set q := |cg₂|
  have hx : 0 ≤ x := abs_nonneg _
  have hy : 0 ≤ y := abs_nonneg _
  have hpq : p * q + x * y ≤ 1 := by nlinarith [sq_nonneg (p - q), sq_nonneg (x - y)]
  have e : 1 - (x - y) ^ 2 - (p * q + x * y) ^ 2 = 2 * (x * y) * (1 - (p * q + x * y)) +
      (1 - x ^ 2) * (1 - y ^ 2) - p ^ 2 * q ^ 2 := by ring
  have e2 : (1 - x ^ 2) * (1 - y ^ 2) - p ^ 2 * q ^ 2 = 0 := by
    rw [a1, a2, a3, a4, show cg₁ ^ 2 = 1 - sg₁ ^ 2 by linarith, show cg₂ ^ 2 = 1 - sg₂ ^ 2 by linarith]
    ring
  have e3 := mul_nonneg (mul_nonneg hx hy) (sub_nonneg.2 hpq)
  nlinarith

theorem rot (cg₁ sg₁ cg₂ sg₂ c : ℝ) (h1 : sg₁ ^ 2 + cg₁ ^ 2 = 1) (h2 : sg₂ ^ 2 + cg₂ ^ 2 = 1)
    (hc : |c| ≤ 1) : (sg₂ * cg₁ + c * sg₁ * cg₂) ^ 2 + (cg₁ * cg₂ - c * sg₁ * sg₂) ^ 2 ≤ 1 := by
  have e : (sg₂ * cg₁ + c * sg₁ * cg₂) ^ 2 + (cg₁ * cg₂ - c * sg₁ * sg₂) ^ 2 =
      (cg₁ ^ 2 + c ^ 2 * sg₁ ^ 2) * (sg₂ ^ 2 + cg₂ ^ 2) := by ring
  rw [e, h2, mul_one]
  have : c ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hc
  nlinarith [sq_nonneg sg₁]

theorem abs_le_half (x A : ℝ) (hA : 0 ≤ A) (h : A ^ 2 ≤ 1 - x) : A ≤ 1 - x / 2 := by
  nlinarith [sq_nonneg (A - 1)]


/-- Scales: `r = D^{-1/2}`, `M = r/√e`. -/
structure Sc (D : ℕ) (r M : ℝ) : Prop where
  hD : 100 ≤ D
  hr : 0 < r
  hDr : (D : ℝ) * r ^ 2 = 1
  hM : 0 < M
  hMr : M ^ 2 * Real.exp 1 = r ^ 2

theorem Sc.pos {D : ℕ} {r M : ℝ} (h : Sc D r M) : 0 < D := by have := h.hD; omega

theorem Sc.D100 {D : ℕ} {r M : ℝ} (h : Sc D r M) : (100 : ℝ) ≤ D := by exact_mod_cast h.hD

theorem exp_lo : 2.718 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
theorem exp_hi : Real.exp 1 < 2.7183 := lt_trans Real.exp_one_lt_d9 (by norm_num)

theorem Sc.r_sq {D : ℕ} {r M : ℝ} (h : Sc D r M) : r ^ 2 ≤ 1 / 100 := by
  by_contra hc
  push Not at hc
  have h1 := h.hDr
  have h2 := h.D100
  have h3 : (100 : ℝ) * r ^ 2 ≤ D * r ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  linarith

theorem Sc.M_sq {D : ℕ} {r M : ℝ} (h : Sc D r M) : M ^ 2 ≤ r ^ 2 / 2.718 := by
  rw [le_div_iff₀ (by norm_num), ← h.hMr]
  exact mul_le_mul_of_nonneg_left exp_lo.le (sq_nonneg _)

theorem Sc.r_le {D : ℕ} {r M : ℝ} (h : Sc D r M) : r ≤ 1.65 * M := by
  have hM := h.hM
  apply abs_le_of_sq_le_sq' _ (by positivity) |>.2
  rw [← h.hMr]
  have := mul_le_mul_of_nonneg_left exp_hi.le (sq_nonneg M)
  nlinarith [sq_nonneg M]

theorem Sc.M_le {D : ℕ} {r M : ℝ} (h : Sc D r M) : M ≤ r := by
  apply abs_le_of_sq_le_sq' _ h.hr.le |>.2
  have := h.M_sq
  rw [le_div_iff₀ (by norm_num)] at this
  nlinarith [sq_nonneg M]

theorem Sc.sc {D : ℕ} {r M : ℝ} (h : Sc D r M) {b B : ℝ} (hb : b ^ 2 + B ^ 2 ≤ 1) :
    |b| * |B| ^ D ≤ M := sc_le D h.pos r M b B h.hDr h.hM.le h.hMr hb

theorem abs_le_one_of_sq {x y : ℝ} (h : x ^ 2 + y ^ 2 ≤ 1) : |y| ≤ 1 :=
  abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg x])

/-- Bounds on the complex factor. -/
theorem z_bounds {D : ℕ} {r M : ℝ} (h : Sc D r M) (cg₂ sg₂ s₁ κ : ℝ) (z : ℂ)
    (i2 : sg₂ ^ 2 + cg₂ ^ 2 = 1) (hs1 : |s₁| ≤ 1) (hκM : |κ| ≤ M)
    (hzn : z = (cg₂ : ℂ) + Complex.I * ((-(s₁ * sg₂ * κ) : ℝ) : ℂ)) :
    ‖z‖ ^ 2 ≤ 1 - 0.99 * |sg₂| ^ 2 ∧ ‖z‖ ≤ 1 ∧ |sg₂| * ‖z‖ ^ D ≤ 1.01 * M ∧
      |z.im| ≤ |sg₂| * |κ| := by
  have hM := h.hM
  have hT0 := abs_nonneg sg₂
  have hM2 : M ^ 2 ≤ 0.01 := by
    have h1 := h.M_sq
    have h2 := h.r_sq
    rw [le_div_iff₀ (by norm_num)] at h1
    nlinarith
  have h1 : |s₁ * sg₂ * κ| ≤ |sg₂| * |κ| := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hT0 hs1) (abs_nonneg _)
  have hz2 : ‖z‖ ^ 2 ≤ 1 - 0.99 * |sg₂| ^ 2 := by
    rw [hzn, normSq_base, neg_sq, sq_abs]
    have h2 : |s₁ * sg₂ * κ| ≤ |sg₂| * M := h1.trans (mul_le_mul_of_nonneg_left hκM hT0)
    have h3 := pow_le_pow_left₀ (abs_nonneg _) h2 2
    rw [sq_abs, mul_pow |sg₂|, sq_abs] at h3
    have h4 := mul_le_mul_of_nonneg_left hM2 (sq_nonneg sg₂)
    linarith
  have hz1 : ‖z‖ ≤ 1 := by
    apply abs_le_of_sq_le_sq' _ zero_le_one |>.2
    have := sq_nonneg |sg₂|
    linarith
  refine ⟨hz2, hz1, ?_, ?_⟩
  · have h2 := mul_pow_le (|sg₂| ^ 2) (‖z‖ ^ 2) 0.99 D (sq_nonneg _) hz2 (by norm_num) h.pos
    have h3 : 1 / (Real.exp 1 * 0.99 * D) = M ^ 2 / 0.99 := by
      have hD : (0 : ℝ) < D := by have := h.D100; linarith
      rw [div_eq_div_iff (by positivity) (by norm_num)]
      calc (1 : ℝ) * 0.99 = D * r ^ 2 * 0.99 := by rw [h.hDr]
        _ = _ := by rw [← h.hMr]; ring
    rw [h3] at h2
    apply abs_le_of_sq_le_sq' _ (by positivity) |>.2
    calc (|sg₂| * ‖z‖ ^ D) ^ 2 = |sg₂| ^ 2 * (‖z‖ ^ 2) ^ D := by
          rw [mul_pow, ← pow_mul, mul_comm D 2, pow_mul]
      _ ≤ M ^ 2 / 0.99 := h2
      _ ≤ _ := by rw [mul_pow, div_le_iff₀ (by norm_num)]; linarith [sq_nonneg M]
  · rw [hzn]
    simpa using h1

theorem q_bound {D : ℕ} {r M : ℝ} (h : Sc D r M) (cg₁ sg₁ cg₂ sg₂ c₁ : ℝ)
    (i1 : sg₁ ^ 2 + cg₁ ^ 2 = 1) (i2 : sg₂ ^ 2 + cg₂ ^ 2 = 1) (hc1 : |c₁| ≤ 1) :
    |qTerm D cg₁ sg₁ cg₂ sg₂ c₁| ≤ M := by
  have hc1' : |-c₁| ≤ 1 := by rwa [abs_neg]
  unfold qTerm
  apply convex_abs c₁ _ _ M hc1
  · rw [abs_mul, abs_pow]; exact h.sc (rot cg₁ sg₁ cg₂ sg₂ c₁ i1 i2 hc1)
  · rw [abs_mul, abs_pow]
    have := rot cg₁ sg₁ cg₂ sg₂ (-c₁) i1 i2 hc1'
    apply h.sc
    rw [show sg₂ * cg₁ - c₁ * sg₁ * cg₂ = sg₂ * cg₁ + -c₁ * sg₁ * cg₂ by ring,
      show cg₁ * cg₂ + c₁ * sg₁ * sg₂ = cg₁ * cg₂ - -c₁ * sg₁ * sg₂ by ring]
    exact this

theorem mu_bound (D : ℕ) (cg₁ sg₁ cg₂ sg₂ c₁ m : ℝ) (hc1 : |c₁| ≤ 1)
    (h : ∀ c : ℝ, |c| ≤ 1 → |cg₁ * cg₂ - c * sg₁ * sg₂| ^ D ≤ m) :
    |muTerm D cg₁ sg₁ cg₂ sg₂ c₁| ≤ m := by
  have hc1' : |-c₁| ≤ 1 := by rwa [abs_neg]
  unfold muTerm
  apply convex_abs' c₁ _ _ m hc1
  · rw [abs_pow]; exact h c₁ hc1
  · rw [abs_pow, show cg₁ * cg₂ + c₁ * sg₁ * sg₂ = cg₁ * cg₂ - -c₁ * sg₁ * sg₂ by ring]
    exact h _ hc1'

theorem mu_one (D : ℕ) (cg₁ sg₁ cg₂ sg₂ c₁ : ℝ)
    (i1 : sg₁ ^ 2 + cg₁ ^ 2 = 1) (i2 : sg₂ ^ 2 + cg₂ ^ 2 = 1) (hc1 : |c₁| ≤ 1) :
    |muTerm D cg₁ sg₁ cg₂ sg₂ c₁| ≤ 1 :=
  mu_bound D _ _ _ _ _ _ hc1 fun c hc =>
    pow_le_one₀ (abs_nonneg _) (abs_le_one_of_sq (rot cg₁ sg₁ cg₂ sg₂ c i1 i2 hc))

theorem smu_bound {D : ℕ} {r M : ℝ} (h : Sc D r M) (cg₁ sg₁ cg₂ sg₂ c₁ ab : ℝ)
    (i1 : sg₁ ^ 2 + cg₁ ^ 2 = 1) (i2 : sg₂ ^ 2 + cg₂ ^ 2 = 1) (hc1 : |c₁| ≤ 1) (hab : 0 ≤ ab) :
    |sg₁| * ab * |muTerm D cg₁ sg₁ cg₂ sg₂ c₁| ≤ |sg₂| * ab + M * ab := by
  by_cases h0 : |sg₁| * ab = 0
  · rw [h0, zero_mul]; have := h.hM.le; positivity
  have hpos : 0 < |sg₁| * ab := lt_of_le_of_ne (by positivity) (Ne.symm h0)
  rw [mul_comm, ← le_div_iff₀ hpos]
  apply mu_bound D _ _ _ _ _ _ hc1
  intro c hc
  rw [le_div_iff₀ hpos]
  have hsp := (sphere cg₁ sg₁ cg₂ sg₂ c i1 i2 hc).1
  have h1 := h.sc hsp
  have h2 : |cg₁ * cg₂ - c * sg₁ * sg₂| ^ D ≤ 1 := pow_le_one₀ (abs_nonneg _) (abs_le_one_of_sq hsp)
  have h3 : 0 ≤ |cg₁ * cg₂ - c * sg₁ * sg₂| ^ D := pow_nonneg (abs_nonneg _) _
  set B := |cg₁ * cg₂ - c * sg₁ * sg₂| ^ D
  set w := abs (|sg₁| - |sg₂|) with hw
  have h4 : |sg₁| ≤ |sg₂| + w := by linarith [le_abs_self (|sg₁| - |sg₂|)]
  calc B * (|sg₁| * ab) ≤ B * ((|sg₂| + w) * ab) := by gcongr
    _ = |sg₂| * ab * B + (w * B) * ab := by ring
    _ ≤ |sg₂| * ab * 1 + M * ab := by gcongr
    _ = _ := by ring

theorem t4_bound (s₁ sg₁ α μ ab : ℝ) (hα : |α| ≤ ab) :
    |2 * s₁ * sg₁ * α * μ| ≤ 2 * |s₁| * (|sg₁| * ab * |μ|) := by
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_two]
  calc 2 * |s₁| * |sg₁| * |α| * |μ| ≤ 2 * |s₁| * |sg₁| * ab * |μ| := by gcongr
    _ = _ := by ring

theorem t2_bound (s₁ sg₂ cg₂ α α' κ Q ab : ℝ) (hα : |α| ≤ ab) (hs1 : |s₁| ≤ 1) (hcg2 : |cg₂| ≤ 1) :
    |s₁ * sg₂ * α' + s₁ ^ 2 * cg₂ * α * κ - Q| ≤
      |s₁| * (|sg₂| * |α'|) + |s₁| * (ab * |κ|) + |Q| := by
  have h2a : |s₁ * sg₂ * α'| ≤ |s₁| * (|sg₂| * |α'|) := by
    rw [abs_mul, abs_mul, mul_assoc]
  have hab : 0 ≤ ab := (abs_nonneg _).trans hα
  have h2b : |s₁ ^ 2 * cg₂ * α * κ| ≤ |s₁| * (ab * |κ|) := by
    rw [abs_mul, abs_mul, abs_mul, abs_pow]
    calc |s₁| ^ 2 * |cg₂| * |α| * |κ| ≤ |s₁| ^ 2 * 1 * ab * |κ| := by gcongr
      _ = (|s₁| * |s₁|) * (ab * |κ|) := by ring
      _ ≤ (|s₁| * 1) * (ab * |κ|) := by gcongr
      _ = _ := by ring
  exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h2a h2b)) le_rfl)

theorem t1_bound (c₁ s₁ κ : ℝ) (j1 : s₁ ^ 2 + c₁ ^ 2 = 1) : |-(2 * c₁ * s₁ * κ)| ≤ |κ| := by
  have hcs : |2 * c₁ * s₁| ≤ 1 := abs_le.2
    ⟨by nlinarith [sq_nonneg (c₁ + s₁)], by nlinarith [sq_nonneg (c₁ - s₁)]⟩
  rw [abs_neg, abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hcs

/-- (a) `s₁` small. -/
theorem nd_a (M s₁ c₁ c₂ s₂ sg₁ sg₂ cg₂ κ α α' ab Q μ : ℝ) (hM : 0 < M)
    (j2 : s₂ ^ 2 + c₂ ^ 2 = 1) (hc1 : |c₁| ≤ 1)
    (hcg2 : |cg₂| ≤ 1) (hα : |α| ≤ ab) (hα' : |α'| ≤ ab) (hab : 0 ≤ ab) (hab1 : ab ≤ 1)
    (hκM : |κ| ≤ M) (hTab : |sg₂| * ab ≤ 1.01 * M) (hQ : |Q| ≤ M)
    (hSμ : |sg₁| * ab * |μ| ≤ |sg₂| * ab + M * ab) (ha : |s₁| ≤ 1 / 200) :
    -(c₂ ^ 2 * -(2 * c₁ * s₁ * κ) + 2 * c₂ * s₂ * (s₁ * sg₂ * α' + s₁ ^ 2 * cg₂ * α * κ - Q) +
      s₂ ^ 2 * (2 * s₁ * sg₁ * α * μ)) ≤ 1.15 * M := by
  have hT1s : |-(2 * c₁ * s₁ * κ)| ≤ 2 * |s₁| * M := by
    rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_two]
    calc 2 * |c₁| * |s₁| * |κ| ≤ 2 * 1 * |s₁| * M := by gcongr
      _ = _ := by ring
  refine (combine c₂ s₂ _ _ _ _ _ _ j2 hT1s
    (t2_bound s₁ sg₂ cg₂ α α' κ Q ab hα (by linarith) hcg2) (t4_bound s₁ sg₁ α μ ab hα)).trans ?_
  have e1 : |sg₂| * |α'| ≤ 1.01 * M := (mul_le_mul_of_nonneg_left hα' (abs_nonneg _)).trans hTab
  have e2 : ab * |κ| ≤ M := (mul_le_of_le_one_left (abs_nonneg _) hab1).trans hκM
  have e3 : |sg₁| * ab * |μ| ≤ 2.01 * M := by
    have : M * ab ≤ M := mul_le_of_le_one_right hM.le hab1
    linarith
  have hs0 := abs_nonneg s₁
  have f1 : |s₁| * (|sg₂| * |α'|) ≤ 1 / 200 * (1.01 * M) :=
    mul_le_mul ha e1 (by positivity) (by norm_num)
  have f2 : |s₁| * (ab * |κ|) ≤ 1 / 200 * M := mul_le_mul ha e2 (by positivity) (by norm_num)
  have f3 : |s₁| * (|sg₁| * ab * |μ|) ≤ 1 / 200 * (2.01 * M) :=
    mul_le_mul ha e3 (by positivity) (by norm_num)
  have f4 : |s₁| * M ≤ 1 / 200 * M := mul_le_mul_of_nonneg_right ha hM.le
  linarith

/-- (b) `γ₁` small. -/
theorem nd_b {D : ℕ} {r M : ℝ} (h : Sc D r M) (s₁ c₁ c₂ s₂ sg₁ sg₂ cg₂ κ Q μ : ℝ) (z : ℂ)
    (j1 : s₁ ^ 2 + c₁ ^ 2 = 1) (j2 : s₂ ^ 2 + c₂ ^ 2 = 1) (hs1 : |s₁| ≤ 1) (hcg2 : |cg₂| ≤ 1)
    (hz2 : ‖z‖ ^ 2 ≤ 1 - 0.99 * |sg₂| ^ 2) (hz1 : ‖z‖ ≤ 1) (hzim : |z.im| ≤ |sg₂| * |κ|)
    (hκS : |κ| ≤ |sg₁|) (hQ : |Q| ≤ M) (hμ : |μ| ≤ 1) (hb : |sg₁| ≤ r / 200) :
    -(c₂ ^ 2 * -(2 * c₁ * s₁ * κ) + 2 * c₂ * s₂ * (s₁ * sg₂ * (z ^ D).im +
      s₁ ^ 2 * cg₂ * (z ^ D).re * κ - Q) + s₂ ^ 2 * (2 * s₁ * sg₁ * (z ^ D).re * μ)) ≤ 1.15 * M := by
  have hz0 := norm_nonneg z
  set ab := ‖z‖ ^ D with habd
  have hab0 : 0 ≤ ab := pow_nonneg hz0 _
  have hab1 : ab ≤ 1 := pow_le_one₀ hz0 hz1
  have hα : |(z ^ D).re| ≤ ab := by rw [habd, ← norm_pow]; exact Complex.abs_re_le_norm _
  refine (combine c₂ s₂ _ _ _ _ _ _ j2 (t1_bound c₁ s₁ κ j1)
    (t2_bound s₁ sg₂ cg₂ _ _ κ Q ab hα hs1 hcg2) (t4_bound s₁ sg₁ _ μ ab hα)).trans ?_
  have hM := h.hM
  have hrM := h.r_le
  have hSM : |sg₁| ≤ 0.00825 * M := by linarith
  have hS0 := abs_nonneg sg₁
  have hT0 := abs_nonneg sg₂
  have hD := h.D100
  have e1 : |sg₂| * |(z ^ D).im| ≤ |sg₁| := by
    have h1 := abs_im_pow z D
    have hn := abs_le_half (0.99 * |sg₂| ^ 2) ‖z‖ hz0 hz2
    have h3 := mul_pow_le (|sg₂| ^ 2) ‖z‖ 0.495 (D - 1) hz0 (by linarith) (by norm_num)
      (by have := h.hD; omega)
    have hcast : ((D - 1 : ℕ) : ℝ) = D - 1 := by
      rw [Nat.cast_sub h.pos]; norm_num
    rw [hcast] at h3
    have h4 : 1 / (Real.exp 1 * 0.495 * (D - 1 : ℝ)) ≤ 1 / D := by
      apply one_div_le_one_div_of_le (by linarith)
      have := mul_le_mul_of_nonneg_right exp_lo.le (show (0 : ℝ) ≤ 0.495 * (D - 1) by linarith)
      linarith
    have h5 : |sg₂| ^ 2 * ‖z‖ ^ (D - 1) ≤ 1 / D := h3.trans h4
    have hDp : (0 : ℝ) < D := by linarith
    calc |sg₂| * |(z ^ D).im| ≤ |sg₂| * (D * |z.im| * ‖z‖ ^ (D - 1)) :=
          mul_le_mul_of_nonneg_left h1 hT0
      _ ≤ |sg₂| * (D * (|sg₂| * |κ|) * ‖z‖ ^ (D - 1)) := by gcongr
      _ = D * |κ| * (|sg₂| ^ 2 * ‖z‖ ^ (D - 1)) := by ring
      _ ≤ D * |κ| * (1 / D) := by gcongr
      _ = |κ| := by field_simp
      _ ≤ |sg₁| := hκS
  have e2 : ab * |κ| ≤ |sg₁| := (mul_le_of_le_one_left (abs_nonneg _) hab1).trans hκS
  have e3 : |sg₁| * ab * |μ| ≤ |sg₁| := by
    calc |sg₁| * ab * |μ| ≤ |sg₁| * 1 * 1 := by gcongr
      _ = |sg₁| := by ring
  have f1 : |s₁| * (|sg₂| * |(z ^ D).im|) ≤ |sg₁| :=
    (mul_le_of_le_one_left (by positivity) hs1).trans e1
  have f2 : |s₁| * (ab * |κ|) ≤ |sg₁| := (mul_le_of_le_one_left (by positivity) hs1).trans e2
  have f3 : |s₁| * (|sg₁| * ab * |μ|) ≤ |sg₁| := (mul_le_of_le_one_left (by positivity) hs1).trans e3
  linarith

end ND2
end LargeLoop

open Finset
namespace LargeLoop

section ND3

theorem DT_bound {D : ℕ} {r M : ℝ} (h : Sc D r M) {T : ℝ} (hT0 : 0 ≤ T) (hc : T ≤ r / 200) :
    (D : ℝ) * T ^ 2 ≤ 0.01 := by
  have h1 : T ^ 2 ≤ (r / 200) ^ 2 := pow_le_pow_left₀ hT0 hc 2
  calc (D : ℝ) * T ^ 2 ≤ D * (r / 200) ^ 2 := by gcongr
    _ = (D * r ^ 2) / 40000 := by ring
    _ ≤ 0.01 := by rw [h.hDr]; norm_num

theorem bw_bound {D : ℕ} {r M : ℝ} (h : Sc D r M) (cg₁ sg₁ cg₂ sg₂ B : ℝ)
    (i1 : sg₁ ^ 2 + cg₁ ^ 2 = 1) (hcg2 : |cg₂| ≤ 1) (hc : |sg₂| ≤ r / 200)
    (hB1 : |B - cg₁ * cg₂| ≤ |sg₁| * |sg₂|) (hB2 : (|sg₁| - |sg₂|) ^ 2 + B ^ 2 ≤ 1) :
    |sg₁ * (B ^ D - (cg₁ * cg₂) ^ D)| ≤ 2.4 * |sg₂| := by
  have hTT := DT_bound h (abs_nonneg sg₂) hc
  have hD := h.D100
  have hSq : |sg₁| ^ 2 + cg₁ ^ 2 = 1 := by rw [sq_abs]; exact i1
  have hS0 := abs_nonneg sg₁
  have hT0 := abs_nonneg sg₂
  set S := |sg₁|
  set T := |sg₂|
  have hBa : |B| ≤ 1 := abs_le_one_of_sq hB2
  have hcast : ((D - 1 : ℕ) : ℝ) = D - 1 := by
    rw [Nat.cast_sub h.pos]; norm_num
  have hD1 : 0 < D - 1 := by have := h.hD; omega
  have hDpos : (0 : ℝ) < D := by linarith
  have hlim : 1 / (Real.exp 1 * (1 / 2) * ((D - 1 : ℕ) : ℝ)) ≤ 0.75 / D := by
    have hpos : (0 : ℝ) < D - 1 := by linarith
    rw [hcast, div_le_div_iff₀ (by positivity) hDpos]
    have := mul_le_mul_of_nonneg_right exp_lo.le hpos.le
    linarith
  have g1 : S ^ 2 * |cg₁ * cg₂| ^ (D - 1) ≤ 0.75 / D := by
    have h1 : |cg₁ * cg₂| ≤ 1 - 1 / 2 * S ^ 2 := by
      have h2 := abs_le_half (S ^ 2) |cg₁| (abs_nonneg _) (by rw [sq_abs]; linarith)
      rw [abs_mul]
      have h3 := mul_le_of_le_one_right (abs_nonneg cg₁) hcg2
      linarith
    exact (mul_pow_le (S ^ 2) _ (1 / 2) (D - 1) (abs_nonneg _) h1 (by norm_num) hD1).trans hlim
  have g2 : (S - T) ^ 2 * |B| ^ (D - 1) ≤ 0.75 / D := by
    have h1 := abs_le_half ((S - T) ^ 2) |B| (abs_nonneg _) (by rw [sq_abs]; linarith)
    exact (mul_pow_le ((S - T) ^ 2) _ (1 / 2) (D - 1) (abs_nonneg _) (by linarith) (by norm_num)
      hD1).trans hlim
  have g3 : S ^ 2 * |B| ^ (D - 1) ≤ 1.5 / D + 2 * T ^ 2 := by
    have h1 : |B| ^ (D - 1) ≤ 1 := pow_le_one₀ (abs_nonneg _) hBa
    have h0 : 0 ≤ |B| ^ (D - 1) := pow_nonneg (abs_nonneg _) _
    have h2 : S ^ 2 ≤ 2 * (S - T) ^ 2 + 2 * T ^ 2 := by
      have := sq_nonneg (S - 2 * T)
      linarith
    calc S ^ 2 * |B| ^ (D - 1) ≤ (2 * (S - T) ^ 2 + 2 * T ^ 2) * |B| ^ (D - 1) :=
          mul_le_mul_of_nonneg_right h2 h0
      _ = 2 * ((S - T) ^ 2 * |B| ^ (D - 1)) + 2 * T ^ 2 * |B| ^ (D - 1) := by ring
      _ ≤ 2 * (0.75 / D) + 2 * T ^ 2 * 1 := by gcongr
      _ = _ := by ring
  have h1 := abs_pow_sub B (cg₁ * cg₂) D
  rw [abs_mul]
  calc S * |B ^ D - (cg₁ * cg₂) ^ D|
      ≤ S * (D * |B - cg₁ * cg₂| * (|B| ^ (D - 1) + |cg₁ * cg₂| ^ (D - 1))) :=
        mul_le_mul_of_nonneg_left h1 hS0
    _ ≤ S * (D * (S * T) * (|B| ^ (D - 1) + |cg₁ * cg₂| ^ (D - 1))) := by gcongr
    _ = D * T * (S ^ 2 * |B| ^ (D - 1) + S ^ 2 * |cg₁ * cg₂| ^ (D - 1)) := by ring
    _ ≤ D * T * ((1.5 / D + 2 * T ^ 2) + 0.75 / D) := by gcongr
    _ = T * (2.25 + 2 * (D * T ^ 2)) := by field_simp; ring
    _ ≤ T * (2.25 + 2 * 0.01) := by gcongr
    _ ≤ _ := by linarith

theorem dB_bound (cg₁ sg₁ cg₂ sg₂ c : ℝ) (hc : |c| ≤ 1) :
    |cg₁ * cg₂ - c * sg₁ * sg₂ - cg₁ * cg₂| ≤ |sg₁| * |sg₂| := by
  rw [show cg₁ * cg₂ - c * sg₁ * sg₂ - cg₁ * cg₂ = -(c * sg₁ * sg₂) by ring, abs_neg, abs_mul, abs_mul]
  calc |c| * |sg₁| * |sg₂| ≤ 1 * |sg₁| * |sg₂| := by gcongr
    _ = _ := by ring

theorem q_c {D : ℕ} {r M : ℝ} (h : Sc D r M) (cg₁ sg₁ cg₂ sg₂ c₁ : ℝ)
    (i1 : sg₁ ^ 2 + cg₁ ^ 2 = 1) (i2 : sg₂ ^ 2 + cg₂ ^ 2 = 1) (hc1 : |c₁| ≤ 1)
    (hcg1 : |cg₁| ≤ 1) (hcg2 : |cg₂| ≤ 1) (hc : |sg₂| ≤ r / 200) :
    |qTerm D cg₁ sg₁ cg₂ sg₂ c₁ - c₁ ^ 2 * cg₂ * ((sg₁ * cg₁ ^ D) * cg₂ ^ D)| ≤ 3.4 * |sg₂| ∧
    |sg₁ * muTerm D cg₁ sg₁ cg₂ sg₂ c₁ - c₁ * ((sg₁ * cg₁ ^ D) * cg₂ ^ D)| ≤ 2.4 * |sg₂| := by
  have hc1' : |-c₁| ≤ 1 := by rwa [abs_neg]
  have hT0 := abs_nonneg sg₂
  have key : ∀ c : ℝ, |c| ≤ 1 →
      |sg₁ * ((cg₁ * cg₂ - c * sg₁ * sg₂) ^ D - (cg₁ * cg₂) ^ D)| ≤ 2.4 * |sg₂| := fun c hcc =>
    bw_bound h cg₁ sg₁ cg₂ sg₂ _ i1 hcg2 hc (dB_bound cg₁ sg₁ cg₂ sg₂ c hcc)
      (sphere cg₁ sg₁ cg₂ sg₂ c i1 i2 hcc).1
  have hp := key c₁ hc1
  have hm := key (-c₁) hc1'
  rw [show cg₁ * cg₂ - -c₁ * sg₁ * sg₂ = cg₁ * cg₂ + c₁ * sg₁ * sg₂ by ring] at hm
  have hwκ : sg₁ * (cg₁ * cg₂) ^ D = (sg₁ * cg₁ ^ D) * cg₂ ^ D := by rw [mul_pow]; ring
  have hBp1 : |cg₁ * cg₂ - c₁ * sg₁ * sg₂| ≤ 1 := abs_le_one_of_sq (rot cg₁ sg₁ cg₂ sg₂ c₁ i1 i2 hc1)
  have hBm1 : |cg₁ * cg₂ + c₁ * sg₁ * sg₂| ≤ 1 := by
    have := abs_le_one_of_sq (rot cg₁ sg₁ cg₂ sg₂ (-c₁) i1 i2 hc1')
    rwa [show cg₁ * cg₂ - -c₁ * sg₁ * sg₂ = cg₁ * cg₂ + c₁ * sg₁ * sg₂ by ring] at this
  rw [← hwκ]
  unfold qTerm muTerm
  set Bp := cg₁ * cg₂ - c₁ * sg₁ * sg₂
  set Bm := cg₁ * cg₂ + c₁ * sg₁ * sg₂
  set w := (cg₁ * cg₂) ^ D
  constructor
  · have e : ((1 + c₁) * ((sg₂ * cg₁ + c₁ * sg₁ * cg₂) * Bp ^ D) +
          (1 - c₁) * ((sg₂ * cg₁ - c₁ * sg₁ * cg₂) * Bm ^ D)) / 2 - c₁ ^ 2 * cg₂ * (sg₁ * w) =
        ((1 + c₁) * (sg₂ * cg₁ * Bp ^ D) + (1 - c₁) * (sg₂ * cg₁ * Bm ^ D)) / 2 +
        ((1 + c₁) * (c₁ * cg₂ * (sg₁ * (Bp ^ D - w))) +
          (1 - c₁) * (-(c₁ * cg₂ * (sg₁ * (Bm ^ D - w))))) / 2 := by ring
    rw [e, show (3.4 : ℝ) * |sg₂| = |sg₂| + 2.4 * |sg₂| by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · have key : ∀ B : ℝ, |B| ≤ 1 → |sg₂ * cg₁ * B ^ D| ≤ |sg₂| := by
        intro B hB
        rw [abs_mul, abs_mul, abs_pow]
        have hB' : |B| ^ D ≤ 1 := pow_le_one₀ (abs_nonneg _) hB
        calc |sg₂| * |cg₁| * |B| ^ D ≤ |sg₂| * 1 * 1 := by gcongr
          _ = |sg₂| := by ring
      exact convex_abs c₁ _ _ _ hc1 (key Bp hBp1) (key Bm hBm1)
    · have key : ∀ x : ℝ, |x| ≤ 2.4 * |sg₂| → |c₁ * cg₂ * x| ≤ 2.4 * |sg₂| := by
        intro x hx
        rw [abs_mul, abs_mul]
        calc |c₁| * |cg₂| * |x| ≤ 1 * 1 * (2.4 * |sg₂|) := by gcongr
          _ = _ := by ring
      exact convex_abs c₁ _ _ _ hc1 (key _ hp) (by rw [abs_neg]; exact key _ hm)
  · have e : sg₁ * (((1 + c₁) * Bp ^ D - (1 - c₁) * Bm ^ D) / 2) - c₁ * (sg₁ * w) =
        ((1 + c₁) * (sg₁ * (Bp ^ D - w)) - (1 - c₁) * (sg₁ * (Bm ^ D - w))) / 2 := by ring
    rw [e]
    exact convex_abs' c₁ _ _ _ hc1 hp hm

theorem alpha_c {D : ℕ} {r M : ℝ} (h : Sc D r M) (cg₂ sg₂ s₁ κ : ℝ) (z : ℂ) (hcg2 : |cg₂| ≤ 1)
    (hs1 : |s₁| ≤ 1) (hκM : |κ| ≤ M) (hz1 : ‖z‖ ≤ 1)
    (hzn : z = (cg₂ : ℂ) + Complex.I * ((-(s₁ * sg₂ * κ) : ℝ) : ℂ)) (hc : |sg₂| ≤ r / 200) :
    |(z ^ D).re - cg₂ ^ D| ≤ 0.005 := by
  have h1 := norm_pow_sub z (cg₂ : ℂ) hz1 (by rw [Complex.norm_real]; exact hcg2) D
  have e : z - (cg₂ : ℂ) = Complex.I * ((-(s₁ * sg₂ * κ) : ℝ) : ℂ) := by rw [hzn]; ring
  have hM := h.hM
  have hr := h.hr
  have hMr := h.M_le
  have e2 : ‖z - (cg₂ : ℂ)‖ ≤ |sg₂| * M := by
    rw [e, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg,
      abs_mul, abs_mul]
    calc |s₁| * |sg₂| * |κ| ≤ 1 * |sg₂| * M := by gcongr
      _ = _ := by ring
  have e3 : |(z ^ D).re - cg₂ ^ D| ≤ ‖z ^ D - (cg₂ : ℂ) ^ D‖ := by
    have : (z ^ D).re - cg₂ ^ D = (z ^ D - (cg₂ : ℂ) ^ D).re := by
      rw [Complex.sub_re, ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [this]; exact Complex.abs_re_le_norm _
  calc _ ≤ D * ‖z - (cg₂ : ℂ)‖ := e3.trans h1
    _ ≤ D * (|sg₂| * M) := by gcongr
    _ ≤ D * (r / 200 * r) := by gcongr
    _ = (D * r ^ 2) / 200 := by ring
    _ = 0.005 := by rw [h.hDr]; norm_num

/-- The main term in case (c) is a rotated one-layer form. -/
theorem main_c (c₁ s₁ c₂ s₂ κ cD cg₂ M E2 E4 : ℝ) (hM : 0 < M) (j1 : s₁ ^ 2 + c₁ ^ 2 = 1)
    (j2 : s₂ ^ 2 + c₂ ^ 2 = 1) (hκM : |κ| ≤ M) (hcD1 : cD ^ 2 ≤ 1) (hcD2 : 1 - cD ^ 2 ≤ 0.01)
    (hcg2 : cg₂ ^ 2 ≤ 1)
    (hE2 : |E2 - (s₁ ^ 2 - c₁ ^ 2) * (κ * (cD * cg₂))| ≤ 0.042 * M)
    (hE4 : |E4 - 2 * s₁ * c₁ * (κ * cD ^ 2)| ≤ 0.045 * M) :
    -(c₂ ^ 2 * -(2 * c₁ * s₁ * κ) + 2 * c₂ * s₂ * E2 + s₂ ^ 2 * E4) ≤ 1.15 * M := by
  set y := cD * cg₂ with hy
  have hy1 : y ^ 2 ≤ 1 := by
    rw [hy, mul_pow]
    exact mul_le_one₀ hcD1 (sq_nonneg _) hcg2
  set p := 2 * c₁ * s₁ with hp'
  set q := s₁ ^ 2 - c₁ ^ 2 with hq'
  have hpq : p ^ 2 + q ^ 2 = 1 := by
    rw [hp', hq']
    have : (2 * c₁ * s₁) ^ 2 + (s₁ ^ 2 - c₁ ^ 2) ^ 2 = (s₁ ^ 2 + c₁ ^ 2) ^ 2 := by ring
    rw [this, j1]; norm_num
  set C := c₂ ^ 2 - s₂ ^ 2 with hC
  set Z := 2 * c₂ * s₂ with hZ
  have hCZ : C ^ 2 + Z ^ 2 = 1 := by
    rw [hC, hZ]
    have : (c₂ ^ 2 - s₂ ^ 2) ^ 2 + (2 * c₂ * s₂) ^ 2 = (s₂ ^ 2 + c₂ ^ 2) ^ 2 := by ring
    rw [this, j2]; norm_num
  have hZ1 : |Z| ≤ 1 := abs_le_one_of_sq hCZ.le
  have hp1 : |p| ≤ 1 := abs_le_one_of_sq (x := q) (by linarith)
  have hbr : |p * C - Z * (q * y)| ≤ 1 := by
    have h1 : (p * C - Z * (q * y)) ^ 2 ≤ (p ^ 2 + (q * y) ^ 2) * (C ^ 2 + Z ^ 2) := by
      have e : (p ^ 2 + (q * y) ^ 2) * (C ^ 2 + Z ^ 2) =
          (p * C - Z * (q * y)) ^ 2 + (p * Z + (q * y) * C) ^ 2 := by ring
      rw [e]; linarith [sq_nonneg (p * Z + (q * y) * C)]
    have h2 : (q * y) ^ 2 ≤ q ^ 2 := by
      rw [mul_pow]; exact mul_le_of_le_one_right (sq_nonneg _) hy1
    rw [hCZ, mul_one] at h1
    exact abs_le_one_of_sq (x := 0) (by linarith)
  have hs2 : s₂ ^ 2 ≤ 1 := by linarith [sq_nonneg c₂]
  have hid : -(c₂ ^ 2 * -(p * κ) + Z * E2 + s₂ ^ 2 * E4) =
      κ * (p * C - Z * (q * y)) + s₂ ^ 2 * (p * κ * (1 - cD ^ 2)) -
        Z * (E2 - q * (κ * y)) - s₂ ^ 2 * (E4 - 2 * s₁ * c₁ * (κ * cD ^ 2)) := by
    rw [hp', hC]; ring
  rw [hid]
  have k1 : κ * (p * C - Z * (q * y)) ≤ M := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    calc |κ| * |p * C - Z * (q * y)| ≤ M * 1 := by gcongr
      _ = M := mul_one M
  have k2 : s₂ ^ 2 * (p * κ * (1 - cD ^ 2)) ≤ 0.01 * M := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg s₂),
      abs_of_nonneg (sub_nonneg.2 hcD1)]
    have : 0 ≤ 1 - cD ^ 2 := sub_nonneg.2 hcD1
    calc s₂ ^ 2 * (|p| * |κ| * (1 - cD ^ 2)) ≤ 1 * (1 * M * 0.01) := by gcongr
      _ = _ := by ring
  have k3 : -(Z * (E2 - q * (κ * y))) ≤ 0.042 * M := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    calc |Z| * |E2 - q * (κ * y)| ≤ 1 * (0.042 * M) := by gcongr
      _ = _ := by ring
  have k4 : -(s₂ ^ 2 * (E4 - 2 * s₁ * c₁ * (κ * cD ^ 2))) ≤ 0.045 * M := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul, abs_of_nonneg (sq_nonneg s₂)]
    calc s₂ ^ 2 * |E4 - 2 * s₁ * c₁ * (κ * cD ^ 2)| ≤ 1 * (0.045 * M) := by gcongr
      _ = _ := by ring
  linarith

/-- (c) `γ₂` small. -/
theorem nd_c {D : ℕ} {r M : ℝ} (h : Sc D r M) (s₁ c₁ c₂ s₂ sg₁ sg₂ cg₁ cg₂ Q μ : ℝ) (z : ℂ)
    (j1 : s₁ ^ 2 + c₁ ^ 2 = 1) (j2 : s₂ ^ 2 + c₂ ^ 2 = 1) (i2 : sg₂ ^ 2 + cg₂ ^ 2 = 1)
    (hs1 : |s₁| ≤ 1) (hcg2 : |cg₂| ≤ 1) (hκM : |sg₁ * cg₁ ^ D| ≤ M) (hz1 : ‖z‖ ≤ 1)
    (hzn : z = (cg₂ : ℂ) + Complex.I * ((-(s₁ * sg₂ * (sg₁ * cg₁ ^ D)) : ℝ) : ℂ))
    (hQ : |Q - c₁ ^ 2 * cg₂ * ((sg₁ * cg₁ ^ D) * cg₂ ^ D)| ≤ 3.4 * |sg₂|)
    (hμ : |sg₁ * μ - c₁ * ((sg₁ * cg₁ ^ D) * cg₂ ^ D)| ≤ 2.4 * |sg₂|) (hc : |sg₂| ≤ r / 200) :
    -(c₂ ^ 2 * -(2 * c₁ * s₁ * (sg₁ * cg₁ ^ D)) + 2 * c₂ * s₂ * (s₁ * sg₂ * (z ^ D).im +
      s₁ ^ 2 * cg₂ * (z ^ D).re * (sg₁ * cg₁ ^ D) - Q) +
      s₂ ^ 2 * (2 * s₁ * sg₁ * (z ^ D).re * μ)) ≤ 1.15 * M := by
  have hαc := alpha_c h cg₂ sg₂ s₁ _ z hcg2 hs1 hκM hz1 hzn hc
  have hM := h.hM
  have hTM : |sg₂| ≤ 0.00825 * M := by have := h.r_le; linarith
  have hT0 := abs_nonneg sg₂
  have hn : ‖z ^ D‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz1
  have hα1 : |(z ^ D).re| ≤ 1 := (Complex.abs_re_le_norm _).trans hn
  have hα'1 : |(z ^ D).im| ≤ 1 := (Complex.abs_im_le_norm _).trans hn
  set α := (z ^ D).re
  set α' := (z ^ D).im
  set κ := sg₁ * cg₁ ^ D
  set cD := cg₂ ^ D with hcD
  have hcD1 : |cD| ≤ 1 := by rw [hcD, abs_pow]; exact pow_le_one₀ (abs_nonneg _) hcg2
  have hcg2' : cg₂ ^ 2 ≤ 1 := by linarith [sq_nonneg sg₂]
  apply main_c c₁ s₁ c₂ s₂ κ cD cg₂ M _ _ hM j1 j2 hκM
  · rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hcD1
  · have hT2 : sg₂ ^ 2 ≤ 1 := by linarith [sq_nonneg cg₂]
    have h1 := one_add_mul_le_pow (a := -sg₂ ^ 2) (by linarith) D
    have e : cD ^ 2 = (1 + -sg₂ ^ 2) ^ D := by
      rw [hcD, ← pow_mul, mul_comm D 2, pow_mul, show cg₂ ^ 2 = 1 + -sg₂ ^ 2 by linarith]
    rw [e]
    have h2 := DT_bound h hT0 hc
    rw [sq_abs] at h2
    linarith
  · exact hcg2'
  · have e : s₁ * sg₂ * α' + s₁ ^ 2 * cg₂ * α * κ - Q - (s₁ ^ 2 - c₁ ^ 2) * (κ * (cD * cg₂)) =
        s₁ * sg₂ * α' + s₁ ^ 2 * cg₂ * κ * (α - cD) - (Q - c₁ ^ 2 * cg₂ * (κ * cD)) := by ring
    rw [e]
    have g1 : |s₁ * sg₂ * α'| ≤ |sg₂| := by
      rw [abs_mul, abs_mul]
      calc |s₁| * |sg₂| * |α'| ≤ 1 * |sg₂| * 1 := by gcongr
        _ = |sg₂| := by ring
    have g2 : |s₁ ^ 2 * cg₂ * κ * (α - cD)| ≤ 0.005 * M := by
      rw [abs_mul, abs_mul, abs_mul, abs_pow]
      calc |s₁| ^ 2 * |cg₂| * |κ| * |α - cD| ≤ 1 ^ 2 * 1 * M * 0.005 := by gcongr
        _ = _ := by ring
    calc _ ≤ |s₁ * sg₂ * α' + s₁ ^ 2 * cg₂ * κ * (α - cD)| + |Q - c₁ ^ 2 * cg₂ * (κ * cD)| :=
          abs_sub _ _
      _ ≤ (|sg₂| + 0.005 * M) + 3.4 * |sg₂| :=
          add_le_add ((abs_add_le _ _).trans (add_le_add g1 g2)) hQ
      _ ≤ _ := by linarith
  · have e : 2 * s₁ * sg₁ * α * μ - 2 * s₁ * c₁ * (κ * cD ^ 2) =
        (2 * c₁ * s₁) * (κ * cD * (α - cD)) + 2 * s₁ * α * (sg₁ * μ - c₁ * (κ * cD)) := by ring
    rw [e]
    have hcs : |2 * c₁ * s₁| ≤ 1 := abs_le.2
      ⟨by linarith [sq_nonneg (c₁ + s₁), show (c₁ + s₁) ^ 2 = (s₁ ^ 2 + c₁ ^ 2) + 2 * c₁ * s₁ by ring],
       by linarith [sq_nonneg (c₁ - s₁), show (c₁ - s₁) ^ 2 = (s₁ ^ 2 + c₁ ^ 2) - 2 * c₁ * s₁ by ring]⟩
    have g1 : |(2 * c₁ * s₁) * (κ * cD * (α - cD))| ≤ 0.005 * M := by
      rw [abs_mul, abs_mul (κ * cD), abs_mul κ cD]
      calc |2 * c₁ * s₁| * (|κ| * |cD| * |α - cD|) ≤ 1 * (M * 1 * 0.005) := by gcongr
        _ = _ := by ring
    have g2 : |2 * s₁ * α * (sg₁ * μ - c₁ * (κ * cD))| ≤ 4.8 * |sg₂| := by
      rw [abs_mul, abs_mul, abs_mul, abs_two]
      calc 2 * |s₁| * |α| * |sg₁ * μ - c₁ * (κ * cD)| ≤ 2 * 1 * 1 * (2.4 * |sg₂|) := by gcongr
        _ = _ := by ring
    calc _ ≤ 0.005 * M + 4.8 * |sg₂| := (abs_add_le _ _).trans (add_le_add g1 g2)
      _ ≤ _ := by linarith

end ND3
end LargeLoop

open Finset
namespace LargeLoop

section ND4

theorem q_gen (D : ℕ) (cg₁ sg₁ cg₂ sg₂ c₁ m : ℝ) (hc1 : |c₁| ≤ 1)
    (h : ∀ c : ℝ, |c| ≤ 1 →
      |sg₂ * cg₁ + c * sg₁ * cg₂| * |cg₁ * cg₂ - c * sg₁ * sg₂| ^ D ≤ m) :
    |qTerm D cg₁ sg₁ cg₂ sg₂ c₁| ≤ m := by
  have hc1' : |-c₁| ≤ 1 := by rwa [abs_neg]
  unfold qTerm
  apply convex_abs c₁ _ _ m hc1
  · rw [abs_mul, abs_pow]; exact h c₁ hc1
  · rw [abs_mul, abs_pow, show sg₂ * cg₁ - c₁ * sg₁ * cg₂ = sg₂ * cg₁ + -c₁ * sg₁ * cg₂ by ring,
      show cg₁ * cg₂ + c₁ * sg₁ * sg₂ = cg₁ * cg₂ - -c₁ * sg₁ * sg₂ by ring]
    exact h _ hc1'

theorem b_le (cg₁ sg₁ cg₂ sg₂ c : ℝ) (hc : |c| ≤ 1) (hcg1 : |cg₁| ≤ 1) (hcg2 : |cg₂| ≤ 1) :
    |sg₂ * cg₁ + c * sg₁ * cg₂| ≤ |sg₁| + |sg₂| := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul]
  have h1 : |sg₂| * |cg₁| ≤ |sg₂| := mul_le_of_le_one_right (abs_nonneg _) hcg1
  have h2 : |c| * |sg₁| * |cg₂| ≤ 1 * |sg₁| * 1 := by gcongr
  linarith

theorem one_sub_sq {s c : ℝ} (h : s ^ 2 + c ^ 2 = 1) : |c| ≤ 1 - |s| ^ 2 / 2 := by
  apply abs_le_half (|s| ^ 2) |c| (abs_nonneg _)
  rw [sq_abs, sq_abs]; linarith

/-- (d) `γ₁` large, `γ₂` not. -/
theorem nd_d {D : ℕ} {r M : ℝ} (h : Sc D r M) (s₁ c₁ c₂ s₂ sg₁ sg₂ cg₁ cg₂ : ℝ) (z : ℂ)
    (j1 : s₁ ^ 2 + c₁ ^ 2 = 1) (j2 : s₂ ^ 2 + c₂ ^ 2 = 1) (i1 : sg₁ ^ 2 + cg₁ ^ 2 = 1)
    (i2 : sg₂ ^ 2 + cg₂ ^ 2 = 1) (hz1 : ‖z‖ ≤ 1) (hzim : |z.im| ≤ |sg₂| * |sg₁ * cg₁ ^ D|)
    (hd : 320 * r ≤ |sg₁|) (hT : |sg₂| ≤ 80 * r) :
    -(c₂ ^ 2 * -(2 * c₁ * s₁ * (sg₁ * cg₁ ^ D)) + 2 * c₂ * s₂ * (s₁ * sg₂ * (z ^ D).im +
      s₁ ^ 2 * cg₂ * (z ^ D).re * (sg₁ * cg₁ ^ D) - qTerm D cg₁ sg₁ cg₂ sg₂ c₁) +
      s₂ ^ 2 * (2 * s₁ * sg₁ * (z ^ D).re * muTerm D cg₁ sg₁ cg₂ sg₂ c₁)) ≤ 1.15 * M := by
  have hM := h.hM
  have hr := h.hr
  have hrM := h.r_le
  have hcg1 : |cg₁| ≤ 1 := abs_le_one_of_sq i1.le
  have hcg2 : |cg₂| ≤ 1 := abs_le_one_of_sq i2.le
  have hc1 : |c₁| ≤ 1 := abs_le_one_of_sq j1.le
  have hs1 : |s₁| ≤ 1 := abs_le_one_of_sq (x := c₁) (by linarith)
  have hS1 : |sg₁| ≤ 1 := abs_le_one_of_sq (x := cg₁) (by linarith)
  have hS0 := abs_nonneg sg₁
  have hT0 := abs_nonneg sg₂
  have hTS : |sg₂| ≤ |sg₁| / 4 := by linarith
  have hnum : (6144 : ℝ) / 320 ^ 6 ≤ 1e-6 := by norm_num
  have tail : ∀ A : ℝ, 0 ≤ A → A ≤ 1 - |sg₁| ^ 2 / 4 → |sg₁| * A ^ D ≤ 1e-6 * r := by
    intro A hA hA1
    refine (tail_bound _ r D hr h.hDr 320 (by norm_num) hd hS1 A hA hA1).1.trans ?_
    exact mul_le_mul_of_nonneg_right hnum hr.le
  have hκ : |sg₁ * cg₁ ^ D| ≤ 1e-6 * r := by
    rw [abs_mul, abs_pow]
    apply tail _ (abs_nonneg _)
    have := one_sub_sq i1
    linarith [sq_nonneg |sg₁|]
  have hB : ∀ c : ℝ, |c| ≤ 1 → |sg₁| * |cg₁ * cg₂ - c * sg₁ * sg₂| ^ D ≤ 1e-6 * r := by
    intro c hc
    apply tail _ (abs_nonneg _)
    have h1 := (sphere cg₁ sg₁ cg₂ sg₂ c i1 i2 hc).2
    have h2 := one_sub_sq i1
    have h3 : |cg₁| * |cg₂| ≤ |cg₁| := mul_le_of_le_one_right (abs_nonneg _) hcg2
    have h4 : |sg₁| * |sg₂| ≤ |sg₁| * (|sg₁| / 4) := mul_le_mul_of_nonneg_left hTS hS0
    have h5 : |sg₁| * (|sg₁| / 4) = |sg₁| ^ 2 / 4 := by ring
    linarith
  have hQ : |qTerm D cg₁ sg₁ cg₂ sg₂ c₁| ≤ 2e-6 * r := by
    apply q_gen D _ _ _ _ _ _ hc1
    intro c hc
    have h1 := b_le cg₁ sg₁ cg₂ sg₂ c hc hcg1 hcg2
    have h0 : 0 ≤ |cg₁ * cg₂ - c * sg₁ * sg₂| ^ D := pow_nonneg (abs_nonneg _) _
    calc _ ≤ (2 * |sg₁|) * |cg₁ * cg₂ - c * sg₁ * sg₂| ^ D :=
          mul_le_mul_of_nonneg_right (by linarith) h0
      _ = 2 * (|sg₁| * |cg₁ * cg₂ - c * sg₁ * sg₂| ^ D) := by ring
      _ ≤ 2 * (1e-6 * r) := mul_le_mul_of_nonneg_left (hB c hc) (by norm_num)
      _ = _ := by ring
  have hSμ : |sg₁| * |muTerm D cg₁ sg₁ cg₂ sg₂ c₁| ≤ 1e-6 * r := by
    have hS : 0 < |sg₁| := lt_of_lt_of_le (by positivity) hd
    rw [mul_comm, ← le_div_iff₀ hS]
    apply mu_bound D _ _ _ _ _ _ hc1
    intro c hc
    rw [le_div_iff₀ hS, mul_comm]
    exact hB c hc
  have hz0 := norm_nonneg z
  have hα : |(z ^ D).re| ≤ ‖z‖ ^ D := by rw [← norm_pow]; exact Complex.abs_re_le_norm _
  have hab1 : ‖z‖ ^ D ≤ 1 := pow_le_one₀ hz0 hz1
  have hab0 : 0 ≤ ‖z‖ ^ D := pow_nonneg hz0 _
  refine (combine c₂ s₂ _ _ _ _ _ _ j2 (t1_bound c₁ s₁ _ j1)
    (t2_bound s₁ sg₂ cg₂ _ _ _ _ (‖z‖ ^ D) hα hs1 hcg2) (t4_bound s₁ sg₁ _ _ (‖z‖ ^ D) hα)).trans ?_
  have e1 : |sg₂| * |(z ^ D).im| ≤ 0.0064 * r := by
    have h1 := abs_im_pow z D
    have h2 : ‖z‖ ^ (D - 1) ≤ 1 := pow_le_one₀ hz0 hz1
    calc |sg₂| * |(z ^ D).im| ≤ |sg₂| * (D * |z.im| * ‖z‖ ^ (D - 1)) :=
          mul_le_mul_of_nonneg_left h1 hT0
      _ ≤ |sg₂| * (D * (|sg₂| * |sg₁ * cg₁ ^ D|) * 1) := by gcongr
      _ = D * |sg₂| ^ 2 * |sg₁ * cg₁ ^ D| := by ring
      _ ≤ D * (80 * r) ^ 2 * (1e-6 * r) := by gcongr
      _ = (D * r ^ 2) * (0.0064 * r) := by ring
      _ = 0.0064 * r := by rw [h.hDr, one_mul]
  have e2 : ‖z‖ ^ D * |sg₁ * cg₁ ^ D| ≤ 1e-6 * r := (mul_le_of_le_one_left (abs_nonneg _) hab1).trans hκ
  have e3 : |sg₁| * ‖z‖ ^ D * |muTerm D cg₁ sg₁ cg₂ sg₂ c₁| ≤ 1e-6 * r := by
    calc _ = ‖z‖ ^ D * (|sg₁| * |muTerm D cg₁ sg₁ cg₂ sg₂ c₁|) := by ring
      _ ≤ |sg₁| * |muTerm D cg₁ sg₁ cg₂ sg₂ c₁| := mul_le_of_le_one_left (by positivity) hab1
      _ ≤ _ := hSμ
  have f1 := (mul_le_of_le_one_left (show 0 ≤ |sg₂| * |(z ^ D).im| by positivity) hs1).trans e1
  have f2 := (mul_le_of_le_one_left (show 0 ≤ ‖z‖ ^ D * |sg₁ * cg₁ ^ D| by positivity) hs1).trans e2
  have f3 := (mul_le_of_le_one_left
    (show 0 ≤ |sg₁| * ‖z‖ ^ D * |muTerm D cg₁ sg₁ cg₂ sg₂ c₁| by positivity) hs1).trans e3
  linarith

/-- (e) `γ₂` large. -/
theorem nd_e {D : ℕ} {r M : ℝ} (h : Sc D r M) (s₁ c₁ c₂ s₂ sg₁ sg₂ cg₁ cg₂ : ℝ) (z : ℂ)
    (j1 : s₁ ^ 2 + c₁ ^ 2 = 1) (j2 : s₂ ^ 2 + c₂ ^ 2 = 1) (i1 : sg₁ ^ 2 + cg₁ ^ 2 = 1)
    (i2 : sg₂ ^ 2 + cg₂ ^ 2 = 1) (hz2 : ‖z‖ ^ 2 ≤ 1 - 0.99 * |sg₂| ^ 2)
    (hT : 80 * r ≤ |sg₂|) :
    -(c₂ ^ 2 * -(2 * c₁ * s₁ * (sg₁ * cg₁ ^ D)) + 2 * c₂ * s₂ * (s₁ * sg₂ * (z ^ D).im +
      s₁ ^ 2 * cg₂ * (z ^ D).re * (sg₁ * cg₁ ^ D) - qTerm D cg₁ sg₁ cg₂ sg₂ c₁) +
      s₂ ^ 2 * (2 * s₁ * sg₁ * (z ^ D).re * muTerm D cg₁ sg₁ cg₂ sg₂ c₁)) ≤ 1.15 * M := by
  have hM := h.hM
  have hr := h.hr
  have hrM := h.r_le
  have hcg1 : |cg₁| ≤ 1 := abs_le_one_of_sq i1.le
  have hcg2 : |cg₂| ≤ 1 := abs_le_one_of_sq i2.le
  have hc1 : |c₁| ≤ 1 := abs_le_one_of_sq j1.le
  have hs1 : |s₁| ≤ 1 := abs_le_one_of_sq (x := c₁) (by linarith)
  have hS1 : |sg₁| ≤ 1 := abs_le_one_of_sq (x := cg₁) (by linarith)
  have hT1 : |sg₂| ≤ 1 := abs_le_one_of_sq (x := cg₂) (by linarith)
  have hS0 := abs_nonneg sg₁
  have hT0 := abs_nonneg sg₂
  have hz0 := norm_nonneg z
  have hκM : |sg₁ * cg₁ ^ D| ≤ M := by rw [abs_mul, abs_pow]; exact h.sc i1.le
  have hzq : ‖z‖ ≤ 1 - |sg₂| ^ 2 / 4 := by
    have := abs_le_half (0.99 * |sg₂| ^ 2) ‖z‖ hz0 hz2
    linarith [sq_nonneg |sg₂|]
  have hnum : (6144 : ℝ) / 80 ^ 6 ≤ 1e-6 := by norm_num
  obtain ⟨t1, t2⟩ := tail_bound _ r D hr h.hDr 80 (by norm_num) hT hT1 ‖z‖ hz0 hzq
  have hTab : |sg₂| * ‖z‖ ^ D ≤ 1e-6 * r := t1.trans (mul_le_mul_of_nonneg_right hnum hr.le)
  have hab : ‖z‖ ^ D ≤ 0.001 := t2.trans (by norm_num)
  have hab0 : 0 ≤ ‖z‖ ^ D := pow_nonneg hz0 _
  have hα : |(z ^ D).re| ≤ ‖z‖ ^ D := by rw [← norm_pow]; exact Complex.abs_re_le_norm _
  have hα' : |(z ^ D).im| ≤ ‖z‖ ^ D := by rw [← norm_pow]; exact Complex.abs_im_le_norm _
  have hSμ := smu_bound h cg₁ sg₁ cg₂ sg₂ c₁ (‖z‖ ^ D) i1 i2 hc1 hab0
  have e1 : |sg₂| * |(z ^ D).im| ≤ 1e-6 * r := (mul_le_mul_of_nonneg_left hα' hT0).trans hTab
  have e2 : ‖z‖ ^ D * |sg₁ * cg₁ ^ D| ≤ 0.001 * M := mul_le_mul hab hκM (abs_nonneg _) (by norm_num)
  have e3 : |sg₁| * ‖z‖ ^ D * |muTerm D cg₁ sg₁ cg₂ sg₂ c₁| ≤ 1e-6 * r + 0.001 * M := by
    have : M * ‖z‖ ^ D ≤ M * 0.001 := mul_le_mul_of_nonneg_left hab hM.le
    linarith
  have f1 := (mul_le_of_le_one_left (show 0 ≤ |sg₂| * |(z ^ D).im| by positivity) hs1).trans e1
  have f2 := (mul_le_of_le_one_left (show 0 ≤ ‖z‖ ^ D * |sg₁ * cg₁ ^ D| by positivity) hs1).trans e2
  have f3 := (mul_le_of_le_one_left
    (show 0 ≤ |sg₁| * ‖z‖ ^ D * |muTerm D cg₁ sg₁ cg₂ sg₂ c₁| by positivity) hs1).trans e3
  refine (combine c₂ s₂ _ _ _ _ _ _ j2 (t1_bound c₁ s₁ _ j1)
    (t2_bound s₁ sg₂ cg₂ _ _ _ _ (‖z‖ ^ D) hα hs1 hcg2) (t4_bound s₁ sg₁ _ _ (‖z‖ ^ D) hα)).trans ?_
  by_cases hcase : |sg₁| ≤ |sg₂| / 4
  · have hQ : |qTerm D cg₁ sg₁ cg₂ sg₂ c₁| ≤ 2e-6 * r := by
      apply q_gen D _ _ _ _ _ _ hc1
      intro c hc
      have h1 := b_le cg₁ sg₁ cg₂ sg₂ c hc hcg1 hcg2
      have h0 : 0 ≤ |cg₁ * cg₂ - c * sg₁ * sg₂| ^ D := pow_nonneg (abs_nonneg _) _
      have hB : |sg₂| * |cg₁ * cg₂ - c * sg₁ * sg₂| ^ D ≤ 1e-6 * r := by
        refine (tail_bound _ r D hr h.hDr 80 (by norm_num) hT hT1 _ (abs_nonneg _) ?_).1.trans
          (mul_le_mul_of_nonneg_right hnum hr.le)
        have h1 := (sphere cg₁ sg₁ cg₂ sg₂ c i1 i2 hc).2
        have h2 := one_sub_sq i2
        have h3 : |cg₁| * |cg₂| ≤ |cg₂| := mul_le_of_le_one_left (abs_nonneg _) hcg1
        have h4 : |sg₁| * |sg₂| ≤ (|sg₂| / 4) * |sg₂| := mul_le_mul_of_nonneg_right hcase hT0
        have h5 : (|sg₂| / 4) * |sg₂| = |sg₂| ^ 2 / 4 := by ring
        linarith
      calc _ ≤ (2 * |sg₂|) * |cg₁ * cg₂ - c * sg₁ * sg₂| ^ D :=
            mul_le_mul_of_nonneg_right (by linarith) h0
        _ = 2 * (|sg₂| * |cg₁ * cg₂ - c * sg₁ * sg₂| ^ D) := by ring
        _ ≤ 2 * (1e-6 * r) := mul_le_mul_of_nonneg_left hB (by norm_num)
        _ = _ := by ring
    linarith
  · push Not at hcase
    have hκ : |sg₁ * cg₁ ^ D| ≤ 0.001 * r := by
      rw [abs_mul, abs_pow]
      refine (tail_bound _ r D hr h.hDr 20 (by norm_num) (by linarith) hS1 _ (abs_nonneg _) ?_).1.trans
        (mul_le_mul_of_nonneg_right (by norm_num) hr.le)
      have := one_sub_sq i1
      linarith [sq_nonneg |sg₁|]
    have hQ := q_bound h cg₁ sg₁ cg₂ sg₂ c₁ i1 i2 hc1
    linarith

/-- In every degenerate regime the two-layer value of the girth-six graph is close to its
one-layer value. -/
theorem nd {D : ℕ} {r M : ℝ} (h : Sc D r M) (γ₁ β₁ γ₂ β₂ : ℝ)
    (hdeg : |Real.sin (2 * β₁)| ≤ 1 / 200 ∨ |Real.sin γ₁| ≤ r / 200 ∨ |Real.sin γ₂| ≤ r / 200 ∨
      320 * r ≤ |Real.sin γ₁| ∨ 80 * r ≤ |Real.sin γ₂|) :
    -treeE D γ₁ β₁ γ₂ β₂ ≤ 1.15 * M := by
  rw [treeE_eq]
  have i1 := Real.sin_sq_add_cos_sq γ₁
  have i2 := Real.sin_sq_add_cos_sq γ₂
  have j1 := Real.sin_sq_add_cos_sq (2 * β₁)
  have j2 := Real.sin_sq_add_cos_sq (2 * β₂)
  have hzn : fA γ₁ γ₂ β₁ D 1 = (Real.cos γ₂ : ℂ) + Complex.I * ((-(Real.sin (2 * β₁) * Real.sin γ₂ *
      (Real.sin γ₁ * Real.cos γ₁ ^ D)) : ℝ) : ℂ) := by
    unfold fA; push_cast; ring
  generalize fA γ₁ γ₂ β₁ D 1 = z at *
  generalize Real.sin γ₁ = sg₁ at *
  generalize Real.cos γ₁ = cg₁ at *
  generalize Real.sin γ₂ = sg₂ at *
  generalize Real.cos γ₂ = cg₂ at *
  generalize Real.sin (2 * β₁) = s₁ at *
  generalize Real.cos (2 * β₁) = c₁ at *
  generalize Real.sin (2 * β₂) = s₂ at *
  generalize Real.cos (2 * β₂) = c₂ at *
  have hcg1 : |cg₁| ≤ 1 := abs_le_one_of_sq i1.le
  have hcg2 : |cg₂| ≤ 1 := abs_le_one_of_sq i2.le
  have hc1 : |c₁| ≤ 1 := abs_le_one_of_sq j1.le
  have hs1 : |s₁| ≤ 1 := abs_le_one_of_sq (x := c₁) (by linarith)
  have hκM : |sg₁ * cg₁ ^ D| ≤ M := by rw [abs_mul, abs_pow]; exact h.sc i1.le
  have hκS : |sg₁ * cg₁ ^ D| ≤ |sg₁| := by
    rw [abs_mul, abs_pow]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hcg1)
  obtain ⟨hz2, hz1, hTab, hzim⟩ := z_bounds h cg₂ sg₂ s₁ _ z i2 hs1 hκM hzn
  have hQ := q_bound h cg₁ sg₁ cg₂ sg₂ c₁ i1 i2 hc1
  have hμ := mu_one D cg₁ sg₁ cg₂ sg₂ c₁ i1 i2 hc1
  have hab0 : 0 ≤ ‖z‖ ^ D := pow_nonneg (norm_nonneg _) _
  have hSμ := smu_bound h cg₁ sg₁ cg₂ sg₂ c₁ (‖z‖ ^ D) i1 i2 hc1 hab0
  have hα : |(z ^ D).re| ≤ ‖z‖ ^ D := by rw [← norm_pow]; exact Complex.abs_re_le_norm _
  have hα' : |(z ^ D).im| ≤ ‖z‖ ^ D := by rw [← norm_pow]; exact Complex.abs_im_le_norm _
  have hab1 : ‖z‖ ^ D ≤ 1 := pow_le_one₀ (norm_nonneg _) hz1
  rcases hdeg with ha | hb | hc | hd | he
  · exact nd_a M s₁ c₁ c₂ s₂ sg₁ sg₂ cg₂ _ _ _ (‖z‖ ^ D) _ _ h.hM j2 hc1 hcg2 hα hα' hab0 hab1 hκM
      hTab hQ hSμ ha
  · exact nd_b h s₁ c₁ c₂ s₂ sg₁ sg₂ cg₂ _ _ _ z j1 j2 hs1 hcg2 hz2 hz1 hzim hκS hQ hμ hb
  · obtain ⟨q1, q2⟩ := q_c h cg₁ sg₁ cg₂ sg₂ c₁ i1 i2 hc1 hcg1 hcg2 hc
    exact nd_c h s₁ c₁ c₂ s₂ sg₁ sg₂ cg₁ cg₂ _ _ z j1 j2 i2 hs1 hcg2 hκM hz1 hzn q1 q2 hc
  · rcases le_total (80 * r) |sg₂| with hT | hT
    · exact nd_e h s₁ c₁ c₂ s₂ sg₁ sg₂ cg₁ cg₂ z j1 j2 i1 i2 hz2 hT
    · exact nd_d h s₁ c₁ c₂ s₂ sg₁ sg₂ cg₁ cg₂ z j1 j2 i1 i2 hz1 hzim hd hT
  · exact nd_e h s₁ c₁ c₂ s₂ sg₁ sg₂ cg₁ cg₂ z j1 j2 i1 i2 hz2 he

end ND4
end LargeLoop

open Finset Filter Topology
namespace LargeLoop

/-! ## Two layers beat one on the girth-six graph: an explicit point -/

section Lower

noncomputable def rr (D : ℕ) : ℝ := (Real.sqrt D)⁻¹

theorem rr_tendsto : Tendsto rr atTop (𝓝 0) := by
  unfold rr
  exact tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

theorem sqrt_mul_rr {D : ℕ} (hD : 0 < D) : Real.sqrt D * rr D = 1 := by
  unfold rr
  have : Real.sqrt D ≠ 0 := by
    have : (0 : ℝ) < D := by exact_mod_cast hD
    positivity
  exact mul_inv_cancel₀ this

theorem lim_sin (g : ℝ) : Tendsto (fun D : ℕ => Real.sqrt D * Real.sin (g * rr D)) atTop (𝓝 g) := by
  have h1 : HasDerivAt (fun x : ℝ => Real.sin (g * x)) g 0 := by
    have := (HasDerivAt.sin ((hasDerivAt_id (0 : ℝ)).const_mul g))
    simpa using this
  have h2 := h1.tendsto_slope_zero
  simp only [zero_add, mul_zero, Real.sin_zero, sub_zero, smul_eq_mul] at h2
  have h3 : Tendsto rr atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨rr_tendsto, eventually_atTop.2 ⟨1, fun D hD => ?_⟩⟩
    have : (0 : ℝ) < D := by exact_mod_cast hD
    have : 0 < rr D := by unfold rr; positivity
    exact this.ne'
  refine (h2.comp h3).congr fun D => ?_
  simp [rr]

theorem lim_cos (g : ℝ) : Tendsto (fun D : ℕ => (D : ℝ) * (Real.cos (g * rr D) - 1)) atTop
    (𝓝 (-(g ^ 2 / 2))) := by
  have h := (lim_sin (g / 2)).mul (lim_sin (g / 2))
  have h2 := h.const_mul (-2)
  rw [show -2 * (g / 2 * (g / 2)) = -(g ^ 2 / 2) by ring] at h2
  refine h2.congr fun D => ?_
  have e : Real.cos (g * rr D) = 1 - 2 * Real.sin (g / 2 * rr D) ^ 2 := by
    rw [show g * rr D = 2 * (g / 2 * rr D) by ring, Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq (g / 2 * rr D)]
  rw [e]
  have hs : Real.sqrt D * Real.sqrt D = D := Real.mul_self_sqrt (Nat.cast_nonneg D)
  linear_combination (-2 * Real.sin (g / 2 * rr D) ^ 2) * hs

theorem lim_cos_pow (g : ℝ) : Tendsto (fun D : ℕ => Real.cos (g * rr D) ^ D) atTop
    (𝓝 (Real.exp (-(g ^ 2 / 2)))) := by
  have := Real.tendsto_one_add_pow_exp_of_tendsto (lim_cos g)
  refine this.congr fun D => ?_
  rw [add_sub_cancel]

theorem lim_cos1 (g : ℝ) : Tendsto (fun D : ℕ => Real.cos (g * rr D)) atTop (𝓝 1) := by
  have h : Tendsto (fun D : ℕ => g * rr D) atTop (𝓝 0) := by
    simpa using rr_tendsto.const_mul g
  have h2 := (Real.continuous_cos.tendsto 0).comp h
  rw [Real.cos_zero] at h2
  exact h2

/-- `√D κ`. -/
theorem lim_kappa (g : ℝ) : Tendsto (fun D : ℕ => Real.sqrt D *
    (Real.sin (g * rr D) * Real.cos (g * rr D) ^ D)) atTop (𝓝 (g * Real.exp (-(g ^ 2 / 2)))) := by
  refine ((lim_sin g).mul (lim_cos_pow g)).congr fun D => ?_
  ring

theorem lim_A (g₁ g₂ β : ℝ) : Tendsto (fun D : ℕ => fA (g₁ * rr D) (g₂ * rr D) β D 1 ^ D) atTop
    (𝓝 (Complex.exp ((-(g₂ ^ 2 / 2) : ℝ) +
      Complex.I * ((-(Real.sin (2 * β) * g₂ * (g₁ * Real.exp (-(g₁ ^ 2 / 2)))) : ℝ) : ℂ)))) := by
  have h1 : Tendsto (fun D : ℕ => (((D : ℝ) * (Real.cos (g₂ * rr D) - 1) : ℝ) : ℂ)) atTop
      (𝓝 ((-(g₂ ^ 2 / 2) : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp (lim_cos g₂)
  have h2 : Tendsto (fun D : ℕ => ((-(Real.sin (2 * β) * (Real.sqrt D * Real.sin (g₂ * rr D)) *
      (Real.sqrt D * (Real.sin (g₁ * rr D) * Real.cos (g₁ * rr D) ^ D))) : ℝ) : ℂ)) atTop
      (𝓝 ((-(Real.sin (2 * β) * g₂ * (g₁ * Real.exp (-(g₁ ^ 2 / 2)))) : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp
      (((lim_sin g₂).const_mul (Real.sin (2 * β))).mul (lim_kappa g₁)).neg
  have h3 := h1.add (h2.const_mul Complex.I)
  have h4 : Tendsto (fun D : ℕ => (D : ℂ) * (fA (g₁ * rr D) (g₂ * rr D) β D 1 - 1)) atTop
      (𝓝 ((-(g₂ ^ 2 / 2) : ℝ) +
        Complex.I * ((-(Real.sin (2 * β) * g₂ * (g₁ * Real.exp (-(g₁ ^ 2 / 2)))) : ℝ) : ℂ))) := by
    refine h3.congr fun D => ?_
    have hs : (D : ℂ) = ((Real.sqrt D * Real.sqrt D : ℝ) : ℂ) := by
      rw [Real.mul_self_sqrt (Nat.cast_nonneg D)]; simp
    unfold fA
    rw [show ∀ x : ℂ, (D : ℂ) * ((Real.cos (g₂ * rr D) : ℂ) - x - 1) =
      (D : ℂ) * ((Real.cos (g₂ * rr D) : ℂ) - 1) - (D : ℂ) * x from fun x => by ring]
    conv_rhs => rw [show ∀ x y : ℂ, x - (D : ℂ) * y = x - ((Real.sqrt D * Real.sqrt D : ℝ) : ℂ) * y
      from fun x y => by rw [← hs]]
    push_cast
    ring
  have h5 := Complex.tendsto_one_add_pow_exp_of_tendsto h4
  refine h5.congr fun D => ?_
  rw [add_sub_cancel]

theorem lim_B (g₁ g₂ β e : ℝ) : Tendsto (fun D : ℕ => fB (g₁ * rr D) (g₂ * rr D) β e ^ D) atTop
    (𝓝 (Real.exp (-(g₁ ^ 2 / 2) + -(g₂ ^ 2 / 2) - e * Real.cos (2 * β) * (g₁ * g₂)))) := by
  have h := ((((lim_cos g₁).mul (lim_cos1 g₂)).add (lim_cos g₂))).sub
    (((lim_sin g₁).mul (lim_sin g₂)).const_mul (e * Real.cos (2 * β)))
  rw [mul_one] at h
  have h4 : Tendsto (fun D : ℕ => (D : ℝ) * (fB (g₁ * rr D) (g₂ * rr D) β e - 1)) atTop
      (𝓝 (-(g₁ ^ 2 / 2) + -(g₂ ^ 2 / 2) - e * Real.cos (2 * β) * (g₁ * g₂))) := by
    refine h.congr fun D => ?_
    have hs : Real.sqrt D * Real.sqrt D = (D : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg D)
    unfold fB
    linear_combination (-(e * Real.cos (2 * β) * Real.sin (g₁ * rr D) * Real.sin (g₂ * rr D))) * hs
  have h5 := Real.tendsto_one_add_pow_exp_of_tendsto h4
  refine h5.congr fun D => ?_
  rw [add_sub_cancel]

theorem exp_neg_bounds (x : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ 100) :
    (1 - x / 100) ^ 100 ≤ Real.exp (-x) ∧ Real.exp (-x) ≤ ((1 + x / 100) ^ 100)⁻¹ := by
  constructor
  · have h := Real.add_one_le_exp (-(x / 100))
    calc (1 - x / 100) ^ 100 ≤ Real.exp (-(x / 100)) ^ 100 :=
          pow_le_pow_left₀ (by linarith) (by linarith) 100
      _ = Real.exp (-x) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  · rw [Real.exp_neg]
    apply inv_anti₀ (by positivity)
    have h := Real.add_one_le_exp (x / 100)
    calc (1 + x / 100) ^ 100 ≤ Real.exp (x / 100) ^ 100 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 100
      _ = Real.exp x := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring

/-- The limiting value is large. -/
theorem limit_value (K x E₁ G b₁ b₂ : ℝ) (hE1 : E₁ = Real.exp (-(9 / 32))) (hG : G = Real.exp (-(8 / 9)))
    (hK : K = 3 / 4 * E₁) (hx : x = 4 / 5 * (4 / 3) * K)
    (hb1 : b₁ = Real.exp (-(337 / 288 + 3 / 5))) (hb2 : b₂ = Real.exp (-(337 / 288 - 3 / 5))) :
    0.75 < (15 / 17) ^ 2 * (2 * (3 / 5) * (4 / 5) * K) +
      2 * (15 / 17) * (8 / 17) * (4 / 5 * (4 / 3) * (G * Real.sin x) -
        (4 / 5) ^ 2 * (G * Real.cos x) * K +
        ((1 + 3 / 5) * ((4 / 3 + 3 / 5 * (3 / 4)) * b₁) +
          (1 - 3 / 5) * ((4 / 3 - 3 / 5 * (3 / 4)) * b₂)) / 2) -
      (8 / 17) ^ 2 * (2 * (4 / 5) * (3 / 4) * (G * Real.cos x) *
        (((1 + 3 / 5) * b₁ - (1 - 3 / 5) * b₂) / 2)) := by
  have e1 := exp_neg_bounds (9 / 32) (by norm_num) (by norm_num)
  have e2 := exp_neg_bounds (8 / 9) (by norm_num) (by norm_num)
  have e3 := exp_neg_bounds (337 / 288 + 3 / 5) (by norm_num) (by norm_num)
  have e4 := exp_neg_bounds (337 / 288 - 3 / 5) (by norm_num) (by norm_num)
  rw [← hE1] at e1
  rw [← hG] at e2
  rw [← hb1] at e3
  rw [← hb2] at e4
  have E1l : 0.75 ≤ E₁ := le_trans (by norm_num) e1.1
  have E1u : E₁ ≤ 0.76 := e1.2.trans (by norm_num)
  have Gl : 0.409 ≤ G := le_trans (by norm_num) e2.1
  have Gu : G ≤ 0.414 := e2.2.trans (by norm_num)
  have b1l : 0.167 ≤ b₁ := le_trans (by norm_num) e3.1
  have b1u : b₁ ≤ 0.174 := e3.2.trans (by norm_num)
  have b2l : 0.563 ≤ b₂ := le_trans (by norm_num) e4.1
  have Kl : 0.5625 ≤ K := by rw [hK]; linarith
  have Ku : K ≤ 0.57 := by rw [hK]; linarith
  have xl : 0.6 ≤ x := by rw [hx]; linarith
  have xu : x ≤ 0.608 := by rw [hx]; linarith
  have hsin : 0.54 ≤ Real.sin x := by
    have h1 := Real.sin_gt_sub_cube (x := x) (by linarith)
    have h2 : x ^ 3 ≤ 0.608 ^ 3 := pow_le_pow_left₀ (by linarith) xu 3
    norm_num at h2
    linarith
  have hcos1 := Real.cos_le_one x
  have hcos0 : 0 ≤ Real.cos x := by
    have := Real.one_sub_sq_div_two_le_cos (x := x)
    have h2 : x ^ 2 ≤ 0.608 ^ 2 := pow_le_pow_left₀ (by linarith) xu 2
    norm_num at h2
    linarith
  have p1 : 0.409 * 0.54 ≤ G * Real.sin x := mul_le_mul Gl hsin (by norm_num) (by linarith)
  have p2 : G * Real.cos x ≤ 0.414 := by
    calc G * Real.cos x ≤ 0.414 * 1 := mul_le_mul Gu hcos1 hcos0 (by norm_num)
      _ = _ := by norm_num
  have p0 : 0 ≤ G * Real.cos x := mul_nonneg (by linarith) hcos0
  have p3 : (G * Real.cos x) * K ≤ 0.414 * 0.57 := mul_le_mul p2 Ku (by linarith) (by norm_num)
  have p4 : (G * Real.cos x) * (((1 + 3 / 5) * b₁ - (1 - 3 / 5) * b₂) / 2) ≤ 0.414 * 0.03 := by
    have hm : ((1 + 3 / 5) * b₁ - (1 - 3 / 5) * b₂) / 2 ≤ 0.03 := by linarith
    calc _ ≤ (G * Real.cos x) * 0.03 := mul_le_mul_of_nonneg_left hm p0
      _ ≤ _ := mul_le_mul_of_nonneg_right p2 (by norm_num)
  linarith

/-- Two-layer angles for large degree. -/
theorem tree_lower : ∃ β₁ β₂ : ℝ, ∀ᶠ D : ℕ in atTop,
    0.75 * rr D ≤ -treeE D (3 / 4 * rr D) β₁ (4 / 3 * rr D) β₂ := by
  refine ⟨Real.arccos (3 / 5) / 2, Real.arccos (15 / 17) / 2, ?_⟩
  set β₁ := Real.arccos (3 / 5) / 2 with hβ1
  set β₂ := Real.arccos (15 / 17) / 2 with hβ2
  have c1 : Real.cos (2 * β₁) = 3 / 5 := by
    rw [hβ1, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.cos_arccos] <;> norm_num
  have s1 : Real.sin (2 * β₁) = 4 / 5 := by
    rw [hβ1, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.sin_arccos,
      show (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have c2 : Real.cos (2 * β₂) = 15 / 17 := by
    rw [hβ2, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.cos_arccos] <;> norm_num
  have s2 : Real.sin (2 * β₂) = 8 / 17 := by
    rw [hβ2, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.sin_arccos,
      show (1 : ℝ) - (15 / 17) ^ 2 = (8 / 17) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  set E₁ := Real.exp (-(9 / 32)) with hE1
  set G := Real.exp (-(8 / 9)) with hG
  set K := 3 / 4 * E₁ with hK
  set x := 4 / 5 * (4 / 3) * K with hx
  set b₁ := Real.exp (-(337 / 288 + 3 / 5)) with hb1
  set b₂ := Real.exp (-(337 / 288 - 3 / 5)) with hb2
  have lk : Tendsto (fun D : ℕ => Real.sqrt D * (Real.sin (3 / 4 * rr D) *
      Real.cos (3 / 4 * rr D) ^ D)) atTop (𝓝 K) := by
    have := lim_kappa (3 / 4)
    rw [show (-((3 / 4 : ℝ) ^ 2 / 2)) = -(9 / 32) by norm_num] at this
    exact this
  have lA : Tendsto (fun D : ℕ => fA (3 / 4 * rr D) (4 / 3 * rr D) β₁ D 1 ^ D) atTop
      (𝓝 (Complex.exp ((-(8 / 9) : ℝ) + Complex.I * ((-x : ℝ) : ℂ)))) := by
    have := lim_A (3 / 4) (4 / 3) β₁
    rw [s1, show (-((4 / 3 : ℝ) ^ 2 / 2)) = -(8 / 9) by norm_num,
      show (-((3 / 4 : ℝ) ^ 2 / 2)) = -(9 / 32) by norm_num] at this
    exact this
  have eA : Complex.exp ((-(8 / 9) : ℝ) + Complex.I * ((-x : ℝ) : ℂ)) =
      (G : ℂ) * (Real.cos x - Complex.I * Real.sin x) := by
    rw [Complex.exp_add, exp_I, Real.cos_neg, Real.sin_neg, hG, Complex.ofReal_exp]
    push_cast
    ring
  rw [eA] at lA
  have lre : Tendsto (fun D : ℕ => (fA (3 / 4 * rr D) (4 / 3 * rr D) β₁ D 1 ^ D).re) atTop
      (𝓝 (G * Real.cos x)) := by
    have h := (Complex.continuous_re.tendsto _).comp lA
    have e : ((G : ℂ) * (Real.cos x - Complex.I * Real.sin x)).re = G * Real.cos x := by
      simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
    rw [e] at h
    exact h
  have lim' : Tendsto (fun D : ℕ => (fA (3 / 4 * rr D) (4 / 3 * rr D) β₁ D 1 ^ D).im) atTop
      (𝓝 (-(G * Real.sin x))) := by
    have h := (Complex.continuous_im.tendsto _).comp lA
    have e : ((G : ℂ) * (Real.cos x - Complex.I * Real.sin x)).im = -(G * Real.sin x) := by
      simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
    rw [e] at h
    exact h
  have lBp : Tendsto (fun D : ℕ => fB (3 / 4 * rr D) (4 / 3 * rr D) β₁ 1 ^ D) atTop (𝓝 b₁) := by
    have := lim_B (3 / 4) (4 / 3) β₁ 1
    rw [c1, show (-((3 / 4 : ℝ) ^ 2 / 2) + -((4 / 3 : ℝ) ^ 2 / 2) - 1 * (3 / 5) * (3 / 4 * (4 / 3))) =
      -(337 / 288 + 3 / 5) by norm_num] at this
    exact this
  have lBm : Tendsto (fun D : ℕ => fB (3 / 4 * rr D) (4 / 3 * rr D) β₁ (-1) ^ D) atTop (𝓝 b₂) := by
    have := lim_B (3 / 4) (4 / 3) β₁ (-1)
    rw [c1, show (-((3 / 4 : ℝ) ^ 2 / 2) + -((4 / 3 : ℝ) ^ 2 / 2) - -1 * (3 / 5) * (3 / 4 * (4 / 3))) =
      -(337 / 288 - 3 / 5) by norm_num] at this
    exact this
  have l1 := lim_sin (3 / 4)
  have l2 := lim_sin (4 / 3)
  have k1 := lim_cos1 (3 / 4)
  have k2 := lim_cos1 (4 / 3)
  -- assemble
  have hT2 := (((l2.mul lim').const_mul (4 / 5)).add
    (((k2.mul lre).mul lk).const_mul ((4 / 5) ^ 2))).sub
    (((((l2.mul k1).add ((l1.mul k2).const_mul (3 / 5))).mul lBp).const_mul ((1 + 3 / 5) / 2)).add
      (((((l2.mul k1).sub ((l1.mul k2).const_mul (3 / 5))).mul lBm)).const_mul ((1 - 3 / 5) / 2)))
  have hT4 := ((l1.mul lre).mul ((lBp.const_mul ((1 + 3 / 5) / 2)).sub
    (lBm.const_mul ((1 - 3 / 5) / 2)))).const_mul (2 * (4 / 5))
  have hall := ((((lk.const_mul (2 * (3 / 5) * (4 / 5))).neg).const_mul ((15 / 17 : ℝ) ^ 2)).add
    (hT2.const_mul (2 * (15 / 17) * (8 / 17)))).add (hT4.const_mul ((8 / 17 : ℝ) ^ 2))
  have hneg := hall.neg
  have hval := limit_value K x E₁ G b₁ b₂ hE1 hG hK hx hb1 hb2
  have hgt : (0.75 : ℝ) < -((15 / 17 : ℝ) ^ 2 * -(2 * (3 / 5) * (4 / 5) * K) +
      2 * (15 / 17) * (8 / 17) * (4 / 5 * (4 / 3 * -(G * Real.sin x)) +
        (4 / 5) ^ 2 * (1 * (G * Real.cos x) * K) -
        ((1 + 3 / 5) / 2 * ((4 / 3 * 1 + 3 / 5 * (3 / 4 * 1)) * b₁) +
          (1 - 3 / 5) / 2 * ((4 / 3 * 1 - 3 / 5 * (3 / 4 * 1)) * b₂))) +
      (8 / 17) ^ 2 * (2 * (4 / 5) * (3 / 4 * (G * Real.cos x) *
        ((1 + 3 / 5) / 2 * b₁ - (1 - 3 / 5) / 2 * b₂)))) := by
    refine lt_of_lt_of_eq hval ?_
    ring
  have hev := hneg.eventually (lt_mem_nhds hgt)
  filter_upwards [hev, eventually_gt_atTop 0] with D hD hD0
  have hsr := sqrt_mul_rr hD0
  have hr0 : 0 < rr D := by
    have : (0 : ℝ) < D := by exact_mod_cast hD0
    unfold rr; positivity
  have h := mul_le_mul_of_nonneg_right hD.le hr0.le
  refine h.trans (le_of_eq ?_)
  unfold treeE
  simp only [c1, s1, c2, s2]
  linear_combination (-((15 / 17 : ℝ) ^ 2 * -(2 * (3 / 5) * (4 / 5) * (Real.sin (3 / 4 * rr D) *
      Real.cos (3 / 4 * rr D) ^ D)) + 2 * (15 / 17) * (8 / 17) *
      (4 / 5 * (Real.sin (4 / 3 * rr D) * (fA (3 / 4 * rr D) (4 / 3 * rr D) β₁ D 1 ^ D).im) +
        (4 / 5) ^ 2 * (Real.cos (4 / 3 * rr D) * (fA (3 / 4 * rr D) (4 / 3 * rr D) β₁ D 1 ^ D).re *
          (Real.sin (3 / 4 * rr D) * Real.cos (3 / 4 * rr D) ^ D)) -
        ((1 + 3 / 5) / 2 * ((Real.sin (4 / 3 * rr D) * Real.cos (3 / 4 * rr D) +
            3 / 5 * (Real.sin (3 / 4 * rr D) * Real.cos (4 / 3 * rr D))) *
            fB (3 / 4 * rr D) (4 / 3 * rr D) β₁ 1 ^ D) +
          (1 - 3 / 5) / 2 * ((Real.sin (4 / 3 * rr D) * Real.cos (3 / 4 * rr D) -
            3 / 5 * (Real.sin (3 / 4 * rr D) * Real.cos (4 / 3 * rr D))) *
            fB (3 / 4 * rr D) (4 / 3 * rr D) β₁ (-1) ^ D))) +
      (8 / 17) ^ 2 * (2 * (4 / 5) * (Real.sin (3 / 4 * rr D) *
        (fA (3 / 4 * rr D) (4 / 3 * rr D) β₁ D 1 ^ D).re *
        ((1 + 3 / 5) / 2 * fB (3 / 4 * rr D) (4 / 3 * rr D) β₁ 1 ^ D -
          (1 - 3 / 5) / 2 * fB (3 / 4 * rr D) (4 / 3 * rr D) β₁ (-1) ^ D))))) * hsr

end Lower
end LargeLoop

open Finset Filter Topology
namespace LargeLoop

/-! ## Parameters of the blow-up -/

section Param

theorem rr_bounds {t : ℕ} (ht : 2 ≤ t) : 1 / (t : ℝ) ^ 2 ≤ rr (t ^ 4 - 1) ∧
    rr (t ^ 4 - 1) ≤ 2 / (t : ℝ) ^ 2 ∧ 0 < rr (t ^ 4 - 1) ∧
    ((t ^ 4 - 1 : ℕ) : ℝ) * rr (t ^ 4 - 1) ^ 2 = 1 := by
  have ht' : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have h4 : 16 ≤ t ^ 4 := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ t ^ 4 := Nat.pow_le_pow_left ht 4
  have hc : ((t ^ 4 - 1 : ℕ) : ℝ) = (t : ℝ) ^ 4 - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have h4' : (16 : ℝ) ≤ (t : ℝ) ^ 4 := by exact_mod_cast h4
  have hpos : (0 : ℝ) < (t : ℝ) ^ 4 - 1 := by linarith
  have hs : 0 < Real.sqrt ((t : ℝ) ^ 4 - 1) := Real.sqrt_pos.2 hpos
  unfold rr
  rw [hc]
  refine ⟨?_, ?_, by positivity, ?_⟩
  · rw [one_div]
    apply inv_anti₀ hs
    apply Real.sqrt_le_iff.2
    exact ⟨by positivity, by nlinarith⟩
  · rw [inv_le_comm₀ hs (by positivity), inv_div]
    apply Real.le_sqrt_of_sq_le
    rw [div_pow]
    have : ((t : ℝ) ^ 2) ^ 2 = (t : ℝ) ^ 4 := by ring
    rw [this]; linarith
  · rw [inv_pow, Real.sq_sqrt hpos.le]
    exact mul_inv_cancel₀ hpos.ne'

theorem exp_small {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : Real.exp (-x) ≤ 1 - x / 2 := by
  have h := Real.add_one_le_exp x
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have : 0 ≤ 1 - x / 2 := by linarith
  nlinarith [mul_le_mul_of_nonneg_left h this]

/-- The constants used in the dephasing estimate. -/
theorem param_hyp {t : ℕ} (ht : 10 ^ 7 ≤ t) (γ₁ β₁ γ₂ : ℝ)
    (ha1 : rr (t ^ 4 - 1) / 200 ≤ |Real.sin γ₁|) (ha2 : |Real.sin γ₁| ≤ 320 * rr (t ^ 4 - 1))
    (hb : 1 / 200 ≤ |Real.sin (2 * β₁)|)
    (hg1 : rr (t ^ 4 - 1) / 200 ≤ |Real.sin γ₂|) (hg2 : |Real.sin γ₂| ≤ 80 * rr (t ^ 4 - 1)) :
    t * |Real.sin (2 * β₁) * Real.sin γ₂| ≤ 1 / 2 ∧
    (1 / 1280000 : ℝ) ≤ (1 - |Real.cos (2 * γ₁)| ^ ((t ^ 3 - 1) * t)) / 8 -
      2 * (t * |Real.sin γ₁|) ^ 2 - 3 * (t * |Real.sin (2 * β₁) * Real.sin γ₂|) ^ 4 ∧
    1 / (40000 * (t : ℝ)) ≤ t * |Real.sin (2 * β₁) * Real.sin γ₂| := by
  obtain ⟨r1, r2, r0, rD⟩ := rr_bounds (t := t) (le_trans (by norm_num) ht)
  set r := rr (t ^ 4 - 1) with hr
  have ht' : (10 : ℝ) ^ 7 ≤ t := by exact_mod_cast ht
  have tpos : (0 : ℝ) < t := lt_of_lt_of_le (by norm_num) ht'
  set τ := (t : ℝ) * |Real.sin (2 * β₁) * Real.sin γ₂| with hτ
  have hτu : τ ≤ 160 / t := by
    have h1 : |Real.sin (2 * β₁) * Real.sin γ₂| ≤ 80 * (2 / (t : ℝ) ^ 2) := by
      rw [abs_mul]
      calc |Real.sin (2 * β₁)| * |Real.sin γ₂| ≤ 1 * (80 * (2 / (t : ℝ) ^ 2)) :=
            mul_le_mul (Real.abs_sin_le_one _) (hg2.trans (by linarith)) (abs_nonneg _) zero_le_one
        _ = _ := one_mul _
    calc τ ≤ t * (80 * (2 / (t : ℝ) ^ 2)) := mul_le_mul_of_nonneg_left h1 tpos.le
      _ = 160 / t := by field_simp; norm_num
  have hτ0 : 0 ≤ τ := by positivity
  have hτs : τ ≤ 1.6e-5 := by
    refine hτu.trans ?_
    rw [div_le_iff₀ tpos]
    linarith
  have hsg : (t : ℝ) * |Real.sin γ₁| ≤ 6.4e-5 := by
    calc (t : ℝ) * |Real.sin γ₁| ≤ t * (320 * (2 / (t : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left (ha2.trans (by linarith)) tpos.le
      _ = 640 / t := by field_simp; norm_num
      _ ≤ _ := by rw [div_le_iff₀ tpos]; linarith
  refine ⟨by linarith, ?_, ?_⟩
  · have hcos : |Real.cos (2 * γ₁)| ^ ((t ^ 3 - 1) * t) ≤ 1 - 1 / 80000 := by
      have e : Real.cos (2 * γ₁) = 1 - 2 * |Real.sin γ₁| ^ 2 := by
        rw [sq_abs, Real.cos_two_mul]; linarith [Real.sin_sq_add_cos_sq γ₁]
      have hs1 : |Real.sin γ₁| ≤ 1e-4 := by
        refine (le_mul_of_one_le_left (abs_nonneg _) (by linarith : (1 : ℝ) ≤ t)).trans ?_
        linarith
      have hs2 : |Real.sin γ₁| ^ 2 ≤ 1e-8 :=
        (pow_le_pow_left₀ (abs_nonneg _) hs1 2).trans (by norm_num)
      have hnn : 0 ≤ Real.cos (2 * γ₁) := by rw [e]; linarith
      rw [abs_of_nonneg hnn, e]
      have hl : (r / 200) ^ 2 ≤ |Real.sin γ₁| ^ 2 := pow_le_pow_left₀ (by positivity) ha1 2
      refine (one_sub_pow_le _ (by linarith) _).trans ?_
      have hN : (1 : ℝ) / 2 ≤ (((t ^ 3 - 1) * t : ℕ) : ℝ) * r ^ 2 := by
        have hc : (((t ^ 3 - 1) * t : ℕ) : ℝ) = (t : ℝ) ^ 4 - t := by
          have : 1 ≤ t ^ 3 := Nat.one_le_pow _ _ (by omega)
          rw [Nat.cast_mul, Nat.cast_sub this]; push_cast; ring
        have h4 : ((t ^ 4 - 1 : ℕ) : ℝ) = (t : ℝ) ^ 4 - 1 := by
          have : 1 ≤ t ^ 4 := Nat.one_le_pow _ _ (by omega)
          rw [Nat.cast_sub this]; push_cast; ring
        have h5 : ((t : ℝ) ^ 4 - 1) / 2 ≤ (t : ℝ) ^ 4 - t := by
          have : 2 * (t : ℝ) ≤ (t : ℝ) ^ 4 := by
            have h3 : (2 : ℝ) ≤ (t : ℝ) ^ 3 := by
              calc (2 : ℝ) ≤ t := by linarith
                _ = (t : ℝ) ^ 1 := (pow_one _).symm
                _ ≤ (t : ℝ) ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
            calc 2 * (t : ℝ) ≤ (t : ℝ) ^ 3 * t := mul_le_mul_of_nonneg_right h3 tpos.le
              _ = _ := by ring
          linarith
        rw [h4] at rD
        rw [hc]
        calc (1 : ℝ) / 2 = ((t : ℝ) ^ 4 - 1) / 2 * r ^ 2 := by linarith
          _ ≤ _ := mul_le_mul_of_nonneg_right h5 (sq_nonneg _)
      have hx : (1 : ℝ) / 40000 ≤ (((t ^ 3 - 1) * t : ℕ) : ℝ) * (2 * |Real.sin γ₁| ^ 2) := by
        calc (1 : ℝ) / 40000 ≤ (((t ^ 3 - 1) * t : ℕ) : ℝ) * r ^ 2 * (2 / 40000) := by linarith
          _ = (((t ^ 3 - 1) * t : ℕ) : ℝ) * (2 * (r / 200) ^ 2) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      calc _ ≤ Real.exp (-(1 / 40000)) := Real.exp_le_exp.2 (by linarith)
        _ ≤ 1 - 1 / 40000 / 2 := exp_small (by norm_num) (by norm_num)
        _ = _ := by norm_num
    have h1 : (t * |Real.sin γ₁|) ^ 2 ≤ 5e-9 :=
      (pow_le_pow_left₀ (by positivity) hsg 2).trans (by norm_num)
    have h2 : τ ^ 4 ≤ 1e-9 := (pow_le_pow_left₀ hτ0 hτs 4).trans (by norm_num)
    linarith
  · rw [hτ, abs_mul]
    have : (1 / 200 : ℝ) * ((1 / (t : ℝ) ^ 2) / 200) ≤ |Real.sin (2 * β₁)| * |Real.sin γ₂| :=
      mul_le_mul hb (le_trans (by linarith) hg1) (by positivity) (abs_nonneg _)
    calc 1 / (40000 * (t : ℝ)) = t * ((1 / 200 : ℝ) * ((1 / (t : ℝ) ^ 2) / 200)) := by
          field_simp; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left this tpos.le

/-- The error term of the blow-up is eventually negligible. -/
theorem param_err : ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t → 10 ^ 7 ≤ t → ∀ S τ : ℝ, 0 ≤ S →
    S ≤ 80 * rr (t ^ 4 - 1) → 1 / (40000 * (t : ℝ)) ≤ τ → τ ≤ 1 / 2 →
    16 * ((1 + S) ^ (2 * t) * Real.sqrt (1 - 1 / 1280000 * τ ^ 2) ^ (t ^ 3 - 1)) ≤
      0.05 * rr (t ^ 4 - 1) := by
  set c : ℝ := 1 / (4 * 1280000 * 1600000000) with hc
  have hc0 : 0 < c := by rw [hc]; norm_num
  have hlim : Tendsto (fun t : ℕ => (t : ℝ) ^ 2 * Real.exp (-c * t)) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2)
    have h2 : Tendsto (fun t : ℕ => c * (t : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop hc0
    have h3 := (h.comp h2).const_mul (1 / c ^ 2)
    rw [mul_zero] at h3
    refine h3.congr fun t => ?_
    simp only [Function.comp]
    rw [neg_mul]
    field_simp
  have hsmall : (0 : ℝ) < 0.05 / (16 * Real.exp 320) := by positivity
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hsmall))
  refine ⟨t₀, fun t ht htb S τ hS0 hS hτ1 hτ2 => ?_⟩
  have hb := ht₀ t ht
  obtain ⟨r1, r2, r0, rD⟩ := rr_bounds (t := t) (le_trans (by norm_num) htb)
  set r := rr (t ^ 4 - 1) with hr
  have ht' : (10 : ℝ) ^ 7 ≤ t := by exact_mod_cast htb
  have tpos : (0 : ℝ) < t := lt_of_lt_of_le (by norm_num) ht'
  have e1 : (1 + S) ^ (2 * t) ≤ Real.exp 320 := by
    have h1 : 1 + S ≤ Real.exp (160 / (t : ℝ) ^ 2) := by
      have := Real.add_one_le_exp (160 / (t : ℝ) ^ 2)
      have h2 : S ≤ 160 / (t : ℝ) ^ 2 := by
        refine hS.trans ?_
        calc 80 * r ≤ 80 * (2 / (t : ℝ) ^ 2) := by linarith
          _ = _ := by ring
      linarith
    calc (1 + S) ^ (2 * t) ≤ Real.exp (160 / (t : ℝ) ^ 2) ^ (2 * t) :=
          pow_le_pow_left₀ (by linarith) h1 _
      _ = Real.exp (320 / t) := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; field_simp; norm_num
      _ ≤ Real.exp 320 := by
          apply Real.exp_le_exp.2
          rw [div_le_iff₀ tpos]; linarith
  have e2 : Real.sqrt (1 - 1 / 1280000 * τ ^ 2) ^ (t ^ 3 - 1) ≤ Real.exp (-c * t) := by
    have h1 : Real.sqrt (1 - 1 / 1280000 * τ ^ 2) ≤ Real.exp (-(1 / 1280000 * τ ^ 2 / 2)) := by
      apply Real.sqrt_le_iff.2
      refine ⟨(Real.exp_pos _).le, ?_⟩
      rw [← Real.exp_nat_mul]
      have := Real.add_one_le_exp (-(1 / 1280000 * τ ^ 2))
      have e : ((2 : ℕ) : ℝ) * -(1 / 1280000 * τ ^ 2 / 2) = -(1 / 1280000 * τ ^ 2) := by
        push_cast; ring
      rw [e]; linarith
    refine (pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 _).trans ?_
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.2
    have hm : (t : ℝ) ^ 3 / 2 ≤ ((t ^ 3 - 1 : ℕ) : ℝ) := by
      have : 1 ≤ t ^ 3 := Nat.one_le_pow _ _ (by omega)
      rw [Nat.cast_sub this]
      push_cast
      have h3 : (2 : ℝ) ≤ (t : ℝ) ^ 3 := by
        calc (2 : ℝ) ≤ t := by linarith
          _ = (t : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (t : ℝ) ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
      linarith
    have hτsq : (1 / (40000 * (t : ℝ))) ^ 2 ≤ τ ^ 2 := pow_le_pow_left₀ (by positivity) hτ1 2
    have h2 : c * t ≤ ((t ^ 3 - 1 : ℕ) : ℝ) * (1 / 1280000 * τ ^ 2 / 2) := by
      calc c * t = (t : ℝ) ^ 3 / 2 * (1 / 1280000 * (1 / (40000 * (t : ℝ))) ^ 2 / 2) := by
            rw [hc]; field_simp; norm_num
        _ ≤ _ := by
            apply mul_le_mul hm _ (by positivity) (Nat.cast_nonneg _)
            linarith
    linarith
  calc 16 * ((1 + S) ^ (2 * t) * Real.sqrt (1 - 1 / 1280000 * τ ^ 2) ^ (t ^ 3 - 1))
      ≤ 16 * (Real.exp 320 * Real.exp (-c * t)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul e1 e2 (pow_nonneg (Real.sqrt_nonneg _) _) (Real.exp_pos _).le
    _ = (16 * Real.exp 320) * ((t : ℝ) ^ 2 * Real.exp (-c * t)) * (1 / (t : ℝ) ^ 2) := by field_simp
    _ ≤ (16 * Real.exp 320) * (0.05 / (16 * Real.exp 320)) * (1 / (t : ℝ) ^ 2) := by
        gcongr
    _ = 0.05 * (1 / (t : ℝ) ^ 2) := by
        rw [mul_div_cancel₀ _ (by positivity)]
    _ ≤ 0.05 * r := by linarith

end Param
end LargeLoop

open Finset Filter Topology
namespace LargeLoop

/-! ## Graphs -/

section Graphs
open scoped Classical

variable {V P : Type*} [Fintype V] [Fintype P]

/-- Bipartite and 4-cycle free. -/
structure Good (H : SimpleGraph P) : Prop where
  bip : ∃ col : P → Bool, ∀ x y, H.Adj x y → col x ≠ col y
  c4 : ∀ x y a b, x ≠ y → H.Adj x a → H.Adj y a → H.Adj x b → H.Adj y b → a = b

theorem Good.blow {H : SimpleGraph P} (h : Good H) (π : V → P) : Blow (H.comap π) H π :=
  ⟨fun _ _ => Iff.rfl, h.bip, h.c4⟩

theorem Good.blow_id {H : SimpleGraph P} (h : Good H) : Blow H H id :=
  ⟨fun _ _ => Iff.rfl, h.bip, h.c4⟩

theorem nbrs_x {H : SimpleGraph P} (h : Good H) {x y : P} (hxy : H.Adj x y) :
    ((nbrs H x y).filter fun g => H.Adj g x).card = deg H x - 1 := by
  rw [← card_nbr_ne hxy]
  congr 1
  ext z
  simp only [nbrs, mem_filter, mem_univ, true_and, H.adj_comm x z]
  constructor
  · rintro ⟨h1 | h1, h2⟩
    · exact absurd h1.1 (h.blow_id.irr h2 hxy)
    · exact h1
  · exact fun h1 => ⟨Or.inr h1, h1.1⟩

theorem nbrs_y {H : SimpleGraph P} (h : Good H) {x y : P} (hxy : H.Adj x y) :
    ((nbrs H x y).filter fun g => H.Adj g y).card = deg H y - 1 := by
  rw [← card_nbr_ne hxy.symm]
  congr 1
  ext z
  simp only [nbrs, mem_filter, mem_univ, true_and, H.adj_comm y z]
  constructor
  · rintro ⟨h1 | h1, h2⟩
    · exact h1
    · exact absurd h1.1 (h.blow_id.irr h2 hxy.symm)
  · exact fun h1 => ⟨Or.inl h1, h1.1⟩

theorem fib_disj (π : V → P) (S : Finset P) : (S : Set P).PairwiseDisjoint (fib π) := by
  intro g _ h _ hne
  refine Finset.disjoint_left.2 fun w h1 h2 => hne ?_
  rw [mem_fib] at h1 h2
  exact h1.symm.trans h2

theorem out_card {G : SimpleGraph V} {H : SimpleGraph P} {π : V → P} (B : Blow G H π) {x y g : P}
    (hg : g ∈ nbrs H x y) (s : ℕ) (hs : ∀ z, H.Adj g z → (fib π z).card = s) :
    (out H π x y g).card = (deg H g - 1) * s := by
  have : out H π x y g = (univ.filter fun z => H.Adj g z ∧ z ≠ par H x y g).biUnion (fib π) := by
    ext w
    simp [out, mem_fib]
  rw [this, Finset.card_biUnion (fun a ha b hb hne => fib_disj π univ (by simp) (by simp) hne),
    Finset.sum_const_nat (m := s), card_nbr_ne (B.par_adj hg)]
  intro z hz
  exact hs z (by simpa using (mem_filter.1 hz).2.1)

theorem deg_blow {G : SimpleGraph V} {H : SimpleGraph P} {π : V → P} (B : Blow G H π) (u : V)
    (s : ℕ) (hs : ∀ z, H.Adj (π u) z → (fib π z).card = s) : deg G u = deg H (π u) * s := by
  have : (univ.filter fun w => G.Adj u w) = (univ.filter fun z => H.Adj (π u) z).biUnion (fib π) := by
    ext w
    simp [mem_fib, B.adj]
  unfold deg
  rw [this, Finset.card_biUnion (fun a ha b hb hne => fib_disj π univ (by simp) (by simp) hne),
    Finset.sum_const_nat (m := s)]
  intro z hz
  exact hs z (by simpa using hz)

/-- Point-line incidence graph: points `(x, y)`, lines `(m, c)`, incident when `y = m x + c`. -/
def lineG (k Q : ℕ) : SimpleGraph (Bool × (Fin k × ZMod Q)) where
  Adj u v := (u.1 = true ∧ v.1 = false ∧ u.2.2 = (v.2.1 : ℕ) * (u.2.1 : ℕ) + v.2.2) ∨
    (v.1 = true ∧ u.1 = false ∧ v.2.2 = (u.2.1 : ℕ) * (v.2.1 : ℕ) + u.2.2)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by rcases h with h | h <;> simp [h.1] at h⟩

theorem cast_inj {k Q : ℕ} (hkQ : k ≤ Q) {a b : Fin k} (h : ((a : ℕ) : ZMod Q) = ((b : ℕ) : ZMod Q)) :
    a = b := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rw [Nat.mod_eq_of_lt (lt_of_lt_of_le a.2 hkQ), Nat.mod_eq_of_lt (lt_of_lt_of_le b.2 hkQ)] at h
  exact Fin.ext h

theorem lineG_good (k Q : ℕ) [Fact Q.Prime] (hkQ : k ≤ Q) : Good (lineG k Q) := by
  refine ⟨⟨Prod.fst, ?_⟩, ?_⟩
  · rintro x y (h | h) <;> simp [h.1, h.2.1]
  · rintro ⟨tx, x1, x2⟩ ⟨ty, y1, y2⟩ ⟨ta, a1, a2⟩ ⟨tb, b1, b2⟩ hne h1 h2 h3 h4
    simp only [lineG] at h1 h2 h3 h4
    cases tx <;> cases ty <;> cases ta <;> cases tb <;> simp at h1 h2 h3 h4
    · -- `x, y` lines, `a, b` points
      have key : (((x1 : ℕ) : ZMod Q) - ((y1 : ℕ) : ZMod Q)) *
          (((a1 : ℕ) : ZMod Q) - ((b1 : ℕ) : ZMod Q)) = 0 := by linear_combination h2 - h1 + h3 - h4
      rcases mul_eq_zero.1 key with h | h
      · have e := cast_inj hkQ (sub_eq_zero.1 h)
        subst e
        have : x2 = y2 := by linear_combination h2 - h1
        subst this
        exact absurd rfl hne
      · have e := cast_inj hkQ (sub_eq_zero.1 h)
        subst e
        have : a2 = b2 := by rw [h1, h3]
        subst this
        rfl
    · -- `x, y` points, `a, b` lines
      have key : (((x1 : ℕ) : ZMod Q) - ((y1 : ℕ) : ZMod Q)) *
          (((a1 : ℕ) : ZMod Q) - ((b1 : ℕ) : ZMod Q)) = 0 := by linear_combination h2 - h1 + h3 - h4
      rcases mul_eq_zero.1 key with h | h
      · have e := cast_inj hkQ (sub_eq_zero.1 h)
        subst e
        have : x2 = y2 := by rw [h1, h2]
        subst this
        exact absurd rfl hne
      · have e := cast_inj hkQ (sub_eq_zero.1 h)
        subst e
        have : a2 = b2 := by linear_combination h3 - h1
        subst this
        rfl

theorem lineG_deg (k Q : ℕ) [NeZero Q] (v : Bool × (Fin k × ZMod Q)) : deg (lineG k Q) v = k := by
  unfold deg
  obtain ⟨tv, v1, v2⟩ := v
  cases tv
  · have : (univ.filter fun w => (lineG k Q).Adj (false, v1, v2) w) =
        (univ : Finset (Fin k)).image fun m =>
          ((true, m, ((v1 : ℕ) : ZMod Q) * ((m : ℕ) : ZMod Q) + v2) : Bool × (Fin k × ZMod Q)) := by
      ext ⟨tw, w1, w2⟩
      simp only [lineG, mem_filter, mem_univ, true_and, mem_image, Prod.mk.injEq]
      constructor
      · rintro (h | h)
        · simp at h
        · exact ⟨w1, h.1.symm, rfl, h.2.symm⟩
      · rintro ⟨m, h1, h2, h3⟩
        subst h2
        exact Or.inr ⟨h1.symm, h3.symm⟩
    rw [this, Finset.card_image_of_injective]
    · simp
    · intro a b h; simpa using (Prod.ext_iff.1 (Prod.ext_iff.1 h).2).1
  · have : (univ.filter fun w => (lineG k Q).Adj (true, v1, v2) w) =
        (univ : Finset (Fin k)).image fun m =>
          ((false, m, v2 - ((m : ℕ) : ZMod Q) * ((v1 : ℕ) : ZMod Q)) : Bool × (Fin k × ZMod Q)) := by
      ext ⟨tw, w1, w2⟩
      simp only [lineG, mem_filter, mem_univ, true_and, mem_image, Prod.mk.injEq]
      constructor
      · rintro (h | h)
        · refine ⟨w1, h.1.symm, rfl, ?_⟩
          rw [h.2]; ring
        · simp at h
      · rintro ⟨m, h1, h2, h3⟩
        subst h2
        refine Or.inl ⟨h1.symm, ?_⟩
        rw [← h3]; ring
    rw [this, Finset.card_image_of_injective]
    · simp
    · intro a b h; simpa using (Prod.ext_iff.1 (Prod.ext_iff.1 h).2).1

theorem Good.sum {P₁ P₂ : Type*} {H₁ : SimpleGraph P₁} {H₂ : SimpleGraph P₂} (h₁ : Good H₁)
    (h₂ : Good H₂) : Good (H₁ ⊕g H₂) := by
  obtain ⟨c1, k1⟩ := h₁.bip
  obtain ⟨c2, k2⟩ := h₂.bip
  refine ⟨⟨Sum.elim c1 c2, ?_⟩, ?_⟩
  · rintro (x | x) (y | y) h <;> simp at h ⊢
    · simpa using k1 _ _ h
    · simpa using k2 _ _ h
  · rintro (x | x) (y | y) (a | a) (b | b) hne h1 h2 h3 h4 <;> simp at h1 h2 h3 h4 hne ⊢
    · exact h₁.c4 x y a b hne h1 h2 h3 h4
    · exact h₂.c4 x y a b hne h1 h2 h3 h4

/-- Large-loop graphs: bipartite, no cycle of length less than `2p+2`. -/
def IsLargeLoop (p : ℕ) (G : SimpleGraph V) : Prop :=
  G.IsBipartite ∧ ((2 * p + 2 : ℕ) : ℕ∞) ≤ G.egirth

theorem good_of_largeLoop {H : SimpleGraph P} (h : IsLargeLoop 2 H) : Good H := by
  obtain ⟨⟨C⟩, hg⟩ := h
  refine ⟨⟨fun x => decide (C x = 0), ?_⟩, ?_⟩
  · intro x y hxy
    have := C.valid hxy
    intro h
    simp only [decide_eq_decide] at h
    apply this
    have hx := (C x).2
    have hy := (C y).2
    apply Fin.ext
    simp only [Fin.ext_iff] at h
    have e0 : ((0 : Fin 2) : ℕ) = 0 := rfl
    rw [e0] at h
    omega
  · intro x y a b hxy h1 h2 h3 h4
    by_contra hab
    let w : H.Walk x x := .cons h1 (.cons h2.symm (.cons h4 (.cons h3.symm .nil)))
    have hw : w.IsCycle := by
      rw [SimpleGraph.Walk.cons_isCycle_iff]
      refine ⟨?_, ?_⟩
      · rw [SimpleGraph.Walk.isPath_def]
        simp [hab, h1.ne', h2.ne', h3.ne', h4.ne, hxy, hxy.symm, h3.ne, h2.ne, h4.ne']
      · simp [h1.ne, h1.ne', hab, hxy, h3.ne, h3.ne']
    have := SimpleGraph.le_egirth.1 hg x w hw
    simp [w] at this
    norm_num at this

theorem good_bipartite {H : SimpleGraph P} (h : Good H) : H.IsBipartite := by
  obtain ⟨col, hc⟩ := h.bip
  refine ⟨SimpleGraph.Coloring.mk (fun x => if col x then 0 else 1) ?_⟩
  intro x y hxy
  have := hc x y hxy
  cases h1 : col x <;> cases h2 : col y <;> simp_all

theorem largeLoop_of_good {H : SimpleGraph P} (h : Good H) : IsLargeLoop 2 H := by
  refine ⟨good_bipartite h, ?_⟩
  rw [SimpleGraph.le_egirth]
  intro a w hw
  have h3 := hw.three_le_length
  have heven : Even w.length := by
    exact SimpleGraph.isBipartite_iff_forall_walk_even_length.1 (good_bipartite h) a w
  have h4 : w.length ≠ 4 := by
    intro hl
    match w, hw, hl with
    | .cons (v := b) h1 (.cons (v := c) h2 (.cons (v := d) h3' (.cons h4' .nil))), hw, _ =>
      rw [SimpleGraph.Walk.cons_isCycle_iff] at hw
      have hp := hw.1
      rw [SimpleGraph.Walk.isPath_def] at hp
      simp at hp
      have hac : a ≠ c := by tauto
      have := h.c4 a c b d hac h1 h2.symm h4'.symm h3'
      tauto
  obtain ⟨m, hm⟩ := heven
  have : 6 ≤ w.length := by omega
  exact_mod_cast this

end Graphs
end LargeLoop

open Finset Filter Topology
namespace LargeLoop

/-! ## The counterexample -/

section Final
open scoped Classical

variable {V P : Type*} [Fintype V] [Fintype P]

theorem expCut_rows (G : SimpleGraph V) (l : List (ℝ × ℝ)) :
    expCut G l = ∑ u, ∑ v ∈ univ.filter (fun v => G.Adj u v), (1 - corr G l u v) / 4 := by
  rw [expCut_eq, Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_filter]

theorem expCut_le (G : SimpleGraph V) (l : List (ℝ × ℝ)) (d : ℕ) (hd : ∀ v, deg G v = d) (X : V → ℝ)
    (hX : ∀ u v, G.Adj u v → -corr G l u v ≤ X u) :
    expCut G l ≤ ∑ u, (d : ℝ) * ((1 + X u) / 4) := by
  rw [expCut_rows]
  refine Finset.sum_le_sum fun u _ => ?_
  have h : ∀ v ∈ univ.filter (fun v => G.Adj u v), (1 - corr G l u v) / 4 ≤ (1 + X u) / 4 := by
    intro v hv
    have := hX u v (by simpa using hv)
    linarith
  refine (Finset.sum_le_card_nsmul _ _ _ h).trans (le_of_eq ?_)
  rw [nsmul_eq_mul]
  congr 2
  exact hd u

theorem expCut_const (G : SimpleGraph V) (l : List (ℝ × ℝ)) (d : ℕ) (hd : ∀ v, deg G v = d) (E : ℝ)
    (hE : ∀ u v, G.Adj u v → corr G l u v = E) :
    expCut G l = (Fintype.card V : ℝ) * (d * ((1 - E) / 4)) := by
  rw [expCut_rows]
  have : ∀ u, ∑ v ∈ univ.filter (fun v => G.Adj u v), (1 - corr G l u v) / 4 = d * ((1 - E) / 4) := by
    intro u
    rw [Finset.sum_congr rfl fun v hv => by rw [hE u v (by simpa using hv)], Finset.sum_const,
      nsmul_eq_mul]
    congr 2
    exact hd u
  simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem cutVal_le (G : SimpleGraph V) (d : ℕ) (hd : ∀ v, deg G v = d) (x : V → Bool) :
    (cutVal G x : ℝ) ≤ (Fintype.card V : ℝ) * d / 2 := by
  rw [cutVal_eq, Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product]
  have : ∀ u, ∑ v, (if G.Adj u v then (1 - sgn (x u) * sgn (x v)) / 4 else 0) ≤ (d : ℝ) / 2 := by
    intro u
    rw [← Finset.sum_filter]
    have h : ∀ v ∈ univ.filter (fun v => G.Adj u v), (1 - sgn (x u) * sgn (x v)) / 4 ≤ (1 : ℝ) / 2 := by
      intro v _
      cases x u <;> cases x v <;> norm_num [sgn]
    refine (Finset.sum_le_card_nsmul _ _ _ h).trans (le_of_eq ?_)
    rw [nsmul_eq_mul, show (univ.filter fun v => G.Adj u v).card = d from hd u]
    ring
  refine (Finset.sum_le_sum fun u _ => this u).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

theorem maxCut_eq (G : SimpleGraph V) (d : ℕ) (hd : ∀ v, deg G v = d) (col : V → Bool)
    (hc : ∀ x y, G.Adj x y → col x ≠ col y) : (maxCut G : ℝ) = (Fintype.card V : ℝ) * d / 2 := by
  apply le_antisymm
  · unfold maxCut
    obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_sup (univ : Finset (V → Bool)) ⟨col, by simp⟩
      (fun x => cutVal G x)
    rw [hx]
    exact cutVal_le G d hd x
  · have h1 : cutVal G col ≤ maxCut G :=
      Finset.le_sup (f := fun x : V → Bool => cutVal G x) (Finset.mem_univ col)
    have h2 : (cutVal G col : ℝ) = (Fintype.card V : ℝ) * d / 2 := by
      rw [cutVal_eq, Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product]
      have : ∀ u, ∑ v, (if G.Adj u v then (1 - sgn (col u) * sgn (col v)) / 4 else 0) = (d : ℝ) / 2 := by
        intro u
        rw [← Finset.sum_filter]
        rw [Finset.sum_congr rfl fun v hv => show (1 - sgn (col u) * sgn (col v)) / 4 = (1 : ℝ) / 2 by
          have := hc u v (by simpa using hv)
          revert this
          cases col u <;> cases col v <;> norm_num [sgn]]
        rw [Finset.sum_const, nsmul_eq_mul, show (univ.filter fun v => G.Adj u v).card = d from hd u]
        ring
      rw [Finset.sum_congr rfl fun u _ => this u, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    rw [← h2]
    exact_mod_cast h1

theorem expCut_le_maxCut (G : SimpleGraph V) (l : List (ℝ × ℝ)) : expCut G l ≤ maxCut G := by
  unfold expCut
  have h : ∀ x : V → Bool, (cutVal G x : ℝ) ≤ maxCut G := fun x => by
    have : cutVal G x ≤ maxCut G :=
      Finset.le_sup (f := fun x : V → Bool => cutVal G x) (Finset.mem_univ x)
    exact_mod_cast this
  calc ∑ x, ‖qaoa G l x‖ ^ 2 * (cutVal G x : ℝ) ≤ ∑ x, ‖qaoa G l x‖ ^ 2 * (maxCut G : ℝ) :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (by positivity)
    _ = maxCut G := by rw [← Finset.sum_mul, norm_qaoa, one_mul]

theorem ofFn_two (θ : Fin 2 → ℝ × ℝ) :
    List.ofFn θ = [((θ 0).1, (θ 0).2), ((θ 1).1, (θ 1).2)] := by
  simp [List.ofFn_succ]

/-- The QAOA value of every large-loop graph, and its consequences. -/
theorem largeLoop_perf [Nonempty V] {H : SimpleGraph V} (hL : IsLargeLoop 2 H) (D : ℕ)
    (hd : ∀ v, deg H v = D + 1) (γ₁ β₁ γ₂ β₂ : ℝ) :
    (1 - treeE D γ₁ β₁ γ₂ β₂) / 2 ≤ perf 2 H := by
  have hG := good_of_largeLoop hL
  have B := hG.blow_id
  have hfib : ∀ g : V, fib (id : V → V) g = {g} := by
    intro g; ext w; simp [fib]
  have hcorr : ∀ u v, H.Adj u v → corr H [(γ₁, β₁), (γ₂, β₂)] u v = treeE D γ₁ β₁ γ₂ β₂ := by
    intro u v huv
    apply corr_tree B D huv (hfib u) (hfib v)
    · intro g _; rw [hfib]; simp
    · intro g hg
      rw [out_card B hg 1 (fun z _ => by rw [hfib]; simp), hd]
      simp
    · have := nbrs_x hG huv
      rw [hd, Nat.add_sub_cancel] at this
      exact this
    · have := nbrs_y hG huv
      rw [hd, Nat.add_sub_cancel] at this
      exact this
  obtain ⟨col, hc⟩ := hG.bip
  have hm := maxCut_eq H (D + 1) hd col hc
  have hv := expCut_const H [(γ₁, β₁), (γ₂, β₂)] (D + 1) hd _ hcorr
  have hcard : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hpos : (0 : ℝ) < maxCut H := by rw [hm]; positivity
  unfold perf
  rw [le_div_iff₀ hpos]
  have hle : expCut H (List.ofFn ![(γ₁, β₁), (γ₂, β₂)]) ≤
      ⨆ θ : Fin 2 → ℝ × ℝ, expCut H (List.ofFn θ) := by
    apply le_ciSup (f := fun θ : Fin 2 → ℝ × ℝ => expCut H (List.ofFn θ))
    exact ⟨maxCut H, by rintro _ ⟨θ, rfl⟩; exact expCut_le_maxCut H _⟩
  refine le_trans (le_of_eq ?_) hle
  rw [ofFn_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hv, hm]
  push_cast
  ring

end Final
end LargeLoop

open Finset Filter Topology
namespace LargeLoop

/-! ## A connected base graph -/

section Conn
open scoped Classical

/-- Parameters: `n` cyclically arranged levels, of which the first `n₁` carry groups of size one and
the others groups of size `t`; each level has `h' t` vertices over every element of `ZMod Q`. -/
structure Par where
  n : ℕ
  n₁ : ℕ
  t : ℕ
  h' : ℕ
  Q : ℕ

abbrev Par.h (c : Par) : ℕ := c.h' * c.t

abbrev CV (c : Par) := Bool × (Fin c.n × (Fin c.h × ZMod c.Q))

variable {c : Par}

def grp (c : Par) (j : Fin c.n) (a : Fin c.h) : Fin c.h :=
  if j.1 < c.n₁ then a else ⟨a.1 / c.t, lt_of_le_of_lt (Nat.div_le_self _ _) a.2⟩

def cpi (c : Par) (v : CV c) : CV c := (v.1, v.2.1, grp c v.2.1 v.2.2.1, v.2.2.2)

def used (p : CV c) : Prop := p.2.1.1 < c.n₁ ∨ p.2.2.1.1 < c.h'

def code (p : CV c) : ℕ := p.2.1.1 * c.h + p.2.2.1.1

def lev (p : CV c) : ℕ := p.2.1.1

/-- Level relation between a point level `j` and a line level `j'`. -/
def RL (n j j' : ℕ) : Prop := j' = j ∨ j = j' + 1 ∨ (j = 0 ∧ j' + 1 = n)

def EE' (p q : CV c) : Prop :=
  p.1 = true ∧ q.1 = false ∧ used p ∧ used q ∧ RL c.n (lev p) (lev q) ∧
    p.2.2.2 = (code q : ZMod c.Q) * (code p : ZMod c.Q) + q.2.2.2

def cH (c : Par) : SimpleGraph (CV c) where
  Adj p q := EE' p q ∨ EE' q p
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun p h => by rcases h with h | h <;> (have h1 := h.1; have h2 := h.2.1; simp [h1] at h2)⟩

def cG (c : Par) : SimpleGraph (CV c) := (cH c).comap (cpi c)

theorem code_lt (p : CV c) : code p < c.n * c.h := by
  unfold code
  have h1 := p.2.1.2
  have h2 := p.2.2.1.2
  calc p.2.1.1 * c.h + p.2.2.1.1 < p.2.1.1 * c.h + c.h := by omega
    _ = (p.2.1.1 + 1) * c.h := by ring
    _ ≤ c.n * c.h := Nat.mul_le_mul_right _ h1

theorem code_inj {p q : CV c} (h : code p = code q) : p.2.1 = q.2.1 ∧ p.2.2.1 = q.2.2.1 := by
  unfold code at h
  have h1 := p.2.2.1.2
  have h2 := q.2.2.1.2
  have hpos : 0 < c.h := lt_of_le_of_lt (Nat.zero_le _) h1
  have e1 : p.2.1.1 = q.2.1.1 := by
    have a1 : (p.2.1.1 * c.h + p.2.2.1.1) / c.h = p.2.1.1 := by
      rw [mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt h1, add_zero]
    have a2 : (q.2.1.1 * c.h + q.2.2.1.1) / c.h = q.2.1.1 := by
      rw [mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt h2, add_zero]
    rw [← a1, ← a2, h]
  refine ⟨Fin.ext e1, Fin.ext ?_⟩
  rw [e1] at h
  omega

theorem code_cast (hQ : c.n * c.h ≤ c.Q) {p q : CV c}
    (h : (code p : ZMod c.Q) = (code q : ZMod c.Q)) : p.2.1 = q.2.1 ∧ p.2.2.1 = q.2.2.1 := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rw [Nat.mod_eq_of_lt (lt_of_lt_of_le (code_lt p) hQ),
    Nat.mod_eq_of_lt (lt_of_lt_of_le (code_lt q) hQ)] at h
  exact code_inj h

theorem CV_ext {p q : CV c} (h1 : p.1 = q.1) (h2 : p.2.1 = q.2.1 ∧ p.2.2.1 = q.2.2.1)
    (h3 : p.2.2.2 = q.2.2.2) : p = q :=
  Prod.ext h1 (Prod.ext h2.1 (Prod.ext h2.2 h3))

theorem cH_good (c : Par) [Fact c.Q.Prime] (hQ : c.n * c.h ≤ c.Q) : Good (cH c) := by
  have side : ∀ {p q : CV c}, (cH c).Adj p q → (p.1 = true → EE' p q) ∧ (p.1 = false → EE' q p) := by
    intro p q h
    rcases h with h | h
    · exact ⟨fun _ => h, fun hf => by have := h.1; simp [hf] at this⟩
    · exact ⟨fun ht => by have := h.2.1; simp [ht] at this, fun _ => h⟩
  refine ⟨⟨Prod.fst, ?_⟩, ?_⟩
  · rintro x y (h | h)
    · rw [h.1, h.2.1]; simp
    · rw [h.1, h.2.1]; simp
  · intro x y a b hne h1 h2 h3 h4
    cases hx : x.1
    · have e1 := (side h1).2 hx
      have hy : y.1 = false := by
        rcases h2 with h | h
        · have := h.2.1; rw [e1.1] at this; simp at this
        · exact h.2.1
      have e2 := (side h2).2 hy
      have e3 := (side h3).2 hx
      have e4 := (side h4).2 hy
      have i1 := e1.2.2.2.2.2
      have i2 := e2.2.2.2.2.2
      have i3 := e3.2.2.2.2.2
      have i4 := e4.2.2.2.2.2
      have key : ((code x : ZMod c.Q) - code y) * ((code a : ZMod c.Q) - code b) = 0 := by
        linear_combination i2 - i1 + i3 - i4
      rcases mul_eq_zero.1 key with h | h
      · have hc := sub_eq_zero.1 h
        have e := code_cast hQ hc
        exact absurd (CV_ext (hx.trans hy.symm) e (by rw [hc] at i1; linear_combination i2 - i1)) hne
      · have hc := sub_eq_zero.1 h
        have e := code_cast hQ hc
        exact CV_ext (e1.1.trans e3.1.symm) e (by rw [i1, i3, hc])
    · have e1 := (side h1).1 hx
      have hy : y.1 = true := by
        rcases h2 with h | h
        · exact h.1
        · have := h.1; rw [e1.2.1] at this; simp at this
      have e2 := (side h2).1 hy
      have e3 := (side h3).1 hx
      have e4 := (side h4).1 hy
      have i1 := e1.2.2.2.2.2
      have i2 := e2.2.2.2.2.2
      have i3 := e3.2.2.2.2.2
      have i4 := e4.2.2.2.2.2
      have key : ((code a : ZMod c.Q) - code b) * ((code x : ZMod c.Q) - code y) = 0 := by
        linear_combination i2 - i1 + i3 - i4
      rcases mul_eq_zero.1 key with h | h
      · have hc := sub_eq_zero.1 h
        have e := code_cast hQ hc
        exact CV_ext (e1.2.1.trans e3.2.1.symm) e (by rw [hc] at i1; linear_combination i3 - i1)
      · have hc := sub_eq_zero.1 h
        have e := code_cast hQ hc
        exact absurd (CV_ext (hx.trans hy.symm) e (by rw [i1, i2, hc])) hne

theorem cpi_used (ht : 0 < c.t) (v : CV c) : used (cpi c v) := by
  unfold used cpi grp
  by_cases h : v.2.1.1 < c.n₁
  · exact Or.inl h
  · right
    simp only [h, ite_false]
    exact (Nat.div_lt_iff_lt_mul ht).2 v.2.2.1.2

/-- Level of the neighbours, away from the wrap-around. -/
theorem lev_step {p q : CV c} (h : (cH c).Adj p q) (h1 : 1 ≤ lev p) (h2 : lev p + 2 ≤ c.n) :
    lev q ≤ lev p + 1 ∧ lev p ≤ lev q + 1 := by
  have hq : lev q < c.n := q.2.1.2
  rcases h with h | h
  · have := h.2.2.2.2.1
    unfold RL at this
    omega
  · have := h.2.2.2.2.1
    unfold RL at this
    omega

theorem adj_used {p q : CV c} (h : (cH c).Adj p q) : used p ∧ used q := by
  rcases h with h | h
  · exact ⟨h.2.2.1, h.2.2.2.1⟩
  · exact ⟨h.2.2.2.1, h.2.2.1⟩

variable [NeZero c.Q]

theorem fib_one {g : CV c} (hg : lev g < c.n₁) : fib (cpi c) g = {g} := by
  ext w
  rw [mem_fib, mem_singleton]
  have hg' : g.2.1.1 < c.n₁ := hg
  constructor
  · intro h
    have e1 : w.2.1 = g.2.1 := by rw [← h]; rfl
    have : cpi c w = w := by
      unfold cpi grp
      rw [e1]
      simp only [hg', ite_true]
      rw [← e1]
    rw [← h, this]
  · rintro rfl
    unfold cpi grp
    simp only [hg', ite_true]

theorem fib_t (ht : 0 < c.t) {g : CV c} (hg : c.n₁ ≤ lev g) (hu : used g) :
    (fib (cpi c) g).card = c.t := by
  have hg' : ¬ g.2.1.1 < c.n₁ := not_lt.2 hg
  have hu' : g.2.2.1.1 < c.h' := by
    rcases hu with h | h
    · exact absurd h hg'
    · exact h
  have hlt : ∀ i : Fin c.t, g.2.2.1.1 * c.t + i.1 < c.h := by
    intro i
    calc g.2.2.1.1 * c.t + i.1 < g.2.2.1.1 * c.t + c.t := by have := i.2; omega
      _ = (g.2.2.1.1 + 1) * c.t := by ring
      _ ≤ c.h' * c.t := Nat.mul_le_mul_right _ hu'
  have : fib (cpi c) g = (univ : Finset (Fin c.t)).image fun i =>
      ((g.1, g.2.1, ⟨g.2.2.1.1 * c.t + i.1, hlt i⟩, g.2.2.2) : CV c) := by
    ext w
    rw [mem_fib, mem_image]
    constructor
    · intro h
      have e0 : w.1 = g.1 := by rw [← h]; rfl
      have e1 : w.2.1 = g.2.1 := by rw [← h]; rfl
      have e2 : grp c w.2.1 w.2.2.1 = g.2.2.1 := by rw [← h]; rfl
      have e3 : w.2.2.2 = g.2.2.2 := by rw [← h]; rfl
      rw [e1] at e2
      unfold grp at e2
      simp only [hg', ite_false] at e2
      have e2' : w.2.2.1.1 / c.t = g.2.2.1.1 := congrArg Fin.val e2
      refine ⟨⟨w.2.2.1.1 % c.t, Nat.mod_lt _ ht⟩, mem_univ _, ?_⟩
      refine CV_ext (p := (g.1, g.2.1, ⟨g.2.2.1.1 * c.t + w.2.2.1.1 % c.t, _⟩, g.2.2.2)) e0.symm
        ⟨e1.symm, Fin.ext ?_⟩ e3.symm
      show g.2.2.1.1 * c.t + w.2.2.1.1 % c.t = w.2.2.1.1
      rw [← e2', mul_comm]
      exact Nat.div_add_mod _ _
    · rintro ⟨i, _, rfl⟩
      unfold cpi grp
      simp only [hg', ite_false]
      refine CV_ext rfl ⟨rfl, Fin.ext ?_⟩ rfl
      show (g.2.2.1.1 * c.t + i.1) / c.t = g.2.2.1.1
      rw [mul_comm, Nat.mul_add_div ht, Nat.div_eq_of_lt i.2, add_zero]
  rw [this, Finset.card_image_of_injective]
  · simp
  · intro i j hij
    have := congrArg (fun p : CV c => p.2.2.1.1) hij
    simp only at this
    exact Fin.ext (by omega)

/-- Predecessor / successor level. -/
def prv (n : ℕ) (j : Fin n) : Fin n :=
  if h : j.1 = 0 then ⟨n - 1, by have := j.2; omega⟩ else ⟨j.1 - 1, by have := j.2; omega⟩

def nxt (n : ℕ) (j : Fin n) : Fin n :=
  if h : j.1 + 1 = n then ⟨0, by have := j.2; omega⟩ else ⟨j.1 + 1, by have := j.2; omega⟩

theorem RL_iff_prv {n : ℕ} (j j' : Fin n) : RL n j.1 j'.1 ↔ j' = j ∨ j' = prv n j := by
  unfold RL prv
  have h1 := j.2
  have h2 := j'.2
  split_ifs with h <;> simp only [Fin.ext_iff] <;> omega

theorem RL_iff_nxt {n : ℕ} (j j' : Fin n) : RL n j.1 j'.1 ↔ j = j' ∨ j = nxt n j' := by
  unfold RL nxt
  have h1 := j.2
  have h2 := j'.2
  split_ifs with h <;> simp only [Fin.ext_iff] <;> omega

theorem prv_ne {n : ℕ} (hn : 2 ≤ n) (j : Fin n) : prv n j ≠ j := by
  unfold prv
  split_ifs with h <;> simp only [ne_eq, Fin.ext_iff] <;> omega

theorem nxt_ne {n : ℕ} (hn : 2 ≤ n) (j : Fin n) : nxt n j ≠ j := by
  unfold nxt
  split_ifs with h <;> simp only [ne_eq, Fin.ext_iff] <;> omega

theorem cG_deg (hn : 2 ≤ c.n) (ht : 0 < c.t) (v : CV c) : deg (cG c) v = 2 * c.h := by
  -- common counting argument
  have count : ∀ (b : Bool) (j₀ j₁ : Fin c.n), j₀ ≠ j₁ → ∀ f : Fin c.n → Fin c.h → ZMod c.Q,
      ((univ : Finset (Bool × Fin c.h)).image fun e =>
        ((b, (if e.1 then j₀ else j₁), e.2, f (if e.1 then j₀ else j₁) e.2) : CV c)).card = 2 * c.h := by
    intro b j₀ j₁ hne f
    rw [Finset.card_image_of_injective]
    · simp
    · rintro ⟨e, a⟩ ⟨e', a'⟩ h
      have h1 : (if e then j₀ else j₁) = (if e' then j₀ else j₁) := congrArg (fun p : CV c => p.2.1) h
      have h2 : a = a' := congrArg (fun p : CV c => p.2.2.1) h
      subst h2
      cases e <;> cases e' <;> simp at h1 ⊢
      · exact hne h1.symm
      · exact hne h1
  unfold deg
  obtain ⟨b, j, a, y⟩ := v
  cases b
  · rw [← count true j (nxt c.n j) (nxt_ne hn j).symm (fun j' a' =>
      (code (cpi c (false, j, a, y)) : ZMod c.Q) * (code (cpi c (true, j', a', 0)) : ZMod c.Q) + y)]
    congr 1
    ext ⟨b', j', a', y'⟩
    rw [mem_filter, mem_image]
    constructor
    · rintro ⟨_, h | h⟩
      · have := h.1; simp [cpi] at this
      · have h1 : true = b' := h.1.symm
        have h2 := (RL_iff_nxt _ _).1 h.2.2.2.2.1
        have h3 := h.2.2.2.2.2
        have h2' : j' = j ∨ j' = nxt c.n j := h2
        subst h1
        rcases h2' with h2' | h2'
        · exact ⟨(true, a'), mem_univ _, by subst h2'; exact CV_ext rfl ⟨rfl, rfl⟩ h3.symm⟩
        · refine ⟨(false, a'), mem_univ _, ?_⟩
          simp only [Bool.false_eq_true, ite_false]
          rw [← h2']
          exact CV_ext rfl ⟨rfl, rfl⟩ h3.symm
    · rintro ⟨⟨e, a''⟩, _, h⟩
      refine ⟨mem_univ _, Or.inr ⟨?_, rfl, cpi_used ht _, cpi_used ht _, ?_, ?_⟩⟩
      · exact (congrArg (fun p : CV c => p.1) h).symm
      · apply (RL_iff_nxt _ _).2
        have h2 := congrArg (fun p : CV c => p.2.1) h
        simp only at h2
        show j' = j ∨ j' = nxt c.n j
        rw [← h2]
        cases e <;> simp
      · rw [← h]; rfl
  · rw [← count false j (prv c.n j) (prv_ne hn j).symm (fun j' a' =>
      y - (code (cpi c (false, j', a', 0)) : ZMod c.Q) * (code (cpi c (true, j, a, y)) : ZMod c.Q))]
    congr 1
    ext ⟨b', j', a', y'⟩
    rw [mem_filter, mem_image]
    constructor
    · rintro ⟨_, h | h⟩
      · have h1 : false = b' := h.2.1.symm
        have h2 := (RL_iff_prv _ _).1 h.2.2.2.2.1
        have h3 : y = (code (cpi c (b', j', a', y')) : ZMod c.Q) *
          (code (cpi c (true, j, a, y)) : ZMod c.Q) + y' := h.2.2.2.2.2
        have h2' : j' = j ∨ j' = prv c.n j := h2
        subst h1
        have h4 : y - (code (cpi c (false, j', a', 0)) : ZMod c.Q) *
            (code (cpi c (true, j, a, y)) : ZMod c.Q) = y' := by
          rw [show code (cpi c ((false, j', a', 0) : CV c)) = code (cpi c (false, j', a', y')) from rfl]
          linear_combination h3
        rcases h2' with h2' | h2'
        · exact ⟨(true, a'), mem_univ _, by subst h2'; exact CV_ext rfl ⟨rfl, rfl⟩ h4⟩
        · refine ⟨(false, a'), mem_univ _, ?_⟩
          simp only [Bool.false_eq_true, ite_false]
          rw [← h2']
          exact CV_ext rfl ⟨rfl, rfl⟩ h4
      · have := h.2.1; simp [cpi] at this
    · rintro ⟨⟨e, a''⟩, _, h⟩
      refine ⟨mem_univ _, Or.inl ⟨rfl, ?_, cpi_used ht _, cpi_used ht _, ?_, ?_⟩⟩
      · exact (congrArg (fun p : CV c => p.1) h).symm
      · apply (RL_iff_prv _ _).2
        have h2 := congrArg (fun p : CV c => p.2.1) h
        simp only at h2
        show j' = j ∨ j' = prv c.n j
        rw [← h2]
        cases e <;> simp
      · rw [← h]
        exact (add_sub_cancel ((code (cpi c (false, if e then j else prv c.n j, a'', 0)) : ZMod c.Q) *
          (code (cpi c (true, j, a, y)) : ZMod c.Q)) y).symm

end Conn
end LargeLoop

open Finset Filter Topology
namespace LargeLoop

section Conn2
open scoped Classical

variable {c : Par} [Fact c.Q.Prime]

/-! ### Connectedness -/

theorem adj_line (ht : 0 < c.t) (j j' : Fin c.n) (hRL : RL c.n j.1 j'.1) (a b : Fin c.h)
    (y z : ZMod c.Q)
    (h : y = (code (cpi c (false, j', b, z)) : ZMod c.Q) * (code (cpi c (true, j, a, y)) : ZMod c.Q) + z) :
    (cG c).Adj (true, j, a, y) (false, j', b, z) :=
  Or.inl ⟨rfl, rfl, cpi_used ht _, cpi_used ht _, hRL, h⟩

/-- Code of the group of `a` at level `j`. -/
def cd (c : Par) (j : Fin c.n) (a : Fin c.h) : ℕ := j.1 * c.h + (grp c j a).1

theorem code_cpi (b : Bool) (j : Fin c.n) (a : Fin c.h) (y : ZMod c.Q) :
    code (cpi c (b, j, a, y)) = cd c j a := rfl

theorem reach_step (ht : 0 < c.t) (j j₂ j' : Fin c.n) (h1 : RL c.n j.1 j'.1) (h2 : RL c.n j₂.1 j'.1)
    (a a₂ b : Fin c.h) (y : ZMod c.Q) :
    (cG c).Reachable (true, j, a, y)
      (true, j₂, a₂, y + (cd c j' b : ZMod c.Q) * ((cd c j₂ a₂ : ZMod c.Q) - cd c j a)) := by
  set z : ZMod c.Q := y - (cd c j' b : ZMod c.Q) * cd c j a with hz
  have e1 : (cG c).Adj (true, j, a, y) (false, j', b, z) := by
    apply adj_line ht j j' h1
    rw [code_cpi, code_cpi, hz]; ring
  have e2 : (cG c).Adj (true, j₂, a₂, y + (cd c j' b : ZMod c.Q) *
      ((cd c j₂ a₂ : ZMod c.Q) - cd c j a)) (false, j', b, z) := by
    apply adj_line ht j₂ j' h2
    rw [code_cpi, code_cpi, hz]; ring
  exact e1.reachable.trans e2.reachable.symm

theorem cG_connected (hQ : c.n * c.h ≤ c.Q) (hn : 2 ≤ c.n) (ht : 0 < c.t) (hh : 2 ≤ c.h') :
    (cG c).Connected := by
  have hQpos : 0 < c.Q := (Fact.out : c.Q.Prime).pos
  haveI : NeZero c.Q := ⟨hQpos.ne'⟩
  have hth : c.t < c.h := by
    calc c.t = 1 * c.t := (one_mul _).symm
      _ < c.h' * c.t := Nat.mul_lt_mul_of_pos_right (by omega) ht
  let o : Fin c.h := ⟨0, by omega⟩
  let s : Fin c.h := ⟨c.t, hth⟩
  have hself : ∀ j : Fin c.n, RL c.n j.1 j.1 := fun j => Or.inl rfl
  -- two different codes at each level
  have hcd : ∀ j : Fin c.n, ((cd c j s : ZMod c.Q) - cd c j o) ≠ 0 := by
    intro j h
    have h2 : (code (cpi c (true, j, s, 0)) : ZMod c.Q) = (code (cpi c (true, j, o, 0)) : ZMod c.Q) := by
      rw [code_cpi, code_cpi]; exact sub_eq_zero.1 h
    have h3 := (code_cast hQ h2).2
    have h4 : (grp c j s).1 = (grp c j o).1 := congrArg Fin.val h3
    unfold grp at h4
    split_ifs at h4
    · have : c.t = 0 := h4
      omega
    · have : c.t / c.t = 0 / c.t := h4
      rw [Nat.div_self ht, Nat.zero_div] at this
      omega
  -- vertical moves
  have hvert : ∀ (j : Fin c.n) (y y' : ZMod c.Q),
      (cG c).Reachable (true, j, o, y) (true, j, o, y') := by
    intro j y y'
    set δ : ZMod c.Q := ((cd c j s : ZMod c.Q) - cd c j o) * ((cd c j s : ZMod c.Q) - cd c j o) with hδ
    have hδ0 : δ ≠ 0 := mul_ne_zero (hcd j) (hcd j)
    have one : ∀ y : ZMod c.Q, (cG c).Reachable (true, j, o, y) (true, j, o, y + δ) := by
      intro y
      have h1 := reach_step ht j j j (hself j) (hself j) o s s y
      have h2 := reach_step ht j j j (hself j) (hself j) s o o
        (y + (cd c j s : ZMod c.Q) * ((cd c j s : ZMod c.Q) - cd c j o))
      have e : y + (cd c j s : ZMod c.Q) * ((cd c j s : ZMod c.Q) - cd c j o) +
          (cd c j o : ZMod c.Q) * ((cd c j o : ZMod c.Q) - cd c j s) = y + δ := by rw [hδ]; ring
      rw [e] at h2
      exact h1.trans h2
    have many : ∀ m : ℕ, (cG c).Reachable (true, j, o, y) (true, j, o, y + m * δ) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have h := ih.trans (one _)
        have e : y + (m : ZMod c.Q) * δ + δ = y + ((m + 1 : ℕ) : ZMod c.Q) * δ := by push_cast; ring
        rwa [e] at h
    have h := many ((y' - y) / δ).val
    rw [ZMod.natCast_zmod_val, div_mul_cancel₀ _ hδ0, add_sub_cancel] at h
    exact h
  -- all points of a level
  have hlevel : ∀ (j : Fin c.n) (a : Fin c.h) (y y' : ZMod c.Q),
      (cG c).Reachable (true, j, a, y) (true, j, o, y') := fun j a y y' =>
    (reach_step ht j j j (hself j) (hself j) a o o y).trans (hvert j _ _)
  have hnext : ∀ (j j₂ : Fin c.n), j₂.1 = j.1 + 1 → ∀ y y' : ZMod c.Q,
      (cG c).Reachable (true, j, o, y) (true, j₂, o, y') := fun j j₂ h y y' =>
    (reach_step ht j j₂ j (hself j) (Or.inr (Or.inl h)) o o o y).trans (hvert j₂ _ _)
  let j₀ : Fin c.n := ⟨0, by omega⟩
  have hall : ∀ (m : ℕ) (hm : m < c.n) (y : ZMod c.Q),
      (cG c).Reachable (true, j₀, o, 0) (true, ⟨m, hm⟩, o, y) := by
    intro m
    induction m with
    | zero => intro hm y; exact hvert j₀ 0 y
    | succ m ih => intro hm y; exact (ih (by omega) 0).trans (hnext _ _ rfl 0 y)
  have hreach : ∀ v : CV c, (cG c).Reachable (true, j₀, o, 0) v := by
    rintro ⟨b, j, a, y⟩
    cases b
    · have h : (cG c).Adj (true, j, o, (cd c j a : ZMod c.Q) * cd c j o + y) (false, j, a, y) := by
        apply adj_line ht j j (hself j)
        rw [code_cpi, code_cpi]
      exact (hall j.1 j.2 _).trans h.reachable
    · exact (hall j.1 j.2 0).trans (hlevel j a y 0).symm
  haveI : Nonempty (CV c) := ⟨(true, j₀, o, 0)⟩
  exact ⟨fun u v => (hreach u).symm.trans (hreach v)⟩

/-! ### Edges with a homogeneous neighbourhood -/

theorem lev_cpi (v : CV c) : lev (cpi c v) = lev v := rfl

theorem fib_card_one {z : CV c} (h : lev z < c.n₁) : (fib (cpi c) z).card = 1 := by
  haveI : NeZero c.Q := ⟨(Fact.out : c.Q.Prime).pos.ne'⟩
  rw [fib_one h]; simp

theorem degH (hn : 2 ≤ c.n) (ht : 0 < c.t) (B : Blow (cG c) (cH c) (cpi c)) (g : CV c) (s : ℕ)
    (hs : 0 < s) (hg : (fib (cpi c) g).card = s)
    (hz : ∀ z, (cH c).Adj g z → (fib (cpi c) z).card = s) : deg (cH c) g * s = 2 * c.h := by
  haveI : NeZero c.Q := ⟨(Fact.out : c.Q.Prime).pos.ne'⟩
  obtain ⟨w, hw⟩ := Finset.card_pos.1 (by rw [hg]; exact hs)
  rw [mem_fib] at hw
  rw [← cG_deg hn ht w, deg_blow B w s (by rw [hw]; exact hz), hw]

/-- All the data needed around an edge. -/
theorem edge_data (hn : 2 ≤ c.n) (ht : 0 < c.t) (hQ : c.n * c.h ≤ c.Q) {u v : CV c}
    (huv : (cG c).Adj u v) (s k : ℕ) (hs : 0 < s) (hk : k * s = 2 * c.h) (hl : 3 ≤ lev u)
    (hr : lev u + 4 ≤ c.n)
    (hsz : ∀ z : CV c, used z → lev z ≤ lev u + 3 → lev u ≤ lev z + 3 → (fib (cpi c) z).card = s) :
    (fib (cpi c) (cpi c u)).card = s ∧ (fib (cpi c) (cpi c v)).card = s ∧
    (∀ g ∈ nbrs (cH c) (cpi c u) (cpi c v), (fib (cpi c) g).card = s) ∧
    (∀ g ∈ nbrs (cH c) (cpi c u) (cpi c v),
      (out (cH c) (cpi c) (cpi c u) (cpi c v) g).card = (k - 1) * s) ∧
    ((nbrs (cH c) (cpi c u) (cpi c v)).filter fun g => (cH c).Adj g (cpi c u)).card = k - 1 ∧
    ((nbrs (cH c) (cpi c u) (cpi c v)).filter fun g => (cH c).Adj g (cpi c v)).card = k - 1 := by
  have hG := cH_good c hQ
  have B := hG.blow (cpi c)
  have hxy : (cH c).Adj (cpi c u) (cpi c v) := huv
  have l1 := lev_step hxy (by rw [lev_cpi]; omega) (by rw [lev_cpi]; omega)
  simp only [lev_cpi] at l1
  have key : ∀ g : CV c, used g → 1 ≤ lev g → lev g + 2 ≤ c.n → lev g ≤ lev u + 2 → lev u ≤ lev g + 2 →
      (fib (cpi c) g).card = s ∧ (∀ z, (cH c).Adj g z → (fib (cpi c) z).card = s) := by
    intro g hg h1 h2 h3 h4
    refine ⟨hsz g hg (by omega) (by omega), fun z hz => ?_⟩
    have := lev_step hz h1 h2
    exact hsz z (adj_used hz).2 (by omega) (by omega)
  have kdeg : ∀ g : CV c, used g → 1 ≤ lev g → lev g + 2 ≤ c.n → lev g ≤ lev u + 2 → lev u ≤ lev g + 2 →
      deg (cH c) g = k := by
    intro g hg h1 h2 h3 h4
    obtain ⟨k1, k2⟩ := key g hg h1 h2 h3 h4
    have := degH hn ht B g s hs k1 k2
    rw [← hk] at this
    exact Nat.eq_of_mul_eq_mul_right hs this
  have hgl : ∀ g ∈ nbrs (cH c) (cpi c u) (cpi c v), used g ∧ 1 ≤ lev g ∧ lev g + 2 ≤ c.n ∧
      lev g ≤ lev u + 2 ∧ lev u ≤ lev g + 2 := by
    intro g hg
    rw [mem_nbrs] at hg
    rcases hg with ⟨h, _⟩ | ⟨h, _⟩
    · have := lev_step h.symm (by rw [lev_cpi]; omega) (by rw [lev_cpi]; omega)
      simp only [lev_cpi] at this
      exact ⟨(adj_used h).1, by omega, by omega, by omega, by omega⟩
    · have := lev_step h.symm (by rw [lev_cpi]; omega) (by rw [lev_cpi]; omega)
      simp only [lev_cpi] at this
      exact ⟨(adj_used h).1, by omega, by omega, by omega, by omega⟩
  have ux := cpi_used ht u
  have uy := cpi_used ht v
  refine ⟨hsz _ ux (by rw [lev_cpi]; omega) (by rw [lev_cpi]; omega),
    hsz _ uy (by rw [lev_cpi]; omega) (by rw [lev_cpi]; omega), ?_, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨a1, a2, a3, a4, a5⟩ := hgl g hg
    exact (key g a1 a2 a3 a4 a5).1
  · intro g hg
    obtain ⟨a1, a2, a3, a4, a5⟩ := hgl g hg
    rw [out_card B hg s (key g a1 a2 a3 a4 a5).2, kdeg g a1 a2 a3 a4 a5]
  · rw [nbrs_x hG hxy, kdeg _ ux (by rw [lev_cpi]; omega) (by rw [lev_cpi]; omega)
      (by rw [lev_cpi]; omega) (by rw [lev_cpi]; omega)]
  · rw [nbrs_y hG hxy, kdeg _ uy (by rw [lev_cpi]; omega) (by rw [lev_cpi]; omega)
      (by rw [lev_cpi]; omega) (by rw [lev_cpi]; omega)]

theorem corr_first (hn : 2 ≤ c.n) (ht : 0 < c.t) (hQ : c.n * c.h ≤ c.Q) {u v : CV c}
    (huv : (cG c).Adj u v) (hl : 3 ≤ lev u) (hr : lev u + 3 < c.n₁) (hnn : c.n₁ ≤ c.n)
    (γ₁ β₁ γ₂ β₂ : ℝ) :
    corr (cG c) [(γ₁, β₁), (γ₂, β₂)] u v = treeE (2 * c.h - 1) γ₁ β₁ γ₂ β₂ := by
  haveI : NeZero c.Q := ⟨(Fact.out : c.Q.Prime).pos.ne'⟩
  have B := (cH_good c hQ).blow (cpi c)
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := edge_data hn ht hQ huv 1 (2 * c.h) one_pos (by ring) hl
    (by omega) (fun z _ hz1 _ => fib_card_one (by omega))
  have hsing : ∀ w : CV c, (fib (cpi c) (cpi c w)).card = 1 → fib (cpi c) (cpi c w) = {w} := by
    intro w hw
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hw
    have : w ∈ fib (cpi c) (cpi c w) := mem_fib.2 rfl
    rw [ha, mem_singleton] at this
    rw [ha, this]
  exact corr_tree B (2 * c.h - 1) huv (hsing u d1) (hsing v d2) d3
    (fun g hg => by rw [d4 g hg, mul_one]) d5 d6 γ₁ β₁ γ₂ β₂

theorem corr_second (hn : 2 ≤ c.n) (hQ : c.n * c.h ≤ c.Q) (ht : 10 ^ 7 ≤ c.t)
    (hh : 2 * c.h' = c.t ^ 3) {u v : CV c}
    (huv : (cG c).Adj u v) (hl : c.n₁ + 3 ≤ lev u) (hr : lev u + 3 < c.n) (γ₁ β₁ γ₂ β₂ : ℝ)
    (ha1 : rr (c.t ^ 4 - 1) / 200 ≤ |Real.sin γ₁|) (ha2 : |Real.sin γ₁| ≤ 320 * rr (c.t ^ 4 - 1))
    (hb : 1 / 200 ≤ |Real.sin (2 * β₁)|)
    (hg1 : rr (c.t ^ 4 - 1) / 200 ≤ |Real.sin γ₂|) (hg2 : |Real.sin γ₂| ≤ 80 * rr (c.t ^ 4 - 1)) :
    |corr (cG c) [(γ₁, β₁), (γ₂, β₂)] u v - diagE (c.t ^ 4 - 1) γ₁ β₁ β₂| ≤
    16 * ((1 + |Real.sin γ₂|) ^ (2 * c.t) * Real.sqrt (1 - 1 / 1280000 *
        (c.t * |Real.sin (2 * β₁) * Real.sin γ₂|) ^ 2) ^ (c.t ^ 3 - 1)) := by
  haveI : NeZero c.Q := ⟨(Fact.out : c.Q.Prime).pos.ne'⟩
  have B := (cH_good c hQ).blow (cpi c)
  have ht1 : 0 < c.t := lt_of_lt_of_le (by norm_num) ht
  have hh4 : 2 * c.h = c.t ^ 4 := by
    show 2 * (c.h' * c.t) = c.t ^ 4
    rw [← mul_assoc, hh]; ring
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := edge_data hn ht1 hQ huv c.t (c.t ^ 3) ht1
    (by rw [hh4]; ring) (by omega) (by omega) (fun z hu _ hz2 => fib_t ht1 (by omega) hu)
  have hD : c.t ^ 4 = (c.t ^ 4 - 1) + 1 := by
    have : 1 ≤ c.t ^ 4 := Nat.one_le_pow _ _ ht1
    omega
  have hdeg : ∀ w : CV c, deg (cG c) w = (c.t ^ 4 - 1) + 1 := fun w =>
    (cG_deg hn ht1 w).trans (hh4.trans hD)
  obtain ⟨p1, p2, p3⟩ := param_hyp ht γ₁ β₁ γ₂ ha1 ha2 hb hg1 hg2
  exact corr_blow B huv (c.t ^ 4 - 1) c.t ((c.t ^ 3 - 1) * c.t) (c.t ^ 3 - 1) ht1 (hdeg u) (hdeg v)
    d3 d4 d1 d2 d5 d6 γ₁ β₁ γ₂ β₂ (1 / 1280000) (by norm_num) (by norm_num) p1 p2

/-! ### Level sums -/

theorem sum_lev [NeZero c.Q] (F : ℕ → ℝ) :
    ∑ u : CV c, F (lev u) = 2 * ((c.h : ℝ) * c.Q) * ∑ j : Fin c.n, F j.1 := by
  have h1 : ∀ b : Bool, ∑ w : Fin c.n × (Fin c.h × ZMod c.Q), F (lev ((b, w) : CV c)) =
      ((c.h : ℝ) * c.Q) * ∑ j : Fin c.n, F j.1 := by
    intro b
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h2 : ∀ z : Fin c.h × ZMod c.Q, F (lev ((b, j, z) : CV c)) = F j.1 := fun z => rfl
    rw [Finset.sum_congr rfl fun z _ => h2 z, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, ZMod.card, nsmul_eq_mul]
    push_cast
    ring
  rw [Fintype.sum_prod_type, Fintype.sum_bool, h1, h1]
  ring

theorem diagE_bound {D : ℕ} {r M : ℝ} (h : Sc D r M) (γ₁ β₁ β₂ : ℝ) : -diagE D γ₁ β₁ β₂ ≤ M := by
  have k1 := t1_bound (Real.cos (2 * β₁)) (Real.sin (2 * β₁))
    (Real.sin γ₁ * Real.cos γ₁ ^ D) (Real.sin_sq_add_cos_sq _)
  have k2 : |Real.sin γ₁ * Real.cos γ₁ ^ D| ≤ M := by
    rw [abs_mul, abs_pow]; exact h.sc (Real.sin_sq_add_cos_sq _).le
  have k3 : Real.cos (2 * β₂) ^ 2 ≤ 1 := Real.cos_sq_le_one _
  have k4 := k1.trans k2
  unfold diagE
  refine (neg_le_abs _).trans ?_
  rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
  calc _ ≤ 1 * M := mul_le_mul k3 k4 (abs_nonneg _) zero_le_one
    _ = M := one_mul M

theorem level_sum (n₁ n₂ : ℕ) (x w : ℝ) (hx : 0 ≤ x) (hw : 0 ≤ w) :
    ∑ j : Fin (n₁ + n₂), (if 3 ≤ j.1 ∧ j.1 + 3 < n₁ then x
      else if n₁ + 3 ≤ j.1 ∧ j.1 + 3 < n₁ + n₂ then w else 1) ≤ n₁ * x + n₂ * w + 12 := by
  have hpt : ∀ i : ℕ, i < n₁ + n₂ → (if 3 ≤ i ∧ i + 3 < n₁ then x
      else if n₁ + 3 ≤ i ∧ i + 3 < n₁ + n₂ then w else 1) ≤ (if i < n₁ then x else w) +
      (if i ∈ (Finset.range 3 ∪ Finset.Ico (n₁ - 3) (n₁ + 3)) ∪ Finset.Ico (n₁ + n₂ - 3) (n₁ + n₂)
        then 1 else 0) := by
    intro i hi
    split_ifs with h1 h2 h3 h4 h5 h6 h7 <;>
      first
      | linarith
      | (exfalso
         simp only [mem_union, mem_range, mem_Ico, not_or, not_and, not_lt] at *
         omega)
  rw [Fin.sum_univ_eq_sum_range (fun i => if 3 ≤ i ∧ i + 3 < n₁ then x
      else if n₁ + 3 ≤ i ∧ i + 3 < n₁ + n₂ then w else (1 : ℝ)) (n₁ + n₂)]
  refine (Finset.sum_le_sum fun i hi => hpt i (Finset.mem_range.1 hi)).trans ?_
  rw [Finset.sum_add_distrib]
  apply add_le_add
  · rw [Finset.sum_range_add]
    have e1 : ∑ i ∈ Finset.range n₁, (if i < n₁ then x else w) = n₁ * x := by
      rw [Finset.sum_congr rfl fun i hi => by rw [ite_eq_left (Finset.mem_range.1 hi)], Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]
    have e2 : ∑ i ∈ Finset.range n₂, (if n₁ + i < n₁ then x else w) = n₂ * w := by
      rw [Finset.sum_congr rfl fun i _ => by rw [ite_eq_right (by omega : ¬ n₁ + i < n₁)],
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [e1, e2]
  · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : ((Finset.range (n₁ + n₂)).filter fun i =>
        i ∈ (Finset.range 3 ∪ Finset.Ico (n₁ - 3) (n₁ + 3)) ∪ Finset.Ico (n₁ + n₂ - 3) (n₁ + n₂)).card
        ≤ 12 := by
      calc _ ≤ ((Finset.range 3 ∪ Finset.Ico (n₁ - 3) (n₁ + 3)) ∪
            Finset.Ico (n₁ + n₂ - 3) (n₁ + n₂)).card :=
            Finset.card_le_card fun i hi => (Finset.mem_filter.1 hi).2
        _ ≤ (3 + 6) + 3 := by
            refine (Finset.card_union_le _ _).trans (add_le_add ((Finset.card_union_le _ _).trans
              (add_le_add ?_ ?_)) ?_)
            · simp
            · rw [Nat.card_Ico]; omega
            · rw [Nat.card_Ico]; omega
        _ = 12 := by norm_num
    exact_mod_cast hcard

end Conn2
end LargeLoop

open Finset Filter Topology
namespace LargeLoop

/-! ## The counterexample -/

section Final2
open scoped Classical

/-- The connected counterexample: `2n` levels in a cycle, the first `n₁` pairs of levels girth six,
the remaining pairs blown up by `t = 2τ`. -/
abbrev cexPar (τ n₁ n₂ Q : ℕ) : Par := ⟨n₁ + n₂, n₁, 2 * τ, 4 * τ ^ 3, Q⟩

set_option maxHeartbeats 1000000 in
/-- For every large even `t` there is a connected bipartite `t^4`-regular graph whose optimal depth-2
QAOA approximation ratio is strictly smaller than that of every `t^4`-regular large-loop graph. -/
theorem counterexample : ∃ T : ℕ, ∀ τ : ℕ, T ≤ τ → ∃ n₁ n₂ Q : ℕ, ∃ _ : Fact Q.Prime,
    ∃ _ : NeZero Q, (2 * τ) ^ 4 ≤ Q ∧
    (∀ v, deg (cG (cexPar τ n₁ n₂ Q)) v = (2 * τ) ^ 4) ∧ (cG (cexPar τ n₁ n₂ Q)).IsBipartite ∧
    (cG (cexPar τ n₁ n₂ Q)).Connected ∧
      ∀ (W : Type) [Fintype W] [Nonempty W] (H : SimpleGraph W), (∀ w, deg H w = (2 * τ) ^ 4) →
        IsLargeLoop 2 H → perf 2 (cG (cexPar τ n₁ n₂ Q)) < perf 2 H := by
  obtain ⟨t₀, ht₀⟩ := param_err
  obtain ⟨b1, b2, hlow⟩ := tree_lower
  obtain ⟨D₀, hD₀⟩ := eventually_atTop.1 hlow
  refine ⟨max (10 ^ 7) (max t₀ (D₀ + 1)), fun τ hτ => ?_⟩
  set t := 2 * τ with htdef
  have ht : 10 ^ 7 ≤ t := by have := le_trans (le_max_left _ _) hτ; omega
  have ht0 : t₀ ≤ t := by
    have := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hτ; omega
  have htD : D₀ + 1 ≤ t := by
    have := le_trans ((le_max_right _ _).trans (le_max_right _ _)) hτ; omega
  have ht1 : 1 ≤ t := le_trans (by norm_num) ht
  have hτ1 : 1 ≤ τ := by omega
  set n₂ := 400 * t ^ 2 with hn₂
  set n₁ := 20 * t ^ 2 * (n₂ + 20) with hn₁
  have ht4 : t ≤ t ^ 4 := by
    calc t = t ^ 1 := (pow_one t).symm
      _ ≤ t ^ 4 := Nat.pow_le_pow_right ht1 (by norm_num)
  obtain ⟨Q, hQ, hp⟩ := Nat.exists_infinite_primes (((n₁ + n₂) * (4 * τ ^ 3 * t)) + t ^ 4)
  haveI f : Fact Q.Prime := ⟨hp⟩
  haveI fz : NeZero Q := ⟨hp.pos.ne'⟩
  have hQt : t ^ 4 ≤ Q := le_trans (Nat.le_add_left _ _) hQ
  set c := cexPar τ n₁ n₂ Q with hc
  haveI fc : Fact c.Q.Prime := f
  haveI fcz : NeZero c.Q := fz
  have hcQ : c.n * c.h ≤ c.Q := le_trans (Nat.le_add_right _ _) hQ
  have hn2pos : 2 ≤ n₂ := by
    rw [hn₂]; have : 1 ≤ t ^ 2 := Nat.one_le_pow _ _ ht1; omega
  have hn : 2 ≤ c.n := le_trans hn2pos (Nat.le_add_left _ _)
  have hct : 0 < c.t := ht1
  have hh : 2 * c.h' = c.t ^ 3 := by
    show 2 * (4 * τ ^ 3) = (2 * τ) ^ 3
    ring
  have hh4 : 2 * c.h = t ^ 4 := by
    show 2 * (4 * τ ^ 3 * (2 * τ)) = (2 * τ) ^ 4
    ring
  have hdeg : ∀ v, deg (cG c) v = t ^ 4 := fun v => (cG_deg hn hct v).trans hh4
  have hgood := cH_good c hcQ
  obtain ⟨col, hcol⟩ := hgood.bip
  have hbip : (cG c).IsBipartite := by
    refine ⟨SimpleGraph.Coloring.mk (fun u => if col (cpi c u) then (0 : Fin 2) else 1) ?_⟩
    intro x y hxy
    have := hcol _ _ hxy
    cases e1 : col (cpi c x) <;> cases e2 : col (cpi c y) <;> simp_all
  have hh2 : 2 ≤ c.h' := by
    show 2 ≤ 4 * τ ^ 3
    have : 1 ≤ τ ^ 3 := Nat.one_le_pow _ _ hτ1
    omega
  refine ⟨n₁, n₂, Q, f, fz, hQt, hdeg, hbip, cG_connected hcQ hn hct hh2, ?_⟩
  intro W _ _ H hH hL
  have hD : t ^ 4 = (t ^ 4 - 1) + 1 := by
    have : 1 ≤ t ^ 4 := Nat.one_le_pow _ _ ht1
    omega
  obtain ⟨r1, r2, r0, rD⟩ := rr_bounds (t := t) (le_trans (by norm_num) ht)
  set D := t ^ 4 - 1 with hDdef
  set r := rr D with hr
  set M := r * Real.sqrt (Real.exp (-1)) with hM
  have hsc : Sc D r M := by
    refine ⟨?_, r0, rD, by positivity, ?_⟩
    · have : 10 ^ 7 ≤ t ^ 4 := ht.trans ht4
      omega
    · rw [hM, mul_pow, Real.sq_sqrt (Real.exp_pos _).le, mul_assoc, ← Real.exp_add]
      norm_num
  have hMr : M ≤ 0.607 * r := by
    apply abs_le_of_sq_le_sq' _ (by positivity) |>.2
    have := hsc.M_sq
    rw [le_div_iff₀ (by norm_num)] at this
    have e : (0.607 * r) ^ 2 = 0.368449 * r ^ 2 := by ring
    rw [e]
    linarith only [this, sq_nonneg r, sq_nonneg M]
  set s := perf 2 H with hs
  have hHd : ∀ w, deg H w = D + 1 := fun w => (hH w).trans hD
  have hupper : ∀ γ₁ β₁ γ₂ β₂ : ℝ, -treeE D γ₁ β₁ γ₂ β₂ ≤ 2 * s - 1 := by
    intro γ₁ β₁ γ₂ β₂
    have := largeLoop_perf hL D hHd γ₁ β₁ γ₂ β₂
    linarith
  have hs75 : 0.75 * r ≤ 2 * s - 1 :=
    (hD₀ D (by omega)).trans (hupper _ _ _ _)
  set G := cG c with hG
  have tpos : (0 : ℝ) < t := by exact_mod_cast ht1
  -- the two length conditions
  have hlen2 : 20 ≤ 0.05 * r * n₂ := by
    have e : (n₂ : ℝ) = 400 * (t : ℝ) ^ 2 := by rw [hn₂]; push_cast; ring
    rw [e]
    calc (20 : ℝ) = 0.05 * (1 / (t : ℝ) ^ 2) * (400 * (t : ℝ) ^ 2) := by field_simp; norm_num
      _ ≤ _ := by gcongr
  have hlen1 : (n₂ : ℝ) + 20 ≤ 0.05 * r * n₁ := by
    have e : (n₁ : ℝ) = 20 * (t : ℝ) ^ 2 * (n₂ + 20) := by rw [hn₁]; push_cast; ring
    rw [e]
    calc (n₂ : ℝ) + 20 = 0.05 * (1 / (t : ℝ) ^ 2) * (20 * (t : ℝ) ^ 2 * (n₂ + 20)) := by
          field_simp; norm_num
      _ ≤ _ := by gcongr
  set N : ℝ := (n₁ : ℝ) + n₂ with hN
  set K : ℝ := 2 * ((c.h : ℝ) * Q) with hK
  have hKpos : 0 < K := by
    have h1 : 0 < c.h := Nat.mul_pos (by omega) hct
    have h2 : (0 : ℝ) < c.h := by exact_mod_cast h1
    have h3 : (0 : ℝ) < Q := by exact_mod_cast hp.pos
    positivity
  have hbound : ∀ θ : Fin 2 → ℝ × ℝ, expCut G (List.ofFn θ) ≤
      ((t ^ 4 : ℕ) : ℝ) / 4 * (K * (N * (2 * s) - 8)) := by
    intro θ
    rw [ofFn_two]
    obtain ⟨γ₁, β₁⟩ := θ 0
    obtain ⟨γ₂, β₂⟩ := θ 1
    dsimp only
    have main : ∀ x w : ℝ, 0 ≤ x → 0 ≤ w → -treeE D γ₁ β₁ γ₂ β₂ ≤ x →
        (∀ u v : CV c, G.Adj u v → n₁ + 3 ≤ lev u → lev u + 3 < n₁ + n₂ →
          -corr G [(γ₁, β₁), (γ₂, β₂)] u v ≤ w) →
        n₁ * x + n₂ * w + 12 ≤ N * (2 * s - 1) - 8 →
        expCut G [(γ₁, β₁), (γ₂, β₂)] ≤ ((t ^ 4 : ℕ) : ℝ) / 4 * (K * (N * (2 * s) - 8)) := by
      intro x w hx0 hw0 hx hw hxw
      have h := expCut_le G [(γ₁, β₁), (γ₂, β₂)] (t ^ 4) hdeg
        (fun u => if 3 ≤ lev u ∧ lev u + 3 < n₁ then x
          else if n₁ + 3 ≤ lev u ∧ lev u + 3 < n₁ + n₂ then w else 1) (by
          intro u v huv
          split_ifs with h1 h2
          · have := corr_first hn hct hcQ huv h1.1 h1.2 (Nat.le_add_right _ _) γ₁ β₁ γ₂ β₂
            rw [this, show 2 * c.h - 1 = D by rw [hh4]]
            exact hx
          · exact hw u v huv h2.1 h2.2
          · have := (abs_le.1 (corr_abs_le G [(γ₁, β₁), (γ₂, β₂)] u v)).1
            linarith)
      refine h.trans ?_
      set F : ℕ → ℝ := fun i => if 3 ≤ i ∧ i + 3 < n₁ then x
          else if n₁ + 3 ≤ i ∧ i + 3 < n₁ + n₂ then w else 1 with hF
      have hsum : ∑ u : CV c, ((t ^ 4 : ℕ) : ℝ) * ((1 + F (lev u)) / 4) =
          ((t ^ 4 : ℕ) : ℝ) / 4 * (K * (N + ∑ j : Fin (n₁ + n₂), F j.1)) := by
        have h9 := sum_lev (c := c) (fun i => ((t ^ 4 : ℕ) : ℝ) * ((1 + F i) / 4))
        have hNc : N = ∑ _j : Fin (n₁ + n₂), (1 : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, hN]
          push_cast; ring
        refine h9.trans ?_
        rw [hNc, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        show 2 * ((c.h : ℝ) * Q) * (((t ^ 4 : ℕ) : ℝ) * ((1 + F j.1) / 4)) = _
        rw [hK]; ring
      refine (le_of_eq hsum).trans ?_
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ hKpos.le
      have := level_sum n₁ n₂ x w hx0 hw0
      linarith
    by_cases hdg : |Real.sin (2 * β₁)| ≤ 1 / 200 ∨ |Real.sin γ₁| ≤ r / 200 ∨
        |Real.sin γ₂| ≤ r / 200 ∨ 320 * r ≤ |Real.sin γ₁| ∨ 80 * r ≤ |Real.sin γ₂|
    · -- degenerate angles: the girth-six part is far from optimal
      apply main (0.7 * r) 1 (by positivity) zero_le_one
      · have := nd hsc γ₁ β₁ γ₂ β₂ hdg
        linarith
      · intro u v _ _ _
        have := (abs_le.1 (corr_abs_le G [(γ₁, β₁), (γ₂, β₂)] u v)).1
        linarith
      · have hN0 : 0 ≤ N := by positivity
        have h3 : N * (0.75 * r) ≤ N * (2 * s - 1) := mul_le_mul_of_nonneg_left hs75 hN0
        have h4 : N * (0.75 * r) = 0.7 * r * n₁ + 0.05 * r * n₁ + 0.75 * r * n₂ := by rw [hN]; ring
        have h5 : (0 : ℝ) ≤ 0.75 * r * n₂ := by positivity
        linarith only [h3, h4, h5, hlen1]
    · -- non-degenerate angles: the blown-up part only sees one layer
      push Not at hdg
      obtain ⟨g1, g2, g3, g4, g5⟩ := hdg
      apply main (2 * s - 1) (0.7 * r) (le_trans (by positivity) hs75) (by positivity)
        (hupper _ _ _ _)
      · intro u v huv hl hr'
        have h5 : |corr G [(γ₁, β₁), (γ₂, β₂)] u v - diagE D γ₁ β₁ β₂| ≤
            16 * ((1 + |Real.sin γ₂|) ^ (2 * t) * Real.sqrt (1 - 1 / 1280000 *
              (t * |Real.sin (2 * β₁) * Real.sin γ₂|) ^ 2) ^ (t ^ 3 - 1)) :=
          corr_second hn hcQ ht hh huv hl hr' γ₁ β₁ γ₂ β₂ g2.le g4.le g1.le g3.le g5.le
        obtain ⟨p1, p2, p3⟩ := param_hyp ht γ₁ β₁ γ₂ g2.le g4.le g1.le g3.le g5.le
        have h6 := ht₀ t ht0 ht |Real.sin γ₂| (t * |Real.sin (2 * β₁) * Real.sin γ₂|)
          (abs_nonneg _) g5.le p3 p1
        have h7 := (abs_le.1 (h5.trans h6)).1
        have h8 := diagE_bound hsc γ₁ β₁ β₂
        rw [← hr] at h7
        linarith only [h7, h8, hMr, r0]
      · have h3 : (n₂ : ℝ) * (0.75 * r) ≤ n₂ * (2 * s - 1) :=
          mul_le_mul_of_nonneg_left hs75 (Nat.cast_nonneg _)
        rw [hN]
        have e1 : ((n₁ : ℝ) + n₂) * (2 * s - 1) = n₁ * (2 * s - 1) + n₂ * (2 * s - 1) := by ring
        rw [e1]
        linarith only [h3, hlen2]
  -- conclusion
  have hm := maxCut_eq G (t ^ 4) hdeg (fun u => col (cpi c u)) (fun u v huv => hcol _ _ huv)
  have hcard : (Fintype.card (CV c) : ℝ) = K * N := by
    have : Fintype.card (CV c) = 2 * ((n₁ + n₂) * (c.h * Q)) := by
      simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, ZMod.card]
      rfl
    rw [this, hK, hN]; push_cast; ring
  rw [hcard] at hm
  have ht4pos : (0 : ℝ) < ((t ^ 4 : ℕ) : ℝ) := by
    have : 0 < t ^ 4 := Nat.pos_of_ne_zero (by positivity)
    exact_mod_cast this
  have hNpos : 0 < N := by
    have : (0 : ℝ) < n₂ := by exact_mod_cast (by omega : 0 < n₂)
    positivity
  have hmpos : (0 : ℝ) < maxCut G := by rw [hm]; positivity
  have hsup : (⨆ θ : Fin 2 → ℝ × ℝ, expCut G (List.ofFn θ)) ≤
      ((t ^ 4 : ℕ) : ℝ) / 4 * (K * (N * (2 * s) - 8)) := ciSup_le hbound
  show perf 2 G < s
  unfold perf
  rw [div_lt_iff₀ hmpos, hm]
  refine lt_of_le_of_lt hsup ?_
  have hpos : 0 < ((t ^ 4 : ℕ) : ℝ) / 4 * (K * 8) := by positivity
  have e : s * (K * N * ((t ^ 4 : ℕ) : ℝ) / 2) =
      ((t ^ 4 : ℕ) : ℝ) / 4 * (K * (N * (2 * s) - 8)) + ((t ^ 4 : ℕ) : ℝ) / 4 * (K * 8) := by ring
  rw [e]
  linarith

end Final2

/-- **Large loop conjecture** (Wurtz–Love 2021, Wurtz–Lykov 2021): among the regular graphs of a
given degree, the worst depth-`p` QAOA approximation ratio is attained by the bipartite graphs with
no cycles of length less than `2p+2`. Stated here for connected graphs only, which makes the
conjecture weaker and its refutation stronger. -/
def LargeLoopConjecture : Prop :=
  ∀ (p d : ℕ), 1 ≤ p → 1 ≤ d →
    ∀ (V W : Type) [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
      (G : SimpleGraph V) (H : SimpleGraph W), G.Connected →
      (∀ v, deg G v = d) → (∀ w, deg H w = d) → IsLargeLoop p H → perf p H ≤ perf p G

/-- At depth `p = 2` and degree `d = (2τ)^4`, for all large `τ`: large-loop graphs exist, and none of
them is a worst-case graph; a connected bipartite graph does strictly worse than all of them. -/
theorem no_largeLoop_is_worst : ∃ T : ℕ, ∀ τ : ℕ, T ≤ τ →
    (∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (G : SimpleGraph V),
      (∀ v, deg G v = (2 * τ) ^ 4) ∧ G.IsBipartite ∧ G.Connected ∧
      ∀ (W : Type) [Fintype W] [Nonempty W] (H : SimpleGraph W), (∀ w, deg H w = (2 * τ) ^ 4) →
        IsLargeLoop 2 H → perf 2 G < perf 2 H) ∧
    (∃ (W : Type) (_ : Fintype W) (_ : Nonempty W) (H : SimpleGraph W),
      (∀ w, deg H w = (2 * τ) ^ 4) ∧ IsLargeLoop 2 H) := by
  obtain ⟨T, hT⟩ := counterexample
  refine ⟨T + 1, fun τ hτ => ?_⟩
  obtain ⟨n₁, n₂, Q, f1, f2, hQ, hd, hb, hc, h⟩ := hT τ (by omega)
  have ht1 : 0 < (2 * τ) ^ 4 := Nat.pow_pos (by omega)
  haveI : NeZero ((2 * τ) ^ 4) := ⟨ht1.ne'⟩
  haveI : NeZero (cexPar τ n₁ n₂ Q).Q := f2
  constructor
  · exact ⟨CV (cexPar τ n₁ n₂ Q), inferInstance, hc.nonempty, cG (cexPar τ n₁ n₂ Q), hd, hb, hc, h⟩
  · exact ⟨Bool × (Fin ((2 * τ) ^ 4) × ZMod Q), inferInstance, ⟨(true, 0, 0)⟩,
      lineG ((2 * τ) ^ 4) Q, lineG_deg _ _, largeLoop_of_good (lineG_good _ _ hQ)⟩

/-- The large loop conjecture is false. -/
theorem not_largeLoopConjecture : ¬ LargeLoopConjecture := by
  intro hconj
  obtain ⟨T, hT⟩ := no_largeLoop_is_worst
  obtain ⟨⟨V, _, _, G, hG, _, hcon, hlt⟩, ⟨W, _, _, H, hH, hL⟩⟩ := hT (T + 1) (by omega)
  have h1 := hconj 2 ((2 * (T + 1)) ^ 4) (by norm_num) (Nat.one_le_pow _ _ (by omega)) V W G H hcon
    hG hH hL
  exact absurd (hlt W H hH hL) (not_lt.2 h1)

/-- Every choice of depth-2 angles, in particular any fixed angles, falls short of the large-loop
guarantee on some connected regular graph. -/
theorem no_fixed_angles : ∃ T : ℕ, ∀ τ : ℕ, T ≤ τ →
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (G : SimpleGraph V),
      (∀ v, deg G v = (2 * τ) ^ 4) ∧ G.Connected ∧
      ∀ (W : Type) [Fintype W] [Nonempty W] (H : SimpleGraph W), (∀ w, deg H w = (2 * τ) ^ 4) →
        IsLargeLoop 2 H → ∀ θ : Fin 2 → ℝ × ℝ, expCut G (List.ofFn θ) / maxCut G < perf 2 H := by
  obtain ⟨T, hT⟩ := no_largeLoop_is_worst
  refine ⟨T, fun τ hτ => ?_⟩
  obtain ⟨⟨V, i1, i2, G, hG, _, hcon, hlt⟩, _⟩ := hT τ hτ
  refine ⟨V, i1, i2, G, hG, hcon, fun W _ _ H hH hL θ => lt_of_le_of_lt ?_ (hlt W H hH hL)⟩
  unfold perf
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply le_ciSup (f := fun θ : Fin 2 → ℝ × ℝ => expCut G (List.ofFn θ))
  exact ⟨maxCut G, by rintro _ ⟨θ, rfl⟩; exact expCut_le_maxCut G _⟩

end LargeLoop

