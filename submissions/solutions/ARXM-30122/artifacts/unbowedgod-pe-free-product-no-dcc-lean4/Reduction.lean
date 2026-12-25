import Mathlib

/-!
# §3.1(a) of arXiv:1901.01313 (Neher): the chain condition cannot be dropped

Loos proved that for a nondegenerate Jordan pair `V` with dcc on principal inner ideals, `PE(V)` is
perfect unless `V` has one of three small finite simple factors, and that `PE(V)` is simple if and
only if `V` is simple and not one of the three.  §3.1(a) asks whether this holds for more general
Jordan pairs.  Here: a simple nondegenerate Jordan pair over `ℚ`, namely `(W∂, W)` for the first
Weyl algebra `W`, for which `PE(V)` is the free product of the additive groups `V⁺` and `V⁻`.  In
particular `PE(V)` is neither perfect nor simple (`counterexample`).

The definitions follow §2.10 of the source, with `ζ = (Id, -Id)` (the source prints `(Id, Id)`,
which does not act by derivations).
-/

set_option linter.style.haveILetI false

open Polynomial

namespace JordanPE

/-! ### The first Weyl algebra over `ℚ`, acting on `ℚ[X]` -/

abbrev E : Type := Module.End ℚ ℚ[X]

/-- Multiplication by the variable. -/
noncomputable def mx : E := LinearMap.mulLeft ℚ (X : ℚ[X])

/-- Differentiation. -/
noncomputable def dd : E := derivative.restrictScalars ℚ

theorem mx_apply (q : ℚ[X]) : mx q = X * q := rfl
theorem dd_apply (q : ℚ[X]) : dd q = derivative q := rfl

theorem dd_mx : dd * mx = mx * dd + 1 := by
  refine LinearMap.ext fun q => ?_
  rw [LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp, one_apply_eq_self, mx_apply,
    mx_apply, dd_apply, dd_apply, derivative_mul, derivative_X, one_mul, add_comm]

/-- The commutator with `x`. -/
noncomputable def ad (w : E) : E := w * mx - mx * w

theorem ad_add (a b : E) : ad (a + b) = ad a + ad b := by simp only [ad]; noncomm_ring
theorem ad_smul (c : ℚ) (a : E) : ad (c • a) = c • ad a := by
  simp only [ad, smul_mul_assoc, mul_smul_comm, smul_sub]
theorem ad_mul (a b : E) : ad (a * b) = ad a * b + a * ad b := by
  simp only [ad, sub_mul, mul_sub, mul_assoc]
  abel
theorem ad_neg (a : E) : ad (-a) = -ad a := by
  refine LinearMap.ext fun q => ?_
  change -(a (mx q)) - X * -(a q) = -(a (mx q) - X * a q)
  ring
theorem ad_zero : ad 0 = 0 := by simp [ad]
theorem ad_mx : ad mx = 0 := by simp [ad]
theorem ad_dd : ad dd = 1 := by simp [ad, dd_mx]
theorem ad_one : ad 1 = 0 := by simp [ad]

theorem adi_zero (n : ℕ) : ad^[n] 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, ad_zero, ih]

theorem adi_add (n : ℕ) (a b : E) : ad^[n] (a + b) = ad^[n] a + ad^[n] b := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, ad_add, ih]; rfl

theorem adi_smul (n : ℕ) (c : ℚ) (a : E) : ad^[n] (c • a) = c • ad^[n] a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, ad_smul, ih]; rfl

theorem adi_mono {n m : ℕ} (h : n ≤ m) {a : E} (ha : ad^[n] a = 0) : ad^[m] a = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm, Function.iterate_add_apply, ha, adi_zero]

/-- The top-order part of the Leibniz rule. -/
theorem leibniz_top : ∀ (N n m : ℕ) (a b : E), n + m = N → ad^[n + 1] a = 0 → ad^[m + 1] b = 0 →
    ad^[N + 1] (a * b) = 0 ∧ ad^[N] (a * b) = (N.choose n : ℚ) • (ad^[n] a * ad^[m] b) := by
  intro N
  induction N with
  | zero =>
    intro n m a b h ha hb
    obtain ⟨rfl, rfl⟩ : n = 0 ∧ m = 0 := by omega
    have ha' : ad a = 0 := ha
    have hb' : ad b = 0 := hb
    refine ⟨?_, by simp⟩
    change ad (a * b) = 0
    rw [ad_mul, ha', hb', zero_mul, mul_zero, add_zero]
  | succ N ih =>
    intro n m a b h ha hb
    have split : ∀ j, ad^[j + 1] (a * b) = ad^[j] (ad a * b) + ad^[j] (a * ad b) := by
      intro j; rw [Function.iterate_succ_apply, ad_mul, adi_add]
    rcases n with _ | n
    · have ha' : ad a = 0 := ha
      obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      obtain ⟨h1, h2⟩ := ih 0 m a (ad b) (by omega) ha (by
        rw [← Function.iterate_succ_apply]; exact hb)
      constructor
      · rw [split, ha', zero_mul, adi_zero, zero_add, h1]
      · rw [split, ha', zero_mul, adi_zero, zero_add, h2, ← Function.iterate_succ_apply]
        simp
    · rcases m with _ | m
      · have hb' : ad b = 0 := hb
        obtain ⟨h1, h2⟩ := ih n 0 (ad a) b (by omega) (by
          rw [← Function.iterate_succ_apply]; exact ha) hb
        constructor
        · rw [split, hb', mul_zero, adi_zero, add_zero, h1]
        · rw [split, hb', mul_zero, adi_zero, add_zero, h2, ← Function.iterate_succ_apply]
          obtain rfl : n = N := by omega
          simp
      · obtain ⟨h1, h2⟩ := ih n (m + 1) (ad a) b (by omega) (by
          rw [← Function.iterate_succ_apply]; exact ha) hb
        obtain ⟨h3, h4⟩ := ih (n + 1) m a (ad b) (by omega) ha (by
          rw [← Function.iterate_succ_apply]; exact hb)
        constructor
        · rw [split, h1, h3, add_zero]
        · rw [split, h2, h4, ← Function.iterate_succ_apply, ← Function.iterate_succ_apply,
            ← add_smul]
          congr 1
          rw [Nat.choose_succ_succ]
          push_cast
          rfl

/-- The kernel of `ad` consists of multiplication operators. -/
theorem eq_mulLeft_of_ad_eq_zero {c : E} (h : ad c = 0) : c = LinearMap.mulLeft ℚ (c 1) := by
  have hc : ∀ q, c (X * q) = X * c q := by
    intro q
    have h1 := congrArg (fun f : E => f q) h
    simp only [ad, LinearMap.sub_apply, mul_apply_eq_comp, mx_apply, LinearMap.zero_apply] at h1
    exact sub_eq_zero.mp h1
  have hp : ∀ n : ℕ, c (X ^ n) = X ^ n * c 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', hc, ih, mul_assoc]
  refine LinearMap.ext fun q => ?_
  rw [LinearMap.mulLeft_apply]
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, hp, hq, mul_add]
  | monomial n a =>
    rw [← mul_one a, ← smul_eq_mul, ← smul_monomial, map_smul, monomial_one_right_eq_X_pow, hp,
      mul_smul_comm, mul_comm]

theorem mul_ne_zero_of_ker {a b : E} (ha : ad a = 0) (hb : ad b = 0) (ha0 : a ≠ 0) (hb0 : b ≠ 0) :
    a * b ≠ 0 := by
  rw [eq_mulLeft_of_ad_eq_zero ha] at ha0 ⊢
  rw [eq_mulLeft_of_ad_eq_zero hb] at hb0 ⊢
  intro h
  have h1 := congrArg (fun f : E => f 1) h
  simp only [mul_apply_eq_comp, LinearMap.mulLeft_apply, mul_one, LinearMap.zero_apply] at h1
  rcases mul_eq_zero.mp h1 with h2 | h2
  · exact ha0 (by rw [h2]; simp)
  · exact hb0 (by rw [h2]; simp)

/-- `w` has finite order: it is killed by some power of `ad`. -/
def FiniteOrder (w : E) : Prop := ∃ n, ad^[n] w = 0

/-- The order of a differential operator. -/
noncomputable def ord (w : E) : ℕ := sInf {n | ad^[n + 1] w = 0}

theorem ord_spec {w : E} (h : FiniteOrder w) : ad^[ord w + 1] w = 0 := by
  obtain ⟨n, hn⟩ := h
  exact Nat.sInf_mem (s := {n | ad^[n + 1] w = 0}) ⟨n, adi_mono (Nat.le_succ n) hn⟩

theorem ord_le {w : E} {n : ℕ} (h : ad^[n + 1] w = 0) : ord w ≤ n := Nat.sInf_le h

theorem top_ne_zero {w : E} (h0 : w ≠ 0) : ad^[ord w] w ≠ 0 := by
  intro h
  rcases hn : ord w with _ | n
  · rw [hn] at h; exact h0 h
  · rw [hn] at h
    have := ord_le h
    omega

theorem lt_ord_of_ne {w : E} {n : ℕ} (hw : FiniteOrder w) (h : ad^[n] w ≠ 0) : n ≤ ord w := by
  by_contra hlt
  exact h (adi_mono (by omega) (ord_spec hw))

theorem ad_top {w : E} (h : FiniteOrder w) : ad (ad^[ord w] w) = 0 := by
  have := ord_spec h
  rwa [Function.iterate_succ_apply'] at this

theorem FiniteOrder.mul {a b : E} (ha : FiniteOrder a) (hb : FiniteOrder b) : FiniteOrder (a * b) :=
  ⟨_, (leibniz_top _ _ _ a b rfl (ord_spec ha) (ord_spec hb)).1⟩

theorem FiniteOrder.add {a b : E} (ha : FiniteOrder a) (hb : FiniteOrder b) : FiniteOrder (a + b) := by
  refine ⟨max (ord a) (ord b) + 1, ?_⟩
  rw [adi_add, adi_mono (by simp) (ord_spec ha), adi_mono (by simp) (ord_spec hb), add_zero]

theorem FiniteOrder.smul {a : E} (c : ℚ) (ha : FiniteOrder a) : FiniteOrder (c • a) :=
  ⟨ord a + 1, by rw [adi_smul, ord_spec ha, smul_zero]⟩

theorem mul_ne_zero' {a b : E} (ha : FiniteOrder a) (hb : FiniteOrder b) (ha0 : a ≠ 0) (hb0 : b ≠ 0) :
    a * b ≠ 0 ∧ ord (a * b) = ord a + ord b := by
  obtain ⟨h1, h2⟩ := leibniz_top _ _ _ a b rfl (ord_spec ha) (ord_spec hb)
  have h3 : ad^[ord a + ord b] (a * b) ≠ 0 := by
    rw [h2]
    refine smul_ne_zero ?_ (mul_ne_zero_of_ker (ad_top ha) (ad_top hb) (top_ne_zero ha0)
      (top_ne_zero hb0))
    exact_mod_cast (Nat.choose_pos (Nat.le_add_right _ _)).ne'
  refine ⟨fun h => h3 (by rw [h, adi_zero]), le_antisymm (ord_le h1) ?_⟩
  exact lt_ord_of_ne (ha.mul hb) h3

theorem ord_add_le {a b : E} (ha : FiniteOrder a) (hb : FiniteOrder b) : ord (a + b) ≤ max (ord a) (ord b) := by
  apply ord_le
  rw [adi_add, adi_mono (by simp) (ord_spec ha), adi_mono (by simp) (ord_spec hb), add_zero]

theorem ord_neg (a : E) : ord (-a) = ord a := by
  have : ∀ n, ad^[n] (-a) = -ad^[n] a := fun n => by
    induction n generalizing a with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply, ad_neg, ih]; rfl
  simp only [ord, this, neg_eq_zero]

theorem ord_smul {c : ℚ} (hc : c ≠ 0) (a : E) : ord (c • a) = ord a := by
  simp only [ord, adi_smul, smul_eq_zero, hc, false_or]

theorem ord_zero : ord 0 = 0 := by
  have := ord_le (w := 0) (n := 0) (adi_zero 1)
  omega

/-- The first Weyl algebra, generated by `x` and `∂`. -/
noncomputable def W : Subalgebra ℚ E := Algebra.adjoin ℚ {mx, dd}

theorem mx_mem : mx ∈ W := Algebra.subset_adjoin (by simp)
theorem dd_mem : dd ∈ W := Algebra.subset_adjoin (by simp)

theorem fin_of_mem {w : E} (hw : w ∈ W) : FiniteOrder w := by
  induction hw using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact ⟨1, ad_mx⟩
    · exact ⟨2, by change ad (ad dd) = 0; rw [ad_dd, ad_one]⟩
  | algebraMap r =>
    refine ⟨1, ?_⟩
    change ad (algebraMap ℚ E r) = 0
    rw [Algebra.algebraMap_eq_smul_one, ad_smul, ad_one, smul_zero]
  | add x y _ _ hx hy => exact hx.add hy
  | mul x y _ _ hx hy => exact hx.mul hy

theorem dd_ne_zero : dd ≠ 0 := by
  intro h
  have := ad_dd
  rw [h, ad_zero] at this
  exact zero_ne_one this

theorem ord_dd : ord dd = 1 := by
  apply le_antisymm
  · apply ord_le
    change ad (ad dd) = 0
    rw [ad_dd, ad_one]
  · refine lt_ord_of_ne (fin_of_mem dd_mem) ?_
    change ad dd ≠ 0
    rw [ad_dd]
    exact one_ne_zero

/-- `W` is simple. -/
theorem one_mem_of_ideal (K : E → Prop) (hadd : ∀ a b, K a → K b → K (a - b))
    (hleft : ∀ w ∈ W, ∀ a, K a → K (w * a)) (hright : ∀ w ∈ W, ∀ a, K a → K (a * w))
    {c : E} (hcW : c ∈ W) (hc : K c) (hc0 : c ≠ 0) : K 1 := by
  -- reduce to multiplication operators
  have step1 : ∀ n (c : E), c ∈ W → K c → c ≠ 0 → ord c ≤ n →
      ∃ a : ℚ[X], a ≠ 0 ∧ K (LinearMap.mulLeft ℚ a) := by
    intro n
    induction n with
    | zero =>
      intro c hcW hc hc0 hn
      have h0 : ad c = 0 := by
        have := ord_spec (fin_of_mem hcW)
        rw [Nat.le_zero.mp hn] at this
        exact this
      have h1 := eq_mulLeft_of_ad_eq_zero h0
      refine ⟨c 1, fun h => hc0 (by rw [h1, h]; simp), ?_⟩
      rw [← h1]; exact hc
    | succ n ih =>
      intro c hcW hc hc0 hn
      by_cases h0 : ad c = 0
      · have h1 := eq_mulLeft_of_ad_eq_zero h0
        refine ⟨c 1, fun h => hc0 (by rw [h1, h]; simp), ?_⟩
        rw [← h1]; exact hc
      · refine ih (ad c) (sub_mem (mul_mem hcW mx_mem) (mul_mem mx_mem hcW))
          (hadd _ _ (hright _ mx_mem _ hc) (hleft _ mx_mem _ hc)) h0 ?_
        apply ord_le
        rw [← Function.iterate_succ_apply]
        exact adi_mono (by omega) (ord_spec (fin_of_mem hcW))
  obtain ⟨a, ha0, ha⟩ := step1 (ord c) c hcW hc hc0 le_rfl
  have comm : ∀ a : ℚ[X], dd * LinearMap.mulLeft ℚ a - LinearMap.mulLeft ℚ a * dd =
      LinearMap.mulLeft ℚ (derivative a) := by
    intro a
    refine LinearMap.ext fun q => ?_
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.mulLeft_apply, dd_apply,
      derivative_mul]
    ring
  have step2 : ∀ n (a : ℚ[X]), a ≠ 0 → K (LinearMap.mulLeft ℚ a) → a.natDegree ≤ n → K 1 := by
    intro n
    induction n with
    | zero =>
      intro a ha0 ha hn
      obtain ⟨r, rfl⟩ : ∃ r, a = C r := ⟨_, eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hn)⟩
      have hr : r ≠ 0 := fun h => ha0 (by rw [h, C_0])
      have h1 := hleft (algebraMap ℚ E r⁻¹) (W.algebraMap_mem _) _ ha
      have h2 : algebraMap ℚ E r⁻¹ * LinearMap.mulLeft ℚ (C r) = 1 := by
        refine LinearMap.ext fun q => ?_
        simp only [mul_apply_eq_comp, LinearMap.mulLeft_apply, Module.algebraMap_end_apply,
          one_apply_eq_self, ← smul_eq_C_mul, smul_smul, inv_mul_cancel₀ hr, one_smul]
      rwa [h2] at h1
    | succ n ih =>
      intro a ha0 ha hn
      by_cases hd : derivative a = 0
      · have := derivative_eq_zero.mp hd
        obtain ⟨r, rfl⟩ : ∃ r, a = C r := ⟨_, eq_C_of_natDegree_eq_zero this⟩
        exact ih _ ha0 ha (by simp)
      · refine ih (derivative a) hd ?_ ((natDegree_derivative_le a).trans (by omega))
        rw [← comm]
        exact hadd _ _ (hleft _ dd_mem _ ha) (hright _ dd_mem _ ha)
  exact step2 _ a ha0 ha le_rfl

/-! ### Jordan pairs, the Tits–Kantor–Koecher module and the projective elementary group -/

/-- A Jordan pair in terms of its triple products (over a field of characteristic `≠ 2, 3` this is
equivalent to Loos's definition by quadratic operators, with `Q x y = ½ {x y x}`). -/
structure JordanPair (k Vp Vm : Type) [Field k] [AddCommGroup Vp] [Module k Vp]
    [AddCommGroup Vm] [Module k Vm] where
  tp : Vp → Vm → Vp → Vp
  tm : Vm → Vp → Vm → Vm
  tp_add_left : ∀ x x' y z, tp (x + x') y z = tp x y z + tp x' y z
  tp_add_mid : ∀ x y y' z, tp x (y + y') z = tp x y z + tp x y' z
  tp_smul_left : ∀ (c : k) x y z, tp (c • x) y z = c • tp x y z
  tp_smul_mid : ∀ (c : k) x y z, tp x (c • y) z = c • tp x y z
  tp_symm : ∀ x y z, tp x y z = tp z y x
  tm_add_left : ∀ x x' y z, tm (x + x') y z = tm x y z + tm x' y z
  tm_add_mid : ∀ x y y' z, tm x (y + y') z = tm x y z + tm x y' z
  tm_smul_left : ∀ (c : k) x y z, tm (c • x) y z = c • tm x y z
  tm_smul_mid : ∀ (c : k) x y z, tm x (c • y) z = c • tm x y z
  tm_symm : ∀ x y z, tm x y z = tm z y x
  tp_jordan : ∀ x y u v z,
    tp x y (tp u v z) - tp u v (tp x y z) = tp (tp x y u) v z - tp u (tm y x v) z
  tm_jordan : ∀ x y u v z,
    tm x y (tm u v z) - tm u v (tm x y z) = tm (tm x y u) v z - tm u (tp y x v) z

namespace JordanPair

variable {k Vp Vm : Type} [Field k] [AddCommGroup Vp] [Module k Vp] [AddCommGroup Vm] [Module k Vm]

/-- Ideals of a Jordan pair. -/
structure IsIdeal (V : JordanPair k Vp Vm) (Ip : Submodule k Vp) (Im : Submodule k Vm) : Prop where
  p_outer : ∀ x y z, z ∈ Ip → V.tp x y z ∈ Ip
  p_inner : ∀ x y z, y ∈ Im → V.tp x y z ∈ Ip
  m_outer : ∀ x y z, z ∈ Im → V.tm x y z ∈ Im
  m_inner : ∀ x y z, y ∈ Ip → V.tm x y z ∈ Im

/-- Simple: nonzero product and only the trivial ideals. -/
def IsSimple (V : JordanPair k Vp Vm) : Prop :=
  (∃ x y z, V.tp x y z ≠ 0) ∧
  ∀ Ip Im, V.IsIdeal Ip Im → (Ip = ⊥ ∧ Im = ⊥) ∨ (Ip = ⊤ ∧ Im = ⊤)

/-- `Q x y = ½ {x y x}`. -/
def Qp (V : JordanPair k Vp Vm) (x : Vp) (y : Vm) : Vp := (2⁻¹ : k) • V.tp x y x
def Qm (V : JordanPair k Vp Vm) (y : Vm) (x : Vp) : Vm := (2⁻¹ : k) • V.tm y x y

/-- Nondegenerate: `Q x = 0` only for `x = 0`. -/
def Nondegenerate (V : JordanPair k Vp Vm) : Prop :=
  (∀ x, (∀ y, V.Qp x y = 0) → x = 0) ∧ (∀ y, (∀ x, V.Qm y x = 0) → y = 0)

variable (V : JordanPair k Vp Vm)

theorem tp_add_right (x y z z') : V.tp x y (z + z') = V.tp x y z + V.tp x y z' := by
  rw [V.tp_symm, V.tp_add_left, V.tp_symm z, V.tp_symm z']
theorem tp_smul_right (c : k) (x y z) : V.tp x y (c • z) = c • V.tp x y z := by
  rw [V.tp_symm, V.tp_smul_left, V.tp_symm z]
theorem tm_add_right (x y z z') : V.tm x y (z + z') = V.tm x y z + V.tm x y z' := by
  rw [V.tm_symm, V.tm_add_left, V.tm_symm z, V.tm_symm z']
theorem tm_smul_right (c : k) (x y z) : V.tm x y (c • z) = c • V.tm x y z := by
  rw [V.tm_symm, V.tm_smul_left, V.tm_symm z]

/-- `D(x, y)`. -/
def Dp (x : Vp) (y : Vm) : Module.End k Vp where
  toFun := V.tp x y
  map_add' := V.tp_add_right x y
  map_smul' c z := V.tp_smul_right c x y z

def Dm (y : Vm) (x : Vp) : Module.End k Vm where
  toFun := V.tm y x
  map_add' := V.tm_add_right y x
  map_smul' c z := V.tm_smul_right c y x z

/-- `ζ`. -/
def zeta (k Vp Vm : Type) [Field k] [AddCommGroup Vp] [Module k Vp] [AddCommGroup Vm]
    [Module k Vm] : Module.End k Vp × Module.End k Vm := (LinearMap.id, -LinearMap.id)

/-- `δ(x, y) = (D(x, y), -D(y, x))`. -/
def delta (x : Vp) (y : Vm) : Module.End k Vp × Module.End k Vm := (V.Dp x y, -V.Dm y x)

/-- The zero part of the TKK algebra. -/
def L0 : Submodule k (Module.End k Vp × Module.End k Vm) :=
  Submodule.span k ({zeta k Vp Vm} ∪ Set.range fun p : Vp × Vm => V.delta p.1 p.2)

/-- The TKK algebra as a module. -/
abbrev TKK : Type := Vp × V.L0 × Vm

def del (x : Vp) (y : Vm) : V.L0 :=
  ⟨V.delta x y, Submodule.subset_span (Or.inr ⟨(x, y), rfl⟩)⟩

theorem del_add_left (x x' : Vp) (y : Vm) : V.del (x + x') y = V.del x y + V.del x' y := by
  apply Subtype.ext
  apply Prod.ext
  · exact LinearMap.ext fun z => V.tp_add_left x x' y z
  · refine LinearMap.ext fun z => ?_
    change -V.tm y (x + x') z = -V.tm y x z + -V.tm y x' z
    rw [V.tm_add_mid, neg_add]

theorem del_add_right (x : Vp) (y y' : Vm) : V.del x (y + y') = V.del x y + V.del x y' := by
  apply Subtype.ext
  apply Prod.ext
  · exact LinearMap.ext fun z => V.tp_add_mid x y y' z
  · refine LinearMap.ext fun z => ?_
    change -V.tm (y + y') x z = -V.tm y x z + -V.tm y' x z
    rw [V.tm_add_left, neg_add]

theorem del_smul_left (c : k) (x : Vp) (y : Vm) : V.del (c • x) y = c • V.del x y := by
  apply Subtype.ext
  apply Prod.ext
  · exact LinearMap.ext fun z => V.tp_smul_left c x y z
  · refine LinearMap.ext fun z => ?_
    change -V.tm y (c • x) z = c • -V.tm y x z
    rw [V.tm_smul_mid, smul_neg]

theorem del_smul_right (c : k) (x : Vp) (y : Vm) : V.del x (c • y) = c • V.del x y := by
  apply Subtype.ext
  apply Prod.ext
  · exact LinearMap.ext fun z => V.tp_smul_mid c x y z
  · refine LinearMap.ext fun z => ?_
    change -V.tm (c • y) x z = c • -V.tm y x z
    rw [V.tm_smul_left, smul_neg]

/-- `exp₊(u)`. -/
def expP (u : Vp) : V.TKK →ₗ[k] V.TKK where
  toFun a := (a.1 - a.2.1.1.1 u + V.Qp u a.2.2, a.2.1 - V.del u a.2.2, a.2.2)
  map_add' a b := by
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · change a.1 + b.1 - (a.2.1.1.1 u + b.2.1.1.1 u) + (2⁻¹ : k) • V.tp u (a.2.2 + b.2.2) u =
        (a.1 - a.2.1.1.1 u + (2⁻¹ : k) • V.tp u a.2.2 u) +
        (b.1 - b.2.1.1.1 u + (2⁻¹ : k) • V.tp u b.2.2 u)
      rw [V.tp_add_mid, smul_add]; abel
    · change a.2.1 + b.2.1 - V.del u (a.2.2 + b.2.2) =
        (a.2.1 - V.del u a.2.2) + (b.2.1 - V.del u b.2.2)
      rw [del_add_right]; abel
  map_smul' c a := by
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · change c • a.1 - c • a.2.1.1.1 u + (2⁻¹ : k) • V.tp u (c • a.2.2) u =
        c • (a.1 - a.2.1.1.1 u + (2⁻¹ : k) • V.tp u a.2.2 u)
      rw [V.tp_smul_mid, smul_add, smul_sub, smul_comm]
    · change c • a.2.1 - V.del u (c • a.2.2) = c • (a.2.1 - V.del u a.2.2)
      rw [del_smul_right, smul_sub]

/-- `exp₋(v)`. -/
def expM (v : Vm) : V.TKK →ₗ[k] V.TKK where
  toFun a := (a.1, a.2.1 + V.del a.1 v, a.2.2 - a.2.1.1.2 v + V.Qm v a.1)
  map_add' a b := by
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · change a.2.1 + b.2.1 + V.del (a.1 + b.1) v =
        (a.2.1 + V.del a.1 v) + (b.2.1 + V.del b.1 v)
      rw [del_add_left]; abel
    · change a.2.2 + b.2.2 - (a.2.1.1.2 v + b.2.1.1.2 v) + (2⁻¹ : k) • V.tm v (a.1 + b.1) v =
        (a.2.2 - a.2.1.1.2 v + (2⁻¹ : k) • V.tm v a.1 v) +
        (b.2.2 - b.2.1.1.2 v + (2⁻¹ : k) • V.tm v b.1 v)
      rw [V.tm_add_mid, smul_add]; abel
  map_smul' c a := by
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · change c • a.2.1 + V.del (c • a.1) v = c • (a.2.1 + V.del a.1 v)
      rw [del_smul_left, smul_add]
    · change c • a.2.2 - c • a.2.1.1.2 v + (2⁻¹ : k) • V.tm v (c • a.1) v =
        c • (a.2.2 - a.2.1.1.2 v + (2⁻¹ : k) • V.tm v a.1 v)
      rw [V.tm_smul_mid, smul_add, smul_sub, smul_comm]

theorem two_smul_half [NeZero (2 : k)] {M : Type*} [AddCommGroup M] [Module k M] (m : M) :
    (2⁻¹ : k) • m + (2⁻¹ : k) • m = m := by
  rw [← add_smul, ← two_mul, mul_inv_cancel₀ (NeZero.ne _), one_smul]

theorem expP_add [NeZero (2 : k)] (u u' : Vp) : V.expP (u + u') = V.expP u ∘ₗ V.expP u' := by
  refine LinearMap.ext fun a => Prod.ext ?_ (Prod.ext ?_ rfl)
  · change a.1 - a.2.1.1.1 (u + u') + (2⁻¹ : k) • V.tp (u + u') a.2.2 (u + u') =
      (a.1 - a.2.1.1.1 u' + (2⁻¹ : k) • V.tp u' a.2.2 u') -
        (a.2.1.1.1 u - V.tp u' a.2.2 u) + (2⁻¹ : k) • V.tp u a.2.2 u
    rw [map_add, V.tp_add_left, V.tp_add_right, V.tp_add_right, V.tp_symm u a.2.2 u']
    have := two_smul_half (k := k) (V.tp u' a.2.2 u)
    rw [smul_add, smul_add, smul_add]
    generalize (2⁻¹ : k) • V.tp u' a.2.2 u = p at this ⊢
    rw [← this]
    abel
  · change a.2.1 - V.del (u + u') a.2.2 = (a.2.1 - V.del u' a.2.2) - V.del u a.2.2
    rw [del_add_left]; abel

theorem expM_add [NeZero (2 : k)] (v v' : Vm) : V.expM (v + v') = V.expM v ∘ₗ V.expM v' := by
  refine LinearMap.ext fun a => Prod.ext rfl (Prod.ext ?_ ?_)
  · change a.2.1 + V.del a.1 (v + v') = (a.2.1 + V.del a.1 v') + V.del a.1 v
    rw [del_add_right]; abel
  · change a.2.2 - a.2.1.1.2 (v + v') + (2⁻¹ : k) • V.tm (v + v') a.1 (v + v') =
      (a.2.2 - a.2.1.1.2 v' + (2⁻¹ : k) • V.tm v' a.1 v') -
        (a.2.1.1.2 v + -V.tm v' a.1 v) + (2⁻¹ : k) • V.tm v a.1 v
    rw [map_add, V.tm_add_left, V.tm_add_right, V.tm_add_right, V.tm_symm v a.1 v']
    have := two_smul_half (k := k) (V.tm v' a.1 v)
    rw [smul_add, smul_add, smul_add]
    generalize (2⁻¹ : k) • V.tm v' a.1 v = p at this ⊢
    rw [← this]
    abel

theorem expP_zero : V.expP 0 = LinearMap.id := by
  refine LinearMap.ext fun a => Prod.ext ?_ (Prod.ext ?_ rfl)
  · change a.1 - a.2.1.1.1 0 + (2⁻¹ : k) • V.tp 0 a.2.2 0 = a.1
    have h : V.tp 0 a.2.2 0 = 0 := by simpa using V.tp_smul_left (0 : k) 0 a.2.2 0
    rw [h, map_zero, smul_zero, sub_zero, add_zero]
  · change a.2.1 - V.del 0 a.2.2 = a.2.1
    have h : V.del 0 a.2.2 = 0 := by simpa using V.del_smul_left (0 : k) 0 a.2.2
    rw [h, sub_zero]

theorem expM_zero : V.expM 0 = LinearMap.id := by
  refine LinearMap.ext fun a => Prod.ext rfl (Prod.ext ?_ ?_)
  · change a.2.1 + V.del a.1 0 = a.2.1
    have h : V.del a.1 0 = 0 := by simpa using V.del_smul_right (0 : k) a.1 0
    rw [h, add_zero]
  · change a.2.2 - a.2.1.1.2 0 + (2⁻¹ : k) • V.tm 0 a.1 0 = a.2.2
    have h : V.tm 0 a.1 0 = 0 := by simpa using V.tm_smul_left (0 : k) 0 a.1 0
    rw [h, map_zero, smul_zero, sub_zero, add_zero]

/-- The homomorphism `exp₊ : (V⁺, +) → GL(L(V))`. -/
def expPHom [NeZero (2 : k)] : Multiplicative Vp →* (V.TKK ≃ₗ[k] V.TKK) where
  toFun u := LinearEquiv.ofLinearMap (V.expP u.toAdd) (V.expP (-u.toAdd))
    (by rw [← expP_add, add_neg_cancel, expP_zero])
    (by rw [← expP_add, neg_add_cancel, expP_zero])
  map_one' := by
    apply LinearEquiv.toLinearMap_injective
    exact V.expP_zero
  map_mul' u u' := by
    apply LinearEquiv.toLinearMap_injective
    exact V.expP_add u.toAdd u'.toAdd

def expMHom [NeZero (2 : k)] : Multiplicative Vm →* (V.TKK ≃ₗ[k] V.TKK) where
  toFun u := LinearEquiv.ofLinearMap (V.expM u.toAdd) (V.expM (-u.toAdd))
    (by rw [← expM_add, add_neg_cancel, expM_zero])
    (by rw [← expM_add, neg_add_cancel, expM_zero])
  map_one' := by
    apply LinearEquiv.toLinearMap_injective
    exact V.expM_zero
  map_mul' u u' := by
    apply LinearEquiv.toLinearMap_injective
    exact V.expM_add u.toAdd u'.toAdd

/-- The projective elementary group: generated by `exp₊(V⁺)` and `exp₋(V⁻)`. -/
def PE [NeZero (2 : k)] : Subgroup (V.TKK ≃ₗ[k] V.TKK) :=
  Subgroup.closure (Set.range V.expPHom ∪ Set.range V.expMHom)

end JordanPair

/-! ### The special Jordan pair `(M d, M)` -/

section Special

variable {R : Type} [Ring R] [Algebra ℚ R]

/-- The left ideal `M d`. -/
def leftIdeal (M : Subalgebra ℚ R) (d : R) : Submodule ℚ R :=
  (Subalgebra.toSubmodule M).map (LinearMap.mulRight ℚ d)

theorem mem_leftIdeal {M : Subalgebra ℚ R} {d r : R} :
    r ∈ leftIdeal M d ↔ ∃ a ∈ M, a * d = r := Iff.rfl

theorem leftIdeal_le {M : Subalgebra ℚ R} {d : R} (hd : d ∈ M) {r : R} (h : r ∈ leftIdeal M d) :
    r ∈ M := by
  obtain ⟨a, ha, rfl⟩ := mem_leftIdeal.mp h
  exact M.mul_mem ha hd

theorem mul_mem_leftIdeal {M : Subalgebra ℚ R} {d a r : R} (ha : a ∈ M) (h : r ∈ leftIdeal M d) :
    a * r ∈ leftIdeal M d := by
  obtain ⟨b, hb, rfl⟩ := mem_leftIdeal.mp h
  exact mem_leftIdeal.mpr ⟨a * b, M.mul_mem ha hb, mul_assoc a b d⟩

/-- The special Jordan pair `(M d, M)` with `{x y z} = x y z + z y x`. -/
def special (M : Subalgebra ℚ R) {d : R} (hd : d ∈ M) :
    JordanPair ℚ (leftIdeal M d) (Subalgebra.toSubmodule M) where
  tp x y z := ⟨x.1 * y.1 * z.1 + z.1 * y.1 * x.1, Submodule.add_mem _
    (mul_mem_leftIdeal (M.mul_mem (leftIdeal_le hd x.2) y.2) z.2)
    (mul_mem_leftIdeal (M.mul_mem (leftIdeal_le hd z.2) y.2) x.2)⟩
  tm x y z := ⟨x.1 * y.1 * z.1 + z.1 * y.1 * x.1, M.add_mem
    (M.mul_mem (M.mul_mem x.2 (leftIdeal_le hd y.2)) z.2)
    (M.mul_mem (M.mul_mem z.2 (leftIdeal_le hd y.2)) x.2)⟩
  tp_add_left x x' y z := Subtype.ext <| by
    change (x.1 + x'.1) * y.1 * z.1 + z.1 * y.1 * (x.1 + x'.1) =
      x.1 * y.1 * z.1 + z.1 * y.1 * x.1 + (x'.1 * y.1 * z.1 + z.1 * y.1 * x'.1)
    noncomm_ring
  tp_add_mid x y y' z := Subtype.ext <| by
    change x.1 * (y.1 + y'.1) * z.1 + z.1 * (y.1 + y'.1) * x.1 =
      x.1 * y.1 * z.1 + z.1 * y.1 * x.1 + (x.1 * y'.1 * z.1 + z.1 * y'.1 * x.1)
    noncomm_ring
  tp_smul_left c x y z := Subtype.ext <| by
    change (c • x.1) * y.1 * z.1 + z.1 * y.1 * (c • x.1) =
      c • (x.1 * y.1 * z.1 + z.1 * y.1 * x.1)
    simp only [smul_mul_assoc, mul_smul_comm, smul_add]
  tp_smul_mid c x y z := Subtype.ext <| by
    change x.1 * (c • y.1) * z.1 + z.1 * (c • y.1) * x.1 =
      c • (x.1 * y.1 * z.1 + z.1 * y.1 * x.1)
    simp only [smul_mul_assoc, mul_smul_comm, smul_add]
  tp_symm x y z := Subtype.ext (add_comm _ _)
  tm_add_left x x' y z := Subtype.ext <| by
    change (x.1 + x'.1) * y.1 * z.1 + z.1 * y.1 * (x.1 + x'.1) =
      x.1 * y.1 * z.1 + z.1 * y.1 * x.1 + (x'.1 * y.1 * z.1 + z.1 * y.1 * x'.1)
    noncomm_ring
  tm_add_mid x y y' z := Subtype.ext <| by
    change x.1 * (y.1 + y'.1) * z.1 + z.1 * (y.1 + y'.1) * x.1 =
      x.1 * y.1 * z.1 + z.1 * y.1 * x.1 + (x.1 * y'.1 * z.1 + z.1 * y'.1 * x.1)
    noncomm_ring
  tm_smul_left c x y z := Subtype.ext <| by
    change (c • x.1) * y.1 * z.1 + z.1 * y.1 * (c • x.1) =
      c • (x.1 * y.1 * z.1 + z.1 * y.1 * x.1)
    simp only [smul_mul_assoc, mul_smul_comm, smul_add]
  tm_smul_mid c x y z := Subtype.ext <| by
    change x.1 * (c • y.1) * z.1 + z.1 * (c • y.1) * x.1 =
      c • (x.1 * y.1 * z.1 + z.1 * y.1 * x.1)
    simp only [smul_mul_assoc, mul_smul_comm, smul_add]
  tm_symm x y z := Subtype.ext (add_comm _ _)
  tp_jordan x y u v z := Subtype.ext <| by
    change x.1 * y.1 * (u.1 * v.1 * z.1 + z.1 * v.1 * u.1) +
        (u.1 * v.1 * z.1 + z.1 * v.1 * u.1) * y.1 * x.1 -
        (u.1 * v.1 * (x.1 * y.1 * z.1 + z.1 * y.1 * x.1) +
          (x.1 * y.1 * z.1 + z.1 * y.1 * x.1) * v.1 * u.1) =
      (x.1 * y.1 * u.1 + u.1 * y.1 * x.1) * v.1 * z.1 +
        z.1 * v.1 * (x.1 * y.1 * u.1 + u.1 * y.1 * x.1) -
        (u.1 * (y.1 * x.1 * v.1 + v.1 * x.1 * y.1) * z.1 +
          z.1 * (y.1 * x.1 * v.1 + v.1 * x.1 * y.1) * u.1)
    noncomm_ring
  tm_jordan x y u v z := Subtype.ext <| by
    change x.1 * y.1 * (u.1 * v.1 * z.1 + z.1 * v.1 * u.1) +
        (u.1 * v.1 * z.1 + z.1 * v.1 * u.1) * y.1 * x.1 -
        (u.1 * v.1 * (x.1 * y.1 * z.1 + z.1 * y.1 * x.1) +
          (x.1 * y.1 * z.1 + z.1 * y.1 * x.1) * v.1 * u.1) =
      (x.1 * y.1 * u.1 + u.1 * y.1 * x.1) * v.1 * z.1 +
        z.1 * v.1 * (x.1 * y.1 * u.1 + u.1 * y.1 * x.1) -
        (u.1 * (y.1 * x.1 * v.1 + v.1 * x.1 * y.1) * z.1 +
          z.1 * (y.1 * x.1 * v.1 + v.1 * x.1 * y.1) * u.1)
    noncomm_ring

/-- The properties of the Weyl algebra and of the order filtration that are used below. -/
structure WeylData (M : Subalgebra ℚ R) (x d : R) (ord : R → ℕ) : Prop where
  hx : x ∈ M
  hd : d ∈ M
  gen : M = Algebra.adjoin ℚ {x, d}
  comm : d * x = x * d + 1
  ord_mul : ∀ a ∈ M, ∀ b ∈ M, a ≠ 0 → b ≠ 0 → a * b ≠ 0 ∧ ord (a * b) = ord a + ord b
  ord_add : ∀ a ∈ M, ∀ b ∈ M, ord (a + b) ≤ max (ord a) (ord b)
  ord_neg : ∀ a ∈ M, ord (-a) = ord a
  ord_zero : ord 0 = 0
  d_ne : d ≠ 0
  ord_d : ord d = 1
  one_ne : (1 : R) ≠ 0
  simple : ∀ K : R → Prop, (∀ a b, K a → K b → K (a - b)) →
    (∀ w ∈ M, ∀ a, K a → K (w * a)) → (∀ w ∈ M, ∀ a, K a → K (a * w)) →
    ∀ c ∈ M, K c → c ≠ 0 → K 1

namespace WeylData

variable {M : Subalgebra ℚ R} {x d : R} {ord : R → ℕ} (H : WeylData M x d ord)
include H

theorem ord_mul_le {a b : R} (ha : a ∈ M) (hb : b ∈ M) : ord (a * b) ≤ ord a + ord b := by
  by_cases h1 : a = 0
  · rw [h1, zero_mul, H.ord_zero]; omega
  by_cases h2 : b = 0
  · rw [h2, mul_zero, H.ord_zero]; omega
  exact (H.ord_mul a ha b hb h1 h2).2.le

theorem ord_sub {a b : R} (ha : a ∈ M) (hb : b ∈ M) : ord (a - b) ≤ max (ord a) (ord b) := by
  rw [sub_eq_add_neg, ← H.ord_neg b hb]
  exact H.ord_add a ha (-b) (M.neg_mem hb)

theorem ord_add_eq {a b : R} (ha : a ∈ M) (hb : b ∈ M) (h : ord a < ord b) :
    ord (a + b) = ord b := by
  have h1 := H.ord_add a ha b hb
  have h2 := H.ord_sub (M.add_mem ha hb) ha
  rw [add_sub_cancel_left] at h2
  omega

theorem ord_mul₃ {a b c : R} (ha : a ∈ M) (hb : b ∈ M) (hc : c ∈ M) (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hc0 : c ≠ 0) : a * b * c ≠ 0 ∧ ord (a * b * c) = ord a + ord b + ord c := by
  obtain ⟨h1, h2⟩ := H.ord_mul a ha b hb ha0 hb0
  obtain ⟨h3, h4⟩ := H.ord_mul _ (M.mul_mem ha hb) c hc h1 hc0
  exact ⟨h3, by rw [h4, h2]⟩

theorem ord_triple_le {a b c : R} (ha : a ∈ M) (hb : b ∈ M) (hc : c ∈ M) :
    ord (a * b * c + c * b * a) ≤ ord a + ord b + ord c := by
  have h1 := H.ord_add _ (M.mul_mem (M.mul_mem ha hb) hc) _ (M.mul_mem (M.mul_mem hc hb) ha)
  have h2 := H.ord_mul_le (M.mul_mem ha hb) hc
  have h3 := H.ord_mul_le ha hb
  have h4 := H.ord_mul_le (M.mul_mem hc hb) ha
  have h5 := H.ord_mul_le hc hb
  omega

theorem one_le_ord {u : R} (hu : u ∈ leftIdeal M d) (h0 : u ≠ 0) : 1 ≤ ord u := by
  obtain ⟨a, ha, rfl⟩ := mem_leftIdeal.mp hu
  have ha0 : a ≠ 0 := fun h => h0 (by rw [h, zero_mul])
  rw [(H.ord_mul a ha d H.hd ha0 H.d_ne).2, H.ord_d]
  omega

/-- Closure under right multiplication by the generators gives closure under `M`. -/
theorem right_closed (K : R → Prop) (hadd : ∀ a b, K a → K b → K (a + b))
    (hsmul : ∀ (c : ℚ) a, K a → K (c • a)) (hx : ∀ a, K a → K (a * x))
    (hd : ∀ a, K a → K (a * d)) : ∀ w ∈ M, ∀ a, K a → K (a * w) := by
  intro w hw
  rw [H.gen] at hw
  induction hw using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with rfl | rfl
    · exact hx
    · exact hd
  | algebraMap r =>
    intro a ha
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
    exact hsmul r a ha
  | add y z _ _ hy hz => intro a ha; rw [mul_add]; exact hadd _ _ (hy a ha) (hz a ha)
  | mul y z _ _ hy hz => intro a ha; rw [← mul_assoc]; exact hz _ (hy a ha)

theorem special_nondegenerate : (special M H.hd).Nondegenerate := by
  have half : ∀ a : R, (2⁻¹ : ℚ) • (a + a) = a := fun a => by
    rw [← two_smul ℚ a, smul_smul]; norm_num
  constructor
  · intro u hu
    by_contra h0
    have h1 := congrArg Subtype.val (hu ⟨1, M.one_mem⟩)
    change (2⁻¹ : ℚ) • (u.1 * 1 * u.1 + u.1 * 1 * u.1) = 0 at h1
    rw [half, mul_one] at h1
    have hu0 : u.1 ≠ 0 := fun h => h0 (Subtype.ext h)
    exact (H.ord_mul _ (leftIdeal_le H.hd u.2) _ (leftIdeal_le H.hd u.2) hu0 hu0).1 h1
  · intro v hv
    by_contra h0
    have h1 := congrArg Subtype.val (hv ⟨d, mem_leftIdeal.mpr ⟨1, M.one_mem, one_mul d⟩⟩)
    change (2⁻¹ : ℚ) • (v.1 * d * v.1 + v.1 * d * v.1) = 0 at h1
    rw [half] at h1
    have hv0 : v.1 ≠ 0 := fun h => h0 (Subtype.ext h)
    exact (H.ord_mul₃ v.2 H.hd v.2 hv0 H.d_ne hv0).1 h1

theorem special_isSimple : (special M H.hd).IsSimple := by
  have hdI : d ∈ leftIdeal M d := mem_leftIdeal.mpr ⟨1, M.one_mem, one_mul d⟩
  refine ⟨⟨⟨d, hdI⟩, ⟨1, M.one_mem⟩, ⟨d, hdI⟩, fun h => ?_⟩, ?_⟩
  · have h1 := congrArg Subtype.val h
    change d * 1 * d + d * 1 * d = 0 at h1
    rw [mul_one, ← two_smul ℚ, smul_eq_zero] at h1
    rcases h1 with h1 | h1
    · norm_num at h1
    · exact (H.ord_mul d H.hd d H.hd H.d_ne H.d_ne).1 h1
  intro Ip Im hI
  -- membership predicates in the ambient ring
  let Kp : R → Prop := fun r => ∃ h : r ∈ leftIdeal M d, (⟨r, h⟩ : leftIdeal M d) ∈ Ip
  let Km : R → Prop := fun r => ∃ h : r ∈ M, (⟨r, h⟩ : Subalgebra.toSubmodule M) ∈ Im
  have kp_add : ∀ a b, Kp a → Kp b → Kp (a + b) := fun a b ⟨h1, h2⟩ ⟨h3, h4⟩ =>
    ⟨Submodule.add_mem _ h1 h3, Ip.add_mem h2 h4⟩
  have kp_sub : ∀ a b, Kp a → Kp b → Kp (a - b) := fun a b ⟨h1, h2⟩ ⟨h3, h4⟩ =>
    ⟨Submodule.sub_mem _ h1 h3, Ip.sub_mem h2 h4⟩
  have kp_smul : ∀ (c : ℚ) a, Kp a → Kp (c • a) := fun c a ⟨h1, h2⟩ =>
    ⟨Submodule.smul_mem _ c h1, Ip.smul_mem c h2⟩
  have km_add : ∀ a b, Km a → Km b → Km (a + b) := fun a b ⟨h1, h2⟩ ⟨h3, h4⟩ =>
    ⟨M.add_mem h1 h3, Im.add_mem h2 h4⟩
  have km_sub : ∀ a b, Km a → Km b → Km (a - b) := fun a b ⟨h1, h2⟩ ⟨h3, h4⟩ =>
    ⟨M.sub_mem h1 h3, Im.sub_mem h2 h4⟩
  have km_smul : ∀ (c : ℚ) a, Km a → Km (c • a) := fun c a ⟨h1, h2⟩ =>
    ⟨M.smul_mem h1 c, Im.smul_mem c h2⟩
  have m_outer : ∀ w ∈ M, ∀ z ∈ leftIdeal M d, ∀ b, Km b → Km (w * z * b + b * z * w) :=
    fun w hw z hz b ⟨h1, h2⟩ => ⟨_, hI.m_outer ⟨w, hw⟩ ⟨z, hz⟩ ⟨b, h1⟩ h2⟩
  have m_inner : ∀ w ∈ M, ∀ u, Kp u → ∀ w' ∈ M, Km (w * u * w' + w' * u * w) :=
    fun w hw u ⟨h1, h2⟩ w' hw' => ⟨_, hI.m_inner ⟨w, hw⟩ ⟨u, h1⟩ ⟨w', hw'⟩ h2⟩
  have p_outer : ∀ z ∈ leftIdeal M d, ∀ w ∈ M, ∀ u, Kp u → Kp (z * w * u + u * w * z) :=
    fun z hz w hw u ⟨h1, h2⟩ => ⟨_, hI.p_outer ⟨z, hz⟩ ⟨w, hw⟩ ⟨u, h1⟩ h2⟩
  have p_inner : ∀ z ∈ leftIdeal M d, ∀ b, Km b → ∀ z' ∈ leftIdeal M d,
      Kp (z * b * z' + z' * b * z) :=
    fun z hz b ⟨h1, h2⟩ z' hz' => ⟨_, hI.p_inner ⟨z, hz⟩ ⟨b, h1⟩ ⟨z', hz'⟩ h2⟩
  -- `I⁻` is a right ideal of `M`
  have km_comm : ∀ b, Km b → ∀ z ∈ leftIdeal M d, ∀ w ∈ M, Km (b * (z * w - w * z)) := by
    intro b hb z hz w hw
    have h1 := m_outer w hw z hz b hb
    have h2 := m_outer 1 M.one_mem (w * z) (mul_mem_leftIdeal hw hz) b hb
    have h3 := km_sub _ _ h1 h2
    have h4 : w * z * b + b * z * w - (1 * (w * z) * b + b * (w * z) * 1) =
        b * (z * w - w * z) := by noncomm_ring
    rwa [h4] at h3
  have km_x : ∀ b, Km b → Km (b * x) := by
    intro b hb
    have h1 := km_comm b hb d hdI (x * x) (M.mul_mem H.hx H.hx)
    have h2 : d * (x * x) - x * x * d = (2 : ℚ) • x := by
      rw [← mul_assoc, H.comm, two_smul]
      have : (x * d + 1) * x = x * (d * x) + x := by noncomm_ring
      rw [this, H.comm]; noncomm_ring
    rw [h2, mul_smul_comm] at h1
    have h3 := km_smul (2⁻¹) _ h1
    rwa [smul_smul, inv_mul_cancel₀ (by norm_num), one_smul] at h3
  have km_d : ∀ b, Km b → Km (b * d) := by
    intro b hb
    have h1 := km_comm b hb d hdI (x * d) (M.mul_mem H.hx H.hd)
    have h2 : d * (x * d) - x * d * d = d := by
      rw [← mul_assoc, H.comm]; noncomm_ring
    rwa [h2] at h1
  have km_right := H.right_closed Km km_add km_smul km_x km_d
  have km_left : ∀ z ∈ leftIdeal M d, ∀ b, Km b → Km (z * b) := by
    intro z hz b hb
    have h1 := m_outer 1 M.one_mem z hz b hb
    have h2 := km_right z (leftIdeal_le H.hd hz) b hb
    have h3 := km_sub _ _ h1 h2
    have h4 : 1 * z * b + b * z * 1 - b * z = z * b := by noncomm_ring
    rwa [h4] at h3
  have full_m : ∀ b, b ≠ 0 → Km b → ∀ w ∈ M, Km w := by
    intro b hb0 hb
    have hbM : b ∈ M := hb.1
    have key := H.simple (fun c => ∀ w ∈ M, Km (w * c))
      (fun a c ha hc w hw => by rw [mul_sub]; exact km_sub _ _ (ha w hw) (hc w hw))
      (fun v hv a ha w hw => by rw [← mul_assoc]; exact ha _ (M.mul_mem hw hv))
      (fun v hv a ha w hw => by rw [← mul_assoc]; exact km_right v hv _ (ha w hw))
      (d * b) (M.mul_mem H.hd hbM)
      (fun w hw => by
        rw [← mul_assoc]; exact km_left _ (mul_mem_leftIdeal hw hdI) b hb)
      (H.ord_mul d H.hd b hbM H.d_ne hb0).1
    intro w hw
    have := key w hw
    rwa [mul_one] at this
  have full_p : (∀ w ∈ M, Km w) → ∀ u ∈ leftIdeal M d, Kp u := by
    intro hm
    have dwd : ∀ w ∈ M, Kp (d * w * d) := by
      intro w hw
      have h1 := p_inner d hdI w (hm w hw) d hdI
      rw [← two_smul ℚ (d * w * d)] at h1
      have h3 := kp_smul (2⁻¹) _ h1
      rwa [smul_smul, inv_mul_cancel₀ (by norm_num), one_smul] at h3
    have key := H.simple (fun c => ∀ a ∈ M, ∀ w ∈ M, Kp (a * c * w * d))
      (fun a c ha hc v hv w hw => by
        rw [mul_sub, sub_mul, sub_mul]; exact kp_sub _ _ (ha v hv w hw) (hc v hv w hw))
      (fun v hv c hc a ha w hw => by
        rw [← mul_assoc a v c]; exact hc _ (M.mul_mem ha hv) w hw)
      (fun v hv c hc a ha w hw => by
        have := hc a ha (v * w) (M.mul_mem hv hw)
        rwa [← mul_assoc (a * c) v w, mul_assoc a c v] at this)
      d H.hd
      (fun a ha w hw => by
        have h1 := p_inner (a * d) (mul_mem_leftIdeal ha hdI) w (hm w hw) d hdI
        have h2 := dwd (w * a) (M.mul_mem hw ha)
        have h3 := kp_sub _ _ h1 h2
        have h4 : a * d * w * d + d * w * (a * d) - d * (w * a) * d = a * d * w * d := by
          noncomm_ring
        rwa [h4] at h3)
      H.d_ne
    intro u hu
    obtain ⟨a, ha, rfl⟩ := mem_leftIdeal.mp hu
    have := key a ha 1 M.one_mem
    rwa [mul_one, mul_one] at this
  by_cases hm0 : Im = ⊥
  · left
    refine ⟨?_, hm0⟩
    rw [eq_bot_iff]
    intro u hu
    have h1 := m_inner 1 M.one_mem u.1 ⟨u.2, hu⟩ 1 M.one_mem
    obtain ⟨h2, h3⟩ := h1
    rw [hm0, Submodule.mem_bot] at h3
    have h4 := congrArg Subtype.val h3
    change 1 * u.1 * 1 + 1 * u.1 * 1 = 0 at h4
    rw [one_mul, mul_one, ← two_smul ℚ, smul_eq_zero] at h4
    rcases h4 with h4 | h4
    · norm_num at h4
    · exact (Submodule.mem_bot ℚ).mpr (Subtype.ext h4)
  · right
    obtain ⟨b, hb, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hm0
    have hm := full_m b.1 (fun h => hb0 (Subtype.ext h)) ⟨b.2, hb⟩
    have hp := full_p hm
    refine ⟨?_, ?_⟩
    · rw [eq_top_iff]; intro u _; exact (hp u.1 u.2).2
    · rw [eq_top_iff]; intro w _; exact (hm w.1 w.2).2

end WeylData

end Special


/-! ### Free product structure -/

/-- The two abelian groups `V⁺` and `V⁻`, written multiplicatively. -/
def Factor (A B : Type) : Bool → Type
  | true => Multiplicative A
  | false => Multiplicative B

instance (A B : Type) [AddCommGroup A] [AddCommGroup B] : ∀ b, Group (Factor A B b)
  | true => inferInstanceAs (Group (Multiplicative A))
  | false => inferInstanceAs (Group (Multiplicative B))

section FreeProduct

variable {k Vp Vm : Type} [Field k] [NeZero (2 : k)] [AddCommGroup Vp] [Module k Vp]
  [AddCommGroup Vm] [Module k Vm] (V : JordanPair k Vp Vm)

/-- The two exponential homomorphisms. -/
def facHom : ∀ b, Factor Vp Vm b →* (V.TKK ≃ₗ[k] V.TKK)
  | true => V.expPHom
  | false => V.expMHom

theorem range_lift_eq : (Monoid.CoprodI.lift (facHom V)).range = V.PE := by
  apply le_antisymm
  · apply Monoid.CoprodI.lift_range_le
    rintro (_ | _) _ ⟨u, rfl⟩
    · exact Subgroup.subset_closure (Or.inr ⟨u, rfl⟩)
    · exact Subgroup.subset_closure (Or.inl ⟨u, rfl⟩)
  · rw [JordanPair.PE, Subgroup.closure_le]
    rintro _ (⟨u, rfl⟩ | ⟨u, rfl⟩)
    · exact ⟨Monoid.CoprodI.of (i := true) (M := Factor Vp Vm) u,
        Monoid.CoprodI.lift_of (i := true) (facHom V) u⟩
    · exact ⟨Monoid.CoprodI.of (i := false) (M := Factor Vp Vm) u,
        Monoid.CoprodI.lift_of (i := false) (facHom V) u⟩

/-- If the two exponential groups are in free position then `PE(V)` is their free product. -/
noncomputable def peEquiv (h : Function.Injective (Monoid.CoprodI.lift (facHom V))) :
    V.PE ≃* Monoid.CoprodI (Factor Vp Vm) :=
  ((MonoidHom.ofInjective h).trans (MulEquiv.subgroupCongr (range_lift_eq V))).symm

/-- The projection of the free product onto its first factor. -/
noncomputable def proj (Vp Vm : Type) [AddCommGroup Vp] [AddCommGroup Vm] :
    Monoid.CoprodI (Factor Vp Vm) →* Multiplicative Vp :=
  Monoid.CoprodI.lift fun
    | true => MonoidHom.id (Multiplicative Vp)
    | false => 1

theorem not_perfect (h : Function.Injective (Monoid.CoprodI.lift (facHom V))) {u : Vp}
    (hu : u ≠ 0) : commutator V.PE ≠ ⊤ := by
  intro htop
  let f : V.PE →* Multiplicative Vp := (proj Vp Vm).comp (peEquiv V h).toMonoidHom
  have h1 : commutator V.PE ≤ f.ker := Group.Abelianization.commutator_le_ker f
  rw [htop] at h1
  have h2 : f ((peEquiv V h).symm (Monoid.CoprodI.of (i := true) (M := Factor Vp Vm)
      (Multiplicative.ofAdd u))) = 1 := h1 (Subgroup.mem_top _)
  simp only [f, MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
    MulEquiv.apply_symm_apply] at h2
  have h3 : proj Vp Vm (Monoid.CoprodI.of (i := true) (M := Factor Vp Vm)
      (Multiplicative.ofAdd u)) = Multiplicative.ofAdd u := Monoid.CoprodI.lift_of _ _
  rw [h3] at h2
  exact hu h2

theorem not_simple (h : Function.Injective (Monoid.CoprodI.lift (facHom V))) {u : Vp}
    (hu : u ≠ 0) {v : Vm} (hv : v ≠ 0) : ¬ IsSimpleGroup V.PE := by
  intro hs
  let f : V.PE →* Multiplicative Vp := (proj Vp Vm).comp (peEquiv V h).toMonoidHom
  rcases hs.eq_bot_or_eq_top_of_normal f.ker with hb | ht
  · have h3 : proj Vp Vm (Monoid.CoprodI.of (i := false) (M := Factor Vp Vm)
        (Multiplicative.ofAdd v)) = 1 := Monoid.CoprodI.lift_of _ _
    have h4 : (peEquiv V h).symm (Monoid.CoprodI.of (i := false) (M := Factor Vp Vm)
        (Multiplicative.ofAdd v)) ∈ f.ker := by
      rw [MonoidHom.mem_ker]
      simp only [f, MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
        MulEquiv.apply_symm_apply]
      exact h3
    rw [hb, Subgroup.mem_bot, MulEquiv.symm_apply_eq, map_one] at h4
    have h5 := Monoid.CoprodI.of_injective (M := Factor Vp Vm) false (h4.trans (map_one _).symm)
    exact hv h5
  · have h2 : f ((peEquiv V h).symm (Monoid.CoprodI.of (i := true) (M := Factor Vp Vm)
        (Multiplicative.ofAdd u))) = 1 := by
      rw [← MonoidHom.mem_ker, ht]; exact Subgroup.mem_top _
    simp only [f, MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
      MulEquiv.apply_symm_apply] at h2
    have h3 : proj Vp Vm (Monoid.CoprodI.of (i := true) (M := Factor Vp Vm)
        (Multiplicative.ofAdd u)) = Multiplicative.ofAdd u := Monoid.CoprodI.lift_of _ _
    rw [h3] at h2
    exact hu h2

end FreeProduct

section PingPong

variable {R : Type} [Ring R] [Algebra ℚ R] {M : Subalgebra ℚ R} {x d : R} {ord : R → ℕ}

/-- The set into which `exp₊` pushes. -/
def setP (H : WeylData M x d ord) : Set (special M H.hd).TKK :=
  {a | ord a.2.2.1 < ord a.1.1 ∧ (∀ u, ord (a.2.1.1.1 u).1 < ord a.1.1 + ord u.1) ∧
    ∀ v, ord (a.2.1.1.2 v).1 < ord a.1.1 + ord v.1}

/-- The set into which `exp₋` pushes. -/
def setM (H : WeylData M x d ord) : Set (special M H.hd).TKK :=
  {a | a.2.2.1 ≠ 0 ∧ ord a.1.1 ≤ ord a.2.2.1 ∧
    (∀ u, ord (a.2.1.1.1 u).1 ≤ ord a.2.2.1 + ord u.1) ∧
    ∀ v, ord (a.2.1.1.2 v).1 ≤ ord a.2.2.1 + ord v.1}

theorem half_add (a : R) : (2⁻¹ : ℚ) • (a + a) = a := by
  rw [← two_smul ℚ a, smul_smul]; norm_num

theorem expP_mem (H : WeylData M x d ord) (u : leftIdeal M d) (hu : u ≠ 0)
    {a : (special M H.hd).TKK} (ha : a ∈ setM H) : (special M H.hd).expP u a ∈ setP H := by
  obtain ⟨h0, h1, h2, h3⟩ := ha
  have hu0 : u.1 ≠ 0 := fun h => hu (Subtype.ext h)
  have huM := leftIdeal_le H.hd u.2
  have hu1 := H.one_le_ord u.2 hu0
  have hwM : a.2.2.1 ∈ M := a.2.2.2
  have hzM : a.1.1 ∈ M := leftIdeal_le H.hd a.1.2
  have hAM : (a.2.1.1.1 u).1 ∈ M := leftIdeal_le H.hd (a.2.1.1.1 u).2
  obtain ⟨-, e2⟩ := H.ord_mul₃ huM hwM huM hu0 h0 hu0
  have hz : ((special M H.hd).expP u a).1.1 =
      (a.1.1 - (a.2.1.1.1 u).1) + u.1 * a.2.2.1 * u.1 := by
    change a.1.1 - (a.2.1.1.1 u).1 + (2⁻¹ : ℚ) • (u.1 * a.2.2.1 * u.1 + u.1 * a.2.2.1 * u.1) = _
    rw [half_add]
  have hr := H.ord_sub hzM hAM
  have hA := h2 u
  have hordz : ord ((special M H.hd).expP u a).1.1 = 2 * ord u.1 + ord a.2.2.1 := by
    rw [hz, H.ord_add_eq (M.sub_mem hzM hAM) (M.mul_mem (M.mul_mem huM hwM) huM) (by omega), e2]
    ring
  refine ⟨?_, fun t => ?_, fun t => ?_⟩
  · rw [hordz]
    change ord a.2.2.1 < _
    omega
  · rw [hordz]
    change ord ((a.2.1.1.1 t).1 - (u.1 * a.2.2.1 * t.1 + t.1 * a.2.2.1 * u.1)) < _
    have htM := leftIdeal_le H.hd t.2
    have b1 := H.ord_sub (leftIdeal_le H.hd (a.2.1.1.1 t).2)
      (M.add_mem (M.mul_mem (M.mul_mem huM hwM) htM) (M.mul_mem (M.mul_mem htM hwM) huM))
    have b2 := H.ord_triple_le huM hwM htM
    have b3 := h2 t
    omega
  · rw [hordz]
    change ord ((a.2.1.1.2 t).1 - -(a.2.2.1 * u.1 * t.1 + t.1 * u.1 * a.2.2.1)) < _
    rw [sub_neg_eq_add]
    have htM : t.1 ∈ M := t.2
    have b1 := H.ord_add _ (a.2.1.1.2 t).2 _
      (M.add_mem (M.mul_mem (M.mul_mem hwM huM) htM) (M.mul_mem (M.mul_mem htM huM) hwM))
    have b2 := H.ord_triple_le hwM huM htM
    have b3 := h3 t
    omega

theorem expM_mem (H : WeylData M x d ord) (v : Subalgebra.toSubmodule M) (hv : v ≠ 0)
    {a : (special M H.hd).TKK} (ha : a ∈ setP H) : (special M H.hd).expM v a ∈ setM H := by
  obtain ⟨h1, h2, h3⟩ := ha
  have hv0 : v.1 ≠ 0 := fun h => hv (Subtype.ext h)
  have hvM : v.1 ∈ M := v.2
  have hwM : a.2.2.1 ∈ M := a.2.2.2
  have hzM : a.1.1 ∈ M := leftIdeal_le H.hd a.1.2
  have hz0 : a.1.1 ≠ 0 := fun h => by rw [h, H.ord_zero] at h1; omega
  have hBM : (a.2.1.1.2 v).1 ∈ M := (a.2.1.1.2 v).2
  obtain ⟨-, e2⟩ := H.ord_mul₃ hvM hzM hvM hv0 hz0 hv0
  have hw : ((special M H.hd).expM v a).2.2.1 =
      (a.2.2.1 - (a.2.1.1.2 v).1) + v.1 * a.1.1 * v.1 := by
    change a.2.2.1 - (a.2.1.1.2 v).1 + (2⁻¹ : ℚ) • (v.1 * a.1.1 * v.1 + v.1 * a.1.1 * v.1) = _
    rw [half_add]
  have hr := H.ord_sub hwM hBM
  have hB := h3 v
  have hordw : ord ((special M H.hd).expM v a).2.2.1 = 2 * ord v.1 + ord a.1.1 := by
    rw [hw, H.ord_add_eq (M.sub_mem hwM hBM) (M.mul_mem (M.mul_mem hvM hzM) hvM) (by omega), e2]
    ring
  refine ⟨fun h => ?_, ?_, fun t => ?_, fun t => ?_⟩
  · rw [h, H.ord_zero] at hordw; omega
  · rw [hordw]
    change ord a.1.1 ≤ _
    omega
  · rw [hordw]
    change ord ((a.2.1.1.1 t).1 + (a.1.1 * v.1 * t.1 + t.1 * v.1 * a.1.1)) ≤ _
    have htM := leftIdeal_le H.hd t.2
    have b1 := H.ord_add _ (leftIdeal_le H.hd (a.2.1.1.1 t).2) _
      (M.add_mem (M.mul_mem (M.mul_mem hzM hvM) htM) (M.mul_mem (M.mul_mem htM hvM) hzM))
    have b2 := H.ord_triple_le hzM hvM htM
    have b3 := h2 t
    omega
  · rw [hordw]
    change ord ((a.2.1.1.2 t).1 + -(v.1 * a.1.1 * t.1 + t.1 * a.1.1 * v.1)) ≤ _
    rw [← sub_eq_add_neg]
    have htM : t.1 ∈ M := t.2
    have b1 := H.ord_sub (a.2.1.1.2 t).2
      (M.add_mem (M.mul_mem (M.mul_mem hvM hzM) htM) (M.mul_mem (M.mul_mem htM hzM) hvM))
    have b2 := H.ord_triple_le hvM hzM htM
    have b3 := h3 t
    omega

theorem lift_injective (H : WeylData M x d ord) :
    Function.Injective (Monoid.CoprodI.lift (facHom (special M H.hd))) := by
  let δ : leftIdeal M d := ⟨d, mem_leftIdeal.mpr ⟨1, M.one_mem, one_mul d⟩⟩
  let X : Bool → Set (special M H.hd).TKK := fun b => cond b (setP H) (setM H)
  refine Monoid.CoprodI.lift_injective_of_ping_pong (facHom (special M H.hd)) (Or.inr ⟨true, ?_⟩)
    X ?_ ?_ ?_
  · have hinj : Function.Injective fun n : Fin 3 =>
        (Multiplicative.ofAdd (((n : ℕ) : ℚ) • δ) : Multiplicative (leftIdeal M d)) := by
      intro n m h
      have h1 : ((n : ℕ) : ℚ) • δ = ((m : ℕ) : ℚ) • δ := h
      have h2 := congrArg Subtype.val h1
      change ((n : ℕ) : ℚ) • d = ((m : ℕ) : ℚ) • d at h2
      rw [← sub_eq_zero, ← sub_smul, smul_eq_zero] at h2
      rcases h2 with h2 | h2
      · exact Fin.ext (by exact_mod_cast sub_eq_zero.mp h2)
      · exact absurd h2 H.d_ne
    have h3 := Cardinal.mk_le_of_injective hinj
    rw [Cardinal.mk_fin] at h3
    change (3 : Cardinal) ≤ Cardinal.mk (Multiplicative (leftIdeal M d))
    exact_mod_cast h3
  · rintro (_ | _)
    · refine ⟨((0 : leftIdeal M d), (0 : (special M H.hd).L0), ⟨1, M.one_mem⟩), H.one_ne, ?_,
        fun u => ?_, fun v => ?_⟩
      · change ord 0 ≤ _; rw [H.ord_zero]; exact Nat.zero_le _
      · change ord 0 ≤ _; rw [H.ord_zero]; exact Nat.zero_le _
      · change ord 0 ≤ _; rw [H.ord_zero]; exact Nat.zero_le _
    · refine ⟨(δ, (0 : (special M H.hd).L0), (0 : Subalgebra.toSubmodule M)), ?_,
        fun u => ?_, fun v => ?_⟩
      · change ord 0 < ord d; rw [H.ord_zero, H.ord_d]; omega
      · change ord 0 < ord d + _; rw [H.ord_zero, H.ord_d]; omega
      · change ord 0 < ord d + _; rw [H.ord_zero, H.ord_d]; omega
  · have hdis : Disjoint (setP H) (setM H) := by
      rw [Set.disjoint_left]
      rintro a ⟨h1, -, -⟩ ⟨-, h2, -, -⟩
      omega
    rintro (_ | _) (_ | _) hij
    · exact absurd rfl hij
    · exact hdis.symm
    · exact hdis
    · exact absurd rfl hij
  · rintro (_ | _) (_ | _) hij
    · exact absurd rfl hij
    · intro v hv
      rintro _ ⟨a, ha, rfl⟩
      exact expM_mem H (Multiplicative.toAdd v) (fun h => hv h) ha
    · intro u hu
      rintro _ ⟨a, ha, rfl⟩
      exact expP_mem H (Multiplicative.toAdd u) (fun h => hu h) ha
    · exact absurd rfl hij

end PingPong

/-! ### The counterexample -/

theorem weylData : WeylData W mx dd ord where
  hx := mx_mem
  hd := dd_mem
  gen := rfl
  comm := dd_mx
  ord_mul _ ha _ hb := mul_ne_zero' (fin_of_mem ha) (fin_of_mem hb)
  ord_add _ ha _ hb := ord_add_le (fin_of_mem ha) (fin_of_mem hb)
  ord_neg a _ := ord_neg a
  ord_zero := ord_zero
  d_ne := dd_ne_zero
  ord_d := ord_dd
  one_ne := one_ne_zero
  simple K h1 h2 h3 _ hcW hc hc0 := one_mem_of_ideal K h1 h2 h3 hcW hc hc0

/-- **§3.1(a).** A simple nondegenerate (infinite) Jordan pair whose projective elementary group is a
free product of `V⁺` and `V⁻`, hence neither perfect nor simple. -/
theorem counterexample : ∃ (Vp Vm : Type) (_ : AddCommGroup Vp) (_ : Module ℚ Vp)
    (_ : AddCommGroup Vm) (_ : Module ℚ Vm) (V : JordanPair ℚ Vp Vm),
    V.IsSimple ∧ V.Nondegenerate ∧ Infinite Vp ∧
      Nonempty (V.PE ≃* Monoid.CoprodI (Factor Vp Vm)) ∧
      commutator V.PE ≠ ⊤ ∧ ¬ IsSimpleGroup V.PE := by
  have hinj := lift_injective weylData
  have hd0 : (⟨dd, mem_leftIdeal.mpr ⟨1, W.one_mem, one_mul dd⟩⟩ : leftIdeal W dd) ≠ 0 :=
    fun h => dd_ne_zero (congrArg Subtype.val h)
  have h10 : (⟨1, W.one_mem⟩ : Subalgebra.toSubmodule W) ≠ 0 :=
    fun h => one_ne_zero (congrArg Subtype.val h)
  refine ⟨leftIdeal W dd, Subalgebra.toSubmodule W, inferInstance, inferInstance, inferInstance,
    inferInstance, special W weylData.hd, weylData.special_isSimple,
    weylData.special_nondegenerate, ?_, ⟨peEquiv _ hinj⟩, not_perfect _ hinj hd0,
    not_simple _ hinj hd0 h10⟩
  refine Infinite.of_injective (fun q : ℚ => q • (⟨dd, mem_leftIdeal.mpr
    ⟨1, W.one_mem, one_mul dd⟩⟩ : leftIdeal W dd)) fun a b h => ?_
  have h1 := congrArg Subtype.val h
  change a • dd = b • dd at h1
  have h2 := congrArg (fun f : E => (f (Polynomial.X : ℚ[X])).coeff 0) h1
  change a • (derivative (Polynomial.X : ℚ[X])).coeff 0 =
    b • (derivative (Polynomial.X : ℚ[X])).coeff 0 at h2
  simpa [derivative_X] using h2

end JordanPE
