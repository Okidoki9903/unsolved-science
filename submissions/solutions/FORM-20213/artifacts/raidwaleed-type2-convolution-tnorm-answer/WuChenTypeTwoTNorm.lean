import Mathlib

/-!
# FORM-20213: convolution t-norms for type-2 fuzzy sets (the published negative answer)

This file formalizes the answer to an open problem given in

Xinxing Wu and Guanrong Chen, *Answering an open problem on t-norms for type-2 fuzzy sets*,
Information Sciences 522 (2020), 124–133, doi:10.1016/j.ins.2020.03.001 (arXiv:1907.12394).

The problem is Question 4 of arXiv:1907.12394v2, posed by P. Hernández, S. Cubillo and
C. Torres-Blanc (IEEE Trans. Fuzzy Syst. 23 (2015), 1155–1163). Let `⋆` be a binary operation on
`I = [0, 1]`, `△` a t-norm and `▽` a t-conorm on `I`, and define, for `f, g : I → I`,
`(f ⋏ g)(x) = sup {f(y) ⋆ g(z) : y △ z = x}` and `(f ⋎ g)(x) = sup {f(y) ⋆ g(z) : y ▽ z = x}`.
The question: apart from the t-norms, is there another binary operation `⋆` on `I` such that `⋏`
and `⋎` are, respectively, a `t_r`-norm and a `t_r`-conorm on the set `𝐋` of normal convex
functions?

Wu and Chen answer no (Theorems 21 and 22, Remark 23): if `⋏` is a t-norm on `𝐋` (it satisfies
the basic conditions (O1)–(O4)), or `⋎` is a t-conorm on `𝐋`, then `⋆` is a t-norm. The result
is theirs.

Definitions follow pp. 2–4 of arXiv:1907.12394v2. Main results:
* `FORM20213.theorem21`, `FORM20213.theorem22`: Theorems 21 and 22 as stated in the paper, with
  their continuity hypotheses;
* `FORM20213.isTNorm_of_isTNormOnL`, `FORM20213.isTNorm_of_isTConormOnL`: the same conclusions
  for arbitrary, not necessarily continuous, `△` and `▽`;
* `FORM20213.remark23` and `FORM20213.question4_negative`: the negative answer to Question 4.

Proofs. Commutativity, associativity and monotonicity of `⋆` are proved as in the paper, by
evaluating at `1` and using the functions `𝒱_x(t) = (x - 1) t + 1` (Proposition 14, Lemmas 13,
19 and 20). Lemma 19 is proved here directly from the definition of `⊑`, not from Theorem 10 of
the paper. The neutral element is obtained by evaluating (O3) for `𝒱_x` at `1`, instead of the
paper's Lemmas 16 and 17. The paper gives no proof of Theorem 22. The proof here evaluates at `0`
and uses `𝒰_x(t) = x + (1 - x) t`. None of these proofs uses the continuity of `△` or `▽`.
-/

namespace FORM20213

noncomputable section

/-! ## The unit interval and `𝐌 = Map(I, I)` -/

/-- The unit interval `I = [0, 1]`, as a subtype of `ℝ`. -/
abbrev I : Type := Set.Icc (0 : ℝ) 1

/-- This makes `I` a complete lattice (`Set.Icc.completeLattice`), so `sSup` below is the
supremum in `I`. -/
instance : Fact ((0 : ℝ) ≤ 1) := ⟨zero_le_one⟩

/-- `𝐌 = Map(I, I)`, the set of all maps from `I` to `I`. -/
abbrev M : Type := I → I

lemma zero_le_I (x : I) : (0 : I) ≤ x := x.2.1

lemma le_one_I (x : I) : x ≤ 1 := x.2.2

/-! ## Definition 1: t-norms and t-conorms on `I` -/

/-- Definition 1: a *t-norm* on `I` is a binary operation `⋆ : I² → I` satisfying (T1)–(T4).
"Increasing" in (T3) means non-decreasing. -/
structure IsTNorm (op : I → I → I) : Prop where
  /-- (T1) commutativity: `x ⋆ y = y ⋆ x` -/
  comm : ∀ x y, op x y = op y x
  /-- (T2) associativity: `(x ⋆ y) ⋆ z = x ⋆ (y ⋆ z)` -/
  assoc : ∀ x y z, op (op x y) z = op x (op y z)
  /-- (T3) increasing in the first argument -/
  mono_left : ∀ x₁ x₂ y, x₁ ≤ x₂ → op x₁ y ≤ op x₂ y
  /-- (T3) increasing in the second argument -/
  mono_right : ∀ x y₁ y₂, y₁ ≤ y₂ → op x y₁ ≤ op x y₂
  /-- (T4) neutral element: `1 ⋆ x = x` -/
  one_op : ∀ x, op 1 x = x
  /-- (T4) neutral element: `x ⋆ 1 = x` -/
  op_one : ∀ x, op x 1 = x

/-- Definition 1: a *t-conorm* on `I` is a binary operation satisfying (T1), (T2), (T3) and
(T4'). -/
structure IsTConorm (op : I → I → I) : Prop where
  /-- (T1) commutativity -/
  comm : ∀ x y, op x y = op y x
  /-- (T2) associativity -/
  assoc : ∀ x y z, op (op x y) z = op x (op y z)
  /-- (T3) increasing in the first argument -/
  mono_left : ∀ x₁ x₂ y, x₁ ≤ x₂ → op x₁ y ≤ op x₂ y
  /-- (T3) increasing in the second argument -/
  mono_right : ∀ x y₁ y₂, y₁ ≤ y₂ → op x y₁ ≤ op x y₂
  /-- (T4') `0 ⋆ x = x` -/
  zero_op : ∀ x, op 0 x = x
  /-- (T4') `x ⋆ 0 = x` -/
  op_zero : ∀ x, op x 0 = x

/-- A binary operation on `I` is *continuous* if it is continuous as a map `I × I → I`. -/
def IsContinuousOp (op : I → I → I) : Prop :=
  Continuous fun p : I × I => op p.1 p.2

/-! ## Characteristic functions, normal and convex functions, and `𝐋` -/

open Classical in
/-- The characteristic function `χ_B` of a subset `B` of `I`. -/
def chi (B : Set I) : M := fun x => if x ∈ B then 1 else 0

/-- `f ∈ 𝐌` is *normal* if `sup {f(x) : x ∈ I} = 1` (p. 3 of the paper). -/
def IsNormal (f : M) : Prop := sSup (Set.range f) = 1

/-- Definition 5: `f ∈ 𝐌` is *convex* if `f(y) ≥ f(x) ∧ f(z)` for all `x ≤ y ≤ z`. -/
def IsConvex (f : M) : Prop := ∀ x y z : I, x ≤ y → y ≤ z → min (f x) (f z) ≤ f y

/-- `𝐋`, the set of all normal and convex functions in `𝐌`. -/
def L : Set M := {f | IsNormal f ∧ IsConvex f}

/-- `𝐉 = {χ_{x} : x ∈ I}`. -/
def J : Set M := {F | ∃ x : I, F = chi {x}}

/-- `𝐊 = {χ_[a,b] : 0 ≤ a ≤ b ≤ 1}`. -/
def K : Set M := {F | ∃ a b : I, a ≤ b ∧ F = chi (Set.Icc a b)}

/-! ## Convolution (Definition 3), `⊓` (Definition 7) and `⊑` (Definition 8) -/

/-- Convolution: `(f • g)(x) = sup {f(y) ▲ g(z) : y ∘ z = x}`, for a binary operation `circ`
(the paper's `∘`) on the arguments and a binary operation `val` (the paper's `▲`) on the values.
The supremum is taken in `I`. -/
def conv (val circ : I → I → I) (f g : M) : M :=
  fun x => sSup {w | ∃ y z, circ y z = x ∧ w = val (f y) (g z)}

/-- Definition 3, (1.1): `(f ⋏ g)(x) = sup {f(y) ⋆ g(z) : y △ z = x}`, where `star` is `⋆` and
`tnorm` is `△`. -/
abbrev wedge (star tnorm : I → I → I) (f g : M) : M := conv star tnorm f g

/-- Definition 3, (1.2): `(f ⋎ g)(x) = sup {f(y) ⋆ g(z) : y ▽ z = x}`, where `star` is `⋆` and
`tconorm` is `▽`. -/
abbrev vee (star tconorm : I → I → I) (f g : M) : M := conv star tconorm f g

/-- Definition 7: `(f ⊓ g)(x) = sup {f(y) ∧ g(z) : y ∧ z = x}`. -/
abbrev meet (f g : M) : M := conv min min f g

/-- Definition 8: `f ⊑ g` if `f ⊓ g = f`. -/
def SqLe (f g : M) : Prop := meet f g = f

/-! ## Definition 2: operations on `𝐋` -/

/-- Definition 2, basic axioms: a binary operation `T : 𝐋² → 𝐋` satisfying (O1)–(O4), called a
*t-norm on `𝐋`*. The operation is given on all of `𝐌`. `closed` says that it maps `𝐋 × 𝐋` into
`𝐋`, and the axioms are required on `𝐋` only. -/
structure IsTNormOnL (T : M → M → M) : Prop where
  /-- `T` maps `𝐋²` into `𝐋` -/
  closed : ∀ f g, f ∈ L → g ∈ L → T f g ∈ L
  /-- (O1) `T(f, g) = T(g, f)` -/
  comm : ∀ f g, f ∈ L → g ∈ L → T f g = T g f
  /-- (O2) `T(T(f, g), h) = T(f, T(g, h))` -/
  assoc : ∀ f g h, f ∈ L → g ∈ L → h ∈ L → T (T f g) h = T f (T g h)
  /-- (O3) `T(f, χ_{1}) = f` -/
  neutral : ∀ f, f ∈ L → T f (chi {1}) = f
  /-- (O4) `g ⊑ h` implies `T(f, g) ⊑ T(f, h)` -/
  mono : ∀ f g h, f ∈ L → g ∈ L → h ∈ L → SqLe g h → SqLe (T f g) (T f h)

/-- Definition 2, basic axioms: a *t-conorm on `𝐋`* satisfies (O1), (O2), (O3') and (O4). -/
structure IsTConormOnL (S : M → M → M) : Prop where
  /-- `S` maps `𝐋²` into `𝐋` -/
  closed : ∀ f g, f ∈ L → g ∈ L → S f g ∈ L
  /-- (O1) -/
  comm : ∀ f g, f ∈ L → g ∈ L → S f g = S g f
  /-- (O2) -/
  assoc : ∀ f g h, f ∈ L → g ∈ L → h ∈ L → S (S f g) h = S f (S g h)
  /-- (O3') `S(f, χ_{0}) = f` -/
  neutral : ∀ f, f ∈ L → S f (chi {0}) = f
  /-- (O4) -/
  mono : ∀ f g h, f ∈ L → g ∈ L → h ∈ L → SqLe g h → SqLe (S f g) (S f h)

/-- Definition 2: a *`t_r`-norm* on `𝐋` satisfies (O1)–(O7). -/
structure IsTrNorm (T : M → M → M) : Prop where
  /-- (O1)–(O4), together with `T(𝐋²) ⊆ 𝐋` -/
  basic : IsTNormOnL T
  /-- (O5) `T(χ_[0,1], χ_[a,b]) = χ_[0,b]` -/
  o5 : ∀ a b : I, a ≤ b → T (chi (Set.Icc 0 1)) (chi (Set.Icc a b)) = chi (Set.Icc 0 b)
  /-- (O6) `T` is closed on `𝐉` -/
  o6 : ∀ F G, F ∈ J → G ∈ J → T F G ∈ J
  /-- (O7) `T` is closed on `𝐊` -/
  o7 : ∀ F G, F ∈ K → G ∈ K → T F G ∈ K

/-- Definition 2: a *`t_r`-conorm* on `𝐋` satisfies (O1), (O2), (O3'), (O4), (O5'), (O6) and
(O7). -/
structure IsTrConorm (S : M → M → M) : Prop where
  /-- (O1), (O2), (O3'), (O4), together with `S(𝐋²) ⊆ 𝐋` -/
  basic : IsTConormOnL S
  /-- (O5') `S(χ_[0,1], χ_[a,b]) = χ_[a,1]` -/
  o5' : ∀ a b : I, a ≤ b → S (chi (Set.Icc 0 1)) (chi (Set.Icc a b)) = chi (Set.Icc a 1)
  /-- (O6) -/
  o6 : ∀ F G, F ∈ J → G ∈ J → S F G ∈ J
  /-- (O7) -/
  o7 : ∀ F G, F ∈ K → G ∈ K → S F G ∈ K

/-- **Question 4** (Hernández, Cubillo and Torres-Blanc), for a given t-norm `△` (`tnorm`) and
t-conorm `▽` (`tconorm`): apart from the t-norms, does there exist another binary operation `⋆`
on `I` such that `⋏` and `⋎` are, respectively, a `t_r`-norm and a `t_r`-conorm on `𝐋`? -/
def Question4 (tnorm tconorm : I → I → I) : Prop :=
  ∃ star : I → I → I,
    ¬ IsTNorm star ∧ IsTrNorm (wedge star tnorm) ∧ IsTrConorm (vee star tconorm)

/-! ## Basic facts -/

lemma le_conv {val circ : I → I → I} {f g : M} {x y z : I} (h : circ y z = x) :
    val (f y) (g z) ≤ conv val circ f g x :=
  le_sSup ⟨y, z, h, rfl⟩

lemma conv_le {val circ : I → I → I} {f g : M} {x c : I}
    (h : ∀ y z, circ y z = x → val (f y) (g z) ≤ c) : conv val circ f g x ≤ c := by
  apply sSup_le
  rintro w ⟨y, z, hyz, rfl⟩
  exact h y z hyz

lemma chi_singleton_self (a : I) : chi {a} a = 1 :=
  if_pos (Set.mem_singleton a)

namespace IsTNorm

variable {T : I → I → I}

lemma le_left (h : IsTNorm T) (x y : I) : T x y ≤ x :=
  (h.mono_right x y 1 (le_one_I y)).trans_eq (h.op_one x)

lemma le_right (h : IsTNorm T) (x y : I) : T x y ≤ y :=
  (h.mono_left x 1 y (le_one_I x)).trans_eq (h.one_op y)

/-- Lemma 12: for a t-norm, `x ⋆ y = 1` if and only if `x = y = 1`. -/
lemma eq_one_iff (h : IsTNorm T) (x y : I) : T x y = 1 ↔ x = 1 ∧ y = 1 := by
  constructor
  · intro hxy
    exact ⟨le_antisymm (le_one_I x) (hxy.symm.le.trans (h.le_left x y)),
      le_antisymm (le_one_I y) (hxy.symm.le.trans (h.le_right x y))⟩
  · rintro ⟨rfl, rfl⟩
    exact h.op_one 1

end IsTNorm

namespace IsTConorm

variable {S : I → I → I}

lemma left_le (h : IsTConorm S) (x y : I) : x ≤ S x y :=
  (h.op_zero x).symm.le.trans (h.mono_right x 0 y (zero_le_I y))

lemma right_le (h : IsTConorm S) (x y : I) : y ≤ S x y :=
  (h.zero_op y).symm.le.trans (h.mono_left 0 x y (zero_le_I x))

/-- The dual of Lemma 12: for a t-conorm, `x ▽ y = 0` if and only if `x = y = 0`. -/
lemma eq_zero_iff (h : IsTConorm S) (x y : I) : S x y = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro hxy
    exact ⟨le_antisymm ((h.left_le x y).trans hxy.le) (zero_le_I x),
      le_antisymm ((h.right_le x y).trans hxy.le) (zero_le_I y)⟩
  · rintro ⟨rfl, rfl⟩
    exact h.op_zero 0

lemma one_one (h : IsTConorm S) : S 1 1 = 1 :=
  le_antisymm (le_one_I _) (h.left_le 1 1)

end IsTConorm

/-- **Lemma 13**: if `△` is a t-norm, then `(f ⋏ g)(1) = f(1) ⋆ g(1)` for every binary operation
`⋆` and all `f, g ∈ 𝐌`. (The paper assumes `△` continuous. This is not needed.) -/
theorem wedge_apply_one (star : I → I → I) {tnorm : I → I → I} (h : IsTNorm tnorm) (f g : M) :
    wedge star tnorm f g 1 = star (f 1) (g 1) := by
  apply le_antisymm
  · apply conv_le
    intro y z hyz
    obtain ⟨rfl, rfl⟩ := (h.eq_one_iff y z).1 hyz
    exact le_rfl
  · exact le_conv (h.op_one 1)

/-- The dual of Lemma 13: if `▽` is a t-conorm, then `(f ⋎ g)(0) = f(0) ⋆ g(0)`. -/
theorem vee_apply_zero (star : I → I → I) {tconorm : I → I → I} (h : IsTConorm tconorm)
    (f g : M) : vee star tconorm f g 0 = star (f 0) (g 0) := by
  apply le_antisymm
  · apply conv_le
    intro y z hyz
    obtain ⟨rfl, rfl⟩ := (h.eq_zero_iff y z).1 hyz
    exact le_rfl
  · exact le_conv (h.op_zero 0)

/-! ## The order `⊑` -/

/-- If `f ⊑ g`, then `f(1) ≤ g(1)`. -/
lemma SqLe.apply_one_le {f g : M} (h : SqLe f g) : f 1 ≤ g 1 := by
  have h' : meet f g = f := h
  have h1 : meet f g 1 ≤ g 1 := by
    apply conv_le
    intro y z hyz
    have hz : z = 1 := le_antisymm (le_one_I z) (hyz.symm.le.trans (min_le_right y z))
    rw [hz]
    exact min_le_right _ _
  calc f 1 = meet f g 1 := (congrFun h' 1).symm
    _ ≤ g 1 := h1

/-- If `f ⊑ g` and `f(1) = 1`, then `g(0) ≤ f(0)`. -/
lemma SqLe.apply_zero_le {f g : M} (h : SqLe f g) (hf : f 1 = 1) : g 0 ≤ f 0 := by
  have h' : meet f g = f := h
  calc g 0 = min (f 1) (g 0) := by rw [hf, min_eq_right (le_one_I _)]
    _ ≤ meet f g 0 := le_conv (min_eq_right (zero_le_I 1))
    _ = f 0 := congrFun h' 0

/-- An antitone `f ∈ 𝐌` with `f ≤ g` pointwise satisfies `f ⊑ g`. -/
lemma sqLe_of_antitone {f g : M} (hf : Antitone f) (hfg : ∀ t, f t ≤ g t) : SqLe f g := by
  show meet f g = f
  funext t
  apply le_antisymm
  · apply conv_le
    intro y z hyz
    exact (min_le_left _ _).trans (hf (hyz.symm.le.trans (min_le_left y z)))
  · calc f t = min (f t) (g t) := (min_eq_left (hfg t)).symm
      _ ≤ meet f g t := le_conv (min_self t)

/-- If `g ≤ f` pointwise and `g(1) = 1`, then `f ⊑ g`. -/
lemma sqLe_of_ge {f g : M} (hgf : ∀ t, g t ≤ f t) (hg : g 1 = 1) : SqLe f g := by
  show meet f g = f
  funext t
  apply le_antisymm
  · apply conv_le
    intro y z hyz
    rcases le_total y z with hle | hle
    · have hy : y = t := (min_eq_left hle).symm.trans hyz
      rw [hy]
      exact min_le_left _ _
    · have hz : z = t := (min_eq_right hle).symm.trans hyz
      rw [hz]
      exact (min_le_right _ _).trans (hgf t)
  · calc f t = min (f t) (g 1) := by rw [hg, min_eq_left (le_one_I _)]
      _ ≤ meet f g t := le_conv (min_eq_left (le_one_I t))

/-! ## Membership in `𝐋` -/

lemma isNormal_of_eq_one {f : M} {t : I} (ht : f t = 1) : IsNormal f :=
  le_antisymm (sSup_le (by rintro _ ⟨s, rfl⟩; exact le_one_I _)) (le_sSup ⟨t, ht⟩)

lemma isConvex_of_antitone {f : M} (hf : Antitone f) : IsConvex f :=
  fun _ _ _ _ hyz => (min_le_right _ _).trans (hf hyz)

lemma isConvex_of_monotone {f : M} (hf : Monotone f) : IsConvex f :=
  fun _ _ _ hxy _ => (min_le_left _ _).trans (hf hxy)

/-! ## The test functions `𝒱_x` (from the paper) and `𝒰_x` -/

/-- `𝒱_x(t) = (x - 1) t + 1` (Section 3.3 of the paper; also the functions `f, g, h` of
Proposition 14). -/
def V (x : I) : M := fun t =>
  ⟨((x : ℝ) - 1) * t + 1, Set.mem_Icc.mpr
    ⟨by nlinarith [mul_nonneg x.2.1 t.2.1, t.2.2],
     by nlinarith [mul_nonneg (sub_nonneg.2 x.2.2) t.2.1]⟩⟩

lemma V_apply_zero (x : I) : V x 0 = 1 :=
  Subtype.ext (by show ((x : ℝ) - 1) * 0 + 1 = 1; ring)

lemma V_apply_one (x : I) : V x 1 = x :=
  Subtype.ext (by show ((x : ℝ) - 1) * 1 + 1 = x; ring)

lemma V_antitone (x : I) : Antitone (V x) := by
  intro a b hab
  have hab' : (a : ℝ) ≤ b := hab
  show ((x : ℝ) - 1) * b + 1 ≤ ((x : ℝ) - 1) * a + 1
  nlinarith [mul_nonneg (sub_nonneg.2 x.2.2) (sub_nonneg.2 hab')]

lemma V_le_V {a b : I} (hab : a ≤ b) (t : I) : V a t ≤ V b t := by
  have hab' : (a : ℝ) ≤ b := hab
  show ((a : ℝ) - 1) * t + 1 ≤ ((b : ℝ) - 1) * t + 1
  nlinarith [mul_nonneg (sub_nonneg.2 hab') t.2.1]

lemma V_mem_L (x : I) : V x ∈ L :=
  ⟨isNormal_of_eq_one (V_apply_zero x), isConvex_of_antitone (V_antitone x)⟩

/-- **Lemma 19**: `𝒱_{x₁} ⊑ 𝒱_{x₂}` whenever `x₁ ≤ x₂`. -/
theorem V_sqLe {a b : I} (hab : a ≤ b) : SqLe (V a) (V b) :=
  sqLe_of_antitone (V_antitone a) (V_le_V hab)

/-- `𝒰_x(t) = x + (1 - x) t`, used for Theorem 22 (not in the paper). -/
def U (x : I) : M := fun t =>
  ⟨(x : ℝ) + (1 - x) * t, Set.mem_Icc.mpr
    ⟨by nlinarith [mul_nonneg (sub_nonneg.2 x.2.2) t.2.1, x.2.1],
     by nlinarith [mul_nonneg (sub_nonneg.2 x.2.2) (sub_nonneg.2 t.2.2)]⟩⟩

lemma U_apply_zero (x : I) : U x 0 = x :=
  Subtype.ext (by show (x : ℝ) + (1 - x) * 0 = x; ring)

lemma U_apply_one (x : I) : U x 1 = 1 :=
  Subtype.ext (by show (x : ℝ) + (1 - x) * 1 = 1; ring)

lemma U_monotone (x : I) : Monotone (U x) := by
  intro a b hab
  have hab' : (a : ℝ) ≤ b := hab
  show (x : ℝ) + (1 - x) * a ≤ (x : ℝ) + (1 - x) * b
  nlinarith [mul_nonneg (sub_nonneg.2 x.2.2) (sub_nonneg.2 hab')]

lemma U_le_U {a b : I} (hab : a ≤ b) (t : I) : U a t ≤ U b t := by
  have hab' : (a : ℝ) ≤ b := hab
  show (a : ℝ) + (1 - a) * t ≤ (b : ℝ) + (1 - b) * t
  nlinarith [mul_nonneg (sub_nonneg.2 hab') (sub_nonneg.2 t.2.2)]

lemma U_mem_L (x : I) : U x ∈ L :=
  ⟨isNormal_of_eq_one (U_apply_one x), isConvex_of_monotone (U_monotone x)⟩

/-- `𝒰_{x₂} ⊑ 𝒰_{x₁}` whenever `x₁ ≤ x₂` (note the reversed order). -/
theorem U_sqLe {a b : I} (hab : a ≤ b) : SqLe (U b) (U a) :=
  sqLe_of_ge (U_le_U hab) (U_apply_one a)

/-! ## Theorem 21: the case of `⋏` -/

section Wedge

variable {star tnorm : I → I → I}

/-- **Proposition 14 (1)**, necessity: if `△` is a t-norm and `⋏` is commutative on `𝐋`, then
`⋆` is commutative. -/
theorem star_comm_of_wedge (htn : IsTNorm tnorm)
    (hcomm : ∀ f g, f ∈ L → g ∈ L → wedge star tnorm f g = wedge star tnorm g f) (u v : I) :
    star u v = star v u := by
  have h := congrFun (hcomm (V u) (V v) (V_mem_L u) (V_mem_L v)) 1
  simp only [wedge_apply_one star htn, V_apply_one] at h
  exact h

/-- **Proposition 14 (2)**: if `△` is a t-norm and `⋏` is associative on `𝐋`, then `⋆` is
associative. -/
theorem star_assoc_of_wedge (htn : IsTNorm tnorm)
    (hassoc : ∀ f g h, f ∈ L → g ∈ L → h ∈ L →
      wedge star tnorm (wedge star tnorm f g) h = wedge star tnorm f (wedge star tnorm g h))
    (u v w : I) : star (star u v) w = star u (star v w) := by
  have h := congrFun (hassoc (V u) (V v) (V w) (V_mem_L u) (V_mem_L v) (V_mem_L w)) 1
  simp only [wedge_apply_one star htn, V_apply_one] at h
  exact h

/-- The neutral element (the paper's Lemma 17, proved here directly from (O3) at `1`): if `△`
is a t-norm and `f ⋏ χ_{1} = f` for `f ∈ 𝐋`, then `u ⋆ 1 = u`. -/
theorem star_one_of_wedge (htn : IsTNorm tnorm)
    (hneutral : ∀ f, f ∈ L → wedge star tnorm f (chi {1}) = f) (u : I) : star u 1 = u := by
  have h := congrFun (hneutral (V u) (V_mem_L u)) 1
  simp only [wedge_apply_one star htn, V_apply_one, chi_singleton_self] at h
  exact h

/-- **Lemma 20** (for the second argument): if `△` is a t-norm and `⋏` satisfies (O4), then
`⋆` is increasing in its second argument. -/
theorem star_mono_of_wedge (htn : IsTNorm tnorm)
    (hmono : ∀ f g h, f ∈ L → g ∈ L → h ∈ L → SqLe g h →
      SqLe (wedge star tnorm f g) (wedge star tnorm f h))
    (x y₁ y₂ : I) (hy : y₁ ≤ y₂) : star x y₁ ≤ star x y₂ := by
  have h := (hmono (V x) (V y₁) (V y₂) (V_mem_L x) (V_mem_L y₁) (V_mem_L y₂)
    (V_sqLe hy)).apply_one_le
  simp only [wedge_apply_one star htn, V_apply_one] at h
  exact h

/-- Theorem 21 from the axioms it uses: if `△` is a t-norm (continuous or not) and `⋏`
satisfies (O1)–(O4) on `𝐋`, then `⋆` is a t-norm. -/
theorem isTNorm_of_wedge (htn : IsTNorm tnorm)
    (hcomm : ∀ f g, f ∈ L → g ∈ L → wedge star tnorm f g = wedge star tnorm g f)
    (hassoc : ∀ f g h, f ∈ L → g ∈ L → h ∈ L →
      wedge star tnorm (wedge star tnorm f g) h = wedge star tnorm f (wedge star tnorm g h))
    (hneutral : ∀ f, f ∈ L → wedge star tnorm f (chi {1}) = f)
    (hmono : ∀ f g h, f ∈ L → g ∈ L → h ∈ L → SqLe g h →
      SqLe (wedge star tnorm f g) (wedge star tnorm f h)) :
    IsTNorm star :=
  have hc := star_comm_of_wedge htn hcomm
  have hm := star_mono_of_wedge htn hmono
  have hn := star_one_of_wedge htn hneutral
  { comm := hc
    assoc := star_assoc_of_wedge htn hassoc
    mono_left := fun x₁ x₂ y hx => (hc x₁ y).trans_le ((hm y x₁ x₂ hx).trans_eq (hc y x₂))
    mono_right := hm
    one_op := fun x => (hc 1 x).trans (hn x)
    op_one := hn }

/-- Theorem 21 without the continuity hypothesis: if `△` is a t-norm and `⋏` is a t-norm on
`𝐋`, then `⋆` is a t-norm. -/
theorem isTNorm_of_isTNormOnL (htn : IsTNorm tnorm) (h : IsTNormOnL (wedge star tnorm)) :
    IsTNorm star :=
  isTNorm_of_wedge htn h.comm h.assoc h.neutral h.mono

end Wedge

/-- **Theorem 21** (Wu–Chen), as stated in the paper. Let `△` be a continuous t-norm on `I` and
`⋆` be a binary operation on `I`. If `⋏` is a t-norm on `𝐋`, then `⋆` is a t-norm. -/
theorem theorem21 :
    ∀ tnorm star : I → I → I, IsTNorm tnorm → IsContinuousOp tnorm →
      IsTNormOnL (wedge star tnorm) → IsTNorm star :=
  fun _ _ htn _ h => isTNorm_of_isTNormOnL htn h

/-! ## Theorem 22: the case of `⋎` -/

section Vee

variable {star tconorm : I → I → I}

/-- If `▽` is a t-conorm and `⋎` is commutative on `𝐋`, then `⋆` is commutative. -/
theorem star_comm_of_vee (htc : IsTConorm tconorm)
    (hcomm : ∀ f g, f ∈ L → g ∈ L → vee star tconorm f g = vee star tconorm g f) (u v : I) :
    star u v = star v u := by
  have h := congrFun (hcomm (U u) (U v) (U_mem_L u) (U_mem_L v)) 0
  simp only [vee_apply_zero star htc, U_apply_zero] at h
  exact h

/-- If `▽` is a t-conorm and `⋎` is associative on `𝐋`, then `⋆` is associative. -/
theorem star_assoc_of_vee (htc : IsTConorm tconorm)
    (hassoc : ∀ f g h, f ∈ L → g ∈ L → h ∈ L →
      vee star tconorm (vee star tconorm f g) h = vee star tconorm f (vee star tconorm g h))
    (u v w : I) : star (star u v) w = star u (star v w) := by
  have h := congrFun (hassoc (U u) (U v) (U w) (U_mem_L u) (U_mem_L v) (U_mem_L w)) 0
  simp only [vee_apply_zero star htc, U_apply_zero] at h
  exact h

/-- If `▽` is a t-conorm and `f ⋎ χ_{0} = f` for `f ∈ 𝐋` (O3'), then `u ⋆ 1 = u`. -/
theorem star_one_of_vee (htc : IsTConorm tconorm)
    (hneutral : ∀ f, f ∈ L → vee star tconorm f (chi {0}) = f) (u : I) : star u 1 = u := by
  have h := congrFun (hneutral (U u) (U_mem_L u)) 0
  simp only [vee_apply_zero star htc, U_apply_zero, chi_singleton_self] at h
  exact h

/-- If `▽` is a t-conorm and `⋎` satisfies (O3') and (O4), then `⋆` is increasing in its
second argument. -/
theorem star_mono_of_vee (htc : IsTConorm tconorm)
    (hneutral : ∀ f, f ∈ L → vee star tconorm f (chi {0}) = f)
    (hmono : ∀ f g h, f ∈ L → g ∈ L → h ∈ L → SqLe g h →
      SqLe (vee star tconorm f g) (vee star tconorm f h))
    (x y₁ y₂ : I) (hy : y₁ ≤ y₂) : star x y₁ ≤ star x y₂ := by
  -- `𝒰_{y₂} ⊑ 𝒰_{y₁}`, hence `𝒰_x ⋎ 𝒰_{y₂} ⊑ 𝒰_x ⋎ 𝒰_{y₁}` by (O4)
  have hsq := hmono (U x) (U y₂) (U y₁) (U_mem_L x) (U_mem_L y₂) (U_mem_L y₁) (U_sqLe hy)
  -- `(𝒰_x ⋎ 𝒰_{y₂})(1) = 1`, because `1 ▽ 1 = 1` and `1 ⋆ 1 = 1`
  have h1 : vee star tconorm (U x) (U y₂) 1 = 1 := by
    apply le_antisymm (le_one_I _)
    calc (1 : I) = star (U x 1) (U y₂ 1) := by
          rw [U_apply_one, U_apply_one, star_one_of_vee htc hneutral]
      _ ≤ vee star tconorm (U x) (U y₂) 1 := le_conv htc.one_one
  have h := hsq.apply_zero_le h1
  simp only [vee_apply_zero star htc, U_apply_zero] at h
  exact h

/-- Theorem 22 from the axioms it uses: if `▽` is a t-conorm (continuous or not) and `⋎`
satisfies (O1), (O2), (O3') and (O4) on `𝐋`, then `⋆` is a t-norm. -/
theorem isTNorm_of_vee (htc : IsTConorm tconorm)
    (hcomm : ∀ f g, f ∈ L → g ∈ L → vee star tconorm f g = vee star tconorm g f)
    (hassoc : ∀ f g h, f ∈ L → g ∈ L → h ∈ L →
      vee star tconorm (vee star tconorm f g) h = vee star tconorm f (vee star tconorm g h))
    (hneutral : ∀ f, f ∈ L → vee star tconorm f (chi {0}) = f)
    (hmono : ∀ f g h, f ∈ L → g ∈ L → h ∈ L → SqLe g h →
      SqLe (vee star tconorm f g) (vee star tconorm f h)) :
    IsTNorm star :=
  have hc := star_comm_of_vee htc hcomm
  have hm := star_mono_of_vee htc hneutral hmono
  have hn := star_one_of_vee htc hneutral
  { comm := hc
    assoc := star_assoc_of_vee htc hassoc
    mono_left := fun x₁ x₂ y hx => (hc x₁ y).trans_le ((hm y x₁ x₂ hx).trans_eq (hc y x₂))
    mono_right := hm
    one_op := fun x => (hc 1 x).trans (hn x)
    op_one := hn }

/-- Theorem 22 without the continuity hypothesis: if `▽` is a t-conorm and `⋎` is a t-conorm
on `𝐋`, then `⋆` is a t-norm. -/
theorem isTNorm_of_isTConormOnL (htc : IsTConorm tconorm) (h : IsTConormOnL (vee star tconorm)) :
    IsTNorm star :=
  isTNorm_of_vee htc h.comm h.assoc h.neutral h.mono

end Vee

/-- **Theorem 22** (Wu–Chen), as stated in the paper. Let `▽` be a continuous t-conorm on `I`
and `⋆` be a binary operation on `I`. If `⋎` is a t-conorm on `𝐋`, then `⋆` is a t-norm. -/
theorem theorem22 :
    ∀ tconorm star : I → I → I, IsTConorm tconorm → IsContinuousOp tconorm →
      IsTConormOnL (vee star tconorm) → IsTNorm star :=
  fun _ _ htc _ h => isTNorm_of_isTConormOnL htc h

/-! ## Remark 23: the answer to Question 4 -/

/-- **Remark 23** (Wu–Chen): a binary operation `⋆` on `I` such that `⋏` is a t-norm on `𝐋` or
`⋎` is a t-conorm on `𝐋` must be a t-norm. In particular this holds when `⋏` is a `t_r`-norm or
`⋎` is a `t_r`-conorm. -/
theorem remark23 {tnorm tconorm : I → I → I} (htn : IsTNorm tnorm) (htc : IsTConorm tconorm)
    (star : I → I → I) :
    (IsTNormOnL (wedge star tnorm) ∨ IsTConormOnL (vee star tconorm) → IsTNorm star) ∧
      (IsTrNorm (wedge star tnorm) ∨ IsTrConorm (vee star tconorm) → IsTNorm star) := by
  have h1 : IsTNormOnL (wedge star tnorm) ∨ IsTConormOnL (vee star tconorm) → IsTNorm star := by
    rintro (h | h)
    · exact isTNorm_of_isTNormOnL htn h
    · exact isTNorm_of_isTConormOnL htc h
  exact ⟨h1, fun h => h1 (h.imp IsTrNorm.basic IsTrConorm.basic)⟩

/-- **The answer to Question 4 is no.** For every t-norm `△` and every t-conorm `▽` on `I`, no
binary operation `⋆` on `I` other than a t-norm makes `⋏` a `t_r`-norm and `⋎` a `t_r`-conorm on
`𝐋`. -/
theorem question4_negative {tnorm tconorm : I → I → I} (htn : IsTNorm tnorm)
    (htc : IsTConorm tconorm) : ¬ Question4 tnorm tconorm := by
  rintro ⟨star, hnot, hT, -⟩
  exact hnot ((remark23 htn htc star).2 (Or.inl hT))

/-- The negative answer to Question 4 under the paper's standing assumptions: `△` a continuous
t-norm and `▽` a continuous t-conorm. -/
theorem question4_negative_continuous :
    ∀ tnorm tconorm : I → I → I, IsTNorm tnorm → IsContinuousOp tnorm →
      IsTConorm tconorm → IsContinuousOp tconorm → ¬ Question4 tnorm tconorm :=
  fun _ _ htn _ htc _ => question4_negative htn htc

/-- The same answer with `△` and `▽` also quantified: there are no t-norm `△`, t-conorm `▽` and
binary operation `⋆` such that `⋆` is not a t-norm, `⋏` is a `t_r`-norm and `⋎` is a
`t_r`-conorm on `𝐋`. -/
theorem question4_negative' :
    ¬ ∃ tnorm tconorm : I → I → I, IsTNorm tnorm ∧ IsTConorm tconorm ∧ Question4 tnorm tconorm := by
  rintro ⟨tnorm, tconorm, htn, htc, hq⟩
  exact question4_negative htn htc hq

/-! ## Sanity checks: the hypotheses on `△` and `▽` can be met -/

/-- `min` is a t-norm on `I`. -/
theorem isTNorm_min : IsTNorm (min : I → I → I) where
  comm := min_comm
  assoc := min_assoc
  mono_left := fun _ _ _ h => min_le_min h le_rfl
  mono_right := fun _ _ _ h => min_le_min le_rfl h
  one_op := fun x => min_eq_right (le_one_I x)
  op_one := fun x => min_eq_left (le_one_I x)

/-- `max` is a t-conorm on `I`. -/
theorem isTConorm_max : IsTConorm (max : I → I → I) where
  comm := max_comm
  assoc := max_assoc
  mono_left := fun _ _ _ h => max_le_max h le_rfl
  mono_right := fun _ _ _ h => max_le_max le_rfl h
  zero_op := fun x => max_eq_right (zero_le_I x)
  op_zero := fun x => max_eq_left (zero_le_I x)

theorem isContinuousOp_min : IsContinuousOp (min : I → I → I) :=
  continuous_fst.min continuous_snd

theorem isContinuousOp_max : IsContinuousOp (max : I → I → I) :=
  continuous_fst.max continuous_snd

/-- Question 4 for `△ = ∧` and `▽ = ∨`: the answer is no. -/
theorem question4_negative_min_max : ¬ Question4 min max :=
  question4_negative isTNorm_min isTConorm_max

end

end FORM20213
