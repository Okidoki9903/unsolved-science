import Mathlib

/-!
# Complete representability on weak units is not elementary

Source (ARXM-30059): T. Sayed Ahmed, arXiv:1304.1149, "On some open problems in algebraic logic".
The paper characterizes complete representations "on weak units" and asks whether the class of
infinite-dimensional algebras that are completely representable on weak units is elementary
("the question remains whether this class is elementary").

Answer: no, in every infinite dimension `α`.

* `CompletelyRepresentable α A`: there is an isomorphism of `A` onto a generalized weak set algebra
  (unit: a disjoint union of weak spaces `^α W^(p)`) that preserves all existing meets.
* `elementary_pair`: an algebra `Alg α Ty` that is not completely representable, with an elementary
  substructure `sub α Ty₀` that is.
* `not_elementary`: no first-order theory in the language of cylindric algebras of dimension `α` has
  exactly the completely representable algebras as its models.

Proof idea. Atoms are `α`-labelled finite complete graphs whose edges carry colours from `ℕ` with no
monochromatic triangle and whose vertices carry a type from a set `I`. The elements of `Alg α I` are
the sets of atoms that are invariant under all permutations of `I` fixing a finite set of types.
* If `I₀ ⊆ I` is infinite, the elements supported in `I₀` form an elementary substructure
  (Tarski–Vaught, moving parameters by permutations of `I`).
* If `I₀` is countably infinite, a generic countable coloured set gives a complete representation.
* In any representation on weak units in which every point lies in an atom, the base of a weak space
  is a coloured set without monochromatic triangles that realizes all types. The Erdős–Rado theorem
  bounds its size by `2^ℵ₀`, so there is none when `I` has more than `2^ℵ₀` elements.
-/

namespace WeakUnits

/-! ## Erdős–Rado for triangles: `(2^ℵ₀)⁺ → (3)²_ℵ₀` -/
section ErdosRado

variable {U : Type} [LinearOrder U] [WellFoundedLT U] (c : U → U → ℕ)

/-- The Erdős–Rado tree order: `Tr c y x` says that `y` is a tree predecessor of `x`, that is,
`y < x` and `c z y = c z x` for every tree predecessor `z` of `y`. -/
noncomputable def Tr : U → U → Prop :=
  (wellFounded_lt (α := U)).fix fun y ih x => y < x ∧ ∀ z, ∀ hz : z < y, ih z hz y → c z y = c z x

theorem Tr_iff (y x : U) : Tr c y x ↔ y < x ∧ ∀ z, Tr c z y → c z y = c z x := by
  have key : ∀ y x, Tr c y x ↔ y < x ∧ ∀ z, z < y → Tr c z y → c z y = c z x := by
    intro y x
    conv_lhs => rw [Tr, WellFounded.fix_eq]
    rfl
  rw [key]
  exact and_congr_right fun _ => forall_congr' fun z =>
    ⟨fun h hz => h ((key z y).1 hz).1 hz, fun h _ => h⟩

variable {c}

theorem Tr.lt {y x : U} (h : Tr c y x) : y < x := ((Tr_iff c y x).1 h).1
theorem Tr.eq {y x z : U} (h : Tr c y x) (hz : Tr c z y) : c z y = c z x :=
  ((Tr_iff c y x).1 h).2 z hz

theorem Tr.trans : ∀ {z y x : U}, Tr c z y → Tr c y x → Tr c z x := by
  intro z
  induction z using WellFoundedLT.induction with
  | ind z ih =>
    intro y x hzy hyx
    refine (Tr_iff c z x).2 ⟨hzy.lt.trans hyx.lt, fun w hw => ?_⟩
    rw [hzy.eq hw, hyx.eq (ih w hw.lt hw hzy)]

theorem Tr.chain : ∀ {y y' x : U}, Tr c y x → Tr c y' x → y < y' → Tr c y y' := by
  intro y
  induction y using WellFoundedLT.induction with
  | ind y ih =>
    intro y' x hy hy' hlt
    refine (Tr_iff c y y').2 ⟨hlt, fun z hz => ?_⟩
    have hzx := hz.trans hy
    have hzy' := ih z hz.lt hzx hy' (hz.lt.trans hlt)
    rw [hy.eq hz, hy'.eq hzy']

variable (hmono : ∀ x y z : U, x < y → y < z → ¬ (c x y = c x z ∧ c x y = c y z))
include hmono

theorem Tr.inj {y y' x : U} (hy : Tr c y x) (hy' : Tr c y' x) (h : c y x = c y' x) : y = y' := by
  rcases lt_trichotomy y y' with hlt | heq | hlt
  · have := hy.chain hy' hlt
    exact absurd ⟨hy'.eq this, (hy'.eq this).trans h⟩ (hmono y y' x hlt hy'.lt)
  · exact heq
  · have := hy'.chain hy hlt
    exact absurd ⟨hy.eq this, (hy.eq this).trans h.symm⟩ (hmono y' y x hlt hy.lt)

variable (c) in
omit hmono in
/-- The code of a point: the colours on its branch, with their order. -/
def code (x : U) : Set ℕ × Set (ℕ × ℕ) :=
  ({n | ∃ y, Tr c y x ∧ c y x = n},
   {q | ∃ y y', Tr c y y' ∧ Tr c y' x ∧ c y x = q.1 ∧ c y' x = q.2})

omit hmono in
theorem eq_of_preds {y y' : U} (h1 : ∀ z, Tr c z y → Tr c z y' ∧ c z y = c z y')
    (h2 : ∀ z, Tr c z y' → Tr c z y ∧ c z y' = c z y) : y = y' := by
  rcases lt_trichotomy y y' with hlt | heq | hlt
  · exact absurd (h2 y ((Tr_iff c y y').2 ⟨hlt, fun z hz => (h1 z hz).2⟩)).1.lt (lt_irrefl _)
  · exact heq
  · exact absurd (h1 y' ((Tr_iff c y' y).2 ⟨hlt, fun z hz => (h2 z hz).2⟩)).1.lt (lt_irrefl _)

theorem code_step {x x' : U} (h : code c x = code c x') :
    ∀ y, Tr c y x → Tr c y x' ∧ c y x = c y x' := by
  have hC : ∀ n, (∃ y, Tr c y x ∧ c y x = n) ↔ (∃ y, Tr c y x' ∧ c y x' = n) := fun n => by
    have := congrArg (fun q => n ∈ q.1) h
    simpa [code] using this
  have hR : ∀ n m, (∃ y y', Tr c y y' ∧ Tr c y' x ∧ c y x = n ∧ c y' x = m) ↔
      (∃ y y', Tr c y y' ∧ Tr c y' x' ∧ c y x' = n ∧ c y' x' = m) := fun n m => by
    have := congrArg (fun q => (n, m) ∈ q.2) h
    simpa [code] using this
  intro y
  induction y using WellFoundedLT.induction with
  | ind y ih =>
    intro hy
    obtain ⟨y', hy', hm⟩ := (hC (c y x)).1 ⟨y, hy, rfl⟩
    have key : y = y' := by
      have h1 : ∀ z, Tr c z y → Tr c z y' ∧ c z y = c z y' := by
        intro z hz
        obtain ⟨hzx', hzc⟩ := ih z hz.lt (hz.trans hy)
        obtain ⟨w, w', hww', hw'x, hwc, hw'c⟩ :=
          (hR (c z x) (c y x)).1 ⟨z, y, hz, hy, rfl, rfl⟩
        have e1 : w = z := Tr.inj hmono (hww'.trans hw'x) hzx' (hwc.trans hzc)
        have e2 : w' = y' := Tr.inj hmono hw'x hy' (hw'c.trans hm.symm)
        subst e1; subst e2
        exact ⟨hww', by rw [hy.eq hz, hy'.eq hww', hzc]⟩
      refine eq_of_preds h1 fun z hz => ?_
      obtain ⟨w, w', hww', hw'x, hwc, hw'c⟩ :=
        (hR (c z x') (c y' x')).2 ⟨z, y', hz, hy', rfl, rfl⟩
      have e2 : w' = y := Tr.inj hmono hw'x hy (hw'c.trans hm)
      subst e2
      obtain ⟨hwx', hwcc⟩ := ih w hww'.lt (hww'.trans hy)
      have e1 : w = z := Tr.inj hmono hwx' (hz.trans hy') (by rw [← hwcc, hwc])
      subst e1
      exact ⟨hww', ((h1 w hww').2).symm⟩
    subst key
    exact ⟨hy', hm.symm⟩

theorem code_injective : Function.Injective (code c) := by
  intro x x' h
  exact eq_of_preds (code_step hmono h) (code_step hmono h.symm)

end ErdosRado

/-- An `ℕ`-colouring of pairs without a monochromatic triangle lives on a set that
injects into `Set ℕ × Set (ℕ × ℕ)`. -/
theorem erdosRado {U : Type} (c : U → U → ℕ)
    (hmono : ∀ x y z : U, x ≠ y → y ≠ z → x ≠ z → ¬ (c x y = c x z ∧ c x y = c y z)) :
    ∃ f : U → Set ℕ × Set (ℕ × ℕ), Function.Injective f := by
  classical
  let _ : LinearOrder U := IsWellOrder.linearOrder (WellOrderingRel : U → U → Prop)
  have _ : WellFoundedLT U := ⟨(inferInstance : IsWellOrder U WellOrderingRel).wf.apply⟩
  exact ⟨code c, code_injective fun x y z hxy hyz =>
    hmono x y z hxy.ne hyz.ne (hxy.trans hyz).ne⟩

/-! ## The generic countable coloured set -/
section Generic

/-- A task for the generic construction: prescribed colours (value `m + 1` at `x` means "colour `m`
to `x`", value `0` means "no demand") and a type. -/
noncomputable def task {T : Type} [Countable T] [Nonempty T] : ℕ → (ℕ →₀ ℕ) × T :=
  fun n => (exists_surjective_nat ((ℕ →₀ ℕ) × T)).choose n.unpair.1

theorem task_spec {T : Type} [Countable T] [Nonempty T] (t : (ℕ →₀ ℕ) × T) (N : ℕ) :
    ∃ n, N ≤ n ∧ task n = t := by
  obtain ⟨a, ha⟩ := (exists_surjective_nat ((ℕ →₀ ℕ) × T)).choose_spec t
  exact ⟨Nat.pair a N, Nat.right_le_pair a N, by simp [task, ha]⟩

variable (T : Type) [Countable T] [Nonempty T]

/-- The colour to `x` demanded by the `n`-th task. -/
noncomputable def want (n x : ℕ) : ℕ := (task (T := T) n).1 x - 1

/-- `x` is in the support of the `n`-th task. -/
def dom (n x : ℕ) : Prop := (task (T := T) n).1 x ≠ 0

/-- The `n`-th task is consistent with the colours given so far. -/
def okTask (n : ℕ) (g : ℕ → ℕ → ℕ) : Prop :=
  ∀ x y, y < x → x < n → dom T n x → dom T n y → ¬ (want T n x = want T n y ∧ want T n x = g x y)

open Classical in
/-- One row of the colouring, given the earlier rows: follow the task where it is consistent, and
use a fresh colour otherwise. -/
noncomputable def rowOf (n : ℕ) (g : ℕ → ℕ → ℕ) (x : ℕ) : ℕ :=
  if okTask T n g ∧ dom T n x then want T n x
  else 1 + (∑ a ∈ Finset.range n, want T n a) + (∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, g a b)
    + x

/-- Rows of the generic colouring, by strong recursion. -/
noncomputable def row : ℕ → ℕ → ℕ :=
  (Nat.lt_wfRel.wf).fix fun n ih => rowOf T n (fun a b => if h : a < n then ih a h b else 0)

theorem row_eq (n : ℕ) : row T n = rowOf T n (fun a b => if a < n then row T a b else 0) := by
  conv_lhs => rw [row, WellFounded.fix_eq]
  rfl

/-- The generic colouring. -/
noncomputable def gcol (x y : ℕ) : ℕ := if y < x then row T x y else row T y x

theorem gcol_symm (x y : ℕ) : gcol T x y = gcol T y x := by
  unfold gcol
  rcases lt_trichotomy x y with h | h | h
  · rw [ite_eq_right (by omega), ite_eq_left h]
  · subst h; rfl
  · rw [ite_eq_left h, ite_eq_right (by omega)]

theorem gcol_lt {x y : ℕ} (h : y < x) : gcol T x y = row T x y := ite_eq_left h

theorem want_lt {n x : ℕ} (hx : x < n) (z : ℕ) (g : ℕ → ℕ → ℕ) :
    want T n x < 1 + (∑ a ∈ Finset.range n, want T n a) +
      (∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, g a b) + z := by
  have := Finset.single_le_sum (f := fun a => want T n a) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.2 hx)
  omega

theorem row_no_mono {x y z : ℕ} (hzy : z < y) (hyx : y < x) :
    ¬ (row T x y = row T x z ∧ row T x y = row T y z) := by
  set g : ℕ → ℕ → ℕ := fun a b => if a < x then row T a b else 0 with hg
  have hgy : g y z = row T y z := by simp [hg, hyx]
  have hbig : row T y z ≤ ∑ a ∈ Finset.range x, ∑ b ∈ Finset.range x, g a b := by
    rw [← hgy]
    calc g y z ≤ ∑ b ∈ Finset.range x, g y b :=
          Finset.single_le_sum (f := fun b => g y b) (fun _ _ => Nat.zero_le _)
            (Finset.mem_range.2 (hzy.trans hyx))
      _ ≤ _ := Finset.single_le_sum (f := fun a => ∑ b ∈ Finset.range x, g a b)
            (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hyx)
  rintro ⟨h1, h2⟩
  rw [row_eq T x] at h1 h2
  rw [← hg] at h1 h2
  unfold rowOf at h1 h2
  by_cases hy : okTask T x g ∧ dom T x y
  · by_cases hz : okTask T x g ∧ dom T x z
    · rw [ite_eq_left hy, ite_eq_left hz] at h1
      rw [ite_eq_left hy] at h2
      exact hy.1 y z hzy hyx hy.2 hz.2 ⟨h1, by rw [h2, hgy]⟩
    · rw [ite_eq_left hy, ite_eq_right hz] at h1
      exact absurd h1 (want_lt T hyx z g).ne
  · rw [ite_eq_right hy] at h2
    omega

theorem gcol_no_mono {x y z : ℕ} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    ¬ (gcol T x y = gcol T x z ∧ gcol T x y = gcol T y z) := by
  have key : ∀ x y z : ℕ, z < y → y < x →
      ¬ (gcol T x y = gcol T x z ∧ gcol T x y = gcol T y z) := by
    intro x y z h1 h2
    rw [gcol_lt T h2, gcol_lt T (h1.trans h2), gcol_lt T h1]
    exact row_no_mono T h1 h2
  rintro ⟨h1, h2⟩
  rcases lt_or_gt_of_ne hxy with a | a <;> rcases lt_or_gt_of_ne hyz with b | b <;>
    rcases lt_or_gt_of_ne hxz with d | d
  · exact key z y x a b ⟨by rw [gcol_symm T z y, gcol_symm T z x, ← h2, h1],
      by rw [gcol_symm T z y, gcol_symm T y x, ← h2]⟩
  · omega
  · exact key y z x d b ⟨by rw [gcol_symm T y x, ← h2], by rw [gcol_symm T z x, ← h1, ← h2]⟩
  · exact key y x z d a ⟨by rw [gcol_symm T y x, h2], by rw [gcol_symm T y x, h1]⟩
  · exact key z x y a d ⟨by rw [gcol_symm T z x, gcol_symm T z y, ← h1, h2],
      by rw [gcol_symm T z x, h1]⟩
  · exact key x z y b d ⟨h1.symm, by rw [gcol_symm T z y, ← h2, h1]⟩
  · omega
  · exact key x y z b a ⟨h1, h2⟩

/-- The extension property of the generic coloured set. -/
theorem gcol_ext (F : Finset ℕ) (f : ℕ → ℕ) (t : T)
    (hf : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → ¬ (f x = f y ∧ f x = gcol T x y)) :
    ∃ u, u ∉ F ∧ (task (T := T) u).2 = t ∧ ∀ x ∈ F, gcol T u x = f x := by
  classical
  let e : ℕ →₀ ℕ := Finsupp.onFinset F (fun x => if x ∈ F then f x + 1 else 0)
    (fun x hx => by by_contra h; simp [h] at hx)
  obtain ⟨u, hu, hut⟩ := task_spec (T := T) (e, t) (F.sup id + 1)
  have hlt : ∀ x ∈ F, x < u := fun x hx =>
    lt_of_le_of_lt (Finset.le_sup (f := id) hx) (by omega)
  have hw : ∀ x ∈ F, want T u x = f x := fun x hx => by simp [want, hut, e, hx]
  have hd : ∀ x, dom T u x ↔ x ∈ F := fun x => by simp [dom, hut, e]
  refine ⟨u, fun h => lt_irrefl _ (hlt u h), by rw [hut], fun x hx => ?_⟩
  rw [gcol_lt T (hlt x hx), row_eq, rowOf, ite_eq_left, hw x hx]
  refine ⟨fun a b hba hau ha hb => ?_, (hd x).2 hx⟩
  rw [hd] at ha hb
  rw [hw a ha, hw b hb]
  simp only [hau, ite_true]
  rw [← gcol_lt T hba]
  exact hf a ha b hb hba.ne'

end Generic

/-! ## Cylindric algebras of dimension `α`, weak spaces, complete representations -/

open FirstOrder FirstOrder.Language

/-- The operation symbols of cylindric algebras of dimension `α`. -/
inductive Fn (α : Type) : ℕ → Type
  | zero : Fn α 0
  | one : Fn α 0
  | diag (i j : α) : Fn α 0
  | compl : Fn α 1
  | cyl (i : α) : Fn α 1
  | sup : Fn α 2
  | inf : Fn α 2

/-- The first-order language of cylindric algebras of dimension `α`. -/
def LCA (α : Type) : FirstOrder.Language.{0, 0} := ⟨Fn α, fun _ => Empty⟩

section Ops

variable (α : Type) {A : Type} [(LCA α).Structure A]

/-- The operation of `A` named by a symbol. -/
def op {n : ℕ} (f : Fn α n) (x : Fin n → A) : A := Structure.funMap (L := LCA α) f x

/-- `m` is the infimum of `X` in the Boolean order of `A` (`b ≤ c` means `b ⊓ c = b`). -/
def IsMeet (X : Set A) (m : A) : Prop :=
  (∀ x ∈ X, op α .inf ![m, x] = m) ∧
    ∀ b : A, (∀ x ∈ X, op α .inf ![b, x] = b) → op α .inf ![b, m] = b

/-- The weak space `^α W^(p)`: all `α`-sequences in `W` that differ from `p` at finitely many places. -/
def weakSpace {α U : Type} (W : Set U) (p : α → U) : Set (α → U) :=
  {s | (∀ i, s i ∈ W) ∧ {i | s i ≠ p i}.Finite}

/-- A generalized weak space: a union of pairwise disjoint weak spaces. -/
def IsGws {U : Type} (V : Set (α → U)) : Prop :=
  ∃ (J : Type) (W : J → Set U) (p : J → α → U), (∀ j i, p j i ∈ W j) ∧
    (∀ j k, j ≠ k → Disjoint (weakSpace (W j) (p j)) (weakSpace (W k) (p k))) ∧
    V = ⋃ j, weakSpace (W j) (p j)

/-- `h` is an isomorphism of `A` onto a generalized weak set algebra with unit `V`. -/
structure IsRep {U : Type} (V : Set (α → U)) (h : A → Set (α → U)) : Prop where
  zero : h (op α .zero ![]) = ∅
  one : h (op α .one ![]) = V
  sup : ∀ a b, h (op α .sup ![a, b]) = h a ∪ h b
  inf : ∀ a b, h (op α .inf ![a, b]) = h a ∩ h b
  compl : ∀ a, h (op α .compl ![a]) = V \ h a
  diag : ∀ i j, h (op α (.diag i j) ![]) = {s | s ∈ V ∧ s i = s j}
  cyl : ∀ i a, h (op α (.cyl i) ![a]) = {s | s ∈ V ∧ ∃ t ∈ h a, ∀ k, k ≠ i → t k = s k}
  inj : Function.Injective h

variable (A) in
/-- `A` has a complete representation on weak units: an isomorphism onto a generalized weak set
algebra that carries every existing meet to the intersection (within the unit). -/
def CompletelyRepresentable : Prop :=
  ∃ (U : Type) (V : Set (α → U)), IsGws α V ∧ ∃ h : A → Set (α → U), IsRep α V h ∧
    ∀ (X : Set A) (m : A), IsMeet α X m → h m = {s | s ∈ V ∧ ∀ x ∈ X, s ∈ h x}

end Ops

/-! ## The atoms: finite edge-coloured complete graphs, labelled by `α` -/

/-- An `α`-labelled complete graph with finitely many vertices, unary types in `I`, and edges
coloured by natural numbers without monochromatic triangles. `col i j = none` means that the labels
`i` and `j` sit on the same vertex. -/
@[ext] structure Net (α I : Type) where
  ty : α → I
  col : α → α → Option ℕ
  refl : ∀ i, col i i = none
  symm : ∀ i j, col i j = col j i
  congr : ∀ i j k, col i j = none → col i k = col j k
  tyc : ∀ i j, col i j = none → ty i = ty j
  mono : ∀ i j k m, ¬ (col i j = some m ∧ col j k = some m ∧ col i k = some m)
  fin : ∃ q : α → ℕ, (Set.range q).Finite ∧ ∀ i j, q i = q j → col i j = none

theorem exists_reps {α : Type} (q : α → ℕ) (hq : (Set.range q).Finite) (P : Set α) :
    ∃ G : Finset α, (∀ g ∈ G, g ∈ P) ∧ ∀ j ∈ P, ∃ g ∈ G, q g = q j := by
  classical
  have hf : (q '' P).Finite := hq.subset (Set.image_subset_range q P)
  choose r hr using fun x : (q '' P) => x.2
  have : Finite (q '' P) := hf
  have : Fintype (q '' P) := Fintype.ofFinite _
  refine ⟨Finset.univ.image r, fun g hg => ?_, fun j hj => ?_⟩
  · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hg
    exact (hr x).1
  · exact ⟨r ⟨q j, j, hj, rfl⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _),
      (hr ⟨q j, j, hj, rfl⟩).2⟩

namespace Net

variable {α I : Type}

/-- Apply a permutation of the types. -/
def map (π : Equiv.Perm I) (a : Net α I) : Net α I :=
  { a with ty := fun i => π (a.ty i), tyc := fun i j h => congrArg π (a.tyc i j h) }

theorem map_map (π ρ : Equiv.Perm I) (a : Net α I) : (a.map ρ).map π = a.map (π * ρ) := rfl

theorem map_one (a : Net α I) : a.map 1 = a := rfl

/-- `a` and `b` agree away from the label `i`. -/
def EqOff (i : α) (a b : Net α I) : Prop :=
  (∀ k, k ≠ i → a.ty k = b.ty k) ∧ ∀ k l, k ≠ i → l ≠ i → a.col k l = b.col k l

theorem EqOff.map {i : α} {a b : Net α I} (h : EqOff i a b) (π : Equiv.Perm I) :
    EqOff i (a.map π) (b.map π) :=
  ⟨fun k hk => congrArg π (h.1 k hk), h.2⟩

theorem ty_finite (a : Net α I) : (Set.range a.ty).Finite := by
  classical
  obtain ⟨q, hq, hc⟩ := a.fin
  obtain ⟨G, -, hG⟩ := exists_reps q hq Set.univ
  refine (G.finite_toSet.image a.ty).subset ?_
  rintro _ ⟨i, rfl⟩
  obtain ⟨g, hg, hgi⟩ := hG i trivial
  exact ⟨g, hg, a.tyc _ _ (hc _ _ hgi)⟩

theorem exists_fresh (a : Net α I) : ∃ M, ∀ k l, a.col k l ≠ some M := by
  classical
  obtain ⟨q, hq, hc⟩ := a.fin
  obtain ⟨G, -, hG⟩ := exists_reps q hq Set.univ
  obtain ⟨M, hM⟩ := Infinite.exists_notMem_finset
    ((G ×ˢ G).image fun x => (a.col x.1 x.2).getD 0)
  refine ⟨M, fun k l h => hM ?_⟩
  obtain ⟨g, hg, hgk⟩ := hG k trivial
  obtain ⟨g', hg', hgl⟩ := hG l trivial
  refine Finset.mem_image.2 ⟨(g, g'), Finset.mem_product.2 ⟨hg, hg'⟩, ?_⟩
  have : a.col g g' = a.col k l := by
    rw [a.congr _ _ g' (hc _ _ hgk), a.symm k g', a.congr _ _ k (hc _ _ hgl), a.symm]
  simp [this, h]

open Classical in
/-- Replace the vertex at `i` by a new vertex of type `τ`, joined to all others by a new colour. -/
noncomputable def fresh (a : Net α I) (i : α) (τ : I) (M : ℕ) (hM : ∀ k l, a.col k l ≠ some M) :
    Net α I where
  ty k := if k = i then τ else a.ty k
  col k l := if k = i then (if l = i then none else some M) else
    (if l = i then some M else a.col k l)
  refl k := by by_cases h : k = i <;> simp [h, a.refl]
  symm k l := by
    by_cases h : k = i <;> by_cases h' : l = i <;> simp [h, h', a.symm k l]
  congr k l m := by
    by_cases h : k = i <;> by_cases h' : l = i <;> by_cases h'' : m = i <;>
      simp [h, h', h'']
    exact a.congr k l m
  tyc k l := by
    by_cases h : k = i <;> by_cases h' : l = i <;> simp [h, h']
    exact a.tyc k l
  mono k l m n := by
    by_cases h : k = i <;> by_cases h' : l = i <;> by_cases h'' : m = i <;>
      simp only [h, h', h'', ite_true, ite_false]
    all_goals simp
    · rintro rfl hlm; exact absurd hlm (hM _ _)
    · rintro rfl hlm; exact absurd hlm (hM _ _)
    · intro hkl hM'; subst hM'; exact absurd hkl (hM _ _)
    · intro h1 h2 h3; exact a.mono k l m n ⟨h1, h2, h3⟩
  fin := by
    obtain ⟨q, hq, hc⟩ := a.fin
    refine ⟨fun k => if k = i then 0 else q k + 1, ?_, fun k l h => ?_⟩
    · refine ((hq.image (· + 1)).insert 0).subset ?_
      rintro _ ⟨k, rfl⟩
      by_cases h : k = i
      · simp [h]
      · right; exact ⟨q k, ⟨k, rfl⟩, by simp [h]⟩
    · by_cases hk : k = i <;> by_cases hl : l = i <;> simp [hk, hl] at h ⊢
      exact hc _ _ h

/-- The one-vertex net. -/
def point (τ : I) : Net α I where
  ty _ := τ
  col _ _ := none
  refl _ := rfl
  symm _ _ := rfl
  congr _ _ _ _ := rfl
  tyc _ _ _ := rfl
  mono _ _ _ _ := by simp
  fin := ⟨fun _ => 0, (Set.finite_singleton 0).subset (by rintro _ ⟨_, rfl⟩; rfl), fun _ _ _ => rfl⟩

end Net

/-! ## The algebra of finitely supported sets of nets -/

section TheAlgebra

variable {α I : Type}

/-- `F` supports `S`: every permutation of the types that fixes `F` pointwise preserves `S`. -/
def Supp (F : Finset I) (S : Set (Net α I)) : Prop :=
  ∀ π : Equiv.Perm I, (∀ x ∈ F, π x = x) → ∀ a ∈ S, a.map π ∈ S

theorem Supp.iff {F : Finset I} {S : Set (Net α I)} (h : Supp F S) {π : Equiv.Perm I}
    (hπ : ∀ x ∈ F, π x = x) (a : Net α I) : a.map π ∈ S ↔ a ∈ S := by
  refine ⟨fun ha => ?_, h π hπ a⟩
  have := h π⁻¹ (fun x hx => by rw [Equiv.Perm.inv_eq_iff_eq]; exact (hπ x hx).symm) _ ha
  rwa [Net.map_map, inv_mul_cancel, Net.map_one] at this

theorem Supp.mono {F G : Finset I} {S : Set (Net α I)} (h : Supp F S) (hFG : F ⊆ G) : Supp G S :=
  fun π hπ => h π fun x hx => hπ x (hFG hx)

/-- The cylindrification of a set of nets. -/
def cylS (i : α) (S : Set (Net α I)) : Set (Net α I) := {a | ∃ b ∈ S, Net.EqOff i a b}

open Classical in
/-- The set operation named by a symbol. -/
def interpS : ∀ {n : ℕ}, Fn α n → (Fin n → Set (Net α I)) → Set (Net α I)
  | _, .zero, _ => ∅
  | _, .one, _ => Set.univ
  | _, .diag i j, _ => {a | a.col i j = none}
  | _, .compl, x => (x 0)ᶜ
  | _, .cyl i, x => cylS i (x 0)
  | _, .sup, x => x 0 ∪ x 1
  | _, .inf, x => x 0 ∩ x 1

theorem Supp.interp {F : Finset I} {n : ℕ} (f : Fn α n) (x : Fin n → Set (Net α I))
    (hx : ∀ k, Supp F (x k)) : Supp F (interpS f x) := by
  intro π hπ a ha
  cases f with
  | zero => exact ha
  | one => trivial
  | diag i j => exact ha
  | compl => exact fun h => ha (((hx 0).iff hπ a).1 h)
  | cyl i =>
    obtain ⟨b, hb, hab⟩ := ha
    exact ⟨b.map π, hx 0 π hπ b hb, hab.map π⟩
  | sup => exact ha.imp (hx 0 π hπ a) (hx 1 π hπ a)
  | inf => exact ⟨hx 0 π hπ a ha.1, hx 1 π hπ a ha.2⟩

variable (α I) in
/-- The carrier: sets of nets with a finite support inside `I₀`. -/
def Fs (I₀ : Set I) : Set (Set (Net α I)) := {S | ∃ F : Finset I, (∀ x ∈ F, x ∈ I₀) ∧ Supp F S}

open Classical in
theorem exists_common_supp {I₀ : Set I} {n : ℕ} (x : Fin n → Set (Net α I))
    (hx : ∀ k, x k ∈ Fs α I I₀) : ∃ F : Finset I, (∀ y ∈ F, y ∈ I₀) ∧ ∀ k, Supp F (x k) := by
  choose F hF hS using hx
  refine ⟨Finset.univ.biUnion F, fun y hy => ?_, fun k => (hS k).mono ?_⟩
  · obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 hy
    exact hF k y hk
  · exact Finset.subset_biUnion_of_mem F (Finset.mem_univ k)

theorem Fs_closed {I₀ : Set I} {n : ℕ} (f : Fn α n) (x : Fin n → Set (Net α I))
    (hx : ∀ k, x k ∈ Fs α I I₀) : interpS f x ∈ Fs α I I₀ := by
  obtain ⟨F, hF, hS⟩ := exists_common_supp x hx
  exact ⟨F, hF, Supp.interp f x hS⟩

variable (α I) in
/-- The algebra of all finitely supported sets of nets. -/
def Alg : Type := {S : Set (Net α I) // S ∈ Fs α I Set.univ}

instance : (LCA α).Structure (Alg α I) where
  funMap f x := ⟨interpS f fun k => (x k).1, Fs_closed f _ fun k => (x k).2⟩
  RelMap r _ := r.elim

variable (α) in
/-- The subalgebra of the sets that are supported by finitely many types of `I₀`. -/
def sub (I₀ : Set I) : (LCA α).Substructure (Alg α I) where
  carrier := {S | S.1 ∈ Fs α I I₀}
  fun_mem f x hx := Fs_closed f _ hx

/-- The subalgebra `sub α I₀` as a type. -/
abbrev SubA (α : Type) {I : Type} (I₀ : Set I) : Type := ↥(sub α I₀)

theorem op_val {n : ℕ} (f : Fn α n) (x : Fin n → Alg α I) :
    (op α f x).1 = interpS f fun k => (x k).1 := rfl

theorem sub_op_val {I₀ : Set I} {n : ℕ} (f : Fn α n) (x : Fin n → SubA α I₀) :
    (op α f x).1.1 = interpS f fun k => (x k).1.1 := rfl

/-- Permuting the types is an automorphism. -/
def act (π : Equiv.Perm I) (S : Set (Net α I)) : Set (Net α I) := {a | a.map π⁻¹ ∈ S}

theorem act_supp [DecidableEq I] {F : Finset I} {S : Set (Net α I)} (h : Supp F S)
    (π : Equiv.Perm I) : Supp (F.image π) (act π S) := by
  intro σ hσ a ha
  have := h (π⁻¹ * σ * π) (fun x hx => by
    simp [hσ (π x) (Finset.mem_image_of_mem _ hx)]) _ ha
  rw [Net.map_map] at this
  change (a.map σ).map π⁻¹ ∈ S
  rw [Net.map_map]
  convert this using 2
  group

theorem act_interp (π : Equiv.Perm I) {n : ℕ} (f : Fn α n) (x : Fin n → Set (Net α I)) :
    act π (interpS f x) = interpS f fun k => act π (x k) := by
  cases f with
  | zero => rfl
  | one => rfl
  | diag i j => rfl
  | compl => rfl
  | cyl i =>
    ext a
    constructor
    · rintro ⟨b, hb, hab⟩
      refine ⟨b.map π, ?_, ?_⟩
      · change (b.map π).map π⁻¹ ∈ x 0
        rwa [Net.map_map, inv_mul_cancel, Net.map_one]
      · have := hab.map π
        rwa [Net.map_map, mul_inv_cancel, Net.map_one] at this
    · rintro ⟨b, hb, hab⟩
      exact ⟨b.map π⁻¹, hb, hab.map π⁻¹⟩
  | sup => rfl
  | inf => rfl

theorem act_act (π ρ : Equiv.Perm I) (S : Set (Net α I)) : act π (act ρ S) = act (π * ρ) S := by
  ext a
  change (a.map π⁻¹).map ρ⁻¹ ∈ S ↔ a.map (π * ρ)⁻¹ ∈ S
  rw [Net.map_map, mul_inv_rev]

theorem act_one (S : Set (Net α I)) : act 1 S = S := by
  ext a
  change a.map 1⁻¹ ∈ S ↔ _
  rw [inv_one, Net.map_one]

open Classical in
/-- Permuting the types, as an automorphism of `Alg α I`. -/
noncomputable def aut (π : Equiv.Perm I) : Alg α I ≃[LCA α] Alg α I where
  toFun S := ⟨act π S.1, let ⟨F, _, hF⟩ := S.2; ⟨F.image π, fun _ _ => trivial, act_supp hF π⟩⟩
  invFun S := ⟨act π⁻¹ S.1, let ⟨F, _, hF⟩ := S.2;
    ⟨F.image ⇑π⁻¹, fun _ _ => trivial, act_supp hF π⁻¹⟩⟩
  left_inv S := Subtype.ext (by simp [act_act, act_one])
  right_inv S := Subtype.ext (by simp [act_act, act_one])
  map_fun' f x := Subtype.ext (act_interp π f _)
  map_rel' r _ := r.elim

end TheAlgebra

/-! ## The subalgebra is elementary (Tarski–Vaught) -/

section Elementary

variable {α I : Type}

open Classical in
/-- Finitely many types can be moved into an infinite `I₀` by a permutation that fixes a given
finite subset of `I₀`. -/
theorem exists_move {I₀ : Set I} (h₀ : I₀.Infinite) (F G : Finset I) (hF : ∀ x ∈ F, x ∈ I₀) :
    ∃ π : Equiv.Perm I, (∀ x ∈ F, π x = x) ∧ ∀ x ∈ G, π x ∈ I₀ := by
  induction G using Finset.induction_on with
  | empty => exact ⟨1, fun _ _ => rfl, fun x hx => by simp at hx⟩
  | insert g G hg ih =>
    obtain ⟨π, h1, h2⟩ := ih
    by_cases hgI : π g ∈ I₀
    · refine ⟨π, h1, fun x hx => ?_⟩
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hgI
      · exact h2 x hx
    · obtain ⟨z, hz, hzF⟩ := h₀.exists_notMem_finset (F ∪ G.image π)
      simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and] at hzF
      refine ⟨Equiv.swap (π g) z * π, fun x hx => ?_, fun x hx => ?_⟩
      · rw [Equiv.Perm.mul_apply, h1 x hx, Equiv.swap_apply_of_ne_of_ne]
        · rintro rfl; exact hgI (hF _ hx)
        · rintro rfl; exact hzF.1 hx
      · rw [Equiv.Perm.mul_apply]
        rcases Finset.mem_insert.1 hx with rfl | hx
        · rw [Equiv.swap_apply_left]; exact hz
        · rw [Equiv.swap_apply_of_ne_of_ne]
          · exact h2 x hx
          · intro h; exact hgI (h ▸ h2 x hx)
          · exact fun h => hzF.2 x hx h

theorem act_eq {F : Finset I} {S : Set (Net α I)} (h : Supp F S) {π : Equiv.Perm I}
    (hπ : ∀ x ∈ F, π x = x) : act π S = S := by
  ext a
  exact h.iff (fun x hx => by rw [Equiv.Perm.inv_eq_iff_eq]; exact (hπ x hx).symm) a

open Classical in
/-- The subalgebra of sets supported in an infinite `I₀` is an elementary substructure. -/
theorem sub_elementary {I₀ : Set I} (h₀ : I₀.Infinite) : (sub α I₀).IsElementary := by
  refine Substructure.isElementary_of_exists _ fun n φ x a hφ => ?_
  obtain ⟨F, hF, hS⟩ := exists_common_supp (α := α) (I₀ := I₀) (fun k => (x k).1.1)
    (fun k => (x k).2)
  obtain ⟨G, -, hG⟩ := a.2
  obtain ⟨π, h1, h2⟩ := exists_move h₀ F G hF
  refine ⟨⟨aut π a, G.image π, fun y hy => ?_, act_supp hG π⟩, ?_⟩
  · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hy
    exact h2 g hg
  · have e : (Fin.snoc ((↑) ∘ x) (aut (α := α) π a) : Fin (n + 1) → Alg α I) =
        (aut (α := α) π) ∘ (Fin.snoc ((↑) ∘ x) a : Fin (n + 1) → Alg α I) := by
      funext k
      refine Fin.lastCases ?_ (fun k => ?_) k
      · simp
      · simp only [Fin.snoc_castSucc, Function.comp_apply]
        exact Subtype.ext (act_eq (hS k) h1).symm
    have d : (default : Empty → Alg α I) = (aut (α := α) π) ∘ default := Subsingleton.elim _ _
    change φ.Realize default (Fin.snoc ((↑) ∘ x) (aut (α := α) π a))
    rw [e, d]
    exact (StrongHomClass.realize_boundedFormula (aut (α := α) π) φ).2 hφ

end Elementary

/-! ## Positive part: a countable `I₀` gives a completely representable algebra -/

section Positive

variable {α I : Type} {I₀ : Set I}

/-- The colour between two vertices of the generic coloured set (`none` if they are equal). -/
noncomputable def cN (T : Type) [Countable T] [Nonempty T] (u v : ℕ) : Option ℕ :=
  if u = v then none else some (gcol T u v)

variable [Countable I₀] [Nonempty I₀]

/-- The type of a vertex of the generic coloured set. -/
noncomputable def tN (I₀ : Set I) [Countable I₀] [Nonempty I₀] (u : ℕ) : I :=
  ((task (T := I₀) u).2 : I)

theorem cN_self (u : ℕ) : cN I₀ u u = none := ite_eq_left rfl
theorem cN_symm (u v : ℕ) : cN I₀ u v = cN I₀ v u := by
  unfold cN; rw [gcol_symm]; simp [eq_comm]
theorem cN_none {u v : ℕ} : cN I₀ u v = none ↔ u = v := by unfold cN; split_ifs <;> simp [*]
theorem cN_some {u v m : ℕ} : cN I₀ u v = some m ↔ u ≠ v ∧ gcol I₀ u v = m := by
  unfold cN; split_ifs with h <;> simp [h]

/-- The net of a finite-range sequence of vertices of the generic coloured set. -/
noncomputable def netOf (I₀ : Set I) [Countable I₀] [Nonempty I₀] (s : α → ℕ)
    (hs : (Set.range s).Finite) : Net α I where
  ty i := tN I₀ (s i)
  col i j := cN I₀ (s i) (s j)
  refl i := cN_self _
  symm i j := cN_symm _ _
  congr i j k h := by rw [cN_none.1 h]
  tyc i j h := by rw [cN_none.1 h]
  mono i j k m := by
    rintro ⟨h1, h2, h3⟩
    rw [cN_some] at h1 h2 h3
    exact gcol_no_mono I₀ h1.1 h2.1 h3.1 ⟨h1.2.trans h3.2.symm, h1.2.trans h2.2.symm⟩
  fin := ⟨s, hs, fun i j h => cN_none.2 h⟩

/-- One-point extension: a vertex of the generic set realizes any prescribed label of a net over a
finite realized part. -/
theorem ext_one (b : Net α I) (i : α) (hb : b.ty i ∈ I₀) (G : Finset α) (v : α → ℕ)
    (hv : ∀ j ∈ G, ∀ k ∈ G, cN I₀ (v j) (v k) = b.col j k)
    (ht : ∀ j ∈ G, tN I₀ (v j) = b.ty j) :
    ∃ u, tN I₀ u = b.ty i ∧ ∀ j ∈ G, cN I₀ u (v j) = b.col i j := by
  classical
  by_cases hex : ∃ j ∈ G, b.col i j = none
  · obtain ⟨j, hj, hij⟩ := hex
    exact ⟨v j, by rw [ht j hj, b.tyc i j hij], fun k hk => by rw [hv j hj k hk, b.congr i j k hij]⟩
  · push Not at hex
    let f : ℕ → ℕ := fun x => if h : ∃ j ∈ G, v j = x then (b.col i h.choose).getD 0 else 0
    have hf : ∀ j ∈ G, b.col i j = some (f (v j)) := by
      intro j hj
      have h : ∃ j' ∈ G, v j' = v j := ⟨j, hj, rfl⟩
      have h1 := h.choose_spec
      have h2 : b.col h.choose j = none := by
        rw [← hv _ h1.1 j hj, h1.2, cN_self]
      have h3 : b.col i h.choose = b.col i j := by
        rw [b.symm i, b.congr _ _ i h2, b.symm]
      have h4 := hex j hj
      simp only [f, h, dite_true, h3]
      obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.1 h4
      simp [hm]
    obtain ⟨u, hu, hut, huc⟩ := gcol_ext I₀ (G.image v) f ⟨b.ty i, hb⟩ (by
      intro x hx y hy hxy
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hy
      rintro ⟨h1, h2⟩
      refine b.mono j i k (f (v j)) ⟨by rw [b.symm]; exact hf j hj, by rw [h1]; exact hf k hk, ?_⟩
      rw [← hv j hj k hk, cN_some]
      exact ⟨hxy, h2.symm⟩)
    refine ⟨u, by rw [tN, hut], fun j hj => ?_⟩
    rw [hf j hj, cN_some]
    refine ⟨?_, huc _ (Finset.mem_image_of_mem v hj)⟩
    rintro rfl
    exact hu (Finset.mem_image_of_mem v hj)

/-- Every net with types in `I₀` is the net of a finite-range sequence. -/
theorem realize (a : Net α I) (ha : ∀ i, a.ty i ∈ I₀) :
    ∃ (s : α → ℕ) (hs : (Set.range s).Finite), netOf I₀ s hs = a := by
  classical
  obtain ⟨q, hq, hc⟩ := a.fin
  obtain ⟨G, -, hG⟩ := exists_reps q hq Set.univ
  have key : ∀ G : Finset α, ∃ v : α → ℕ, (∀ j ∈ G, ∀ k ∈ G, cN I₀ (v j) (v k) = a.col j k) ∧
      ∀ j ∈ G, tN I₀ (v j) = a.ty j := by
    intro G
    induction G using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp, by simp⟩
    | insert i G hi ih =>
      obtain ⟨v, hv, ht⟩ := ih
      obtain ⟨u, hu, huc⟩ := ext_one a i (ha i) G v hv ht
      have hne : ∀ j ∈ G, j ≠ i := fun j hj h => hi (h ▸ hj)
      refine ⟨Function.update v i u, fun j hj k hk => ?_, fun j hj => ?_⟩
      · rcases Finset.mem_insert.1 hj with hj' | hj' <;>
          rcases Finset.mem_insert.1 hk with hk' | hk'
        · rw [hj', hk', cN_self, a.refl]
        · rw [hj', Function.update_self, Function.update_of_ne (hne k hk'), huc k hk']
        · rw [hk', Function.update_self, Function.update_of_ne (hne j hj'), cN_symm, huc j hj',
            a.symm]
        · rw [Function.update_of_ne (hne j hj'), Function.update_of_ne (hne k hk'), hv j hj' k hk']
      · rcases Finset.mem_insert.1 hj with hj' | hj'
        · rw [hj', Function.update_self, hu]
        · rw [Function.update_of_ne (hne j hj'), ht j hj']
  obtain ⟨v, hv, ht⟩ := key G
  choose r hr hrq using fun j => hG j trivial
  have hrc : ∀ j, a.col (r j) j = none := fun j => hc _ _ (hrq j)
  refine ⟨fun j => v (r j), (G.finite_toSet.image v).subset ?_, Net.ext ?_ ?_⟩
  · rintro _ ⟨j, rfl⟩; exact ⟨r j, hr j, rfl⟩
  · funext j
    exact (ht _ (hr j)).trans (a.tyc _ _ (hrc j))
  · funext j k
    change cN I₀ (v (r j)) (v (r k)) = _
    rw [hv _ (hr j) _ (hr k), a.congr _ _ _ (hrc j), a.symm, a.congr _ _ _ (hrc k), a.symm]

/-- The cylindrifier witness in the generic set. -/
theorem realize_cyl (s : α → ℕ) (hs : (Set.range s).Finite) (i : α) (b : Net α I)
    (hb : b.ty i ∈ I₀) (hab : Net.EqOff i (netOf I₀ s hs) b) :
    ∃ (t : α → ℕ) (ht : (Set.range t).Finite), (∀ k, k ≠ i → t k = s k) ∧ netOf I₀ t ht = b := by
  classical
  obtain ⟨G, hG, hGr⟩ := exists_reps s hs {j | j ≠ i}
  obtain ⟨u, hu, huc⟩ := ext_one b i hb G s
    (fun j hj k hk => hab.2 j k (hG j hj) (hG k hk)) (fun j hj => hab.1 j (hG j hj))
  have huc' : ∀ j, j ≠ i → cN I₀ u (s j) = b.col i j := by
    intro j hj
    obtain ⟨g, hg, hgj⟩ := hGr j hj
    rw [← hgj, huc g hg, b.symm, b.congr g j i, b.symm]
    rw [← hab.2 g j (hG g hg) hj]
    exact cN_none.2 hgj
  refine ⟨Function.update s i u, (hs.insert u).subset ?_, fun k hk => Function.update_of_ne hk _ _,
    Net.ext ?_ ?_⟩
  · rintro _ ⟨k, rfl⟩
    by_cases h : k = i
    · subst h; simp
    · rw [Function.update_of_ne h]; exact Or.inr ⟨k, rfl⟩
  · funext k
    change tN I₀ (Function.update s i u k) = _
    by_cases h : k = i
    · subst h; rw [Function.update_self, hu]
    · rw [Function.update_of_ne h]; exact hab.1 k h
  · funext k l
    change cN I₀ (Function.update s i u k) (Function.update s i u l) = _
    by_cases hk : k = i <;> by_cases hl : l = i
    · subst hk; subst hl; rw [cN_self, b.refl]
    · subst hk; rw [Function.update_self, Function.update_of_ne hl, huc' l hl]
    · subst hl; rw [Function.update_self, Function.update_of_ne hk, cN_symm, huc' k hk, b.symm]
    · rw [Function.update_of_ne hk, Function.update_of_ne hl]; exact hab.2 k l hk hl

/-- The sequences of finite range form a generalized weak space. -/
theorem isGws_finite : IsGws α {s : α → ℕ | (Set.range s).Finite} := by
  classical
  let R : Setoid (α → ℕ) :=
    { r := fun s t => {i | s i ≠ t i}.Finite
      iseqv := ⟨fun s => by simp, fun {s t} h => by simpa [ne_comm] using h,
        fun {s t w} h h' => (h.union h').subset fun i hi => by
          by_contra hc
          simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc
          exact hi (hc.1.trans hc.2)⟩ }
  let J := {x : Quotient R // ∃ s : α → ℕ, (Set.range s).Finite ∧ Quotient.mk R s = x}
  have hp : ∀ j : J, (Set.range j.2.choose).Finite := fun j => j.2.choose_spec.1
  have hmem : ∀ (j : J) (s : α → ℕ), s ∈ weakSpace Set.univ j.2.choose ↔ Quotient.mk R s = j.1 := by
    intro j s
    have he : Quotient.mk R j.2.choose = j.1 := j.2.choose_spec.2
    exact ⟨fun h => (Quotient.sound h.2).trans he,
      fun h => ⟨fun _ => trivial, Quotient.exact (h.trans he.symm)⟩⟩
  refine ⟨J, fun _ => Set.univ, fun j => j.2.choose, fun _ _ => trivial, fun j k hjk => ?_, ?_⟩
  · rw [Set.disjoint_left]
    intro s hs ht
    rw [hmem] at hs ht
    exact hjk (Subtype.ext (hs.symm.trans ht))
  · ext s
    simp only [Set.mem_iUnion]
    constructor
    · intro hs
      exact ⟨⟨Quotient.mk R s, s, hs, rfl⟩, (hmem _ _).2 rfl⟩
    · rintro ⟨j, hj⟩
      refine ((hp j).union (hj.2.image s)).subset ?_
      rintro _ ⟨i, rfl⟩
      by_cases h : s i = j.2.choose i
      · left; exact ⟨i, h.symm⟩
      · right; exact ⟨i, h, rfl⟩

open Classical in
/-- **Positive part.** For countably infinite `I₀` the subalgebra is completely representable on
weak units. -/
theorem sub_completelyRepresentable (h₀ : I₀.Infinite) :
    CompletelyRepresentable α (SubA α I₀) := by
  set V : Set (α → ℕ) := {s | (Set.range s).Finite} with hV
  let h : (SubA α I₀) → Set (α → ℕ) :=
    fun S => {s | ∃ hs : (Set.range s).Finite, netOf I₀ s hs ∈ S.1.1}
  have hmem : ∀ (S : (SubA α I₀)) (s : α → ℕ)
      (hs : (Set.range s).Finite), s ∈ h S ↔ netOf I₀ s hs ∈ S.1.1 :=
    fun S s hs => ⟨fun ⟨_, h⟩ => h, fun h => ⟨hs, h⟩⟩
  have hsub : ∀ S, h S ⊆ V := fun S s hs => hs.1
  have hty : ∀ (s : α → ℕ) hs i, (netOf I₀ s hs).ty i ∈ I₀ :=
    fun s hs i => (task (T := I₀) (s i)).2.2
  have hinj : Function.Injective h := by
    intro S S' hSS
    have key : ∀ S S' : (SubA α I₀), h S = h S' →
        ∀ a ∈ S.1.1, a ∈ S'.1.1 := by
      intro S S' hSS a ha
      obtain ⟨F, hF, hS⟩ := S.2
      obtain ⟨F', hF', hS'⟩ := S'.2
      obtain ⟨π, h1, h2⟩ := exists_move h₀ (F ∪ F') a.ty_finite.toFinset (by
        intro x hx
        rcases Finset.mem_union.1 hx with hx | hx
        · exact hF x hx
        · exact hF' x hx)
      obtain ⟨s, hs, hsa⟩ := realize (I₀ := I₀) (a.map π)
        (fun i => h2 _ ((Set.Finite.mem_toFinset _).2 ⟨i, rfl⟩))
      have h3 : s ∈ h S := (hmem S s hs).2 (by
        rw [hsa]; exact hS π (fun x hx => h1 x (Finset.mem_union_left _ hx)) a ha)
      rw [hSS, hmem S' s hs, hsa] at h3
      exact (hS'.iff (fun x hx => h1 x (Finset.mem_union_right _ hx)) a).1 h3
    exact Subtype.ext (Subtype.ext (Set.Subset.antisymm (key S S' hSS) (key S' S hSS.symm)))
  refine ⟨ℕ, V, isGws_finite, h, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hinj⟩, ?_⟩
  · ext s
    exact ⟨fun ⟨_, hs⟩ => hs, fun hs => hs.elim⟩
  · ext s
    exact ⟨fun ⟨hs, _⟩ => hs, fun hs => ⟨hs, trivial⟩⟩
  · intro a b
    ext s
    constructor
    · rintro ⟨hs, hab | hab⟩
      · exact Or.inl ⟨hs, hab⟩
      · exact Or.inr ⟨hs, hab⟩
    · rintro (⟨hs, hab⟩ | ⟨hs, hab⟩)
      · exact ⟨hs, Or.inl hab⟩
      · exact ⟨hs, Or.inr hab⟩
  · intro a b
    ext s
    exact ⟨fun ⟨hs, hab⟩ => ⟨⟨hs, hab.1⟩, ⟨hs, hab.2⟩⟩,
      fun ⟨⟨hs, ha⟩, ⟨_, hb⟩⟩ => ⟨hs, ha, hb⟩⟩
  · intro a
    ext s
    exact ⟨fun ⟨hs, ha⟩ => ⟨hs, fun ⟨_, h⟩ => ha h⟩, fun ⟨hs, ha⟩ => ⟨hs, fun h => ha ⟨hs, h⟩⟩⟩
  · intro i j
    ext s
    exact ⟨fun ⟨hs, ha⟩ => ⟨hs, cN_none.1 ha⟩, fun ⟨hs, ha⟩ => ⟨hs, cN_none.2 ha⟩⟩
  · intro i S
    ext s
    constructor
    · rintro ⟨hs, b, hb, hab⟩
      obtain ⟨F, hF, hS⟩ := S.2
      obtain ⟨π, h1, h2⟩ := exists_move h₀ (F ∪ (netOf I₀ s hs).ty_finite.toFinset) {b.ty i} (by
        intro x hx
        rcases Finset.mem_union.1 hx with hx | hx
        · exact hF x hx
        · obtain ⟨j, rfl⟩ := (Set.Finite.mem_toFinset _).1 hx
          exact hty s hs j)
      have hab' : Net.EqOff i (netOf I₀ s hs) (b.map π) := by
        refine ⟨fun k hk => ?_, hab.2⟩
        change _ = π (b.ty k)
        rw [← hab.1 k hk]
        exact (h1 _ (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 ⟨k, rfl⟩))).symm
      obtain ⟨t, ht, hts, hb'⟩ := realize_cyl s hs i (b.map π) (h2 _ (by simp)) hab'
      refine ⟨hs, t, ⟨ht, ?_⟩, hts⟩
      rw [hb']
      exact hS π (fun x hx => h1 x (Finset.mem_union_left _ hx)) b hb
    · rintro ⟨hs, t, ⟨ht, htS⟩, hts⟩
      refine ⟨hs, netOf I₀ t ht, htS, fun k hk => ?_, fun k l hk hl => ?_⟩
      · change tN I₀ (s k) = tN I₀ (t k)
        rw [hts k hk]
      · change cN I₀ (s k) (s l) = cN I₀ (t k) (t l)
        rw [hts k hk, hts l hl]
  · intro X m hm
    have hle : ∀ a b : (SubA α I₀),
        op α .inf ![a, b] = a ↔ a.1.1 ⊆ b.1.1 := by
      intro a b
      exact ⟨fun h => Set.inter_eq_left.1 (congrArg (fun z => z.1.1) h),
        fun h => Subtype.ext (Subtype.ext (Set.inter_eq_left.2 h))⟩
    ext s
    constructor
    · rintro ⟨hs, hsm⟩
      exact ⟨hs, fun x hx => ⟨hs, (hle m x).1 (hm.1 x hx) hsm⟩⟩
    · rintro ⟨hs, hsx⟩
      refine ⟨hs, ?_⟩
      let b : (SubA α I₀) :=
        ⟨⟨m.1.1 ∪ {netOf I₀ s hs}, by
          obtain ⟨F, -, hS⟩ := m.1.2
          refine ⟨F ∪ (netOf I₀ s hs).ty_finite.toFinset, fun _ _ => trivial, ?_⟩
          rintro π hπ a (ha | rfl)
          · exact Or.inl (hS π (fun x hx => hπ x (Finset.mem_union_left _ hx)) a ha)
          · right
            refine Net.ext (funext fun k => ?_) rfl
            exact hπ _ (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 ⟨k, rfl⟩))⟩, by
          obtain ⟨F, hF, hS⟩ := m.2
          refine ⟨F ∪ (netOf I₀ s hs).ty_finite.toFinset, fun x hx => ?_, ?_⟩
          · rcases Finset.mem_union.1 hx with hx | hx
            · exact hF x hx
            · obtain ⟨j, rfl⟩ := (Set.Finite.mem_toFinset _).1 hx
              exact hty s hs j
          · rintro π hπ a (ha | rfl)
            · exact Or.inl (hS π (fun x hx => hπ x (Finset.mem_union_left _ hx)) a ha)
            · right
              refine Net.ext (funext fun k => ?_) rfl
              exact hπ _ (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 ⟨k, rfl⟩))⟩
      have hb : op α .inf ![b, m] = b := hm.2 b fun x hx => (hle b x).2 (by
        rintro a (ha | rfl)
        · exact (hle m x).1 (hm.1 x hx) ha
        · exact (hsx x hx).2)
      exact (hle b m).1 hb (Or.inr rfl)

end Positive

/-! ## Negative part: too many types -/

section Negative

variable {α I : Type}

/-- The atom `{a}` of the algebra. -/
def sing (a : Net α I) : Alg α I :=
  ⟨{a}, a.ty_finite.toFinset, fun _ _ => trivial, by
    rintro π hπ _ rfl
    exact Net.ext (funext fun k => hπ _ ((Set.Finite.mem_toFinset _).2 ⟨k, rfl⟩)) rfl⟩

/-- A step along one coordinate inside a generalized weak space stays in the same weak space. -/
theorem weakSpace_step [Infinite α] {U J : Type} {W : J → Set U} {p : J → α → U}
    (hd : ∀ j k, j ≠ k → Disjoint (weakSpace (W j) (p j)) (weakSpace (W k) (p k)))
    {j : J} {s t : α → U} (hs : s ∈ weakSpace (W j) (p j)) (ht : t ∈ ⋃ k, weakSpace (W k) (p k))
    {i : α} (hst : ∀ k, k ≠ i → t k = s k) : t ∈ weakSpace (W j) (p j) := by
  classical
  obtain ⟨k, hk⟩ := Set.mem_iUnion.1 ht
  by_cases hjk : j = k
  · subst hjk; exact hk
  · exfalso
    obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset ({i} : Finset α)
    have hli : l ≠ i := by simpa using hl
    have hd' : Function.update s i (s l) ∈ weakSpace (W j) (p j) →
        Function.update s i (s l) ∉ weakSpace (W k) (p k) :=
      fun h => Set.disjoint_left.1 (hd j k hjk) h
    refine hd' ⟨fun m => ?_, ?_⟩ ⟨fun m => ?_, ?_⟩
    · by_cases h : m = i
      · subst h; rw [Function.update_self]; exact hs.1 l
      · rw [Function.update_of_ne h]; exact hs.1 m
    · refine (hs.2.insert i).subset fun m hm => ?_
      by_cases h : m = i
      · exact Or.inl h
      · right; simpa [Function.update_of_ne h] using hm
    · by_cases h : m = i
      · subst h; rw [Function.update_self, ← hst l hli]; exact hk.1 l
      · rw [Function.update_of_ne h, ← hst m h]; exact hk.1 m
    · refine (hk.2.insert i).subset fun m hm => ?_
      by_cases h : m = i
      · exact Or.inl h
      · right; simpa [Function.update_of_ne h, hst m h] using hm

theorem weakSpace_update [DecidableEq α] {U : Type} {W : Set U} {p s : α → U}
    (hs : s ∈ weakSpace W p) (i : α) {u : U} (hu : u ∈ W) : Function.update s i u ∈ weakSpace W p := by
  refine ⟨fun m => ?_, (hs.2.insert i).subset fun m hm => ?_⟩
  · by_cases h : m = i
    · subst h; rw [Function.update_self]; exact hu
    · rw [Function.update_of_ne h]; exact hs.1 m
  · by_cases h : m = i
    · exact Or.inl h
    · right; simpa [Function.update_of_ne h] using hm

open Classical in
/-- **Negative part.** If there are more than `2^ℵ₀` types, the full algebra `Alg α I` has no complete
representation on weak units. -/
theorem not_completelyRepresentable [Infinite α] [Nonempty I]
    (hI : ¬ ∃ f : I → Set ℕ × Set (ℕ × ℕ), Function.Injective f) :
    ¬ CompletelyRepresentable α (Alg α I) := by
  rintro ⟨U, V, ⟨J, W, p, hpW, hd, rfl⟩, h, hr, hc⟩
  set V : Set (α → U) := ⋃ j, weakSpace (W j) (p j) with hV
  have hle : ∀ a b : Alg α I, op α .inf ![a, b] = a ↔ a.1 ⊆ b.1 := fun a b =>
    ⟨fun h => Set.inter_eq_left.1 (congrArg (fun z => z.1) h),
      fun h => Subtype.ext (Set.inter_eq_left.2 h)⟩
  have hmono : ∀ a b : Alg α I, a.1 ⊆ b.1 → h a ⊆ h b := fun a b hab => by
    have := hr.inf a b
    rw [(hle a b).2 hab] at this
    exact Set.inter_eq_left.1 this.symm
  have hdisj : ∀ (a b : Alg α I) (s : α → U), s ∈ h a → s ∈ h b → (a.1 ∩ b.1).Nonempty := by
    intro a b s ha hb
    by_contra hne
    have h0 : op α .inf ![a, b] = op α .zero ![] :=
      Subtype.ext (Set.not_nonempty_iff_eq_empty.1 hne)
    have : s ∈ h (op α .inf ![a, b]) := by rw [hr.inf]; exact ⟨ha, hb⟩
    rw [h0, hr.zero] at this
    exact this
  have hV1 : ∀ a : Alg α I, h a ⊆ V := fun a => by
    have := hmono a (op α .one ![]) (Set.subset_univ _)
    rwa [hr.one] at this
  -- every point of the unit lies in (the image of) an atom
  have hcover : ∀ s : α → U, ∃ a : Net α I, s ∈ V → s ∈ h (sing a) := by
    intro s
    by_cases hs : s ∈ V
    · have hm := hc (Set.range fun a : Net α I => op α .compl ![sing a]) (op α .zero ![]) ⟨by
          rintro _ ⟨a, rfl⟩
          exact (hle _ _).2 (Set.empty_subset _), fun b hb => (hle _ _).2 fun a ha => by
            have := (hle _ _).1 (hb _ ⟨a, rfl⟩) ha
            exact this rfl⟩
      rw [hr.zero] at hm
      by_contra hcon
      push Not at hcon
      have : s ∈ (∅ : Set (α → U)) := by
        rw [hm]
        refine ⟨hs, ?_⟩
        rintro _ ⟨a, rfl⟩
        rw [hr.compl]
        exact ⟨hs, (hcon a).2⟩
      exact this
    · exact ⟨Net.point (Classical.arbitrary I), fun h => absurd h hs⟩
  choose at' hat using hcover
  have hmemat : ∀ (s : α → U) (b : Alg α I), s ∈ h b → at' s ∈ b.1 := by
    intro s b hb
    obtain ⟨a, ha, hab⟩ := hdisj _ _ s (hat s (hV1 b hb)) hb
    rwa [show a = at' s from ha] at hab
  have hatmem : ∀ (s : α → U) (b : Alg α I), s ∈ V → at' s ∈ b.1 → s ∈ h b := fun s b hs hb =>
    hmono (sing (at' s)) b (Set.singleton_subset_iff.2 hb) (hat s hs)
  have hD : ∀ s ∈ V, ∀ i j, (at' s).col i j = none ↔ s i = s j := by
    intro s hs i j
    constructor
    · intro hij
      have := hatmem s (op α (.diag i j) ![]) hs hij
      rw [hr.diag] at this
      exact this.2
    · intro hij
      exact hmemat s (op α (.diag i j) ![]) (by rw [hr.diag]; exact ⟨hs, hij⟩)
  have hC : ∀ s ∈ V, ∀ t ∈ V, ∀ i, (∀ k, k ≠ i → t k = s k) → Net.EqOff i (at' s) (at' t) := by
    intro s hs t ht i hst
    have : at' s ∈ (op α (.cyl i) ![sing (at' t)]).1 := hmemat s _ (by
      rw [hr.cyl]; exact ⟨hs, t, hat t ht, hst⟩)
    obtain ⟨b, hb, hsb⟩ := this
    rwa [show b = at' t from hb] at hsb
  have hE : ∀ s ∈ V, ∀ i (b : Net α I), Net.EqOff i (at' s) b →
      ∃ t ∈ V, (∀ k, k ≠ i → t k = s k) ∧ at' t = b := by
    intro s hs i b hsb
    have := hatmem s (op α (.cyl i) ![sing b]) hs ⟨b, rfl, hsb⟩
    rw [hr.cyl] at this
    obtain ⟨-, t, ht, hts⟩ := this
    exact ⟨t, hV1 _ ht, hts, hmemat t _ ht⟩
  -- a base point
  have hne : V.Nonempty := by
    by_contra hemp
    have h01 : h (op α .zero ![]) = h (op α .one ![]) := by
      rw [hr.zero, hr.one, Set.not_nonempty_iff_eq_empty.1 hemp]
    have h2 := congrArg (fun z => z.1) (hr.inj h01)
    have h3 : Net.point (α := α) (Classical.arbitrary I) ∈ (∅ : Set (Net α I)) := by
      change _ = Set.univ at h2
      change ∅ = Set.univ at h2
      rw [h2]; trivial
    exact h3
  obtain ⟨s₀, hs₀⟩ := hne
  obtain ⟨j₀, hj₀⟩ := Set.mem_iUnion.1 hs₀
  set W₀ := weakSpace (W j₀) (p j₀) with hW₀
  have hWV : ∀ s ∈ W₀, s ∈ V := fun s hs => Set.mem_iUnion.2 ⟨j₀, hs⟩
  have hup : ∀ s ∈ W₀, ∀ i, ∀ u ∈ W j₀, Function.update s i u ∈ W₀ :=
    fun s hs i u hu => weakSpace_update hs i hu
  -- colours depend on the two vertices only
  have hinv : ∀ D : Finset α, ∀ s ∈ W₀, ∀ t ∈ W₀, (∀ k, k ∉ D → s k = t k) → ∀ i j, s i = t i →
      s j = t j → (at' s).col i j = (at' t).col i j := by
    intro D
    induction D using Finset.induction_on with
    | empty =>
      intro s _ t _ hst i j _ _
      rw [show s = t from funext fun k => hst k (by simp)]
    | insert k D hk ih =>
      intro s hs t ht hst i j hi hj
      by_cases hkst : s k = t k
      · refine ih s hs t ht (fun l hl => ?_) i j hi hj
        by_cases hlk : l = k
        · rw [hlk, hkst]
        · exact hst l (by simp [hl, hlk])
      · have hik : i ≠ k := by rintro rfl; exact hkst hi
        have hjk : j ≠ k := by rintro rfl; exact hkst hj
        have hs' := hup s hs k (t k) (ht.1 k)
        have h1 := (hC s (hWV s hs) _ (hWV _ hs') k
          (fun l hl => Function.update_of_ne hl _ _)).2 i j hik hjk
        rw [h1]
        refine ih _ hs' t ht (fun l hl => ?_) i j ?_ ?_
        · by_cases hlk : l = k
          · rw [hlk, Function.update_self]
          · rw [Function.update_of_ne hlk]; exact hst l (by simp [hl, hlk])
        · rw [Function.update_of_ne hik, hi]
        · rw [Function.update_of_ne hjk, hj]
  have hinv' : ∀ s ∈ W₀, ∀ t ∈ W₀, ∀ i j, s i = t i → s j = t j →
      (at' s).col i j = (at' t).col i j := by
    intro s hs t ht i j hi hj
    refine hinv ((hs.2.union ht.2).toFinset) s hs t ht (fun k hk => ?_) i j hi hj
    rw [Set.Finite.mem_toFinset] at hk
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hk
    rw [hk.1, hk.2]
  have hmove : ∀ s ∈ W₀, ∀ i j k l, k ≠ i → k ≠ j → l ≠ i → l ≠ j → k ≠ l →
      (at' (Function.update (Function.update s k (s i)) l (s j))).col k l = (at' s).col i j := by
    intro s hs i j k l hki hkj hli hlj hkl
    set s' := Function.update (Function.update s k (s i)) l (s j) with hs'
    have hs'W : s' ∈ W₀ := hup _ (hup s hs k _ (hs.1 i)) l _ (hs.1 j)
    have e1 : s' k = s i := by rw [hs', Function.update_of_ne hkl, Function.update_self]
    have e2 : s' l = s j := by rw [hs', Function.update_self]
    have e3 : s' i = s i := by
      rw [hs', Function.update_of_ne hli.symm, Function.update_of_ne hki.symm]
    have e4 : s' j = s j := by
      rw [hs', Function.update_of_ne hlj.symm, Function.update_of_ne hkj.symm]
    have hV' := hWV _ hs'W
    rw [(at' s').congr k i l ((hD s' hV' k i).2 (e1.trans e3.symm)), (at' s').symm,
      (at' s').congr l j i ((hD s' hV' l j).2 (e2.trans e4.symm)), (at' s').symm]
    exact hinv' s' hs'W s hs i j e3 e4
  have hinv2 : ∀ s ∈ W₀, ∀ t ∈ W₀, ∀ i j i' j', s i = t i' → s j = t j' →
      (at' s).col i j = (at' t).col i' j' := by
    intro s hs t ht i j i' j' hi hj
    obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset ({i, j, i', j'} : Finset α)
    obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset ({i, j, i', j', k} : Finset α)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk hl
    rw [← hmove s hs i j k l hk.1 hk.2.1 hl.1 hl.2.1 (Ne.symm hl.2.2.2.2),
      ← hmove t ht i' j' k l hk.2.2.1 hk.2.2.2 hl.2.2.1 hl.2.2.2.1 (Ne.symm hl.2.2.2.2)]
    refine hinv' _ (hup _ (hup s hs k _ (hs.1 i)) l _ (hs.1 j)) _
      (hup _ (hup t ht k _ (ht.1 i')) l _ (ht.1 j')) k l ?_ ?_
    · rw [Function.update_of_ne (Ne.symm hl.2.2.2.2), Function.update_self,
        Function.update_of_ne (Ne.symm hl.2.2.2.2), Function.update_self, hi]
    · rw [Function.update_self, Function.update_self, hj]
  -- the induced colouring of the base has no monochromatic triangle
  obtain ⟨i₀⟩ : Nonempty α := inferInstance
  obtain ⟨i₁, hi₁⟩ := Infinite.exists_notMem_finset ({i₀} : Finset α)
  obtain ⟨i₂, hi₂⟩ := Infinite.exists_notMem_finset ({i₀, i₁} : Finset α)
  have h10 : i₁ ≠ i₀ := by simpa using hi₁
  have h20 : i₂ ≠ i₀ := by intro h; simp [h] at hi₂
  have h21 : i₂ ≠ i₁ := by intro h; simp [h] at hi₂
  let c : W j₀ → W j₀ → ℕ := fun u v =>
    ((at' (Function.update (Function.update s₀ i₀ u.1) i₁ v.1)).col i₀ i₁).getD 0
  obtain ⟨f, hf⟩ := erdosRado c (by
    rintro u v w huv hvw huw ⟨e1, e2⟩
    let s := Function.update (Function.update (Function.update s₀ i₀ u.1) i₁ v.1) i₂ w.1
    have hs : s ∈ W₀ := hup _ (hup _ (hup _ hj₀ _ _ u.2) _ _ v.2) _ _ w.2
    have s0 : s i₀ = u.1 := by
      simp only [s]
      rw [Function.update_of_ne h20.symm, Function.update_of_ne h10.symm, Function.update_self]
    have s1 : s i₁ = v.1 := by
      simp only [s]
      rw [Function.update_of_ne h21.symm, Function.update_self]
    have s2 : s i₂ = w.1 := by simp only [s]; rw [Function.update_self]
    have hcol : ∀ (x y : W j₀) (i j : α), s i = x.1 → s j = y.1 → x ≠ y →
        (at' s).col i j = some (c x y) := by
      intro x y i j hx hy hxy
      have ht : Function.update (Function.update s₀ i₀ x.1) i₁ y.1 ∈ W₀ :=
        hup _ (hup _ hj₀ _ _ x.2) _ _ y.2
      have e := hinv2 s hs _ ht i j i₀ i₁
        (by rw [hx, Function.update_of_ne h10.symm, Function.update_self])
        (by rw [hy, Function.update_self])
      have hnn : (at' s).col i j ≠ none := by
        rw [Ne, hD s (hWV s hs), hx, hy]
        exact fun h => hxy (Subtype.ext h)
      obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.1 hnn
      have : c x y = m := by simp only [c]; rw [← e, hm]; rfl
      rw [hm, this]
    refine (at' s).mono i₀ i₁ i₂ (c u v) ⟨hcol u v _ _ s0 s1 huv, ?_, ?_⟩
    · rw [e2]; exact hcol v w _ _ s1 s2 hvw
    · rw [e1]; exact hcol u w _ _ s0 s2 huw)
  -- every type is realized in the base
  refine hI ?_
  have hreal : ∀ τ : I, ∃ u : W j₀, (at' (Function.update s₀ i₀ u.1)).ty i₀ = τ := by
    intro τ
    obtain ⟨M, hM⟩ := (at' s₀).exists_fresh
    obtain ⟨t, htV, hts, hta⟩ := hE s₀ hs₀ i₀ ((at' s₀).fresh i₀ τ M hM)
      ⟨fun k hk => by simp [Net.fresh, hk], fun k l hk hl => by simp [Net.fresh, hk, hl]⟩
    have htW : t ∈ W₀ := weakSpace_step hd hj₀ htV hts
    refine ⟨⟨t i₀, htW.1 i₀⟩, ?_⟩
    have : Function.update s₀ i₀ (t i₀) = t := by
      funext k
      by_cases hk : k = i₀
      · rw [hk, Function.update_self]
      · rw [Function.update_of_ne hk, hts k hk]
    rw [this, hta]
    simp [Net.fresh]
  choose g hg using hreal
  exact ⟨f ∘ g, hf.comp fun τ τ' hττ => by rw [← hg τ, ← hg τ', hττ]⟩

end Negative

/-! ## The theorem -/

/-- The set of types: more than continuum many. -/
abbrev Ty : Type := Set (Set ℕ × Set (ℕ × ℕ))

theorem no_code : ¬ ∃ f : Ty → Set ℕ × Set (ℕ × ℕ), Function.Injective f :=
  fun ⟨f, hf⟩ => Function.cantor_injective f hf

/-- A countably infinite set of types. -/
def Ty₀ : Set Ty := Set.range fun n : ℕ => ({({n}, ∅)} : Ty)

theorem Ty₀_infinite : Ty₀.Infinite := by
  refine Set.infinite_range_of_injective fun m n hmn => ?_
  have h1 : (({m} : Set ℕ), (∅ : Set (ℕ × ℕ))) = ({n}, ∅) := Set.singleton_injective hmn
  exact Set.singleton_injective (congrArg Prod.fst h1)

instance : Countable Ty₀ := (Set.countable_range _).to_subtype

/-- **Main theorem (pair form).** In every infinite dimension `α` there are an algebra `B` that is not
completely representable on weak units and an elementary substructure of `B` that is. -/
theorem elementary_pair (α : Type) [Infinite α] :
    (sub α Ty₀).IsElementary ∧ CompletelyRepresentable α (SubA α Ty₀) ∧
      ¬ CompletelyRepresentable α (Alg α Ty) := by
  have : Nonempty Ty₀ := Ty₀_infinite.nonempty.to_subtype
  exact ⟨sub_elementary Ty₀_infinite, sub_completelyRepresentable Ty₀_infinite,
    not_completelyRepresentable no_code⟩

/-- **Main theorem.** For every infinite `α`, the class of algebras of dimension `α` that are
completely representable on weak units is not elementary: no first-order theory has exactly these
algebras as its models. -/
theorem not_elementary (α : Type) [Infinite α] :
    ¬ ∃ T : (LCA α).Theory, ∀ (A : Type) [(LCA α).Structure A],
      A ⊨ T ↔ CompletelyRepresentable α A := by
  rintro ⟨T, hT⟩
  obtain ⟨h1, h2, h3⟩ := elementary_pair α
  let S : (LCA α).ElementarySubstructure (Alg α Ty) := ⟨sub α Ty₀, h1⟩
  have hE : SubA α Ty₀ ≅[LCA α] Alg α Ty := S.elementarilyEquivalent
  exact h3 ((hT _).1 (hE.theory_model_iff.1 ((hT _).2 h2)))

/-- The class is not even closed under elementary equivalence. -/
theorem not_closed_under_elementary_equivalence (α : Type) [Infinite α] :
    ∃ (A B : Type) (_ : (LCA α).Structure A) (_ : (LCA α).Structure B),
      (A ≅[LCA α] B) ∧ CompletelyRepresentable α A ∧ ¬ CompletelyRepresentable α B := by
  obtain ⟨h1, h2, h3⟩ := elementary_pair α
  let S : (LCA α).ElementarySubstructure (Alg α Ty) := ⟨sub α Ty₀, h1⟩
  exact ⟨SubA α Ty₀, Alg α Ty, inferInstance, inferInstance, S.elementarilyEquivalent, h2, h3⟩

end WeakUnits
