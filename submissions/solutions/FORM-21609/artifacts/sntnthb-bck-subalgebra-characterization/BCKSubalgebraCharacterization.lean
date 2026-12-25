/-
Complete structural characterization resolving Open Problems 6, 7, 8, 9, and 11
of W. A. Dudek, "Unsolved Problems in BCK-Algebras",
East Asian Math. J. 17 (2001), No. 1, pp. 115-128.

Pure Lean 4 (Init-only, zero external imports, zero custom axioms).
-/

namespace BCKSubalgebraCharacterization

universe u

/-! ## 1. Core Algebraic Definitions (Dudek 2001, Sections 1, 4, 5) -/

/-- A BCK-algebra `(G, op, zero)` satisfying Dudek's axioms (1)-(5). -/
structure BCKAlgebra (G : Type u) where
  op : G → G → G
  zero : G
  ax1 : ∀ x y z : G, op (op (op x y) (op x z)) (op z y) = zero
  ax2 : ∀ x y : G, op (op x (op x y)) y = zero
  ax3 : ∀ x : G, op x x = zero
  ax4 : ∀ x : G, op zero x = zero
  ax5 : ∀ x y : G, op x y = zero → op y x = zero → x = y

/-- A BCC-algebra `(G, op, zero)` satisfying Dudek's axioms (15), (3), (4), (5). -/
structure BCCAlgebra (G : Type u) where
  op : G → G → G
  zero : G
  ax15 : ∀ x y z : G, op (op (op x y) (op z y)) (op x z) = zero
  ax3 : ∀ x : G, op x x = zero
  ax4 : ∀ x : G, op zero x = zero
  ax5 : ∀ x y : G, op x y = zero → op y x = zero → x = y

/-- A bounded BCK-algebra with greatest element `one`. -/
structure BoundedBCKAlgebra (G : Type u) extends BCKAlgebra G where
  one : G
  le_one : ∀ x : G, op x one = zero

/-- A subset `S` of `G` is a subalgebra if it is closed under `op`. -/
def IsSubalgebra {G : Type u} (op : G → G → G) (S : G → Prop) : Prop :=
  ∀ x y : G, S x → S y → S (op x y)

/-- Every subset containing `zero` is a subalgebra. -/
def EveryZeroSubsetIsSubalgebra {G : Type u} (op : G → G → G) (zero : G) : Prop :=
  ∀ S : G → Prop, S zero → IsSubalgebra op S

/-- Every subset containing `zero` and `one` is a subalgebra. -/
def EveryExtremalSubsetIsSubalgebra {G : Type u} (op : G → G → G) (zero one : G) : Prop :=
  ∀ S : G → Prop, S zero → S one → IsSubalgebra op S

/-- A subset `I` of `G` is a BCK-ideal (Dudek 2001, p. 116). -/
def IsIdeal {G : Type u} (op : G → G → G) (zero : G) (I : G → Prop) : Prop :=
  I zero ∧ ∀ x y : G, I y → I (op x y) → I x

/-- Every subset containing `zero` is an ideal. -/
def EveryZeroSubsetIsIdeal {G : Type u} (op : G → G → G) (zero : G) : Prop :=
  ∀ I : G → Prop, I zero → IsIdeal op zero I

/-- A partially ordered set with least element `zero`. -/
structure PointedPoset (G : Type u) where
  le : G → G → Prop
  zero : G
  le_refl : ∀ x : G, le x x
  le_antisymm : ∀ x y : G, le x y → le y x → x = y
  le_trans : ∀ x y z : G, le x y → le y z → le x z
  zero_le : ∀ x : G, le zero x

/-- A bounded partially ordered set with least element `zero` and greatest element `one`. -/
structure BoundedPoset (G : Type u) extends PointedPoset G where
  one : G
  le_one : ∀ x : G, le x one

/--
An isolated covering matching `R` on a pointed poset `P`:
every pair `(x, y)` in `R` satisfies `0 < y < x`, `y` is the unique maximal
element strictly below `x` (upper isolation), `x` is the unique minimal
element strictly above `y` (lower isolation), and `R` has no 2-step chain.
-/
structure IsIsolatedCoveringMatching {G : Type u} (P : PointedPoset G)
    (R : G → G → Prop) : Prop where
  pos_and_lt : ∀ x y : G, R x y → y ≠ P.zero ∧ y ≠ x ∧ P.le y x
  upper_iso : ∀ x y z : G, R x y → P.le z x → z ≠ x → P.le z y
  lower_iso : ∀ x y z : G, R x y → P.le y z → y ≠ z → P.le x z
  no_chain : ∀ x y z : G, R x y → R y z → False

/-- Relational specification of the operation determined by `(P, R)`. -/
structure IsMatchingOp {G : Type u} (P : PointedPoset G)
    (R : G → G → Prop) (op : G → G → G) : Prop where
  of_le : ∀ x y : G, P.le x y → op x y = P.zero
  of_R : ∀ x y : G, R x y → op x y = y
  of_else : ∀ x y : G, ¬ P.le x y → ¬ R x y → op x y = x

/-! ## 2. Basic Properties of BCK-Algebras and Isolated Covering Matchings -/

theorem bck_op_zero {G : Type u} (A : BCKAlgebra G) (x : G) : A.op x A.zero = x := by
  have h1 : A.op (A.op x A.zero) x = A.zero := by
    have h := A.ax2 x x
    rw [A.ax3 x] at h
    exact h
  have h2 : A.op x (A.op x A.zero) = A.zero :=
    A.ax5 _ _ (A.ax2 x A.zero) (A.ax4 _)
  exact A.ax5 _ _ h1 h2

theorem bck_le_trans {G : Type u} (A : BCKAlgebra G) {x y z : G}
    (hxy : A.op x y = A.zero) (hyz : A.op y z = A.zero) : A.op x z = A.zero := by
  have h := A.ax1 x z y
  rw [hxy, hyz, bck_op_zero, bck_op_zero] at h
  exact h

theorem bck_op_le_left {G : Type u} (A : BCKAlgebra G) (x y : G) :
    A.op (A.op x y) x = A.zero := by
  have h1 : A.op (A.op x y) (A.op x A.zero) = A.zero := by
    have h := A.ax1 x y A.zero
    rw [A.ax4 y, bck_op_zero] at h
    exact h
  rw [bck_op_zero] at h1
  exact h1

def bck_to_bcc {G : Type u} (A : BCKAlgebra G) : BCCAlgebra G where
  op := A.op
  zero := A.zero
  ax15 := fun x y z => by
    have hle_antitone : ∀ a b c : G, A.op a b = A.zero → A.op (A.op c b) (A.op c a) = A.zero := by
      intro a b c hab
      have h := A.ax1 c b a
      rw [hab, bck_op_zero] at h
      exact h
    have hexch_le : ∀ a b c : G, A.op (A.op (A.op a b) c) (A.op (A.op a c) b) = A.zero := by
      intro a b c
      have s1 : A.op (A.op (A.op a b) c) (A.op (A.op a b) (A.op a (A.op a c))) = A.zero :=
        hle_antitone _ _ (A.op a b) (A.ax2 a c)
      have s2 : A.op (A.op (A.op a b) (A.op a (A.op a c))) (A.op (A.op a c) b) = A.zero :=
        A.ax1 a b (A.op a c)
      exact bck_le_trans A s1 s2
    have hexch : ∀ a b c : G, A.op (A.op a b) c = A.op (A.op a c) b := by
      intro a b c
      exact A.ax5 _ _ (hexch_le a b c) (hexch_le a c b)
    rw [hexch (A.op x y) (A.op z y) (A.op x z)]
    exact A.ax1 x y z
  ax3 := A.ax3
  ax4 := A.ax4
  ax5 := A.ax5

theorem isolated_matching_unique_right {G : Type u} {P : PointedPoset G} {R : G → G → Prop}
    (hR : IsIsolatedCoveringMatching P R) {x y1 y2 : G}
    (h1 : R x y1) (h2 : R x y2) : y1 = y2 := by
  have ⟨_, hy1ne, hy1le⟩ := hR.pos_and_lt x y1 h1
  have ⟨_, hy2ne, hy2le⟩ := hR.pos_and_lt x y2 h2
  exact P.le_antisymm y1 y2 (hR.upper_iso x y2 y1 h2 hy1le hy1ne)
    (hR.upper_iso x y1 y2 h1 hy2le hy2ne)

theorem isolated_matching_unique_left {G : Type u} {P : PointedPoset G} {R : G → G → Prop}
    (hR : IsIsolatedCoveringMatching P R) {x1 x2 y : G}
    (h1 : R x1 y) (h2 : R x2 y) : x1 = x2 := by
  have ⟨_, hx1ne, hx1le⟩ := hR.pos_and_lt x1 y h1
  have ⟨_, hx2ne, hx2le⟩ := hR.pos_and_lt x2 y h2
  exact P.le_antisymm x1 x2 (hR.lower_iso x1 y x2 h1 hx2le hx2ne)
    (hR.lower_iso x2 y x1 h2 hx1le hx1ne)

/-- Distinct pairs in an isolated covering matching are vertex-disjoint. -/
theorem isolated_matching_vertex_disjoint {G : Type u} {P : PointedPoset G} {R : G → G → Prop}
    (hR : IsIsolatedCoveringMatching P R) {x1 y1 x2 y2 : G}
    (h1 : R x1 y1) (h2 : R x2 y2) (hne : x1 ≠ x2 ∨ y1 ≠ y2) :
    x1 ≠ x2 ∧ x1 ≠ y2 ∧ y1 ≠ x2 ∧ y1 ≠ y2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    subst h
    have hy := isolated_matching_unique_right hR h1 h2
    cases hne with
    | inl hx => exact hx rfl
    | inr hy' => exact hy' hy
  · intro h
    subst h
    exact hR.no_chain x2 x1 y1 h2 h1
  · intro h
    subst h
    exact hR.no_chain x1 y1 y2 h1 h2
  · intro h
    subst h
    have hx := isolated_matching_unique_left hR h1 h2
    cases hne with
    | inl hx' => exact hx' hx
    | inr hy => exact hy rfl

/-! ## 3. Theorem 1: Universal Disjunction Equivalence -/

theorem everyZeroSubsetIsSubalgebra_iff_op_mem {G : Type u} (op : G → G → G) (zero : G) :
    EveryZeroSubsetIsSubalgebra op zero ↔
      ∀ x y : G, op x y = zero ∨ op x y = x ∨ op x y = y := by
  constructor
  · intro h x y
    let S : G → Prop := fun w => w = zero ∨ w = x ∨ w = y
    exact h S (Or.inl rfl) x y (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
  · intro h S h0 x y hx hy
    rcases h x y with heq | heq | heq
    · rw [heq]; exact h0
    · rw [heq]; exact hx
    · rw [heq]; exact hy

/-! ## 4. Theorem 2: Sufficiency (Isolated Covering Matching -> BCK-Algebra) -/

/-- Classical binary operation determined by a pointed poset `P` and matching `R`. -/
noncomputable def matchingOp {G : Type u} (P : PointedPoset G) (R : G → G → Prop)
    (x y : G) : G :=
  @ite G (P.le x y) (Classical.propDecidable _) P.zero
    (@ite G (R x y) (Classical.propDecidable _) y x)

theorem matchingOp_spec {G : Type u} (P : PointedPoset G) (R : G → G → Prop)
    (hR : IsIsolatedCoveringMatching P R) :
    IsMatchingOp P R (matchingOp P R) where
  of_le := fun x y hle => by
    unfold matchingOp
    cases Classical.propDecidable (P.le x y) with
    | isTrue _ => rfl
    | isFalse h => exact False.elim (h hle)
  of_R := fun x y hr => by
    unfold matchingOp
    have ⟨_, hne, hlt⟩ := hR.pos_and_lt x y hr
    have hnle : ¬ P.le x y := fun hle => hne (P.le_antisymm y x hlt hle)
    cases Classical.propDecidable (P.le x y) with
    | isTrue h => exact False.elim (hnle h)
    | isFalse _ =>
      cases Classical.propDecidable (R x y) with
      | isTrue _ => rfl
      | isFalse h => exact False.elim (h hr)
  of_else := fun x y hnle hnr => by
    unfold matchingOp
    cases Classical.propDecidable (P.le x y) with
    | isTrue h => exact False.elim (hnle h)
    | isFalse _ =>
      cases Classical.propDecidable (R x y) with
      | isTrue h => exact False.elim (hnr h)
      | isFalse _ => rfl

/-- Any operation matching `(P, R)` gives a BCK-algebra in which every 0-subset is a subalgebra. -/
theorem bck_of_matchingOp {G : Type u} (P : PointedPoset G) (R : G → G → Prop)
    (op : G → G → G) (hR : IsIsolatedCoveringMatching P R) (hop : IsMatchingOp P R op) :
    ∃ A : BCKAlgebra G,
      A.op = op ∧ A.zero = P.zero ∧
      EveryZeroSubsetIsSubalgebra A.op A.zero ∧
      (∀ x y : G, A.op x y = A.zero ↔ P.le x y) ∧
      (∀ x y : G, R x y ↔ ¬ P.le x y ∧ A.op x y = y) := by
  have hop_zero_iff : ∀ x y : G, op x y = P.zero ↔ P.le x y := by
    intro x y
    constructor
    · intro h
      by_cases hle : P.le x y
      · exact hle
      · by_cases hr : R x y
        · have hy0 := (hR.pos_and_lt x y hr).1
          rw [hop.of_R x y hr] at h
          exact False.elim (hy0 h)
        · rw [hop.of_else x y hle hr] at h
          rw [h]
          exact P.zero_le y
    · exact hop.of_le x y
  have hop_x_zero : ∀ x : G, op x P.zero = x := by
    intro x
    by_cases hx : x = P.zero
    · rw [hx]; exact hop.of_le P.zero P.zero (P.le_refl P.zero)
    · have hnle : ¬ P.le x P.zero := fun h => hx (P.le_antisymm x P.zero h (P.zero_le x))
      have hnr : ¬ R x P.zero := fun hr => (hR.pos_and_lt x P.zero hr).1 rfl
      exact hop.of_else x P.zero hnle hnr
  have hax1 : ∀ x y z : G, op (op (op x y) (op x z)) (op z y) = P.zero := by
    intro x y z
    rw [hop_zero_iff]
    by_cases hxy : P.le x y
    · rw [hop.of_le x y hxy, hop.of_le P.zero (op x z) (P.zero_le _)]
      exact P.zero_le _
    · by_cases hxz : P.le x z
      · rw [hop.of_le x z hxz, hop_x_zero]
        have hnzy : ¬ P.le z y := fun hzy => hxy (P.le_trans x z y hxz hzy)
        by_cases heq : x = z
        · subst heq; exact P.le_refl _
        · have hnrzy : ¬ R z y := fun hr => hxy (hR.upper_iso z y x hr hxz heq)
          rw [hop.of_else z y hnzy hnrzy]
          by_cases hrxy : R x y
          · rw [hop.of_R x y hrxy]
            exact P.le_trans y x z (hR.pos_and_lt x y hrxy).2.2 hxz
          · rw [hop.of_else x y hxy hrxy]
            exact hxz
      · by_cases hrxy : R x y
        · by_cases hrxz : R x z
          · have hyz : y = z := isolated_matching_unique_right hR hrxy hrxz
            subst hyz
            rw [hop.of_R x y hrxy, hop.of_le y y (P.le_refl y)]
            exact P.zero_le _
          · rw [hop.of_R x y hrxy, hop.of_else x z hxz hrxz]
            have hyx : P.le y x := (hR.pos_and_lt x y hrxy).2.2
            rw [hop.of_le y x hyx]
            exact P.zero_le _
        · by_cases hrxz : R x z
          · rw [hop.of_else x y hxy hrxy, hop.of_R x z hrxz, hop.of_R x z hrxz]
            have hnzy : ¬ P.le z y := by
              intro hzy
              by_cases hzy_eq : z = y
              · subst hzy_eq; exact hrxy hrxz
              · exact hxy (hR.lower_iso x z y hrxz hzy hzy_eq)
            have hnrzy : ¬ R z y := fun hrzy => hR.no_chain x z y hrxz hrzy
            rw [hop.of_else z y hnzy hnrzy]
            exact P.le_refl z
          · rw [hop.of_else x y hxy hrxy, hop.of_else x z hxz hrxz, hop.of_le x x (P.le_refl x)]
            exact P.zero_le _
  have hax2 : ∀ x y : G, op (op x (op x y)) y = P.zero := by
    intro x y
    rw [hop_zero_iff]
    by_cases hxy : P.le x y
    · rw [hop.of_le x y hxy, hop_x_zero]; exact hxy
    · by_cases hr : R x y
      · rw [hop.of_R x y hr, hop.of_R x y hr]; exact P.le_refl y
      · rw [hop.of_else x y hxy hr, hop.of_le x x (P.le_refl x)]; exact P.zero_le y
  let A : BCKAlgebra G := {
    op := op
    zero := P.zero
    ax1 := hax1
    ax2 := hax2
    ax3 := fun x => hop.of_le x x (P.le_refl x)
    ax4 := fun x => hop.of_le P.zero x (P.zero_le x)
    ax5 := fun x y h1 h2 => P.le_antisymm x y ((hop_zero_iff x y).mp h1) ((hop_zero_iff y x).mp h2)
  }
  refine ⟨A, rfl, rfl, ?_, hop_zero_iff, ?_⟩
  · rw [everyZeroSubsetIsSubalgebra_iff_op_mem]
    intro x y
    by_cases hxy : P.le x y
    · exact Or.inl (hop.of_le x y hxy)
    · by_cases hr : R x y
      · exact Or.inr (Or.inr (hop.of_R x y hr))
      · exact Or.inr (Or.inl (hop.of_else x y hxy hr))
  · intro x y
    constructor
    · intro hr
      have ⟨_, hne, hlt⟩ := hR.pos_and_lt x y hr
      exact ⟨fun hle => hne (P.le_antisymm y x hlt hle), hop.of_R x y hr⟩
    · intro ⟨hnle, hxy⟩
      by_cases hr : R x y
      · exact hr
      · dsimp only [A] at hxy
        rw [hop.of_else x y hnle hr] at hxy
        exact False.elim (hnle (hxy ▸ P.le_refl y))

/-! ## 5. Theorem 3: Necessity + Dudek Proposition 5.1 (BCC -> Matching -> BCK) -/

/--
In any BCC-algebra where every subset containing `0` is a subalgebra:
the natural order forms a `PointedPoset`, `R x y := op x y ≠ 0 ∧ op x y = y`
is an isolated covering matching, `op` is the matching operation of `(P, R)`,
and hence the algebra is automatically a BCK-algebra (proving Dudek's Prop. 5.1).
-/
theorem matching_and_bck_of_bcc_everyZeroSubsetIsSubalgebra {G : Type u}
    (B : BCCAlgebra G) (hsub : EveryZeroSubsetIsSubalgebra B.op B.zero) :
    ∃ (P : PointedPoset G) (R : G → G → Prop),
      P.zero = B.zero ∧
      (∀ x y : G, P.le x y ↔ B.op x y = B.zero) ∧
      IsIsolatedCoveringMatching P R ∧
      IsMatchingOp P R B.op := by
  have hmem : ∀ x y : G, B.op x y = B.zero ∨ B.op x y = x ∨ B.op x y = y :=
    (everyZeroSubsetIsSubalgebra_iff_op_mem B.op B.zero).mp hsub
  have hop_zero : ∀ x : G, B.op x B.zero = x := by
    intro x
    rcases hmem x B.zero with h | h | h
    · have hx0 : x = B.zero := B.ax5 x B.zero h (B.ax4 x)
      rw [h, hx0]
    · exact h
    · have hx0 : x = B.zero := B.ax5 x B.zero h (B.ax4 x)
      rw [h, hx0]
  have hle_trans : ∀ x y z : G, B.op x y = B.zero → B.op y z = B.zero → B.op x z = B.zero := by
    intro x y z hxy hyz
    have h := B.ax15 x z y
    rw [hyz, hxy, hop_zero, hop_zero] at h
    exact h
  have hmono_left : ∀ a b c : G, B.op a c = B.zero → B.op (B.op a b) (B.op c b) = B.zero := by
    intro a b c hac
    have h := B.ax15 a b c
    rw [hac, hop_zero] at h
    exact h
  have hanti_right : ∀ x y z : G, B.op y z = B.zero → B.op (B.op x z) (B.op x y) = B.zero := by
    intro x y z hyz
    have h := B.ax15 x z y
    rw [hyz, hop_zero] at h
    exact h
  have hop_le_left : ∀ x y : G, B.op (B.op x y) x = B.zero := by
    intro x y
    have h := B.ax15 x y B.zero
    rw [B.ax4 y, hop_zero, hop_zero] at h
    exact h
  let P : PointedPoset G := {
    le := fun x y => B.op x y = B.zero
    zero := B.zero
    le_refl := B.ax3
    le_antisymm := B.ax5
    le_trans := hle_trans
    zero_le := B.ax4
  }
  let R : G → G → Prop := fun x y => B.op x y ≠ B.zero ∧ B.op x y = y
  have hpos_lt : ∀ x y : G, R x y → y ≠ P.zero ∧ y ≠ x ∧ P.le y x := by
    intro x y ⟨hne0, hxy⟩
    refine ⟨?_, ?_, ?_⟩
    · intro hy0; exact hne0 (hxy.trans hy0)
    · intro hyx; exact hne0 (hyx ▸ B.ax3 x)
    · have h := hop_le_left x y
      rw [hxy] at h
      exact h
  have hlower_iso : ∀ x y z : G, R x y → P.le y z → y ≠ z → P.le x z := by
    intro x y z hr hyz hyz_ne
    have hxz_le_y : B.op (B.op x z) y = B.zero := by
      have h := hanti_right x y z hyz
      rw [hr.2] at h
      exact h
    rcases hmem x z with h | h | h
    · exact h
    · rw [h] at hxz_le_y
      exact False.elim (hr.1 hxz_le_y)
    · rw [h] at hxz_le_y
      exact False.elim (hyz_ne (B.ax5 y z hyz hxz_le_y))
  have hupper_iso : ∀ x y z : G, R x y → P.le z x → z ≠ x → P.le z y := by
    intro x y z hr hzx hzx_ne
    have hzy_le_y : B.op (B.op z y) y = B.zero := by
      have h := hmono_left z y x hzx
      rw [hr.2] at h
      exact h
    rcases hmem z y with h | h | h
    · exact h
    · rw [h] at hzy_le_y
      exact hzy_le_y
    · have hyz : P.le y z := by
        have h' := hop_le_left z y
        rw [h] at h'
        exact h'
      by_cases hyz_eq : y = z
      · rw [hyz_eq]; exact B.ax3 z
      · have hxz : P.le x z := hlower_iso x y z hr hyz hyz_eq
        exact False.elim (hzx_ne (B.ax5 z x hzx hxz))
  have hno_chain : ∀ x y z : G, R x y → R y z → False := by
    intro x y z hrxy hryz
    have ⟨_, hzy_ne, hzy_le⟩ := hpos_lt y z hryz
    have ⟨_, hyx_ne, hyx_le⟩ := hpos_lt x y hrxy
    have hzx_le : P.le z x := hle_trans z y x hzy_le hyx_le
    have h1 := B.ax15 x y z
    rw [hrxy.2, hzy_le, hop_zero] at h1
    have h2 := B.ax15 x z y
    rw [hryz.2, hrxy.2] at h2
    rcases hmem x z with h | h | h
    · have hxz_eq : z = x := B.ax5 z x hzx_le h
      have hyx_eq : y = x := B.ax5 y x hyx_le (hxz_eq ▸ hzy_le)
      exact hyx_ne hyx_eq
    · rw [h, h] at h2
      exact hrxy.1 h2
    · rw [h] at h1
      exact hzy_ne (B.ax5 z y hzy_le h1)
  have hR : IsIsolatedCoveringMatching P R := {
    pos_and_lt := hpos_lt
    upper_iso := hupper_iso
    lower_iso := hlower_iso
    no_chain := hno_chain
  }
  have hop : IsMatchingOp P R B.op := {
    of_le := fun _ _ h => h
    of_R := fun _ _ hr => hr.2
    of_else := fun x y hnle hnr => by
      rcases hmem x y with h | h | h
      · exact False.elim (hnle h)
      · exact h
      · exact False.elim (hnr ⟨hnle, h⟩)
  }
  exact ⟨P, R, rfl, fun _ _ => Iff.rfl, hR, hop⟩

/-! ## 6. Resolution of Problem 7 (Subalgebra Part) and Dudek Prop. 5.1 -/

/--
**Problem 7 (Subalgebra Part):**
An algebra `(G, op, zero)` of type `(2, 0)` is a BCK-algebra in which every subset
containing `0` is a subalgebra if and only if it arises from a pointed poset
`(G, ≤, 0)` and an isolated covering matching `R`.
-/
theorem problem7_subalgebra_iff {G : Type u} (op : G → G → G) (zero : G) :
    (∃ A : BCKAlgebra G, A.op = op ∧ A.zero = zero ∧ EveryZeroSubsetIsSubalgebra A.op A.zero) ↔
    (∃ (P : PointedPoset G) (R : G → G → Prop),
      P.zero = zero ∧ IsIsolatedCoveringMatching P R ∧ IsMatchingOp P R op) := by
  constructor
  · rintro ⟨A, rfl, rfl, hsub⟩
    obtain ⟨P, R, h0, _, hR, hop⟩ :=
      matching_and_bck_of_bcc_everyZeroSubsetIsSubalgebra (bck_to_bcc A) hsub
    exact ⟨P, R, h0, hR, hop⟩
  · rintro ⟨P, R, rfl, hR, hop⟩
    obtain ⟨A, hop_eq, h0_eq, hsub, _, _⟩ := bck_of_matchingOp P R op hR hop
    exact ⟨A, hop_eq, h0_eq, hsub⟩

/-- Dudek's Proposition 5.1 (BCC-algebras with all 0-subsets subalgebras collapse to BCK). -/
theorem bcc_everyZeroSubsetIsSubalgebra_iff_bck {G : Type u} (op : G → G → G) (zero : G) :
    (∃ B : BCCAlgebra G, B.op = op ∧ B.zero = zero ∧ EveryZeroSubsetIsSubalgebra B.op B.zero) ↔
    (∃ A : BCKAlgebra G, A.op = op ∧ A.zero = zero ∧ EveryZeroSubsetIsSubalgebra A.op A.zero) := by
  constructor
  · rintro ⟨B, rfl, rfl, hsub⟩
    obtain ⟨P, R, h0, _, hR, hop⟩ := matching_and_bck_of_bcc_everyZeroSubsetIsSubalgebra B hsub
    exact (problem7_subalgebra_iff B.op B.zero).mpr ⟨P, R, h0, hR, hop⟩
  · rintro ⟨A, rfl, rfl, hsub⟩
    exact ⟨bck_to_bcc A, rfl, rfl, hsub⟩

/-! ## 7. Resolution of Problem 7 (Ideal Part) -/

/--
**Problem 7 (Ideal Part):**
In a BCK-algebra `A`, every subset containing `0` is an ideal if and only if
`A` is the flat (discrete-order) implicative BCK-algebra, i.e.
`x * y = 0` when `x = y` and `x * y = x` when `x ≠ y`.
-/
theorem problem7_ideal_iff {G : Type u} (A : BCKAlgebra G) :
    EveryZeroSubsetIsIdeal A.op A.zero ↔
      ∀ x y : G, (x = y → A.op x y = A.zero) ∧ (x ≠ y → A.op x y = x) := by
  constructor
  · intro hideal x y
    refine ⟨fun h => h ▸ A.ax3 x, fun hne => ?_⟩
    by_cases hx0 : x = A.zero
    · rw [hx0]; exact A.ax4 y
    · let I : G → Prop := fun w => w = A.zero ∨ w = y
      have hI : IsIdeal A.op A.zero I := hideal I (Or.inl rfl)
      have hxy_le_x : A.op (A.op x y) x = A.zero := bck_op_le_left A x y
      have hxx_in_I : I (A.op x (A.op x y)) :=
        hI.2 (A.op x (A.op x y)) y (Or.inr rfl) (Or.inl (A.ax2 x y))
      cases hxx_in_I with
      | inl h0 =>
        exact (A.ax5 x (A.op x y) h0 hxy_le_x).symm
      | inr hy =>
        let M : G → Prop := fun w => w = A.zero ∨ w = A.op x y ∨ w = y
        have hM : IsIdeal A.op A.zero M := hideal M (Or.inl rfl)
        have hx_in_M : M x := hM.2 x (A.op x y) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr hy))
        rcases hx_in_M with h0 | heq | heq
        · exact False.elim (hx0 h0)
        · exact heq.symm
        · exact False.elim (hne heq)
  · intro h I h0
    refine ⟨h0, fun x y hy hxy => ?_⟩
    by_cases hEq : x = y
    · rw [hEq]; exact hy
    · rw [(h x y).2 hEq] at hxy; exact hxy

/-- Every subset containing `0` is an ideal iff every 0-subset is a subalgebra and A is implicative. -/
theorem problem7_ideal_iff_implicative_subalgebra {G : Type u} (A : BCKAlgebra G) :
    EveryZeroSubsetIsIdeal A.op A.zero ↔
      EveryZeroSubsetIsSubalgebra A.op A.zero ∧ (∀ x y : G, A.op x (A.op y x) = x) := by
  rw [problem7_ideal_iff A]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rw [everyZeroSubsetIsSubalgebra_iff_op_mem]
      intro x y
      by_cases hEq : x = y
      · exact Or.inl ((h x y).1 hEq)
      · exact Or.inr (Or.inl ((h x y).2 hEq))
    · intro x y
      by_cases hEq : y = x
      · rw [hEq, A.ax3, bck_op_zero]
      · rw [(h y x).2 hEq]
        exact (h x y).2 (fun hxy => hEq hxy.symm)
  · intro ⟨hsub, himpl⟩ x y
    refine ⟨fun h => h ▸ A.ax3 x, fun hne => ?_⟩
    have hmem := (everyZeroSubsetIsSubalgebra_iff_op_mem A.op A.zero).mp hsub x y
    rcases hmem with h0 | hx | hy
    · have hyx := (everyZeroSubsetIsSubalgebra_iff_op_mem A.op A.zero).mp hsub y x
      rcases hyx with h0' | hy' | hx'
      · exact False.elim (hne (A.ax5 x y h0 h0'))
      · have hx0 : x = A.zero := by
          have := himpl x y
          rw [hy', h0] at this
          exact this.symm
        rw [hx0, A.ax4]
      · have hx0 : x = A.zero := by
          have := himpl x y
          rw [hx', A.ax3] at this
          exact this.symm
        rw [hx0, A.ax4]
    · exact hx
    · have hy0 : y = A.zero := by
        have := himpl y x
        rw [hy, A.ax3] at this
        exact this.symm
      rw [hy0, bck_op_zero]

/-! ## 8. Resolution of Problem 8 (Bounded BCK-Algebras) -/

/--
**Problem 8 (Complete Resolution):**
In any bounded BCK-algebra, every subset containing `0` and `1` is a subalgebra
if and only if every subset containing `0` is a subalgebra.
-/
theorem problem8_bounded_collapse {G : Type u} (A : BoundedBCKAlgebra G) :
    EveryExtremalSubsetIsSubalgebra A.op A.zero A.one ↔
      EveryZeroSubsetIsSubalgebra A.op A.zero := by
  constructor
  · intro hext
    rw [everyZeroSubsetIsSubalgebra_iff_op_mem]
    intro x y
    let S : G → Prop := fun w => w = A.zero ∨ w = A.one ∨ w = x ∨ w = y
    rcases hext S (Or.inl rfl) (Or.inr (Or.inl rfl)) x y
        (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl))) with h | h | h | h
    · exact Or.inl h
    · have h1x : A.op A.one x = A.zero := h ▸ bck_op_le_left A.toBCKAlgebra x y
      have hx1 : x = A.one := A.ax5 x A.one (A.le_one x) h1x
      exact Or.inr (Or.inl (h.trans hx1.symm))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · intro hzero S h0 _
    exact hzero S h0

theorem problem8_bounded_iff {G : Type u} (op : G → G → G) (zero one : G) :
    (∃ A : BoundedBCKAlgebra G, A.op = op ∧ A.zero = zero ∧ A.one = one ∧
      EveryExtremalSubsetIsSubalgebra A.op A.zero A.one) ↔
    (∃ (P : BoundedPoset G) (R : G → G → Prop),
      P.zero = zero ∧ P.one = one ∧
      IsIsolatedCoveringMatching P.toPointedPoset R ∧
      IsMatchingOp P.toPointedPoset R op) := by
  constructor
  · rintro ⟨A, rfl, rfl, rfl, hext⟩
    have hsub := (problem8_bounded_collapse A).mp hext
    obtain ⟨P, R, h0, hle, hR, hop⟩ :=
      matching_and_bck_of_bcc_everyZeroSubsetIsSubalgebra (bck_to_bcc A.toBCKAlgebra) hsub
    let BP : BoundedPoset G := {
      toPointedPoset := P
      one := A.one
      le_one := fun x => (hle x A.one).mpr (A.le_one x)
    }
    exact ⟨BP, R, h0, rfl, hR, hop⟩
  · rintro ⟨BP, R, rfl, rfl, hR, hop⟩
    obtain ⟨A, hop_eq, h0_eq, hsub, hle, _⟩ :=
      bck_of_matchingOp BP.toPointedPoset R op hR hop
    let BA : BoundedBCKAlgebra G := {
      toBCKAlgebra := A
      one := BP.one
      le_one := fun x => (hle x BP.one).mpr (BP.le_one x)
    }
    have hext : EveryExtremalSubsetIsSubalgebra BA.op BA.zero BA.one :=
      (problem8_bounded_collapse BA).mpr hsub
    exact ⟨BA, hop_eq, h0_eq, rfl, hext⟩

/-! ## 9. Resolution of Problems 6, 9, and 11 (Finite Counting Bridge on `Fin n`) -/

/-- Exact cardinality of a decidable subset of `Fin n`. -/
def finCard {n : Nat} (S : Fin n → Prop) [DecidablePred S] : Nat :=
  (List.finRange n).countP (fun x => decide (S x))

private theorem countP_mem_nodup {α : Type u} [DecidableEq α] :
    ∀ (l L : List α), l.Nodup → L.Nodup → (∀ x, x ∈ L → x ∈ l) →
      l.countP (fun x => decide (x ∈ L)) = L.length := by
  intro l
  induction l with
  | nil =>
    intro L _ _ hsub
    cases L with
    | nil => rfl
    | cons a t => exact False.elim (List.not_mem_nil (hsub a List.mem_cons_self))
  | cons a t ih =>
    intro L hl hL hsub
    have ha_not_t : a ∉ t := (List.nodup_cons.mp hl).1
    have ht_nodup : t.Nodup := (List.nodup_cons.mp hl).2
    rw [List.countP_cons]
    by_cases haL : a ∈ L
    · have hdec : decide (a ∈ L) = true := decide_eq_true haL
      rw [hdec]
      let L' := L.erase a
      have hL'_nodup : L'.Nodup := List.Nodup.erase a hL
      have hL'_sub : ∀ x, x ∈ L' → x ∈ t := by
        intro x hx
        have hxne : x ≠ a := fun h => by
          subst h
          exact (List.Nodup.not_mem_erase hL) hx
        have hxL : x ∈ L := List.mem_of_mem_erase hx
        rcases List.mem_cons.mp (hsub x hxL) with h | h
        · exact False.elim (hxne h)
        · exact h
      have hsame : ∀ x, x ∈ t → decide (x ∈ L) = decide (x ∈ L') := by
        intro x hxt
        have hxne : x ≠ a := fun h => ha_not_t (h ▸ hxt)
        by_cases hxL : x ∈ L
        · have hxL' : x ∈ L' := (List.mem_erase_of_ne hxne).mpr hxL
          rw [decide_eq_true hxL, decide_eq_true hxL']
        · have hnxL' : x ∉ L' := fun h => hxL (List.mem_of_mem_erase h)
          rw [decide_eq_false hxL, decide_eq_false hnxL']
      have hcount_eq : t.countP (fun x => decide (x ∈ L)) = t.countP (fun x => decide (x ∈ L')) := by
        clear ih hL'_nodup hL'_sub hL hl ha_not_t ht_nodup hsub haL hdec
        induction t with
        | nil => rfl
        | cons b u ihu =>
          rw [List.countP_cons, List.countP_cons, hsame b List.mem_cons_self]
          rw [ihu (fun x hx => hsame x (List.mem_cons_of_mem b hx))]
      rw [hcount_eq, ih L' ht_nodup hL'_nodup hL'_sub]
      have hlen : L'.length + 1 = L.length := by
        have h : L'.length = L.length - 1 := List.length_erase_of_mem haL
        have hpos : 0 < L.length := List.length_pos_of_mem haL
        omega
      simpa using hlen
    · have hdec : decide (a ∈ L) = false := decide_eq_false haL
      rw [hdec]
      have hL_sub : ∀ x, x ∈ L → x ∈ t := by
        intro x hxL
        rcases List.mem_cons.mp (hsub x hxL) with h | h
        · exact False.elim (haL (h ▸ hxL))
        · exact h
      simpa using ih L ht_nodup hL hL_sub

private theorem finCard_of_nodup_list {n : Nat} (L : List (Fin n)) (hL : L.Nodup) :
    finCard (fun x => x ∈ L) = L.length :=
  countP_mem_nodup (List.finRange n) L (List.nodup_finRange n) hL (fun x _ => List.mem_finRange x)

/--
**Problems 6 & 11 (Finite Counting Characterization):**
In any finite BCC-algebra (in particular any finite BCK-algebra) of order `n ≥ 2` on `Fin n`,
having every subset of size `i` containing `0` be a subalgebra for all `2 ≤ i ≤ n`
(equivalently `N(i) = C(n-1, i-1)` for all `i = 2, ..., n`) holds if and only if
every subset containing `0` is a subalgebra, and hence if and only if it is a BCK-algebra
arising from a pointed poset on `Fin n` and an isolated covering matching `R`.
-/
theorem problem6_problem11_finite_iff {n : Nat} (_hn : n ≥ 2) (B : BCCAlgebra (Fin n)) :
    (∀ (i : Nat), 2 ≤ i → i ≤ n →
      ∀ (S : Fin n → Prop) [DecidablePred S], S B.zero → finCard S = i → IsSubalgebra B.op S) ↔
    (∃ (P : PointedPoset (Fin n)) (R : Fin n → Fin n → Prop),
      P.zero = B.zero ∧ IsIsolatedCoveringMatching P R ∧ IsMatchingOp P R B.op) := by
  have hbridge :
      (∀ (i : Nat), 2 ≤ i → i ≤ n →
        ∀ (S : Fin n → Prop) [DecidablePred S], S B.zero → finCard S = i → IsSubalgebra B.op S) ↔
      EveryZeroSubsetIsSubalgebra B.op B.zero := by
    constructor
    · intro hall
      rw [everyZeroSubsetIsSubalgebra_iff_op_mem]
      intro x y
      by_cases hx0 : x = B.zero
      · exact Or.inl (hx0 ▸ B.ax4 y)
      · by_cases hxy : x = y
        · exact Or.inl (hxy ▸ B.ax3 x)
        · by_cases hy0 : y = B.zero
          · -- Show B.op x B.zero = x using {B.zero, x} of size 2
            let L : List (Fin n) := [B.zero, x]
            have hnodup : L.Nodup := by
              rw [List.nodup_cons, List.nodup_cons]
              refine ⟨?_, List.not_mem_nil, List.nodup_nil⟩
              simp [Ne.symm hx0]
            have hcard : finCard (fun w => w ∈ L) = 2 := by
              simpa [L] using finCard_of_nodup_list L hnodup
            have hle : 2 ≤ n := _hn
            have hsub2 := hall 2 (Nat.le_refl 2) hle (fun w => w ∈ L) (by simp [L]) hcard
            have hmem := hsub2 x B.zero (by simp [L]) (by simp [L])
            simp [L] at hmem
            rw [hy0]
            rcases hmem with h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
          · -- Distinct elements B.zero, x, y form a subset of size 3 (so 3 ≤ n)
            let L : List (Fin n) := [B.zero, x, y]
            have hnodup : L.Nodup := by
              rw [List.nodup_cons, List.nodup_cons, List.nodup_cons]
              refine ⟨?_, ?_, List.not_mem_nil, List.nodup_nil⟩
              · simp [Ne.symm hx0, Ne.symm hy0]
              · simp [hxy]
            have hcard : finCard (fun w => w ∈ L) = 3 := by
              simpa [L] using finCard_of_nodup_list L hnodup
            have h3len : 3 ≤ n := by
              have hle_count : finCard (fun w => w ∈ L) ≤ (List.finRange n).length :=
                List.countP_le_length
              rw [hcard, List.length_finRange] at hle_count
              exact hle_count
            have hsub3 := hall 3 (by omega) h3len (fun w => w ∈ L) (by simp [L]) hcard
            have hmem := hsub3 x y (by simp [L]) (by simp [L])
            simp [L] at hmem
            exact hmem
    · intro hsub i _ _ S _ h0 _
      exact hsub S h0
  rw [hbridge]
  constructor
  · intro hsub
    obtain ⟨P, R, h0, _, hR, hop⟩ := matching_and_bck_of_bcc_everyZeroSubsetIsSubalgebra B hsub
    exact ⟨P, R, h0, hR, hop⟩
  · rintro ⟨P, R, h0, hR, hop⟩
    have hP : P.zero = B.zero := h0
    obtain ⟨A, hop_eq, h0_eq, hsub, _, _⟩ := bck_of_matchingOp P R B.op hR hop
    rw [hop_eq, h0_eq, hP] at hsub
    exact hsub

/--
**Problem 9 (Finite Bounded Counting Characterization):**
In any finite bounded BCK-algebra of order `n ≥ 3` on `Fin n` (with `0 ≠ 1`),
having every extremal subset of size `i` containing `0` and `1` be a subalgebra
for all `3 ≤ i ≤ n` (equivalently `N_e(i) = C(n-2, i-2)` for all `i = 3, ..., n`)
holds if and only if every subset containing `0` is a subalgebra, and hence if and
only if it arises from a bounded poset on `Fin n` and an isolated covering matching `R`.
-/
theorem problem9_finite_iff {n : Nat} (_hn : n ≥ 3) (A : BoundedBCKAlgebra (Fin n))
    (h01 : A.zero ≠ A.one) :
    (∀ (i : Nat), 3 ≤ i → i ≤ n →
      ∀ (S : Fin n → Prop) [DecidablePred S],
        S A.zero → S A.one → finCard S = i → IsSubalgebra A.op S) ↔
    (∃ (P : BoundedPoset (Fin n)) (R : Fin n → Fin n → Prop),
      P.zero = A.zero ∧ P.one = A.one ∧
      IsIsolatedCoveringMatching P.toPointedPoset R ∧
      IsMatchingOp P.toPointedPoset R A.op) := by
  have hbridge :
      (∀ (i : Nat), 3 ≤ i → i ≤ n →
        ∀ (S : Fin n → Prop) [DecidablePred S],
          S A.zero → S A.one → finCard S = i → IsSubalgebra A.op S) ↔
      EveryExtremalSubsetIsSubalgebra A.op A.zero A.one := by
    constructor
    · intro hall
      rw [problem8_bounded_collapse A, everyZeroSubsetIsSubalgebra_iff_op_mem]
      intro x y
      by_cases hx0 : x = A.zero
      · exact Or.inl (hx0 ▸ A.ax4 y)
      · by_cases hy0 : y = A.zero
        · exact Or.inr (Or.inl (hy0 ▸ bck_op_zero A.toBCKAlgebra x))
        · by_cases hxy : x = y
          · exact Or.inl (hxy ▸ A.ax3 x)
          · by_cases hy1 : y = A.one
            · exact Or.inl (hy1 ▸ A.le_one x)
            · by_cases hx1 : x = A.one
              · -- x = A.one, y ∉ {A.zero, A.one}: subset [A.zero, A.one, y] has size 3
                let L : List (Fin n) := [A.zero, A.one, y]
                have hnodup : L.Nodup := by
                  rw [List.nodup_cons, List.nodup_cons, List.nodup_cons]
                  refine ⟨?_, ?_, List.not_mem_nil, List.nodup_nil⟩
                  · simp [h01, Ne.symm hy0]
                  · simp [Ne.symm hy1]
                have hcard : finCard (fun w => w ∈ L) = 3 := by
                  simpa [L] using finCard_of_nodup_list L hnodup
                have hsub3 := hall 3 (Nat.le_refl 3) _hn (fun w => w ∈ L)
                  (by simp [L]) (by simp [L]) hcard
                have hmem := hsub3 A.one y (by simp [L]) (by simp [L])
                simp [L] at hmem
                rw [hx1]
                exact hmem
              · -- All four elements A.zero, A.one, x, y are pairwise distinct (so 4 ≤ n)
                let L : List (Fin n) := [A.zero, A.one, x, y]
                have hnodup : L.Nodup := by
                  rw [List.nodup_cons, List.nodup_cons, List.nodup_cons, List.nodup_cons]
                  refine ⟨?_, ?_, ?_, List.not_mem_nil, List.nodup_nil⟩
                  · simp [h01, Ne.symm hx0, Ne.symm hy0]
                  · simp [Ne.symm hx1, Ne.symm hy1]
                  · simp [hxy]
                have hcard : finCard (fun w => w ∈ L) = 4 := by
                  simpa [L] using finCard_of_nodup_list L hnodup
                have h4len : 4 ≤ n := by
                  have hle_count : finCard (fun w => w ∈ L) ≤ (List.finRange n).length :=
                    List.countP_le_length
                  rw [hcard, List.length_finRange] at hle_count
                  exact hle_count
                have hsub4 := hall 4 (by omega) h4len (fun w => w ∈ L)
                  (by simp [L]) (by simp [L]) hcard
                have hmem := hsub4 x y (by simp [L]) (by simp [L])
                simp [L] at hmem
                rcases hmem with h | h | h | h
                · exact Or.inl h
                · have h1x : A.op A.one x = A.zero := h ▸ bck_op_le_left A.toBCKAlgebra x y
                  have hx1' : x = A.one := A.ax5 x A.one (A.le_one x) h1x
                  exact False.elim (hx1 hx1')
                · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr h)
    · intro hext i _ _ S _ h0 h1 _
      exact hext S h0 h1
  rw [hbridge]
  constructor
  · intro hext
    exact (problem8_bounded_iff A.op A.zero A.one).mp ⟨A, rfl, rfl, rfl, hext⟩
  · rintro ⟨P, R, h0, h1, hR, hop⟩
    obtain ⟨A', hop_eq, h0_eq, h1_eq, hext⟩ :=
      (problem8_bounded_iff A.op A.zero A.one).mpr ⟨P, R, h0, h1, hR, hop⟩
    rw [hop_eq, h0_eq, h1_eq] at hext
    exact hext

/-! ## 10. Structural Corollaries Inside the Characterized Class -/

/--
Within the class of BCK-algebras where every 0-subset is a subalgebra,
positive implicativity `(x * y) * y = x * y` holds if and only if `R` is empty.
-/
theorem posImplicative_iff_matching_empty {G : Type u} (P : PointedPoset G) (R : G → G → Prop)
    (op : G → G → G) (hR : IsIsolatedCoveringMatching P R) (hop : IsMatchingOp P R op) :
    (∀ x y : G, op (op x y) y = op x y) ↔ (∀ x y : G, ¬ R x y) := by
  constructor
  · intro hpi x y hr
    have h1 := hpi x y
    rw [hop.of_R x y hr, hop.of_le y y (P.le_refl y)] at h1
    exact (hR.pos_and_lt x y hr).1 h1.symm
  · intro hempty x y
    by_cases hle : P.le x y
    · rw [hop.of_le x y hle, hop.of_le P.zero y (P.zero_le y)]
    · rw [hop.of_else x y hle (hempty x y), hop.of_else x y hle (hempty x y)]

/-- The 2-element BCK-algebra G2 on `Bool` (false = 0, true = 1). -/
def G2 : BCKAlgebra Bool where
  op := fun x y => if x && !y then true else false
  zero := false
  ax1 := by decide
  ax2 := by decide
  ax3 := by decide
  ax4 := by decide
  ax5 := by decide

/-- The direct product `G2 × G2` as a BCK-algebra. -/
def G2Prod : BCKAlgebra (Bool × Bool) where
  op := fun p q => (G2.op p.1 q.1, G2.op p.2 q.2)
  zero := (false, false)
  ax1 := fun x y z => Prod.ext (G2.ax1 x.1 y.1 z.1) (G2.ax1 x.2 y.2 z.2)
  ax2 := fun x y => Prod.ext (G2.ax2 x.1 y.1) (G2.ax2 x.2 y.2)
  ax3 := fun x => Prod.ext (G2.ax3 x.1) (G2.ax3 x.2)
  ax4 := fun x => Prod.ext (G2.ax4 x.1) (G2.ax4 x.2)
  ax5 := fun x y h1 h2 =>
    Prod.ext (G2.ax5 x.1 y.1 (congrArg Prod.fst h1) (congrArg Prod.fst h2))
      (G2.ax5 x.2 y.2 (congrArg Prod.snd h1) (congrArg Prod.snd h2))

/--
The characterized class is NOT closed under direct products (hence is neither
a variety nor a quasivariety): `G2` belongs to the class, but `G2 × G2` does not.
-/
theorem class_not_closed_under_direct_product :
    EveryZeroSubsetIsSubalgebra G2.op G2.zero ∧
    ¬ EveryZeroSubsetIsSubalgebra G2Prod.op G2Prod.zero := by
  constructor
  · rw [everyZeroSubsetIsSubalgebra_iff_op_mem]
    decide
  · intro h
    have hmem := (everyZeroSubsetIsSubalgebra_iff_op_mem G2Prod.op G2Prod.zero).mp h
      (true, true) (true, false)
    rcases hmem with h0 | h1 | h2
    · exact Bool.noConfusion (congrArg Prod.snd h0)
    · exact Bool.noConfusion (congrArg Prod.fst h1)
    · exact Bool.noConfusion (congrArg Prod.snd h2)

end BCKSubalgebraCharacterization

#print axioms BCKSubalgebraCharacterization.problem7_subalgebra_iff
#print axioms BCKSubalgebraCharacterization.bcc_everyZeroSubsetIsSubalgebra_iff_bck
#print axioms BCKSubalgebraCharacterization.problem7_ideal_iff
#print axioms BCKSubalgebraCharacterization.problem7_ideal_iff_implicative_subalgebra
#print axioms BCKSubalgebraCharacterization.problem8_bounded_collapse
#print axioms BCKSubalgebraCharacterization.problem8_bounded_iff
#print axioms BCKSubalgebraCharacterization.problem6_problem11_finite_iff
#print axioms BCKSubalgebraCharacterization.problem9_finite_iff
#print axioms BCKSubalgebraCharacterization.posImplicative_iff_matching_empty
#print axioms BCKSubalgebraCharacterization.class_not_closed_under_direct_product
