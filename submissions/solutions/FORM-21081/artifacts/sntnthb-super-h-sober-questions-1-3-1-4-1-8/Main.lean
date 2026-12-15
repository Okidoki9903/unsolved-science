/-!
# Disproof of Questions 1.3, 1.4, and 1.8 from arXiv:2109.11299

Target paper: M. Jin, H. Miao, Q. Li,
"On some open problems concerning strong d-spaces and super H-sober spaces",
arXiv:2109.11299 (citing X. Xu, "On H-sober spaces and H-sobrifications of T_0 spaces",
Topology Appl. 289 (2021) 107548 / arXiv:2003.07737).

This file is completely self-contained in pure Lean 4 (`Init`-only, zero external imports).

We construct an explicit irreducible subset system (R-subset system) `H_ce` and a T_0 space
`X = (Nat, tau_upper)` such that:
1. `X` is super `H_ce`-sober, yet `X × X` is NOT super `H_ce`-sober
   (disproving Question 1.3).
2. For the 2-point discrete T_0 space `T = Bool`, `X` is super `H_ce`-sober, yet the function
   space `Top_0(T, X)` with the topology of pointwise convergence is NOT super `H_ce`-sober
   (disproving Question 1.4).
3. The T_0 space `X × X` has NO super `H_ce`-sobrification, so `SH-Sob` is NOT reflective
   in `Top_0` (disproving Question 1.8).
-/

namespace SuperHSoberCounterexample

/-! ## 1. Basic Set Operations -/

abbrev Set (α : Type u) : Type u := α → Prop

namespace Set

def univ {α : Type u} : Set α := fun _ => True
def empty {α : Type u} : Set α := fun _ => False
def singleton {α : Type u} (a : α) : Set α := fun x => x = a
def Subset {α : Type u} (A B : Set α) : Prop := ∀ x, A x → B x
def union {α : Type u} (A B : Set α) : Set α := fun x => A x ∨ B x
def inter {α : Type u} (A B : Set α) : Set α := fun x => A x ∧ B x
def compl {α : Type u} (A : Set α) : Set α := fun x => ¬ A x
def sUnion {α : Type u} (ℱ : Set (Set α)) : Set α := fun x => ∃ U, ℱ U ∧ U x
def image {α : Type u} {β : Type v} (f : α → β) (A : Set α) : Set β := fun y => ∃ x, A x ∧ f x = y
def preimage {α : Type u} {β : Type v} (f : α → β) (B : Set β) : Set α := fun x => B (f x)

theorem ext {α : Type u} {A B : Set α} (h : ∀ x, A x ↔ B x) : A = B :=
  funext (fun x => propext (h x))

theorem image_singleton {α : Type u} {β : Type v} (f : α → β) (x : α) :
    image f (singleton x) = singleton (f x) := by
  apply ext; intro y; constructor
  · rintro ⟨a, rfl, rfl⟩; rfl
  · intro hy; exact ⟨x, rfl, hy.symm⟩

theorem image_comp {α : Type u} {β : Type v} {γ : Type w}
    (g : β → γ) (f : α → β) (A : Set α) :
    image g (image f A) = image (fun x => g (f x)) A := by
  apply ext; intro z; constructor
  · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨f x, ⟨x, hx, rfl⟩, rfl⟩

end Set

/-! ## 2. Topological Spaces, Specialization Order, T_0 Spaces, Continuity -/

structure TopSpace (α : Type u) : Type u where
  IsOpen : Set α → Prop
  isOpen_univ : IsOpen Set.univ
  isOpen_inter : ∀ U V, IsOpen U → IsOpen V → IsOpen (Set.inter U V)
  isOpen_sUnion : ∀ ℱ : Set (Set α), (∀ U, ℱ U → IsOpen U) → IsOpen (Set.sUnion ℱ)

theorem TopSpace.isOpen_empty {α : Type u} (X : TopSpace α) : X.IsOpen Set.empty := by
  have h : Set.empty = Set.sUnion (Set.empty : Set (Set α)) := by
    apply Set.ext; intro x; constructor
    · intro hx; exact False.elim hx
    · rintro ⟨_, hU, _⟩; exact False.elim hU
  rw [h]
  exact X.isOpen_sUnion Set.empty (fun _ hU => False.elim hU)

theorem TopSpace.isOpen_union {α : Type u} (X : TopSpace α) {U V : Set α}
    (hU : X.IsOpen U) (hV : X.IsOpen V) : X.IsOpen (Set.union U V) := by
  have h : Set.union U V = Set.sUnion (fun W => W = U ∨ W = V) := by
    apply Set.ext; intro x; constructor
    · rintro (hx | hx)
      · exact ⟨U, Or.inl rfl, hx⟩
      · exact ⟨V, Or.inr rfl, hx⟩
    · rintro ⟨W, (rfl | rfl), hx⟩
      · exact Or.inl hx
      · exact Or.inr hx
  rw [h]
  exact X.isOpen_sUnion _ (fun W hW => by rcases hW with rfl | rfl; exact hU; exact hV)

def IsClosed {α : Type u} (X : TopSpace α) (F : Set α) : Prop :=
  X.IsOpen (Set.compl F)

theorem isClosed_compl_open {α : Type u} (X : TopSpace α) {U : Set α} (hU : X.IsOpen U) :
    IsClosed X (Set.compl U) := by
  unfold IsClosed
  have h : Set.compl (Set.compl U) = U := by
    apply Set.ext; intro x; exact Classical.not_not
  rw [h]; exact hU

def closure {α : Type u} (X : TopSpace α) (A : Set α) : Set α :=
  fun x => ∀ F, IsClosed X F → Set.Subset A F → F x

theorem subset_closure {α : Type u} (X : TopSpace α) (A : Set α) :
    Set.Subset A (closure X A) :=
  fun _ hx _ _ hAF => hAF _ hx

theorem mem_closure_iff {α : Type u} (X : TopSpace α) (A : Set α) (x : α) :
    closure X A x ↔ ∀ U, X.IsOpen U → U x → ∃ a, A a ∧ U a := by
  constructor
  · intro hx U hU hUx
    apply Classical.byContradiction
    intro h
    have hsub : Set.Subset A (Set.compl U) := fun a ha hUa => h ⟨a, ha, hUa⟩
    have hcl := isClosed_compl_open X hU
    exact hx (Set.compl U) hcl hsub hUx
  · intro h F hF hAF
    apply Classical.byContradiction
    intro hFx
    rcases h (Set.compl F) hF hFx with ⟨a, ha, hnFa⟩
    exact hnFa (hAF a ha)

theorem closure_eq_iff {α : Type u} (X : TopSpace α) (A B : Set α) :
    closure X A = closure X B ↔
      ∀ U, X.IsOpen U → ((∃ a, A a ∧ U a) ↔ (∃ b, B b ∧ U b)) := by
  constructor
  · intro hEq U hU
    constructor
    · rintro ⟨a, ha, hUa⟩
      have hclA : closure X A a := subset_closure X A a ha
      rw [hEq] at hclA
      exact (mem_closure_iff X B a).mp hclA U hU hUa
    · rintro ⟨b, hb, hUb⟩
      have hclB : closure X B b := subset_closure X B b hb
      rw [← hEq] at hclB
      exact (mem_closure_iff X A b).mp hclB U hU hUb
  · intro h
    apply Set.ext; intro x
    rw [mem_closure_iff, mem_closure_iff]
    constructor
    · intro hx U hU hUx; exact (h U hU).mp (hx U hU hUx)
    · intro hx U hU hUx; exact (h U hU).mpr (hx U hU hUx)

def SpecLe {α : Type u} (X : TopSpace α) (x y : α) : Prop :=
  closure X (Set.singleton y) x

theorem specLe_iff {α : Type u} (X : TopSpace α) (x y : α) :
    SpecLe X x y ↔ ∀ U, X.IsOpen U → U x → U y := by
  unfold SpecLe
  rw [mem_closure_iff]
  constructor
  · intro h U hU hUx
    rcases h U hU hUx with ⟨a, rfl, hUa⟩
    exact hUa
  · intro h U hU hUx
    exact ⟨y, rfl, h U hU hUx⟩

theorem isClosed_lower {α : Type u} (X : TopSpace α) {F : Set α} (hF : IsClosed X F)
    {x y : α} (hxy : SpecLe X x y) (hy : F y) : F x := by
  apply Classical.byContradiction
  intro hnx
  have hny : Set.compl F y := (specLe_iff X x y).mp hxy (Set.compl F) hF hnx
  exact hny hy

def IsT0 {α : Type u} (X : TopSpace α) : Prop :=
  ∀ x y, SpecLe X x y → SpecLe X y x → x = y

structure T0Space : Type 1 where
  carrier : Type 0
  top : TopSpace carrier
  t0 : IsT0 top

def Continuous {α : Type u} {β : Type v} (X : TopSpace α) (Y : TopSpace β) (f : α → β) : Prop :=
  ∀ U, Y.IsOpen U → X.IsOpen (Set.preimage f U)

theorem continuous_id {α : Type u} (X : TopSpace α) : Continuous X X id :=
  fun _ hU => hU

theorem continuous_comp {α : Type u} {β : Type v} {γ : Type w}
    {X : TopSpace α} {Y : TopSpace β} {Z : TopSpace γ}
    {f : α → β} {g : β → γ} (hg : Continuous Y Z g) (hf : Continuous X Y f) :
    Continuous X Z (fun x => g (f x)) :=
  fun U hU => hf (Set.preimage g U) (hg U hU)

theorem continuous_monotone {α : Type u} {β : Type v}
    {X : TopSpace α} {Y : TopSpace β} {f : α → β} (hf : Continuous X Y f)
    {x y : α} (hxy : SpecLe X x y) : SpecLe Y (f x) (f y) := by
  rw [specLe_iff]
  intro U hU hfx
  exact (specLe_iff X x y).mp hxy (Set.preimage f U) (hf U hU) hfx

theorem closure_singleton_eq_iff {X : T0Space} {x y : X.carrier} :
    closure X.top (Set.singleton x) = closure X.top (Set.singleton y) ↔ x = y := by
  constructor
  · intro h
    have hxy : SpecLe X.top x y := by
      unfold SpecLe; rw [← h]; exact subset_closure X.top (Set.singleton x) x rfl
    have hyx : SpecLe X.top y x := by
      unfold SpecLe; rw [h]; exact subset_closure X.top (Set.singleton y) y rfl
    exact X.t0 x y hxy hyx
  · rintro rfl; rfl

/-! ## 3. Irreducible Subsets -/

def IsIrreducible {α : Type u} (X : TopSpace α) (A : Set α) : Prop :=
  (∃ x, A x) ∧ ∀ B C, IsClosed X B → IsClosed X C → Set.Subset A (Set.union B C) →
    Set.Subset A B ∨ Set.Subset A C

theorem isIrreducible_singleton {α : Type u} (X : TopSpace α) (x : α) :
    IsIrreducible X (Set.singleton x) := by
  refine ⟨⟨x, rfl⟩, fun B C _ _ hsub => ?_⟩
  rcases hsub x rfl with hxB | hxC
  · left; intro a ha; subst ha; exact hxB
  · right; intro a ha; subst ha; exact hxC

theorem isIrreducible_image {α : Type u} {β : Type v}
    {X : TopSpace α} {Y : TopSpace β} {f : α → β}
    (hf : Continuous X Y f) {A : Set α} (hA : IsIrreducible X A) :
    IsIrreducible Y (Set.image f A) := by
  rcases hA with ⟨⟨x₀, hx₀⟩, hirr⟩
  refine ⟨⟨f x₀, x₀, hx₀, rfl⟩, fun B C hB hC hsub => ?_⟩
  have hBp : IsClosed X (Set.preimage f B) := hf (Set.compl B) hB
  have hCp : IsClosed X (Set.preimage f C) := hf (Set.compl C) hC
  have hsub' : Set.Subset A (Set.union (Set.preimage f B) (Set.preimage f C)) := by
    intro a ha
    exact hsub (f a) ⟨a, ha, rfl⟩
  rcases hirr (Set.preimage f B) (Set.preimage f C) hBp hCp hsub' with h1 | h2
  · left; rintro y ⟨a, ha, rfl⟩; exact h1 a ha
  · right; rintro y ⟨a, ha, rfl⟩; exact h2 a ha

/-! ## 4. Compact Saturated Subsets and the Smyth Power Space P_S(X) -/

def IsSaturated {α : Type u} (X : TopSpace α) (K : Set α) : Prop :=
  ∀ x y, K x → SpecLe X x y → K y

theorem isSaturated_of_isOpen {α : Type u} (X : TopSpace α) {U : Set α} (hU : X.IsOpen U) :
    IsSaturated X U :=
  fun x y hx hxy => (specLe_iff X x y).mp hxy U hU hx

/-- Equivalently, a subset is saturated iff it equals the intersection of all open sets containing it. -/
theorem isSaturated_iff_sInter_open {α : Type u} (X : TopSpace α) (K : Set α) :
    IsSaturated X K ↔ ∀ y, (∀ U, X.IsOpen U → Set.Subset K U → U y) → K y := by
  constructor
  · intro hsat y hy
    apply Classical.byContradiction
    intro hny
    have hKsub : Set.Subset K (Set.compl (closure X (Set.singleton y))) := by
      intro x hx hcl
      exact hny (hsat x y hx hcl)
    have hopen : X.IsOpen (Set.compl (closure X (Set.singleton y))) := by
      have heq : Set.compl (closure X (Set.singleton y)) =
          Set.sUnion (fun U => X.IsOpen U ∧ ¬ U y) := by
        apply Set.ext; intro z; constructor
        · intro hnz
          unfold Set.compl at hnz
          rw [mem_closure_iff] at hnz
          have h1 : ∃ U, X.IsOpen U ∧ U z ∧ ¬ ∃ a, Set.singleton y a ∧ U a := by
            apply Classical.byContradiction
            intro h
            apply hnz
            intro U hU hUz
            apply Classical.byContradiction
            intro h2
            exact h ⟨U, hU, hUz, h2⟩
          rcases h1 with ⟨U, hU, hUz, hnyU⟩
          exact ⟨U, ⟨hU, fun hUy => hnyU ⟨y, rfl, hUy⟩⟩, hUz⟩
        · rintro ⟨U, ⟨hU, hnyU⟩, hUz⟩ hclz
          rcases (mem_closure_iff X (Set.singleton y) z).mp hclz U hU hUz with ⟨a, rfl, hUy⟩
          exact hnyU hUy
      rw [heq]
      exact X.isOpen_sUnion _ (fun _ h => h.1)
    exact hy _ hopen hKsub (subset_closure X (Set.singleton y) y rfl)
  · intro h x y hx hxy
    apply h y
    intro U hU hKU
    exact (specLe_iff X x y).mp hxy U hU (hKU x hx)

def IsCompact {α : Type u} (X : TopSpace α) (K : Set α) : Prop :=
  ∀ ℱ : Set (Set α), (∀ U, ℱ U → X.IsOpen U) → Set.Subset K (Set.sUnion ℱ) →
    ∃ L : List (Set α), (∀ U, U ∈ L → ℱ U) ∧ ∀ x, K x → ∃ U, U ∈ L ∧ U x

structure CompactSat {α : Type u} (X : TopSpace α) : Type u where
  val : Set α
  nonempty : ∃ x, val x
  compact : IsCompact X val
  saturated : IsSaturated X val

theorem CompactSat.ext {α : Type u} {X : TopSpace α} {K₁ K₂ : CompactSat X}
    (h : K₁.val = K₂.val) : K₁ = K₂ := by
  cases K₁; cases K₂; simp only at h; subst h; rfl

def Box {α : Type u} (X : TopSpace α) (U : Set α) : Set (CompactSat X) :=
  fun K => Set.Subset K.val U

/-- The upper Vietoris topology on `CompactSat X`, with base `{Box X U | X.IsOpen U}`. -/
def smythTop {α : Type u} (X : TopSpace α) : TopSpace (CompactSat X) where
  IsOpen 𝒲 := ∀ K, 𝒲 K → ∃ U, X.IsOpen U ∧ Box X U K ∧ Set.Subset (Box X U) 𝒲
  isOpen_univ := fun _ _ => ⟨Set.univ, X.isOpen_univ, fun _ _ => trivial, fun _ _ => trivial⟩
  isOpen_inter := fun 𝒲₁ 𝒲₂ h₁ h₂ K ⟨hK₁, hK₂⟩ => by
    rcases h₁ K hK₁ with ⟨U₁, hU₁, hKU₁, hsub₁⟩
    rcases h₂ K hK₂ with ⟨U₂, hU₂, hKU₂, hsub₂⟩
    refine ⟨Set.inter U₁ U₂, X.isOpen_inter U₁ U₂ hU₁ hU₂,
      fun x hx => ⟨hKU₁ x hx, hKU₂ x hx⟩,
      fun K' hK' => ⟨hsub₁ K' (fun x hx => (hK' x hx).1), hsub₂ K' (fun x hx => (hK' x hx).2)⟩⟩
  isOpen_sUnion := fun ℱ hℱ K ⟨𝒲, h𝒲ℱ, hK𝒲⟩ => by
    rcases hℱ 𝒲 h𝒲ℱ K hK𝒲 with ⟨U, hU, hKU, hsub⟩
    exact ⟨U, hU, hKU, fun K' hK' => ⟨𝒲, h𝒲ℱ, hsub K' hK'⟩⟩

theorem isOpen_box {α : Type u} (X : TopSpace α) {U : Set α} (hU : X.IsOpen U) :
    (smythTop X).IsOpen (Box X U) :=
  fun _ hK => ⟨U, hU, hK, fun _ h => h⟩

theorem smythTop_specLe_iff {α : Type u} (X : TopSpace α) (K₁ K₂ : CompactSat X) :
    SpecLe (smythTop X) K₁ K₂ ↔ Set.Subset K₂.val K₁.val := by
  rw [specLe_iff]
  constructor
  · intro h y hy₂
    apply (isSaturated_iff_sInter_open X K₁.val).mp K₁.saturated y
    intro U hU hK₁U
    have hK₂U : Box X U K₂ := h (Box X U) (isOpen_box X hU) hK₁U
    exact hK₂U y hy₂
  · intro hsub 𝒲 h𝒲 hK₁
    rcases h𝒲 K₁ hK₁ with ⟨U, hU, hK₁U, hBoxSub⟩
    exact hBoxSub K₂ (fun x hx => hK₁U x (hsub x hx))

theorem isT0_smythTop {α : Type u} (X : TopSpace α) : IsT0 (smythTop X) := by
  intro K₁ K₂ h₁₂ h₂₁
  have hs₁ := (smythTop_specLe_iff X K₁ K₂).mp h₁₂
  have hs₂ := (smythTop_specLe_iff X K₂ K₁).mp h₂₁
  exact CompactSat.ext (Set.ext (fun x => ⟨hs₂ x, hs₁ x⟩))

def smythSpace (X : T0Space) : T0Space where
  carrier := CompactSat X.top
  top := smythTop X.top
  t0 := isT0_smythTop X.top

/-! ## 5. R-Subset Systems, H-Sober Spaces, and Super H-Sober Spaces -/

structure RSubsetSystem : Type 1 where
  H : (X : T0Space) → Set (Set X.carrier)
  singleton_mem : ∀ (X : T0Space) (x : X.carrier), H X (Set.singleton x)
  irreducible_mem : ∀ (X : T0Space) (A : Set X.carrier), H X A → IsIrreducible X.top A
  image_mem : ∀ (X Y : T0Space) (f : X.carrier → Y.carrier),
    Continuous X.top Y.top f → ∀ A, H X A → H Y (Set.image f A)

/-- Definition 4.3 of arXiv:2109.11299: X is H-sober if every A ∈ H(X) has a unique generic point. -/
def IsHSober (H : RSubsetSystem) (X : T0Space) : Prop :=
  ∀ A, H.H X A →
    ∃ x : X.carrier,
      closure X.top A = closure X.top (Set.singleton x) ∧
      ∀ y : X.carrier, closure X.top A = closure X.top (Set.singleton y) → y = x

/-- Definition 4.8 of arXiv:2109.11299: X is super H-sober iff P_S(X) is H-sober. -/
def IsSuperHSober (H : RSubsetSystem) (X : T0Space) : Prop :=
  IsHSober H (smythSpace X)

/-- Helper: in any T_0 space, uniqueness of generic point is automatic from T_0. -/
theorem isHSober_of_exists {H : RSubsetSystem} {X : T0Space}
    (h : ∀ A, H.H X A → ∃ x : X.carrier, closure X.top A = closure X.top (Set.singleton x)) :
    IsHSober H X := by
  intro A hA
  rcases h A hA with ⟨x, hx⟩
  refine ⟨x, hx, fun y hy => ?_⟩
  exact closure_singleton_eq_iff.mp (hy.symm.trans hx)

/-! ## 6. Homeomorphisms and Invariance of Super H-Sobriety -/

structure Homeo (X Y : T0Space) where
  toFun : X.carrier → Y.carrier
  invFun : Y.carrier → X.carrier
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y
  cont_to : Continuous X.top Y.top toFun
  cont_inv : Continuous Y.top X.top invFun

def smythMap {X Y : T0Space} (e : Homeo X Y) (K : CompactSat X.top) : CompactSat Y.top where
  val := Set.image e.toFun K.val
  nonempty := by
    rcases K.nonempty with ⟨x, hx⟩
    exact ⟨e.toFun x, x, hx, rfl⟩
  compact := by
    intro ℱ hℱ hsub
    let 𝒢 : Set (Set X.carrier) := fun V => ∃ U, ℱ U ∧ V = Set.preimage e.toFun U
    have h𝒢 : ∀ V, 𝒢 V → X.top.IsOpen V := by
      rintro V ⟨U, hUℱ, rfl⟩; exact e.cont_to U (hℱ U hUℱ)
    have hKsub : Set.Subset K.val (Set.sUnion 𝒢) := by
      intro x hx
      rcases hsub (e.toFun x) ⟨x, hx, rfl⟩ with ⟨U, hUℱ, hUx⟩
      exact ⟨Set.preimage e.toFun U, ⟨U, hUℱ, rfl⟩, hUx⟩
    rcases K.compact 𝒢 h𝒢 hKsub with ⟨L, hL𝒢, hLcov⟩
    refine ⟨L.map (fun V => Set.preimage e.invFun V), ?_, ?_⟩
    · intro W hW
      rcases List.mem_map.mp hW with ⟨V, hVL, rfl⟩
      rcases hL𝒢 V hVL with ⟨U, hUℱ, rfl⟩
      have heq : Set.preimage e.invFun (Set.preimage e.toFun U) = U := by
        apply Set.ext; intro y; simp only [Set.preimage, e.right_inv]
      rw [heq]; exact hUℱ
    · rintro y ⟨x, hx, rfl⟩
      rcases hLcov x hx with ⟨V, hVL, hVx⟩
      refine ⟨Set.preimage e.invFun V, List.mem_map.mpr ⟨V, hVL, rfl⟩, ?_⟩
      simp only [Set.preimage, e.left_inv]; exact hVx
  saturated := by
    rintro y₁ y₂ ⟨x₁, hx₁, rfl⟩ hle
    have hle' : SpecLe X.top x₁ (e.invFun y₂) := by
      have h := continuous_monotone e.cont_inv hle
      rw [e.left_inv] at h; exact h
    exact ⟨e.invFun y₂, K.saturated x₁ (e.invFun y₂) hx₁ hle', e.right_inv y₂⟩

def smythHomeo {X Y : T0Space} (e : Homeo X Y) : Homeo (smythSpace X) (smythSpace Y) where
  toFun := smythMap e
  invFun := smythMap ⟨e.invFun, e.toFun, e.right_inv, e.left_inv, e.cont_inv, e.cont_to⟩
  left_inv := fun K => by
    apply CompactSat.ext; apply Set.ext; intro x
    simp only [smythMap, Set.image]; constructor
    · rintro ⟨y, ⟨x', hx', rfl⟩, hy⟩
      rw [e.left_inv] at hy; subst hy; exact hx'
    · intro hx; exact ⟨e.toFun x, ⟨x, hx, rfl⟩, e.left_inv x⟩
  right_inv := fun K => by
    apply CompactSat.ext; apply Set.ext; intro y
    simp only [smythMap, Set.image]; constructor
    · rintro ⟨x, ⟨y', hy', rfl⟩, hx⟩
      rw [e.right_inv] at hx; subst hx; exact hy'
    · intro hy; exact ⟨e.invFun y, ⟨y, hy, rfl⟩, e.right_inv y⟩
  cont_to := fun 𝒲 h𝒲 K hK => by
    rcases h𝒲 (smythMap e K) hK with ⟨U, hU, hKU, hsub⟩
    refine ⟨Set.preimage e.toFun U, e.cont_to U hU, ?_, ?_⟩
    · intro x hx; exact hKU (e.toFun x) ⟨x, hx, rfl⟩
    · intro K' hK'
      apply hsub
      rintro y ⟨x, hx, rfl⟩
      exact hK' x hx
  cont_inv := fun 𝒲 h𝒲 K hK => by
    rcases h𝒲 (smythMap ⟨e.invFun, e.toFun, e.right_inv, e.left_inv, e.cont_inv, e.cont_to⟩ K) hK
      with ⟨U, hU, hKU, hsub⟩
    refine ⟨Set.preimage e.invFun U, e.cont_inv U hU, ?_, ?_⟩
    · intro y hy; exact hKU (e.invFun y) ⟨y, hy, rfl⟩
    · intro K' hK'
      apply hsub
      rintro x ⟨y, hy, rfl⟩
      exact hK' y hy

theorem isHSober_of_homeo {H : RSubsetSystem} {X Y : T0Space}
    (e : Homeo X Y) (hY : IsHSober H Y) : IsHSober H X := by
  apply isHSober_of_exists
  intro A hA
  have hImg : H.H Y (Set.image e.toFun A) := H.image_mem X Y e.toFun e.cont_to A hA
  rcases hY (Set.image e.toFun A) hImg with ⟨y₀, hy₀, _⟩
  refine ⟨e.invFun y₀, ?_⟩
  rw [closure_eq_iff]
  intro U hU
  have hU' : Y.top.IsOpen (Set.preimage e.invFun U) := e.cont_inv U hU
  have heq := (closure_eq_iff Y.top _ _).mp hy₀ (Set.preimage e.invFun U) hU'
  constructor
  · rintro ⟨a, ha, hUa⟩
    have h1 : ∃ b, Set.image e.toFun A b ∧ Set.preimage e.invFun U b :=
      ⟨e.toFun a, ⟨a, ha, rfl⟩, by simp only [Set.preimage, e.left_inv]; exact hUa⟩
    rcases heq.mp h1 with ⟨b, hb, hUb⟩
    have hbeq : b = y₀ := hb
    rw [hbeq] at hUb
    exact ⟨e.invFun y₀, rfl, hUb⟩
  · rintro ⟨a, rfl, hUa⟩
    have h2 : ∃ b, Set.singleton y₀ b ∧ Set.preimage e.invFun U b := ⟨y₀, rfl, hUa⟩
    rcases heq.mpr h2 with ⟨b, ⟨x, hx, rfl⟩, hUb⟩
    simp only [Set.preimage, e.left_inv] at hUb
    exact ⟨x, hx, hUb⟩

theorem isSuperHSober_of_homeo {H : RSubsetSystem} {X Y : T0Space}
    (e : Homeo X Y) (hY : IsSuperHSober H Y) : IsSuperHSober H X :=
  isHSober_of_homeo (smythHomeo e) hY

/-! ## 7. Product Space and Function Space of Pointwise Convergence -/

def prodTop {α : Type u} {β : Type v} (X : TopSpace α) (Y : TopSpace β) : TopSpace (α × β) where
  IsOpen W := ∀ p, W p → ∃ U V, X.IsOpen U ∧ Y.IsOpen V ∧ U p.1 ∧ V p.2 ∧
    ∀ q, U q.1 → V q.2 → W q
  isOpen_univ := fun _ _ =>
    ⟨Set.univ, Set.univ, X.isOpen_univ, Y.isOpen_univ, trivial, trivial, fun _ _ _ => trivial⟩
  isOpen_inter := fun W₁ W₂ h₁ h₂ p ⟨hp₁, hp₂⟩ => by
    rcases h₁ p hp₁ with ⟨U₁, V₁, hU₁, hV₁, hpU₁, hpV₁, hsub₁⟩
    rcases h₂ p hp₂ with ⟨U₂, V₂, hU₂, hV₂, hpU₂, hpV₂, hsub₂⟩
    exact ⟨Set.inter U₁ U₂, Set.inter V₁ V₂,
      X.isOpen_inter U₁ U₂ hU₁ hU₂, Y.isOpen_inter V₁ V₂ hV₁ hV₂,
      ⟨hpU₁, hpU₂⟩, ⟨hpV₁, hpV₂⟩,
      fun q hqU hqV => ⟨hsub₁ q hqU.1 hqV.1, hsub₂ q hqU.2 hqV.2⟩⟩
  isOpen_sUnion := fun ℱ hℱ p ⟨W, hWℱ, hpW⟩ => by
    rcases hℱ W hWℱ p hpW with ⟨U, V, hU, hV, hpU, hpV, hsub⟩
    exact ⟨U, V, hU, hV, hpU, hpV, fun q hqU hqV => ⟨W, hWℱ, hsub q hqU hqV⟩⟩

theorem isOpen_prod_rect {α : Type u} {β : Type v}
    (X : TopSpace α) (Y : TopSpace β) {U : Set α} {V : Set β}
    (hU : X.IsOpen U) (hV : Y.IsOpen V) :
    (prodTop X Y).IsOpen (fun p => U p.1 ∧ V p.2) :=
  fun _ ⟨h₁, h₂⟩ => ⟨U, V, hU, hV, h₁, h₂, fun _ hu hv => ⟨hu, hv⟩⟩

theorem continuous_fst {α : Type u} {β : Type v} (X : TopSpace α) (Y : TopSpace β) :
    Continuous (prodTop X Y) X Prod.fst :=
  fun U hU _ hp => ⟨U, Set.univ, hU, Y.isOpen_univ, hp, trivial, fun _ hq _ => hq⟩

theorem continuous_snd {α : Type u} {β : Type v} (X : TopSpace α) (Y : TopSpace β) :
    Continuous (prodTop X Y) Y Prod.snd :=
  fun V hV _ hp => ⟨Set.univ, V, X.isOpen_univ, hV, trivial, hp, fun _ _ hq => hq⟩

theorem continuous_prod_mk {α : Type u} {β : Type v} {γ : Type w}
    {Z : TopSpace γ} {X : TopSpace α} {Y : TopSpace β}
    {f : γ → α} {g : γ → β} (hf : Continuous Z X f) (hg : Continuous Z Y g) :
    Continuous Z (prodTop X Y) (fun z => (f z, g z)) := by
  intro W hW
  have heq : Set.preimage (fun z => (f z, g z)) W =
      Set.sUnion (fun O => ∃ U V, X.IsOpen U ∧ Y.IsOpen V ∧
        (∀ q, U q.1 → V q.2 → W q) ∧ O = Set.inter (Set.preimage f U) (Set.preimage g V)) := by
    apply Set.ext; intro z; constructor
    · intro hz
      rcases hW (f z, g z) hz with ⟨U, V, hU, hV, hfz, hgz, hsub⟩
      exact ⟨Set.inter (Set.preimage f U) (Set.preimage g V),
        ⟨U, V, hU, hV, hsub, rfl⟩, ⟨hfz, hgz⟩⟩
    · rintro ⟨_, ⟨U, V, _, _, hsub, rfl⟩, ⟨hfz, hgz⟩⟩
      exact hsub (f z, g z) hfz hgz
  rw [heq]
  apply Z.isOpen_sUnion
  rintro _ ⟨U, V, hU, hV, _, rfl⟩
  exact Z.isOpen_inter _ _ (hf U hU) (hg V hV)

theorem prodTop_specLe_iff {α : Type u} {β : Type v}
    (X : TopSpace α) (Y : TopSpace β) (p q : α × β) :
    SpecLe (prodTop X Y) p q ↔ SpecLe X p.1 q.1 ∧ SpecLe Y p.2 q.2 := by
  constructor
  · intro h
    exact ⟨continuous_monotone (continuous_fst X Y) h,
           continuous_monotone (continuous_snd X Y) h⟩
  · rintro ⟨h₁, h₂⟩
    rw [specLe_iff]
    intro W hW hpW
    rcases hW p hpW with ⟨U, V, hU, hV, hpU, hpV, hsub⟩
    exact hsub q ((specLe_iff X p.1 q.1).mp h₁ U hU hpU) ((specLe_iff Y p.2 q.2).mp h₂ V hV hpV)

def prodSpace (X Y : T0Space) : T0Space where
  carrier := X.carrier × Y.carrier
  top := prodTop X.top Y.top
  t0 := fun p q hpq hqp => by
    have h₁ := (prodTop_specLe_iff X.top Y.top p q).mp hpq
    have h₂ := (prodTop_specLe_iff X.top Y.top q p).mp hqp
    cases p; cases q
    have ha := X.t0 _ _ h₁.1 h₂.1
    have hb := Y.t0 _ _ h₁.2 h₂.2
    subst ha; subst hb; rfl

/-- Continuous maps `Top_0(T, Y)`. -/
structure ContMap (T Y : T0Space) : Type 0 where
  toFun : T.carrier → Y.carrier
  cont : Continuous T.top Y.top toFun

theorem ContMap.ext {T Y : T0Space} {φ ψ : ContMap T Y} (h : ∀ t, φ.toFun t = ψ.toFun t) :
    φ = ψ := by
  cases φ; cases ψ; simp only at h; congr; exact funext h

/-- Topology of pointwise convergence on `Top_0(T, Y)`. -/
def pointwiseTop (T Y : T0Space) : TopSpace (ContMap T Y) where
  IsOpen W := ∀ φ, W φ → ∃ L : List (T.carrier × Set Y.carrier),
    (∀ p, p ∈ L → Y.top.IsOpen p.2 ∧ p.2 (φ.toFun p.1)) ∧
    (∀ ψ, (∀ p, p ∈ L → p.2 (ψ.toFun p.1)) → W ψ)
  isOpen_univ := fun _ _ => ⟨[], (fun _ h => False.elim (List.not_mem_nil h)), (fun _ _ => trivial)⟩
  isOpen_inter := fun W₁ W₂ h₁ h₂ φ ⟨hφ₁, hφ₂⟩ => by
    rcases h₁ φ hφ₁ with ⟨L₁, hL₁, hsub₁⟩
    rcases h₂ φ hφ₂ with ⟨L₂, hL₂, hsub₂⟩
    refine ⟨L₁ ++ L₂, ?_, ?_⟩
    · intro p hp
      rcases List.mem_append.mp hp with hp₁ | hp₂
      · exact hL₁ p hp₁
      · exact hL₂ p hp₂
    · intro ψ hψ
      exact ⟨hsub₁ ψ (fun p hp => hψ p (List.mem_append_left L₂ hp)),
             hsub₂ ψ (fun p hp => hψ p (List.mem_append_right L₁ hp))⟩
  isOpen_sUnion := fun ℱ hℱ φ ⟨W, hWℱ, hφW⟩ => by
    rcases hℱ W hWℱ φ hφW with ⟨L, hL, hsub⟩
    exact ⟨L, hL, fun ψ hψ => ⟨W, hWℱ, hsub ψ hψ⟩⟩

theorem isOpen_ptSubbase (T Y : T0Space) (t : T.carrier) {U : Set Y.carrier} (hU : Y.top.IsOpen U) :
    (pointwiseTop T Y).IsOpen (fun f => U (f.toFun t)) := by
  change ∀ f : ContMap T Y, U (f.toFun t) → _
  intro f hf
  refine ⟨[(t, U)], ?_, ?_⟩
  · intro p hp
    have hpeq : p = (t, U) := List.mem_singleton.mp hp
    subst hpeq
    exact ⟨hU, hf⟩
  · intro g hg
    exact hg (t, U) (List.mem_singleton_self (t, U))

theorem isT0_pointwiseTop (T Y : T0Space) : IsT0 (pointwiseTop T Y) := by
  intro φ ψ h₁ h₂
  apply ContMap.ext; intro t
  apply Y.t0
  · rw [specLe_iff]; intro U hU hφt
    exact (specLe_iff (pointwiseTop T Y) φ ψ).mp h₁ _ (isOpen_ptSubbase T Y t hU) hφt
  · rw [specLe_iff]; intro U hU hψt
    exact (specLe_iff (pointwiseTop T Y) ψ φ).mp h₂ _ (isOpen_ptSubbase T Y t hU) hψt

def pointwiseSpace (T Y : T0Space) : T0Space where
  carrier := ContMap T Y
  top := pointwiseTop T Y
  t0 := isT0_pointwiseTop T Y

/-- The 2-point discrete T_0 space. -/
def discBool : T0Space where
  carrier := Bool
  top := {
    IsOpen := fun _ => True
    isOpen_univ := trivial
    isOpen_inter := fun _ _ _ _ => trivial
    isOpen_sUnion := fun _ _ => trivial
  }
  t0 := fun x y hxy _ => by
    have h : Set.singleton x y := (specLe_iff _ x y).mp hxy (Set.singleton x) trivial rfl
    exact h.symm

def buildUV {α : Type u} : List (Bool × Set α) → Set α × Set α
  | [] => (Set.univ, Set.univ)
  | (false, U) :: tl =>
    let r := buildUV tl
    (Set.inter U r.1, r.2)
  | (true, V) :: tl =>
    let r := buildUV tl
    (r.1, Set.inter V r.2)

/-- `Top_0(Bool, X)` with pointwise convergence is homeomorphic to `X × X`. -/
def pointwiseBoolHomeoProd (X : T0Space) :
    Homeo (pointwiseSpace discBool X) (prodSpace X X) where
  toFun φ := (φ.toFun false, φ.toFun true)
  invFun p := ⟨fun (b : Bool) => if b then p.2 else p.1, fun _ _ => trivial⟩
  left_inv φ := by
    apply ContMap.ext; intro b; cases b <;> rfl
  right_inv p := by
    cases p; rfl
  cont_to := by
    intro W hW
    change ∀ φ : ContMap discBool X, W (φ.toFun false, φ.toFun true) → _
    intro φ hφ
    rcases hW (φ.toFun false, φ.toFun true) hφ with ⟨U, V, hU, hV, hφf, hφt, hsub⟩
    refine ⟨[(false, U), (true, V)], ?_, ?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact ⟨hU, hφf⟩
      · have hpeq := List.mem_singleton.mp hp'
        subst hpeq; exact ⟨hV, hφt⟩
    · intro ψ hψ
      exact hsub (ψ.toFun false, ψ.toFun true)
        (hψ (false, U) (List.mem_cons_self ..))
        (hψ (true, V) (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
  cont_inv := by
    intro W hW
    change ∀ p : X.carrier × X.carrier, W ⟨fun (b : Bool) => if b then p.2 else p.1, fun _ _ => trivial⟩ → _
    intro p hp
    let φ₀ : ContMap discBool X := ⟨fun (b : Bool) => if b then p.2 else p.1, fun _ _ => trivial⟩
    have hW' : ∀ φ : ContMap discBool X, W φ → ∃ L : List (Bool × Set X.carrier),
        (∀ q, q ∈ L → X.top.IsOpen q.2 ∧ q.2 (φ.toFun q.1)) ∧
        (∀ ψ, (∀ q, q ∈ L → q.2 (ψ.toFun q.1)) → W ψ) := hW
    rcases hW' φ₀ hp with ⟨L, hL, hsub⟩
    have hbuild : ∀ (M : List (Bool × Set X.carrier)),
        (∀ q, q ∈ M → X.top.IsOpen q.2 ∧ q.2 (φ₀.toFun q.1)) →
        X.top.IsOpen (buildUV M).1 ∧ X.top.IsOpen (buildUV M).2 ∧
        (buildUV M).1 p.1 ∧ (buildUV M).2 p.2 ∧
        (∀ r : X.carrier × X.carrier, (buildUV M).1 r.1 → (buildUV M).2 r.2 →
          ∀ q, q ∈ M → q.2 (if q.1 then r.2 else r.1)) := by
      intro M
      induction M with
      | nil =>
        intro _
        exact ⟨X.top.isOpen_univ, X.top.isOpen_univ, trivial, trivial,
               fun _ _ _ _ h => False.elim (List.not_mem_nil h)⟩
      | cons hd tl ih =>
        intro hM
        have hhd := hM hd (List.mem_cons_self ..)
        have htl := ih (fun q hq => hM q (List.mem_cons_of_mem hd hq))
        rcases hd with ⟨b, S⟩
        cases b
        · simp only [buildUV]
          refine ⟨X.top.isOpen_inter S _ hhd.1 htl.1, htl.2.1,
            ⟨hhd.2, htl.2.2.1⟩, htl.2.2.2.1, fun r hrU hrV q hq => ?_⟩
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact hrU.1
          · exact htl.2.2.2.2 r hrU.2 hrV q hq'
        · simp only [buildUV]
          refine ⟨htl.1, X.top.isOpen_inter S _ hhd.1 htl.2.1,
            htl.2.2.1, ⟨hhd.2, htl.2.2.2.1⟩, fun r hrU hrV q hq => ?_⟩
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact hrV.1
          · exact htl.2.2.2.2 r hrU hrV.2 q hq'
    rcases hbuild L hL with ⟨hU, hV, hpU, hpV, hcov⟩
    exact ⟨(buildUV L).1, (buildUV L).2, hU, hV, hpU, hpV,
      fun r hrU hrV => hsub ⟨fun (b : Bool) => if b then r.2 else r.1, fun _ _ => trivial⟩
        (hcov r hrU hrV)⟩

/-! ## 8. Super H-Sobrification / Reflectivity Definition (Question 1.8) -/

def HasSuperHSobrification (H : RSubsetSystem) (X : T0Space) : Prop :=
  ∃ (Xhat : T0Space) (μ : X.carrier → Xhat.carrier),
    IsSuperHSober H Xhat ∧
    Continuous X.top Xhat.top μ ∧
    ∀ (Y : T0Space), IsSuperHSober H Y →
      ∀ (f : X.carrier → Y.carrier), Continuous X.top Y.top f →
        ∃ (fStar : Xhat.carrier → Y.carrier),
          Continuous Xhat.top Y.top fStar ∧
          (∀ x, fStar (μ x) = f x) ∧
          (∀ g : Xhat.carrier → Y.carrier, Continuous Xhat.top Y.top g →
            (∀ x, g (μ x) = f x) → g = fStar)

/-- If `X` is super H-sober and `X × X` has a super H-sobrification, then `X × X` is super H-sober. -/
theorem superHSober_prod_of_hasSuperHSobrification {H : RSubsetSystem} {X : T0Space}
    (hX : IsSuperHSober H X) (hRef : HasSuperHSobrification H (prodSpace X X)) :
    IsSuperHSober H (prodSpace X X) := by
  rcases hRef with ⟨Xhat, μ, hXhat, hμ, huniv⟩
  rcases huniv X hX Prod.fst (continuous_fst X.top X.top) with ⟨π₁, hπ₁, hπ₁μ, _⟩
  rcases huniv X hX Prod.snd (continuous_snd X.top X.top) with ⟨π₂, hπ₂, hπ₂μ, _⟩
  let g : Xhat.carrier → X.carrier × X.carrier := fun z => (π₁ z, π₂ z)
  have hg : Continuous Xhat.top (prodSpace X X).top g := continuous_prod_mk hπ₁ hπ₂
  have hleft : ∀ p, g (μ p) = p := fun p => by
    show (π₁ (μ p), π₂ (μ p)) = p
    rw [hπ₁μ p, hπ₂μ p]
    cases p; rfl
  have hright : ∀ z, μ (g z) = z := by
    rcases huniv Xhat hXhat μ hμ with ⟨u, _, _, huUniq⟩
    have hid : (id : Xhat.carrier → Xhat.carrier) = u :=
      huUniq id (continuous_id Xhat.top) (fun _ => rfl)
    have hcomp : (fun z => μ (g z)) = u :=
      huUniq (fun z => μ (g z)) (continuous_comp hμ hg) (fun p => by rw [hleft p])
    intro z
    exact congrFun (hcomp.trans hid.symm) z
  let e : Homeo (prodSpace X X) Xhat := ⟨μ, g, hleft, hright, hμ, hg⟩
  exact isSuperHSober_of_homeo e hXhat

/-! ## 9. The Explicit Counterexample Space X = (Nat, tau_upper) -/

def upNat (n : Nat) : Set Nat := fun m => n ≤ m

/-- Well-ordering of Nat: every nonempty predicate on Nat has a least element. -/
theorem nat_exists_min (P : Nat → Prop) (h : ∃ n, P n) :
    ∃ m, P m ∧ ∀ k, P k → m ≤ k := by
  rcases h with ⟨n, hn⟩
  suffices ∀ b, (∃ k, k ≤ b ∧ P k) → ∃ m, P m ∧ ∀ k, P k → m ≤ k from
    this n ⟨n, Nat.le_refl n, hn⟩
  intro b
  induction b with
  | zero =>
    rintro ⟨k, hk0, hPk⟩
    have hk : k = 0 := Nat.eq_zero_of_le_zero hk0
    subst hk
    exact ⟨0, hPk, fun j _ => Nat.zero_le j⟩
  | succ b ih =>
    rintro ⟨k, hkb, hPk⟩
    cases Classical.em (∃ j, j ≤ b ∧ P j) with
    | inl hle => exact ih hle
    | inr hle =>
      refine ⟨b + 1, ?_, ?_⟩
      · have hkeq : k = b + 1 := by
          rcases Nat.lt_or_eq_of_le hkb with hlt | heq
          · exfalso; exact hle ⟨k, Nat.le_of_lt_succ hlt, hPk⟩
          · exact heq
        subst hkeq; exact hPk
      · intro j hPj
        apply Classical.byContradiction
        intro hlt
        have hjb : j ≤ b := Nat.le_of_lt_succ (Nat.lt_of_not_le hlt)
        exact hle ⟨j, hjb, hPj⟩

/-- Upper Alexandrov topology on Nat: open sets are `empty` and `upNat n`. -/
def upperNatTop : TopSpace Nat where
  IsOpen U := U = Set.empty ∨ ∃ n, U = upNat n
  isOpen_univ := Or.inr ⟨0, Set.ext (fun _ => ⟨fun _ => Nat.zero_le _, fun _ => trivial⟩)⟩
  isOpen_inter := fun U V hU hV => by
    rcases hU with rfl | ⟨m, rfl⟩
    · left; apply Set.ext; intro x; exact ⟨fun h => h.1, fun h => False.elim h⟩
    · rcases hV with rfl | ⟨n, rfl⟩
      · left; apply Set.ext; intro x; exact ⟨fun h => h.2, fun h => False.elim h⟩
      · right; refine ⟨Nat.max m n, Set.ext (fun x => ?_)⟩
        simp only [Set.inter, upNat, Nat.max_le]
  isOpen_sUnion := fun ℱ hℱ => by
    cases Classical.em (∃ n, ∃ U, ℱ U ∧ U = upNat n) with
    | inl hne =>
      rcases nat_exists_min (fun n => ∃ U, ℱ U ∧ U = upNat n) hne with ⟨m, ⟨U₀, hU₀, rfl⟩, hmin⟩
      right; refine ⟨m, Set.ext (fun x => ?_)⟩
      constructor
      · rintro ⟨U, hUℱ, hUx⟩
        rcases hℱ U hUℱ with rfl | ⟨n, rfl⟩
        · exact False.elim hUx
        · exact Nat.le_trans (hmin n ⟨upNat n, hUℱ, rfl⟩) hUx
      · intro hmx
        exact ⟨upNat m, hU₀, hmx⟩
    | inr hne =>
      left; apply Set.ext; intro x; constructor
      · rintro ⟨U, hUℱ, hUx⟩
        rcases hℱ U hUℱ with rfl | ⟨n, rfl⟩
        · exact False.elim hUx
        · exact False.elim (hne ⟨n, upNat n, hUℱ, rfl⟩)
      · intro h; exact False.elim h

theorem upperNat_specLe_iff (m n : Nat) : SpecLe upperNatTop m n ↔ m ≤ n := by
  rw [specLe_iff]
  constructor
  · intro h
    exact h (upNat m) (Or.inr ⟨m, rfl⟩) (Nat.le_refl m)
  · intro hmn U hU hmU
    rcases hU with rfl | ⟨k, rfl⟩
    · exact False.elim hmU
    · exact Nat.le_trans hmU hmn

def upperNat : T0Space where
  carrier := Nat
  top := upperNatTop
  t0 := fun m n hmn hnm =>
    Nat.le_antisymm ((upperNat_specLe_iff m n).mp hmn) ((upperNat_specLe_iff n m).mp hnm)

/-- Every compact saturated subset of `upperNat` is `upNat m` for some `m : Nat`. -/
theorem compactSat_upperNat_eq (K : CompactSat upperNatTop) :
    ∃ m : Nat, K.val = upNat m := by
  rcases nat_exists_min K.val K.nonempty with ⟨m, hmK, hmin⟩
  refine ⟨m, Set.ext (fun x => ⟨fun hx => hmin x hx, fun hmx => ?_⟩)⟩
  exact K.saturated m x hmK ((upperNat_specLe_iff m x).mpr hmx)

/-! ## 10. The Irreducible Chain `A₀` in `P_S(upperNat × upperNat)` -/

def X2 : T0Space := prodSpace upperNat upperNat
def Z0 : T0Space := smythSpace X2

def KnSet (n : Nat) : Set (Nat × Nat) :=
  fun p => n ≤ p.1 ∨ 1 ≤ p.2

theorem isOpen_KnSet (n : Nat) : (prodTop upperNatTop upperNatTop).IsOpen (KnSet n) := by
  have h1 : (prodTop upperNatTop upperNatTop).IsOpen (fun p : Nat × Nat => upNat n p.1 ∧ upNat 0 p.2) :=
    isOpen_prod_rect upperNatTop upperNatTop (Or.inr ⟨n, rfl⟩) (Or.inr ⟨0, rfl⟩)
  have h2 : (prodTop upperNatTop upperNatTop).IsOpen (fun p : Nat × Nat => upNat 0 p.1 ∧ upNat 1 p.2) :=
    isOpen_prod_rect upperNatTop upperNatTop (Or.inr ⟨0, rfl⟩) (Or.inr ⟨1, rfl⟩)
  have heq : KnSet n = Set.union (fun p : Nat × Nat => upNat n p.1 ∧ upNat 0 p.2)
                                 (fun p : Nat × Nat => upNat 0 p.1 ∧ upNat 1 p.2) := by
    apply Set.ext; rintro ⟨a, b⟩; simp only [KnSet, Set.union, upNat]
    constructor
    · rintro (h | h)
      · exact Or.inl ⟨h, Nat.zero_le b⟩
      · exact Or.inr ⟨Nat.zero_le a, h⟩
    · rintro (⟨h, _⟩ | ⟨_, h⟩)
      · exact Or.inl h
      · exact Or.inr h
  rw [heq]; exact (prodTop upperNatTop upperNatTop).isOpen_union h1 h2

def Kn (n : Nat) : CompactSat (prodTop upperNatTop upperNatTop) where
  val := KnSet n
  nonempty := ⟨((0 : Nat), (1 : Nat)), Or.inr (Nat.le_refl 1)⟩
  compact := fun ℱ hℱ hsub => by
    rcases hsub (n, 0) (Or.inl (Nat.le_refl n)) with ⟨U₁, hU₁ℱ, hU₁n⟩
    rcases hsub (0, 1) (Or.inr (Nat.le_refl 1)) with ⟨U₂, hU₂ℱ, hU₂1⟩
    refine ⟨[U₁, U₂], ?_, ?_⟩
    · intro U hU
      rcases List.mem_cons.mp hU with rfl | hU'
      · exact hU₁ℱ
      · have hEq := List.mem_singleton.mp hU'
        subst hEq; exact hU₂ℱ
    · rintro ⟨a, b⟩ (ha | hb)
      · refine ⟨U₁, List.mem_cons_self .., ?_⟩
        have hle : SpecLe (prodTop upperNatTop upperNatTop) (n, 0) (a, b) :=
          (prodTop_specLe_iff upperNatTop upperNatTop (n, 0) (a, b)).mpr
            ⟨(upperNat_specLe_iff n a).mpr ha, (upperNat_specLe_iff 0 b).mpr (Nat.zero_le b)⟩
        exact (specLe_iff (prodTop upperNatTop upperNatTop) (n, 0) (a, b)).mp hle U₁ (hℱ U₁ hU₁ℱ) hU₁n
      · refine ⟨U₂, List.mem_cons_of_mem _ (List.mem_singleton_self _), ?_⟩
        have hle : SpecLe (prodTop upperNatTop upperNatTop) (0, 1) (a, b) :=
          (prodTop_specLe_iff upperNatTop upperNatTop (0, 1) (a, b)).mpr
            ⟨(upperNat_specLe_iff 0 a).mpr (Nat.zero_le a), (upperNat_specLe_iff 1 b).mpr hb⟩
        exact (specLe_iff (prodTop upperNatTop upperNatTop) (0, 1) (a, b)).mp hle U₂ (hℱ U₂ hU₂ℱ) hU₂1
  saturated := isSaturated_of_isOpen (prodTop upperNatTop upperNatTop) (isOpen_KnSet n)

def R0Set : Set (Nat × Nat) := fun p => 1 ≤ p.2

theorem isOpen_R0Set : (prodTop upperNatTop upperNatTop).IsOpen R0Set := by
  have h : (prodTop upperNatTop upperNatTop).IsOpen (fun p : Nat × Nat => upNat 0 p.1 ∧ upNat 1 p.2) :=
    isOpen_prod_rect upperNatTop upperNatTop (Or.inr ⟨0, rfl⟩) (Or.inr ⟨1, rfl⟩)
  have heq : R0Set = (fun p : Nat × Nat => upNat 0 p.1 ∧ upNat 1 p.2) := by
    apply Set.ext; rintro ⟨a, b⟩; simp only [R0Set, upNat]
    exact ⟨fun hb => ⟨Nat.zero_le a, hb⟩, fun h => h.2⟩
  rw [heq]; exact h

def R0 : CompactSat (prodTop upperNatTop upperNatTop) where
  val := R0Set
  nonempty := ⟨((0 : Nat), (1 : Nat)), Nat.le_refl 1⟩
  compact := fun ℱ hℱ hsub => by
    rcases hsub (0, 1) (Nat.le_refl 1) with ⟨U₀, hU₀ℱ, hU₀1⟩
    refine ⟨[U₀], ?_, ?_⟩
    · intro U hU
      have hEq := List.mem_singleton.mp hU
      subst hEq; exact hU₀ℱ
    · rintro ⟨a, b⟩ hb
      refine ⟨U₀, List.mem_singleton_self _, ?_⟩
      have hle : SpecLe (prodTop upperNatTop upperNatTop) (0, 1) (a, b) :=
        (prodTop_specLe_iff upperNatTop upperNatTop (0, 1) (a, b)).mpr
          ⟨(upperNat_specLe_iff 0 a).mpr (Nat.zero_le a), (upperNat_specLe_iff 1 b).mpr hb⟩
      exact (specLe_iff (prodTop upperNatTop upperNatTop) (0, 1) (a, b)).mp hle U₀ (hℱ U₀ hU₀ℱ) hU₀1
  saturated := isSaturated_of_isOpen (prodTop upperNatTop upperNatTop) isOpen_R0Set

theorem Kn_specLe_Kn {m n : Nat} (hmn : m ≤ n) : SpecLe Z0.top (Kn m) (Kn n) := by
  show SpecLe (smythTop (prodTop upperNatTop upperNatTop)) (Kn m) (Kn n)
  rw [smythTop_specLe_iff]
  rintro ⟨a, b⟩ (ha | hb)
  · exact Or.inl (Nat.le_trans hmn ha)
  · exact Or.inr hb

theorem Kn_specLe_R0 (n : Nat) : SpecLe Z0.top (Kn n) R0 := by
  show SpecLe (smythTop (prodTop upperNatTop upperNatTop)) (Kn n) R0
  rw [smythTop_specLe_iff]
  intro p hp
  exact Or.inr hp

def A0 : Set Z0.carrier := fun K => ∃ n : Nat, K = Kn n

theorem isIrreducible_A0 : IsIrreducible Z0.top A0 := by
  refine ⟨⟨Kn 0, 0, rfl⟩, fun B C hB hC hsub => ?_⟩
  apply Classical.byContradiction
  intro h
  have hnB : ¬ Set.Subset A0 B := fun h1 => h (Or.inl h1)
  have hnC : ¬ Set.Subset A0 C := fun h2 => h (Or.inr h2)
  have hexB : ∃ m, ¬ B (Kn m) := by
    apply Classical.byContradiction
    intro hall
    apply hnB; rintro K ⟨m, rfl⟩
    apply Classical.byContradiction
    intro hnm; exact hall ⟨m, hnm⟩
  have hexC : ∃ n, ¬ C (Kn n) := by
    apply Classical.byContradiction
    intro hall
    apply hnC; rintro K ⟨n, rfl⟩
    apply Classical.byContradiction
    intro hnn; exact hall ⟨n, hnn⟩
  rcases hexB with ⟨m, hm⟩
  rcases hexC with ⟨n, hn⟩
  let p := Nat.max m n
  have hpB : ¬ B (Kn p) := fun hBp => hm (isClosed_lower Z0.top hB (Kn_specLe_Kn (Nat.le_max_left m n)) hBp)
  have hpC : ¬ C (Kn p) := fun hCp => hn (isClosed_lower Z0.top hC (Kn_specLe_Kn (Nat.le_max_right m n)) hCp)
  rcases hsub (Kn p) ⟨p, rfl⟩ with h1 | h2
  · exact hpB h1
  · exact hpC h2

/-! ## 11. The Counterexample R-Subset System `H_ce` -/

def H_ce : RSubsetSystem where
  H W B := (∃ w : W.carrier, B = Set.singleton w) ∨
           (∃ f : Z0.carrier → W.carrier, Continuous Z0.top W.top f ∧ B = Set.image f A0)
  singleton_mem := fun _ x => Or.inl ⟨x, rfl⟩
  irreducible_mem := fun W B hB => by
    rcases hB with ⟨w, rfl⟩ | ⟨f, hf, rfl⟩
    · exact isIrreducible_singleton W.top w
    · exact isIrreducible_image hf isIrreducible_A0
  image_mem := fun W₁ W₂ g hg B hB => by
    rcases hB with ⟨w, rfl⟩ | ⟨f, hf, rfl⟩
    · left; exact ⟨g w, Set.image_singleton g w⟩
    · right; exact ⟨fun z => g (f z), continuous_comp hg hf, Set.image_comp g f A0⟩

/-! ## 12. Proof that `upperNat` IS Super `H_ce`-Sober -/

/-- Bounded nonempty subset of Nat has a maximum element. -/
theorem nat_exists_max_of_bounded (P : Nat → Prop) (M : Nat)
    (hne : ∃ n, P n) (hbdd : ∀ n, P n → n ≤ M) :
    ∃ m, P m ∧ ∀ k, P k → k ≤ m := by
  induction M generalizing P with
  | zero =>
    rcases hne with ⟨n, hPn⟩
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero (hbdd n hPn)
    subst hn0
    exact ⟨0, hPn, fun k hPk => hbdd k hPk⟩
  | succ M ih =>
    cases Classical.em (P (M + 1)) with
    | inl htop => exact ⟨M + 1, htop, hbdd⟩
    | inr htop =>
      apply ih P hne
      intro n hPn
      rcases Nat.lt_or_eq_of_le (hbdd n hPn) with hlt | heq
      · exact Nat.le_of_lt_succ hlt
      · exfalso; subst heq; exact htop hPn

theorem upperNat_isSuperHSober : IsSuperHSober H_ce upperNat := by
  apply isHSober_of_exists
  intro ℬ hℬ
  rcases hℬ with ⟨K, rfl⟩ | ⟨f, hf, rfl⟩
  · exact ⟨K, rfl⟩
  · -- f : Z0 → P_S(upperNat) is continuous, hence monotone.
    -- Since Kn n ≤ R0 for all n, f(Kn n) ≤ f(R0) for all n.
    rcases compactSat_upperNat_eq (f R0) with ⟨M, hM⟩
    let P : Nat → Prop := fun k => ∃ n : Nat, (f (Kn n)).val = upNat k
    have hne : ∃ k, P k := by
      rcases compactSat_upperNat_eq (f (Kn 0)) with ⟨k, hk⟩
      exact ⟨k, 0, hk⟩
    have hbdd : ∀ k, P k → k ≤ M := by
      rintro k ⟨n, hn⟩
      have hle : SpecLe (smythTop upperNatTop) (f (Kn n)) (f R0) :=
        continuous_monotone hf (Kn_specLe_R0 n)
      have hsub : Set.Subset (f R0).val (f (Kn n)).val :=
        (smythTop_specLe_iff upperNatTop _ _).mp hle
      rw [hM, hn] at hsub
      exact hsub M (Nat.le_refl M)
    rcases nat_exists_max_of_bounded P M hne hbdd with ⟨kMax, ⟨n₀, hn₀⟩, hmax⟩
    refine ⟨f (Kn n₀), ?_⟩
    rw [closure_eq_iff]
    intro 𝒲 h𝒲
    constructor
    · rintro ⟨K, ⟨_, ⟨n, rfl⟩, rfl⟩, hK𝒲⟩
      rcases compactSat_upperNat_eq (f (Kn n)) with ⟨kn, hkn⟩
      have hkn_le : kn ≤ kMax := hmax kn ⟨n, hkn⟩
      have hle : SpecLe (smythTop upperNatTop) (f (Kn n)) (f (Kn n₀)) := by
        apply (smythTop_specLe_iff upperNatTop (f (Kn n)) (f (Kn n₀))).mpr
        rw [hn₀, hkn]
        intro x hx; exact Nat.le_trans hkn_le hx
      exact ⟨f (Kn n₀), rfl, (specLe_iff (smythTop upperNatTop) _ _).mp hle 𝒲 h𝒲 hK𝒲⟩
    · rintro ⟨K, rfl, hK𝒲⟩
      exact ⟨f (Kn n₀), ⟨Kn n₀, ⟨n₀, rfl⟩, rfl⟩, hK𝒲⟩

/-! ## 13. Proof that `upperNat × upperNat` is NOT Super `H_ce`-Sober -/

theorem upperNat_prod_not_isSuperHSober : ¬ IsSuperHSober H_ce (prodSpace upperNat upperNat) := by
  intro hSober
  have hA0_mem : H_ce.H Z0 A0 :=
    Or.inr ⟨id, continuous_id Z0.top, Set.ext (fun K => ⟨fun h => ⟨K, h, rfl⟩, fun ⟨_, h, rfl⟩ => h⟩)⟩
  rcases hSober A0 hA0_mem with ⟨KStar, hEq, _⟩
  have hchar := (closure_eq_iff Z0.top A0 (Set.singleton KStar)).mp hEq
  -- For every n, KStar ⊆ KnSet n because Box (KnSet n) is open and contains Kn n ∈ A0.
  have hsubKn : ∀ n : Nat, Set.Subset KStar.val (KnSet n) := by
    intro n
    have hopen : Z0.top.IsOpen (Box X2.top (KnSet n)) := isOpen_box X2.top (isOpen_KnSet n)
    have h1 : ∃ K, A0 K ∧ Box X2.top (KnSet n) K := ⟨Kn n, ⟨n, rfl⟩, fun _ hx => hx⟩
    rcases (hchar (Box X2.top (KnSet n)) hopen).mp h1 with ⟨K, rfl, hK⟩
    exact hK
  -- Hence KStar ⊆ R0Set (since (a, b) ∈ KnSet (a + 1) forces 1 ≤ b).
  have hsubR0 : Set.Subset KStar.val R0Set := by
    rintro ⟨a, b⟩ hab
    have hmem : KnSet (Nat.succ a) (a, b) := hsubKn (Nat.succ a) (a, b) hab
    rcases hmem with ha | hb
    · exact False.elim (Nat.not_succ_le_self a ha)
    · exact hb
  -- Since Box R0Set is open and contains KStar, some Kn n ∈ A0 must lie in Box R0Set.
  have h2 : ∃ K, Set.singleton KStar K ∧ Box X2.top R0Set K := ⟨KStar, rfl, hsubR0⟩
  have hopenR0 : Z0.top.IsOpen (Box X2.top R0Set) := isOpen_box X2.top isOpen_R0Set
  rcases (hchar (Box X2.top R0Set) hopenR0).mpr h2 with ⟨_, ⟨n, rfl⟩, hKnR0⟩
  -- Contradiction: (n, 0) ∈ Kn n, but (n, 0) ∉ R0Set.
  have h0 : 1 ≤ 0 := hKnR0 (n, (0 : Nat)) (Or.inl (Nat.le_refl n))
  exact Nat.not_succ_le_zero 0 h0

/-! ## 14. Main Theorems: Disproofs of Questions 1.3, 1.4, and 1.8 -/

/-- Disproof of Question 1.3 (arXiv:2109.11299):
    The product of two super H-sober spaces need NOT be super H-sober. -/
theorem question_1_3_false :
    ∃ (H : RSubsetSystem) (X : T0Space),
      IsSuperHSober H X ∧ ¬ IsSuperHSober H (prodSpace X X) :=
  ⟨H_ce, upperNat, upperNat_isSuperHSober, upperNat_prod_not_isSuperHSober⟩

/-- Disproof of Question 1.4 (arXiv:2109.11299):
    For a T_0 space T and a super H-sober space Y, the function space Top_0(T, Y)
    equipped with the topology of pointwise convergence need NOT be super H-sober. -/
theorem question_1_4_false :
    ∃ (H : RSubsetSystem) (T Y : T0Space),
      IsSuperHSober H Y ∧ ¬ IsSuperHSober H (pointwiseSpace T Y) := by
  refine ⟨H_ce, discBool, upperNat, upperNat_isSuperHSober, ?_⟩
  intro hPt
  have hProd : IsSuperHSober H_ce (prodSpace upperNat upperNat) :=
    isSuperHSober_of_homeo
      ⟨(pointwiseBoolHomeoProd upperNat).invFun,
       (pointwiseBoolHomeoProd upperNat).toFun,
       (pointwiseBoolHomeoProd upperNat).right_inv,
       (pointwiseBoolHomeoProd upperNat).left_inv,
       (pointwiseBoolHomeoProd upperNat).cont_inv,
       (pointwiseBoolHomeoProd upperNat).cont_to⟩
      hPt
  exact upperNat_prod_not_isSuperHSober hProd

/-- Disproof of Question 1.8 (arXiv:2109.11299):
    There exist an R-subset system H and a T_0 space X having NO super H-sobrification;
    equivalently, SH-Sob is NOT reflective in Top_0. -/
theorem question_1_8_false :
    ∃ (H : RSubsetSystem) (X : T0Space), ¬ HasSuperHSobrification H X := by
  refine ⟨H_ce, prodSpace upperNat upperNat, ?_⟩
  intro hRef
  exact upperNat_prod_not_isSuperHSober
    (superHSober_prod_of_hasSuperHSobrification upperNat_isSuperHSober hRef)

end SuperHSoberCounterexample

#print axioms SuperHSoberCounterexample.question_1_3_false
#print axioms SuperHSoberCounterexample.question_1_4_false
#print axioms SuperHSoberCounterexample.question_1_8_false
