/-
  FORM-21081 (Part 2): Resolution of Question 1.6 (negative) and the H^D, H^R
  parts of Question 1.7 (positive) from M. Jin, H. Miao, and Q. Li,
  "On some open problems concerning strong d-spaces and super H-sober spaces"
  (arXiv:2109.11299).

  Pure Lean 4 (v4.36.0), Init-only, zero external imports, zero custom axioms.
-/

namespace StrongDSpacesPart2

/-! ### 1. Basic Set Operations -/

abbrev Set (α : Type u) := α → Prop

def Set.empty {α : Type u} : Set α := fun _ => False
def Set.univ {α : Type u} : Set α := fun _ => True
def Set.inter {α : Type u} (A B : Set α) : Set α := fun x => A x ∧ B x
def Set.union {α : Type u} (A B : Set α) : Set α := fun x => A x ∨ B x
def Set.sUnion {α : Type u} (F : Set (Set α)) : Set α := fun x => ∃ U, F U ∧ U x
def Set.compl {α : Type u} (A : Set α) : Set α := fun x => ¬ A x
def Set.singleton {α : Type u} (a : α) : Set α := fun x => x = a
def Set.image {α : Type u} {β : Type v} (f : α → β) (A : Set α) : Set β :=
  fun y => ∃ x, A x ∧ f x = y
def Set.preimage {α : Type u} {β : Type v} (f : α → β) (B : Set β) : Set α :=
  fun x => B (f x)
def Set.Nonempty {α : Type u} (A : Set α) : Prop := ∃ x, A x
def Set.Subset {α : Type u} (A B : Set α) : Prop := ∀ x, A x → B x

theorem set_ext {α : Type u} {A B : Set α} (h : ∀ x, A x ↔ B x) : A = B :=
  funext fun x => propext (h x)

/-! ### 2. T0 Topological Spaces and Fundamental Notions -/

structure T0Space where
  Carrier : Type
  IsOpen : Set Carrier → Prop
  isOpen_univ : IsOpen Set.univ
  isOpen_inter : ∀ U V, IsOpen U → IsOpen V → IsOpen (Set.inter U V)
  isOpen_sUnion : ∀ F, (∀ U, F U → IsOpen U) → IsOpen (Set.sUnion F)
  t0 : ∀ x y : Carrier, (∀ U, IsOpen U → (U x ↔ U y)) → x = y

theorem T0Space.isOpen_empty (X : T0Space) : X.IsOpen Set.empty := by
  have h : Set.empty = Set.sUnion (Set.empty : Set (Set X.Carrier)) :=
    set_ext fun _ => ⟨False.elim, fun ⟨_, hF, _⟩ => hF⟩
  rw [h]
  exact X.isOpen_sUnion _ fun _ hF => False.elim hF

theorem T0Space.isOpen_union (X : T0Space) {U V : Set X.Carrier}
    (hU : X.IsOpen U) (hV : X.IsOpen V) : X.IsOpen (Set.union U V) := by
  have h : Set.union U V = Set.sUnion (fun W => W = U ∨ W = V) :=
    set_ext fun x => ⟨
      fun hx => match hx with
        | Or.inl h1 => ⟨U, Or.inl rfl, h1⟩
        | Or.inr h2 => ⟨V, Or.inr rfl, h2⟩,
      fun ⟨W, hW, hx⟩ => match hW with
        | Or.inl h1 => Or.inl (h1 ▸ hx)
        | Or.inr h2 => Or.inr (h2 ▸ hx)⟩
  rw [h]
  exact X.isOpen_sUnion _ fun W hW => match hW with
    | Or.inl h1 => h1 ▸ hU
    | Or.inr h2 => h2 ▸ hV

def IsClosed (X : T0Space) (F : Set X.Carrier) : Prop :=
  X.IsOpen (Set.compl F)

def closure (X : T0Space) (A : Set X.Carrier) : Set X.Carrier :=
  fun x => ∀ U, X.IsOpen U → U x → ∃ a, A a ∧ U a

theorem subset_closure (X : T0Space) (A : Set X.Carrier) : Set.Subset A (closure X A) :=
  fun x hx _ _ hUx => ⟨x, hx, hUx⟩

theorem isClosed_closure (X : T0Space) (A : Set X.Carrier) : IsClosed X (closure X A) := by
  have h : Set.compl (closure X A) =
      Set.sUnion (fun U => X.IsOpen U ∧ ∀ a, A a → ¬ U a) := by
    apply set_ext; intro x; constructor
    · intro hnx
      have h1 : ∃ U, X.IsOpen U ∧ U x ∧ ¬ ∃ a, A a ∧ U a := by
        apply Classical.byContradiction
        intro h2
        apply hnx
        intro U hU hUx
        apply Classical.byContradiction
        intro h3
        exact h2 ⟨U, hU, hUx, h3⟩
      rcases h1 with ⟨U, hU, hUx, hna⟩
      exact ⟨U, ⟨hU, fun a ha hUa => hna ⟨a, ha, hUa⟩⟩, hUx⟩
    · rintro ⟨_, ⟨_, hna⟩, hUx⟩ hx
      rcases hx _ (by assumption) hUx with ⟨a, ha, hUa⟩
      exact hna a ha hUa
  unfold IsClosed
  rw [h]
  exact X.isOpen_sUnion _ fun _ hU => hU.1

theorem closure_eq_self_of_isClosed (X : T0Space) {F : Set X.Carrier} (hF : IsClosed X F) :
    closure X F = F := by
  apply set_ext; intro x; constructor
  · intro hx
    apply Classical.byContradiction
    intro hnx
    rcases hx (Set.compl F) hF hnx with ⟨a, ha, hna⟩
    exact hna ha
  · exact subset_closure X F x

theorem closure_mono (X : T0Space) {A B : Set X.Carrier} (h : Set.Subset A B) :
    Set.Subset (closure X A) (closure X B) :=
  fun _ hx U hU hUx => let ⟨a, ha, hUa⟩ := hx U hU hUx; ⟨a, h a ha, hUa⟩

theorem closure_minimal (X : T0Space) {A F : Set X.Carrier}
    (hF : IsClosed X F) (hAF : Set.Subset A F) : Set.Subset (closure X A) F := by
  have h := closure_mono X hAF
  rw [closure_eq_self_of_isClosed X hF] at h
  exact h

def specLe (X : T0Space) (x y : X.Carrier) : Prop :=
  ∀ U, X.IsOpen U → U x → U y

theorem specLe_refl (X : T0Space) (x : X.Carrier) : specLe X x x :=
  fun _ _ h => h

theorem specLe_trans (X : T0Space) {x y z : X.Carrier}
    (h1 : specLe X x y) (h2 : specLe X y z) : specLe X x z :=
  fun U hU hx => h2 U hU (h1 U hU hx)

theorem specLe_antisymm (X : T0Space) {x y : X.Carrier}
    (h1 : specLe X x y) (h2 : specLe X y x) : x = y :=
  X.t0 x y fun U hU => ⟨h1 U hU, h2 U hU⟩

theorem mem_closure_singleton_iff (X : T0Space) (x y : X.Carrier) :
    closure X (Set.singleton y) x ↔ specLe X x y := by
  constructor
  · intro hx U hU hUx
    rcases hx U hU hUx with ⟨a, ha, hUa⟩
    exact ha ▸ hUa
  · intro hle U hU hUx
    exact ⟨y, rfl, hle U hU hUx⟩

theorem closure_singleton_eq_iff (X : T0Space) (x y : X.Carrier) :
    closure X (Set.singleton x) = closure X (Set.singleton y) ↔ x = y := by
  constructor
  · intro h
    apply specLe_antisymm X
    · rw [← mem_closure_singleton_iff, ← h, mem_closure_singleton_iff]
      exact specLe_refl X x
    · rw [← mem_closure_singleton_iff, h, mem_closure_singleton_iff]
      exact specLe_refl X y
  · intro h; rw [h]

def IsSaturated (X : T0Space) (A : Set X.Carrier) : Prop :=
  ∀ x y, A x → specLe X x y → A y

def upClosure (X : T0Space) (A : Set X.Carrier) : Set X.Carrier :=
  fun y => ∃ x, A x ∧ specLe X x y

theorem subset_upClosure (X : T0Space) (A : Set X.Carrier) : Set.Subset A (upClosure X A) :=
  fun x hx => ⟨x, hx, specLe_refl X x⟩

theorem isSaturated_upClosure (X : T0Space) (A : Set X.Carrier) :
    IsSaturated X (upClosure X A) :=
  fun _ _ ⟨a, ha, hax⟩ hxy => ⟨a, ha, specLe_trans X hax hxy⟩

theorem upClosure_subset_open_iff (X : T0Space) (A : Set X.Carrier) {U : Set X.Carrier}
    (hU : X.IsOpen U) : Set.Subset (upClosure X A) U ↔ Set.Subset A U := by
  constructor
  · intro h x hx; exact h x (subset_upClosure X A x hx)
  · intro h y ⟨x, hx, hxy⟩; exact hxy U hU (h x hx)

def IsCompact (X : T0Space) (K : Set X.Carrier) : Prop :=
  ∀ F : Set (Set X.Carrier),
    (∀ U, F U → X.IsOpen U) →
    (∀ x, K x → ∃ U, F U ∧ U x) →
    ∃ L : List (Set X.Carrier), (∀ U, U ∈ L → F U) ∧ (∀ x, K x → ∃ U, U ∈ L ∧ U x)

theorem isCompact_upClosure (X : T0Space) {A : Set X.Carrier} (hA : IsCompact X A) :
    IsCompact X (upClosure X A) := by
  intro F hF hcov
  have hcovA : ∀ x, A x → ∃ U, F U ∧ U x :=
    fun x hx => hcov x (subset_upClosure X A x hx)
  rcases hA F hF hcovA with ⟨L, hLF, hLcov⟩
  refine ⟨L, hLF, ?_⟩
  intro y ⟨x, hx, hxy⟩
  rcases hLcov x hx with ⟨U, hUL, hUx⟩
  exact ⟨U, hUL, hxy U (hF U (hLF U hUL)) hUx⟩

theorem isCompact_inter_closed (X : T0Space) {K A : Set X.Carrier}
    (hK : IsCompact X K) (hA : IsClosed X A) : IsCompact X (Set.inter K A) := by
  intro F hF hcov
  let F' : Set (Set X.Carrier) := fun U => F U ∨ U = Set.compl A
  have hF' : ∀ U, F' U → X.IsOpen U := fun U hU => match hU with
    | Or.inl h => hF U h
    | Or.inr h => h ▸ hA
  have hcovK : ∀ x, K x → ∃ U, F' U ∧ U x := by
    intro x hx
    by_cases hAx : A x
    · rcases hcov x ⟨hx, hAx⟩ with ⟨U, hUF, hUx⟩
      exact ⟨U, Or.inl hUF, hUx⟩
    · exact ⟨Set.compl A, Or.inr rfl, hAx⟩
  rcases hK F' hF' hcovK with ⟨L', hL'F', hL'cov⟩
  -- Filter out sets that are not in F
  letI : DecidablePred F := fun U => Classical.propDecidable (F U)
  refine ⟨L'.filter (fun U => decide (F U)), ?_, ?_⟩
  · intro U hU
    rw [List.mem_filter] at hU
    exact of_decide_eq_true hU.2
  · intro x ⟨hxK, hxA⟩
    rcases hL'cov x hxK with ⟨U, hUL', hUx⟩
    cases hL'F' U hUL' with
    | inl hUF =>
      refine ⟨U, ?_, hUx⟩
      rw [List.mem_filter]
      exact ⟨hUL', decide_eq_true hUF⟩
    | inr hUc =>
      rw [hUc] at hUx
      exact False.elim (hUx hxA)

def IsIrreducible (X : T0Space) (A : Set X.Carrier) : Prop :=
  A.Nonempty ∧
  ∀ U V, X.IsOpen U → X.IsOpen V →
    (Set.inter A U).Nonempty → (Set.inter A V).Nonempty →
    (Set.inter A (Set.inter U V)).Nonempty

theorem isIrreducible_singleton (X : T0Space) (x : X.Carrier) :
    IsIrreducible X (Set.singleton x) :=
  ⟨⟨x, rfl⟩, fun _ _ _ _ ⟨_, ha, hUa⟩ ⟨_, hb, hVb⟩ => ⟨x, rfl, ha ▸ hUa, hb ▸ hVb⟩⟩

def Continuous (X Y : T0Space) (f : X.Carrier → Y.Carrier) : Prop :=
  ∀ V, Y.IsOpen V → X.IsOpen (Set.preimage f V)

theorem continuous_id (X : T0Space) : Continuous X X id :=
  fun _ hV => hV

theorem continuous_comp {X Y Z : T0Space} {f : X.Carrier → Y.Carrier} {g : Y.Carrier → Z.Carrier}
    (hg : Continuous Y Z g) (hf : Continuous X Y f) : Continuous X Z (fun x => g (f x)) :=
  fun W hW => hf _ (hg W hW)

theorem continuous_const (X Y : T0Space) (y : Y.Carrier) :
    Continuous X Y (fun _ => y) := by
  intro V _
  by_cases hVy : V y
  · have h : Set.preimage (fun _ : X.Carrier => y) V = Set.univ :=
      set_ext fun _ => ⟨fun _ => trivial, fun _ => hVy⟩
    rw [h]; exact X.isOpen_univ
  · have h : Set.preimage (fun _ : X.Carrier => y) V = Set.empty :=
      set_ext fun _ => ⟨fun h1 => hVy h1, False.elim⟩
    rw [h]; exact X.isOpen_empty

theorem continuous_mono {X Y : T0Space} {f : X.Carrier → Y.Carrier}
    (hf : Continuous X Y f) {x₁ x₂ : X.Carrier} (h : specLe X x₁ x₂) :
    specLe Y (f x₁) (f x₂) :=
  fun V hV hVx => h (Set.preimage f V) (hf V hV) hVx

theorem isIrreducible_image {X Y : T0Space} {f : X.Carrier → Y.Carrier}
    (hf : Continuous X Y f) {A : Set X.Carrier} (hA : IsIrreducible X A) :
    IsIrreducible Y (Set.image f A) := by
  refine ⟨?_, ?_⟩
  · rcases hA.1 with ⟨x, hx⟩
    exact ⟨f x, x, hx, rfl⟩
  · intro U V hU hV ⟨_, ⟨x₁, hx₁, rfl⟩, hUx₁⟩ ⟨_, ⟨x₂, hx₂, rfl⟩, hVx₂⟩
    rcases hA.2 (Set.preimage f U) (Set.preimage f V) (hf U hU) (hf V hV)
      ⟨x₁, hx₁, hUx₁⟩ ⟨x₂, hx₂, hVx₂⟩ with ⟨x, hx, hUx, hVx⟩
    exact ⟨f x, ⟨x, hx, rfl⟩, hUx, hVx⟩

theorem isCompact_image {X Y : T0Space} {f : X.Carrier → Y.Carrier}
    (hf : Continuous X Y f) {K : Set X.Carrier} (hK : IsCompact X K) :
    IsCompact Y (Set.image f K) := by
  intro F hF hcov
  let G : Set (Set X.Carrier) := fun W => ∃ V, F V ∧ W = Set.preimage f V
  have hG : ∀ W, G W → X.IsOpen W := fun _ ⟨V, hFV, hW⟩ => hW ▸ hf V (hF V hFV)
  have hcovK : ∀ x, K x → ∃ W, G W ∧ W x := by
    intro x hx
    rcases hcov (f x) ⟨x, hx, rfl⟩ with ⟨V, hFV, hVx⟩
    exact ⟨Set.preimage f V, ⟨V, hFV, rfl⟩, hVx⟩
  rcases hK G hG hcovK with ⟨L, hLG, hLcov⟩
  -- For each W in L, choose V with F V ∧ W = preimage f V
  have hchoice : ∀ W, G W → ∃ V, F V ∧ W = Set.preimage f V := fun _ h => h
  letI : DecidablePred G := fun W => Classical.propDecidable (G W)
  let pick : Set X.Carrier → Set Y.Carrier := fun W =>
    if h : G W then Classical.choose (hchoice W h) else Set.empty
  refine ⟨L.map pick, ?_, ?_⟩
  · intro V hV
    rw [List.mem_map] at hV
    rcases hV with ⟨W, hWL, rfl⟩
    have hGW : G W := hLG W hWL
    simp only [pick, hGW, ↓reduceDIte]
    exact (Classical.choose_spec (hchoice W hGW)).1
  · rintro y ⟨x, hx, rfl⟩
    rcases hLcov x hx with ⟨W, hWL, hWx⟩
    have hGW : G W := hLG W hWL
    refine ⟨pick W, List.mem_map_of_mem hWL, ?_⟩
    simp only [pick, hGW, ↓reduceDIte]
    have heq := (Classical.choose_spec (hchoice W hGW)).2
    rw [heq] at hWx
    exact hWx

/-! ### 3. Smyth Power Space P_S(X) -/

structure KSat (X : T0Space) where
  val : Set X.Carrier
  nonempty : val.Nonempty
  compact : IsCompact X val
  saturated : IsSaturated X val

theorem KSat.ext {X : T0Space} {K₁ K₂ : KSat X} (h : K₁.val = K₂.val) : K₁ = K₂ := by
  cases K₁; cases K₂; simp only at h; subst h; rfl

def boxSet (X : T0Space) (U : Set X.Carrier) : Set (KSat X) :=
  fun K => Set.Subset K.val U

def SmythPower (X : T0Space) : T0Space where
  Carrier := KSat X
  IsOpen O := ∀ K, O K → ∃ U, X.IsOpen U ∧ boxSet X U K ∧ Set.Subset (boxSet X U) O
  isOpen_univ := fun _ _ => ⟨Set.univ, X.isOpen_univ, fun _ _ => trivial, fun _ _ => trivial⟩
  isOpen_inter := fun O₁ O₂ h₁ h₂ K ⟨hK₁, hK₂⟩ =>
    let ⟨U₁, hU₁, hKU₁, hsub₁⟩ := h₁ K hK₁
    let ⟨U₂, hU₂, hKU₂, hsub₂⟩ := h₂ K hK₂
    ⟨Set.inter U₁ U₂, X.isOpen_inter U₁ U₂ hU₁ hU₂,
      fun x hx => ⟨hKU₁ x hx, hKU₂ x hx⟩,
      fun L hL => ⟨hsub₁ L (fun x hx => (hL x hx).1), hsub₂ L (fun x hx => (hL x hx).2)⟩⟩
  isOpen_sUnion := fun F hF K ⟨O, hFO, hKO⟩ =>
    let ⟨U, hU, hKU, hsub⟩ := hF O hFO K hKO
    ⟨U, hU, hKU, fun L hL => ⟨O, hFO, hsub L hL⟩⟩
  t0 := by
    intro K₁ K₂ h
    apply KSat.ext
    apply set_ext; intro x; constructor
    · intro hx
      apply Classical.byContradiction
      intro hnx
      -- U = X \ closure {x} is open, contains K₂? Wait:
      -- If x ∉ K₂, then since K₂ is saturated, K₂ ⊆ compl (closure {x})?
      -- Wait: y ∈ K₂ and y ≤ x implies x ∈ K₂, contradiction!
      let U : Set X.Carrier := Set.compl (closure X (Set.singleton x))
      have hU : X.IsOpen U := isClosed_closure X (Set.singleton x)
      have hboxU : (∀ K, boxSet X U K → ∃ V, X.IsOpen V ∧ boxSet X V K ∧ Set.Subset (boxSet X V) (boxSet X U)) :=
        fun _ hK => ⟨U, hU, hK, fun _ hL => hL⟩
      have hK₂U : boxSet X U K₂ := by
        intro y hy hcl
        rw [mem_closure_singleton_iff] at hcl
        exact hnx (K₂.saturated y x hy hcl)
      have hK₁U : boxSet X U K₁ := (h (boxSet X U) hboxU).mpr hK₂U
      exact hK₁U x hx (subset_closure X (Set.singleton x) x rfl)
    · intro hx
      apply Classical.byContradiction
      intro hnx
      let U : Set X.Carrier := Set.compl (closure X (Set.singleton x))
      have hU : X.IsOpen U := isClosed_closure X (Set.singleton x)
      have hboxU : (∀ K, boxSet X U K → ∃ V, X.IsOpen V ∧ boxSet X V K ∧ Set.Subset (boxSet X V) (boxSet X U)) :=
        fun _ hK => ⟨U, hU, hK, fun _ hL => hL⟩
      have hK₁U : boxSet X U K₁ := by
        intro y hy hcl
        rw [mem_closure_singleton_iff] at hcl
        exact hnx (K₁.saturated y x hy hcl)
      have hK₂U : boxSet X U K₂ := (h (boxSet X U) hboxU).mp hK₁U
      exact hK₂U x hx (subset_closure X (Set.singleton x) x rfl)

theorem isOpen_boxSet (X : T0Space) {U : Set X.Carrier} (hU : X.IsOpen U) :
    (SmythPower X).IsOpen (boxSet X U) :=
  fun _ hK => ⟨U, hU, hK, fun _ hL => hL⟩

theorem smythPower_specLe_iff (X : T0Space) (K₁ K₂ : KSat X) :
    specLe (SmythPower X) K₁ K₂ ↔ Set.Subset K₂.val K₁.val := by
  constructor
  · intro hle x hx
    apply Classical.byContradiction
    intro hnx
    let U : Set X.Carrier := Set.compl (closure X (Set.singleton x))
    have hU : X.IsOpen U := isClosed_closure X (Set.singleton x)
    have hK₁U : boxSet X U K₁ := by
      intro y hy hcl
      rw [mem_closure_singleton_iff] at hcl
      exact hnx (K₁.saturated y x hy hcl)
    have hK₂U : boxSet X U K₂ := hle (boxSet X U) (isOpen_boxSet X hU) hK₁U
    exact hK₂U x hx (subset_closure X (Set.singleton x) x rfl)
  · intro hsub O hO hOK₁
    rcases hO K₁ hOK₁ with ⟨U, _, hK₁U, hUO⟩
    exact hUO K₂ (fun x hx => hK₁U x (hsub x hx))

def smythMap {X Y : T0Space} (f : X.Carrier → Y.Carrier) (hf : Continuous X Y f)
    (K : KSat X) : KSat Y where
  val := upClosure Y (Set.image f K.val)
  nonempty := let ⟨x, hx⟩ := K.nonempty; ⟨f x, subset_upClosure Y _ (f x) ⟨x, hx, rfl⟩⟩
  compact := isCompact_upClosure Y (isCompact_image hf K.compact)
  saturated := isSaturated_upClosure Y _

theorem continuous_smythMap {X Y : T0Space} {f : X.Carrier → Y.Carrier} (hf : Continuous X Y f) :
    Continuous (SmythPower X) (SmythPower Y) (smythMap f hf) := by
  intro O hO K hOK
  rcases hO (smythMap f hf K) hOK with ⟨V, hV, hKV, hVO⟩
  refine ⟨Set.preimage f V, hf V hV, ?_, ?_⟩
  · intro x hx
    exact hKV (f x) (subset_upClosure Y _ (f x) ⟨x, hx, rfl⟩)
  · intro L hL
    apply hVO
    show Set.Subset (upClosure Y (Set.image f L.val)) V
    rw [upClosure_subset_open_iff Y _ hV]
    rintro y ⟨x, hx, rfl⟩
    exact hL x hx

/-! ### 4. Homeomorphisms, R-Subset Systems, H-Sobriety, Super H-Sobriety -/

structure Homeomorph (X Y : T0Space) where
  toFun : X.Carrier → Y.Carrier
  invFun : Y.Carrier → X.Carrier
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y
  cont_toFun : Continuous X Y toFun
  cont_invFun : Continuous Y X invFun

structure RSubsetSystem where
  H : ∀ X : T0Space, Set (Set X.Carrier)
  singleton_mem : ∀ (X : T0Space) (x : X.Carrier), H X (Set.singleton x)
  isIrreducible : ∀ (X : T0Space) (A : Set X.Carrier), H X A → IsIrreducible X A
  image_mem : ∀ (X Y : T0Space) (f : X.Carrier → Y.Carrier),
    Continuous X Y f → ∀ A, H X A → H Y (Set.image f A)

def IsHSober (sys : RSubsetSystem) (X : T0Space) : Prop :=
  ∀ A, sys.H X A → ∃ x : X.Carrier, closure X A = closure X (Set.singleton x)

def IsSuperHSober (sys : RSubsetSystem) (X : T0Space) : Prop :=
  IsHSober sys (SmythPower X)

theorem closure_image_homeo {X Y : T0Space} (e : Homeomorph X Y) (A : Set X.Carrier) (y : Y.Carrier) :
    closure Y (Set.image e.toFun A) y ↔ closure X A (e.invFun y) := by
  constructor
  · intro hy U hU hUy
    have hV : Y.IsOpen (Set.preimage e.invFun U) := e.cont_invFun U hU
    rcases hy (Set.preimage e.invFun U) hV hUy with ⟨_, ⟨x, hx, rfl⟩, hUx⟩
    rw [Set.preimage, e.left_inv] at hUx
    exact ⟨x, hx, hUx⟩
  · intro hx V hV hVy
    have hU : X.IsOpen (Set.preimage e.toFun V) := e.cont_toFun V hV
    have hUy : Set.preimage e.toFun V (e.invFun y) := by
      simp only [Set.preimage, e.right_inv]; exact hVy
    rcases hx (Set.preimage e.toFun V) hU hUy with ⟨a, ha, hVa⟩
    exact ⟨e.toFun a, ⟨a, ha, rfl⟩, hVa⟩

theorem isHSober_of_homeomorph (sys : RSubsetSystem) {X Y : T0Space}
    (e : Homeomorph X Y) (hX : IsHSober sys X) : IsHSober sys Y := by
  intro B hB
  have hA : sys.H X (Set.image e.invFun B) := sys.image_mem Y X e.invFun e.cont_invFun B hB
  rcases hX _ hA with ⟨x, hx⟩
  refine ⟨e.toFun x, ?_⟩
  have hBeq : B = Set.image e.toFun (Set.image e.invFun B) := by
    apply set_ext; intro y; constructor
    · intro hy; exact ⟨e.invFun y, ⟨y, hy, rfl⟩, e.right_inv y⟩
    · rintro ⟨_, ⟨y', hy', rfl⟩, rfl⟩; rw [e.right_inv]; exact hy'
  apply set_ext; intro y
  conv => lhs; rw [hBeq]
  rw [closure_image_homeo e, hx]
  have hsing : Set.singleton (e.toFun x) = Set.image e.toFun (Set.singleton x) := by
    apply set_ext; intro z; constructor
    · intro hz; exact ⟨x, rfl, hz.symm⟩
    · rintro ⟨a, ha, rfl⟩; exact congrArg e.toFun ha
  rw [hsing, closure_image_homeo e]

def smythHomeomorph {X Y : T0Space} (e : Homeomorph X Y) :
    Homeomorph (SmythPower X) (SmythPower Y) where
  toFun := smythMap e.toFun e.cont_toFun
  invFun := smythMap e.invFun e.cont_invFun
  left_inv := by
    intro K; apply KSat.ext; apply set_ext; intro x; constructor
    · rintro ⟨x', ⟨y, ⟨y', ⟨w, hw, rfl⟩, hwy⟩, rfl⟩, hx'x⟩
      have h1 : specLe X w (e.invFun y) := by
        have := continuous_mono e.cont_invFun hwy
        rw [e.left_inv] at this
        exact this
      exact K.saturated w x hw (specLe_trans X h1 hx'x)
    · intro hx
      refine ⟨x, ?_, specLe_refl X x⟩
      exact ⟨e.toFun x, ⟨e.toFun x, ⟨x, hx, rfl⟩, specLe_refl Y _⟩, e.left_inv x⟩
  right_inv := by
    intro K; apply KSat.ext; apply set_ext; intro y; constructor
    · rintro ⟨y', ⟨x, ⟨x', ⟨w, hw, rfl⟩, hwx⟩, rfl⟩, hy'y⟩
      have h1 : specLe Y w (e.toFun x) := by
        have := continuous_mono e.cont_toFun hwx
        rw [e.right_inv] at this
        exact this
      exact K.saturated w y hw (specLe_trans Y h1 hy'y)
    · intro hy
      refine ⟨y, ?_, specLe_refl Y y⟩
      exact ⟨e.invFun y, ⟨e.invFun y, ⟨y, hy, rfl⟩, specLe_refl X _⟩, e.right_inv y⟩
  cont_toFun := continuous_smythMap e.cont_toFun
  cont_invFun := continuous_smythMap e.cont_invFun

theorem isSuperHSober_of_homeomorph (sys : RSubsetSystem) {X Y : T0Space}
    (e : Homeomorph X Y) (hX : IsSuperHSober sys X) : IsSuperHSober sys Y :=
  isHSober_of_homeomorph sys (smythHomeomorph e) hX

/-! ### 5. Part 1: Complete Disproof of Question 1.6 (SH-Sob is Not Complete) -/

/-- The R-subset system of bounded-above irreducible subsets. -/
def BoundedIrr : RSubsetSystem where
  H X A := IsIrreducible X A ∧ ∃ u : X.Carrier, ∀ a, A a → specLe X a u
  singleton_mem X x := ⟨isIrreducible_singleton X x, x, fun _ ha => ha ▸ specLe_refl X x⟩
  isIrreducible _ _ h := h.1
  image_mem _ _ f hf _ h :=
    ⟨isIrreducible_image hf h.1,
     let ⟨u, hu⟩ := h.2
     ⟨f u, fun _ ⟨a, ha, hy⟩ => hy ▸ continuous_mono hf (hu a ha)⟩⟩

/-- The one-point T0 space. -/
def UnitSpace : T0Space where
  Carrier := Unit
  IsOpen _ := True
  isOpen_univ := trivial
  isOpen_inter _ _ _ _ := trivial
  isOpen_sUnion _ _ := trivial
  t0 x y _ := by cases x; cases y; rfl

theorem unit_superHSober (sys : RSubsetSystem) : IsSuperHSober sys UnitSpace := by
  intro A hA
  rcases (sys.isIrreducible _ A hA).1 with ⟨K, hKA⟩
  refine ⟨K, set_ext fun L => ?_⟩
  have hLK : L = K := by
    apply KSat.ext; apply set_ext; intro u; cases u
    constructor
    · intro _; rcases K.nonempty with ⟨⟨⟩, h⟩; exact h
    · intro _; rcases L.nonempty with ⟨⟨⟩, h⟩; exact h
  rw [hLK]
  exact ⟨fun _ => subset_closure _ _ K rfl, fun _ => subset_closure _ A K hKA⟩

/-- The Sierpinski space {false < true} with {true} open. -/
def Sierp : T0Space where
  Carrier := Bool
  IsOpen U := U false → U true
  isOpen_univ _ := trivial
  isOpen_inter _ _ hU hV h := ⟨hU h.1, hV h.2⟩
  isOpen_sUnion _ hF := fun ⟨U, hFU, hUf⟩ => ⟨U, hFU, hF U hFU hUf⟩
  t0 x y h := by
    cases x <;> cases y
    · rfl
    · have h1 := (h (fun b => b = true) (fun hf => Bool.noConfusion hf)).mpr rfl
      exact Bool.noConfusion h1
    · have h1 := (h (fun b => b = true) (fun hf => Bool.noConfusion hf)).mp rfl
      exact Bool.noConfusion h1
    · rfl

theorem sierp_specLe_iff (a b : Bool) : specLe Sierp a b ↔ (a = true → b = true) := by
  constructor
  · intro h ha
    exact h (fun x => x = true) (fun hf => Bool.noConfusion hf) ha
  · intro h U hU ha
    cases a
    · cases b
      · exact ha
      · exact hU ha
    · have hb := h rfl
      rw [hb]; exact ha

theorem sierp_superHSober (sys : RSubsetSystem) : IsSuperHSober sys Sierp := by
  intro A hA
  have hne := (sys.isIrreducible _ A hA).1
  -- Every K ∈ KSat Sierp contains true; either K = {true} or K = {false, true}.
  by_cases htop : ∃ K : KSat Sierp, A K ∧ ¬ K.val false
  · rcases htop with ⟨K, hKA, hnf⟩
    refine ⟨K, set_ext fun L => ?_⟩
    constructor
    · intro _
      refine (mem_closure_singleton_iff (SmythPower Sierp) L K).mpr ?_
      refine (smythPower_specLe_iff Sierp L K).mpr ?_
      intro b hb
      cases b
      · exact False.elim (hnf hb)
      · rcases L.nonempty with ⟨x, hx⟩
        exact L.saturated x true hx ((sierp_specLe_iff x true).mpr fun _ => rfl)
    · intro hL
      exact closure_mono (SmythPower Sierp) (fun _ h => h ▸ hKA) L hL
  · rcases hne with ⟨K, hKA⟩
    refine ⟨K, set_ext fun L => ?_⟩
    have hKall : ∀ b : Bool, K.val b := by
      intro b; cases b
      · apply Classical.byContradiction; intro hnf; exact htop ⟨K, hKA, hnf⟩
      · rcases K.nonempty with ⟨x, hx⟩
        exact K.saturated x true hx ((sierp_specLe_iff x true).mpr fun _ => rfl)
    have hAeq : ∀ M, A M → M = K := by
      intro M hMA
      apply KSat.ext; apply set_ext; intro b
      constructor
      · intro _; exact hKall b
      · intro _; cases b
        · apply Classical.byContradiction; intro hnf; exact htop ⟨M, hMA, hnf⟩
        · rcases M.nonempty with ⟨x, hx⟩
          exact M.saturated x true hx ((sierp_specLe_iff x true).mpr fun _ => rfl)
    have hAsing : A = Set.singleton K :=
      set_ext fun M => ⟨hAeq M, fun h => h ▸ hKA⟩
    rw [hAsing]

/-- The natural numbers with the Alexandroff topology (upper sets are open). -/
def NatAlex : T0Space where
  Carrier := Nat
  IsOpen U := ∀ m n, m ≤ n → U m → U n
  isOpen_univ _ _ _ _ := trivial
  isOpen_inter _ _ hU hV m n hmn h := ⟨hU m n hmn h.1, hV m n hmn h.2⟩
  isOpen_sUnion _ hF m n hmn := fun ⟨U, hFU, hUm⟩ => ⟨U, hFU, hF U hFU m n hmn hUm⟩
  t0 m n h := by
    have h1 : m ≤ n := (h (fun k => m ≤ k) (fun _ _ hab hma => Nat.le_trans hma hab)).mp (Nat.le_refl m)
    have h2 : n ≤ m := (h (fun k => n ≤ k) (fun _ _ hab hna => Nat.le_trans hna hab)).mpr (Nat.le_refl n)
    exact Nat.le_antisymm h1 h2

theorem natAlex_specLe_iff (m n : Nat) : specLe NatAlex m n ↔ m ≤ n := by
  constructor
  · intro h
    exact h (fun k => m ≤ k) (fun _ _ hab hma => Nat.le_trans hma hab) (Nat.le_refl m)
  · intro h U hU hm
    exact hU m n h hm

/-- Every nonempty subset of Nat has a least element (well-ordering). -/
theorem nat_exists_min {P : Nat → Prop} (hne : ∃ n, P n) :
    ∃ m, P m ∧ ∀ k, P k → m ≤ k := by
  rcases hne with ⟨n, hn⟩
  induction n using Nat.strongRecOn generalizing P with
  | ind n ih =>
    by_cases hlt : ∃ k, k < n ∧ P k
    · rcases hlt with ⟨k, hkn, hk⟩
      exact ih k hkn hk
    · refine ⟨n, hn, fun k hk => ?_⟩
      apply Classical.byContradiction
      intro hnk
      exact hlt ⟨k, Nat.lt_of_not_ge hnk, hk⟩

/-- Every nonempty bounded-above subset of Nat has a greatest element. -/
theorem nat_exists_max {P : Nat → Prop} (hne : ∃ n, P n) (hbdd : ∃ u, ∀ n, P n → n ≤ u) :
    ∃ m, P m ∧ ∀ k, P k → k ≤ m := by
  rcases hbdd with ⟨u, hu⟩
  have hne' : ∃ d, ∃ k, P k ∧ d = u - k := by
    rcases hne with ⟨k, hk⟩
    exact ⟨u - k, k, hk, rfl⟩
  rcases nat_exists_min hne' with ⟨d, ⟨m, hm, hdm⟩, hdmin⟩
  refine ⟨m, hm, fun k hk => ?_⟩
  have h1 : d ≤ u - k := hdmin (u - k) ⟨k, hk, rfl⟩
  have hmu : m ≤ u := hu m hm
  have hku : k ≤ u := hu k hk
  omega

/-- Every K ∈ KSat NatAlex is of the form ↑m = {k | m ≤ k}. -/
theorem natAlex_ksat_eq_up (K : KSat NatAlex) :
    ∃ m : Nat, K.val = fun k => m ≤ k := by
  rcases nat_exists_min K.nonempty with ⟨m, hm, hmin⟩
  refine ⟨m, set_ext fun k => ⟨fun hk => hmin k hk, fun hmk => ?_⟩⟩
  exact K.saturated m k hm ((natAlex_specLe_iff m k).mpr hmk)

/-- NatAlex is super BoundedIrr-sober! -/
theorem natAlex_superHSober : IsSuperHSober BoundedIrr NatAlex := by
  intro A hA
  rcases hA with ⟨hIrr, U, hU⟩
  rcases natAlex_ksat_eq_up U with ⟨u, hu⟩
  -- Define P m ↔ ∃ K, A K ∧ K.val = fun k => m ≤ k
  let P : Nat → Prop := fun m => ∃ K : KSat NatAlex, A K ∧ K.val = fun k => m ≤ k
  have hPne : ∃ m, P m := by
    rcases hIrr.1 with ⟨K, hKA⟩
    rcases natAlex_ksat_eq_up K with ⟨m, hm⟩
    exact ⟨m, K, hKA, hm⟩
  have hPbdd : ∃ u0, ∀ m, P m → m ≤ u0 := by
    refine ⟨u, fun m ⟨K, hKA, hKm⟩ => ?_⟩
    have hsub : Set.Subset U.val K.val := (smythPower_specLe_iff NatAlex K U).mp (hU K hKA)
    have huU : U.val u := by rw [hu]; exact Nat.le_refl u
    have huK : K.val u := hsub u huU
    rw [hKm] at huK
    exact huK
  rcases nat_exists_max hPne hPbdd with ⟨m, ⟨Km, hKmA, hKmEq⟩, hmax⟩
  refine ⟨Km, set_ext fun L => ?_⟩
  constructor
  · intro hL
    refine (mem_closure_singleton_iff (SmythPower NatAlex) L Km).mpr ?_
    refine (smythPower_specLe_iff NatAlex L Km).mpr ?_
    -- Show Km.val ⊆ L.val by showing L.val = ↑l with l ≤ m
    rcases natAlex_ksat_eq_up L with ⟨l, hLeq⟩
    have hOpenL : NatAlex.IsOpen L.val := by
      rw [hLeq]; intro a b hab h1; exact Nat.le_trans h1 hab
    rcases hL (boxSet NatAlex L.val) (isOpen_boxSet NatAlex hOpenL) (fun _ h => h) with
      ⟨K, hKA, hKL⟩
    rcases natAlex_ksat_eq_up K with ⟨k, hKeq⟩
    have hkm : k ≤ m := hmax k ⟨K, hKA, hKeq⟩
    have hlk : l ≤ k := by
      have hkK : K.val k := by rw [hKeq]; exact Nat.le_refl k
      have hkL : L.val k := hKL k hkK
      rw [hLeq] at hkL; exact hkL
    intro x hx
    rw [hKmEq] at hx
    rw [hLeq]
    exact Nat.le_trans (Nat.le_trans hlk hkm) hx
  · intro hL
    exact closure_mono (SmythPower NatAlex) (fun _ h => h ▸ hKmA) L hL

/-- Product topology on two T0 spaces. -/
def ProdSpace (X Y : T0Space) : T0Space where
  Carrier := X.Carrier × Y.Carrier
  IsOpen W := ∀ p : X.Carrier × Y.Carrier, W p →
    ∃ U V, X.IsOpen U ∧ Y.IsOpen V ∧ U p.1 ∧ V p.2 ∧
      ∀ q : X.Carrier × Y.Carrier, U q.1 → V q.2 → W q
  isOpen_univ := fun _ _ => ⟨Set.univ, Set.univ, X.isOpen_univ, Y.isOpen_univ, trivial, trivial, fun _ _ _ => trivial⟩
  isOpen_inter := fun W₁ W₂ h₁ h₂ p ⟨hp₁, hp₂⟩ =>
    let ⟨U₁, V₁, hU₁, hV₁, hpU₁, hpV₁, hsub₁⟩ := h₁ p hp₁
    let ⟨U₂, V₂, hU₂, hV₂, hpU₂, hpV₂, hsub₂⟩ := h₂ p hp₂
    ⟨Set.inter U₁ U₂, Set.inter V₁ V₂,
      X.isOpen_inter U₁ U₂ hU₁ hU₂, Y.isOpen_inter V₁ V₂ hV₁ hV₂,
      ⟨hpU₁, hpU₂⟩, ⟨hpV₁, hpV₂⟩,
      fun q hqU hqV => ⟨hsub₁ q hqU.1 hqV.1, hsub₂ q hqU.2 hqV.2⟩⟩
  isOpen_sUnion := fun F hF p ⟨W, hFW, hpW⟩ =>
    let ⟨U, V, hU, hV, hpU, hpV, hsub⟩ := hF W hFW p hpW
    ⟨U, V, hU, hV, hpU, hpV, fun q hqU hqV => ⟨W, hFW, hsub q hqU hqV⟩⟩
  t0 := fun p q h => by
    have h1 : p.1 = q.1 := by
      apply X.t0; intro U hU
      have hW : (∀ r : X.Carrier × Y.Carrier, U r.1 →
          ∃ U' V', X.IsOpen U' ∧ Y.IsOpen V' ∧ U' r.1 ∧ V' r.2 ∧
            ∀ s : X.Carrier × Y.Carrier, U' s.1 → V' s.2 → U s.1) :=
        fun r hr => ⟨U, Set.univ, hU, Y.isOpen_univ, hr, trivial, fun _ hs _ => hs⟩
      exact h (fun r => U r.1) hW
    have h2 : p.2 = q.2 := by
      apply Y.t0; intro V hV
      have hW : (∀ r : X.Carrier × Y.Carrier, V r.2 →
          ∃ U' V', X.IsOpen U' ∧ Y.IsOpen V' ∧ U' r.1 ∧ V' r.2 ∧
            ∀ s : X.Carrier × Y.Carrier, U' s.1 → V' s.2 → V s.2) :=
        fun r hr => ⟨Set.univ, V, X.isOpen_univ, hV, trivial, hr, fun _ _ hs => hs⟩
      exact h (fun r => V r.2) hW
    cases p; cases q; simp only at h1 h2; rw [h1, h2]

theorem continuous_fst (X Y : T0Space) : Continuous (ProdSpace X Y) X Prod.fst :=
  fun U hU _ hp => ⟨U, Set.univ, hU, Y.isOpen_univ, hp, trivial, fun _ hs _ => hs⟩

theorem continuous_snd (X Y : T0Space) : Continuous (ProdSpace X Y) Y Prod.snd :=
  fun V hV _ hp => ⟨Set.univ, V, X.isOpen_univ, hV, trivial, hp, fun _ _ hs => hs⟩

theorem prodSpace_specLe_iff (X Y : T0Space) (p q : X.Carrier × Y.Carrier) :
    specLe (ProdSpace X Y) p q ↔ specLe X p.1 q.1 ∧ specLe Y p.2 q.2 := by
  constructor
  · intro h
    exact ⟨continuous_mono (continuous_fst X Y) h, continuous_mono (continuous_snd X Y) h⟩
  · rintro ⟨h1, h2⟩ W hW hpW
    rcases hW p hpW with ⟨U, V, hU, hV, hpU, hpV, hsub⟩
    exact hsub q (h1 U hU hpU) (h2 V hV hpV)

/-- An Alexandroff T0 space is one where every saturated (upper) set is open. -/
def IsAlexandroff (X : T0Space) : Prop :=
  ∀ U : Set X.Carrier, IsSaturated X U → X.IsOpen U

theorem natAlex_isAlexandroff : IsAlexandroff NatAlex := by
  intro U hU m n hmn hm
  exact hU m n hm ((natAlex_specLe_iff m n).mpr hmn)

theorem sierp_isAlexandroff : IsAlexandroff Sierp := by
  intro U hU hf
  exact hU false true hf ((sierp_specLe_iff false true).mpr fun _ => rfl)

theorem prodSpace_isAlexandroff {X Y : T0Space}
    (hX : IsAlexandroff X) (hY : IsAlexandroff Y) : IsAlexandroff (ProdSpace X Y) := by
  intro W hW p hpW
  let U : Set X.Carrier := fun x => specLe X p.1 x
  let V : Set Y.Carrier := fun y => specLe Y p.2 y
  have hU : X.IsOpen U := hX U (fun _ _ h1 h2 => specLe_trans X h1 h2)
  have hV : Y.IsOpen V := hY V (fun _ _ h1 h2 => specLe_trans Y h1 h2)
  refine ⟨U, V, hU, hV, specLe_refl X p.1, specLe_refl Y p.2, fun q hqU hqV => ?_⟩
  exact hW p q hpW ((prodSpace_specLe_iff X Y p q).mpr ⟨hqU, hqV⟩)

/-- Helper: finite upper closure of 1 or 2 points is compact in any T0 space. -/
theorem isCompact_upSingleton (X : T0Space) (x : X.Carrier) :
    IsCompact X (upClosure X (Set.singleton x)) := by
  apply isCompact_upClosure
  intro F _ hcov
  rcases hcov x rfl with ⟨U, hFU, hUx⟩
  exact ⟨[U], fun V hV => by simp at hV; exact hV ▸ hFU,
         fun y hy => ⟨U, by simp, hy ▸ hUx⟩⟩

theorem isCompact_union (X : T0Space) {A B : Set X.Carrier}
    (hA : IsCompact X A) (hB : IsCompact X B) : IsCompact X (Set.union A B) := by
  intro F hF hcov
  rcases hA F hF (fun x hx => hcov x (Or.inl hx)) with ⟨L₁, hL₁F, hL₁cov⟩
  rcases hB F hF (fun x hx => hcov x (Or.inr hx)) with ⟨L₂, hL₂F, hL₂cov⟩
  refine ⟨L₁ ++ L₂, ?_, ?_⟩
  · intro U hU
    rw [List.mem_append] at hU
    exact hU.elim (hL₁F U) (hL₂F U)
  · intro x hx
    cases hx with
    | inl hxA =>
      rcases hL₁cov x hxA with ⟨U, hUL₁, hUx⟩
      exact ⟨U, List.mem_append_left L₂ hUL₁, hUx⟩
    | inr hxB =>
      rcases hL₂cov x hxB with ⟨U, hUL₂, hUx⟩
      exact ⟨U, List.mem_append_right L₁ hUL₂, hUx⟩

/-- The compact saturated sets M_n = ↑(n, false) ∪ ↑(0, true) in NatAlex × Sierp. -/
def M_set (n : Nat) : KSat (ProdSpace NatAlex Sierp) where
  val := Set.union
    (upClosure (ProdSpace NatAlex Sierp) (Set.singleton ((n : Nat), false)))
    (upClosure (ProdSpace NatAlex Sierp) (Set.singleton ((0 : Nat), true)))
  nonempty := ⟨((n : Nat), false), Or.inl (subset_upClosure (ProdSpace NatAlex Sierp) _ ((n : Nat), false) rfl)⟩
  compact := isCompact_union (ProdSpace NatAlex Sierp)
    (isCompact_upSingleton (ProdSpace NatAlex Sierp) ((n : Nat), false))
    (isCompact_upSingleton (ProdSpace NatAlex Sierp) ((0 : Nat), true))
  saturated := fun x y hx hxy => match hx with
    | Or.inl h => Or.inl (isSaturated_upClosure (ProdSpace NatAlex Sierp) _ x y h hxy)
    | Or.inr h => Or.inr (isSaturated_upClosure (ProdSpace NatAlex Sierp) _ x y h hxy)

/-- The upper bound U_top = ↑(0, true) in P_S(NatAlex × Sierp). -/
def U_top : KSat (ProdSpace NatAlex Sierp) where
  val := upClosure (ProdSpace NatAlex Sierp) (Set.singleton ((0 : Nat), true))
  nonempty := ⟨((0 : Nat), true), subset_upClosure (ProdSpace NatAlex Sierp) _ ((0 : Nat), true) rfl⟩
  compact := isCompact_upSingleton (ProdSpace NatAlex Sierp) ((0 : Nat), true)
  saturated := isSaturated_upClosure (ProdSpace NatAlex Sierp) _

theorem M_set_mem_iff (n : Nat) (p : (ProdSpace NatAlex Sierp).Carrier) :
    (M_set n).val p ↔ (n ≤ p.1 ∨ p.2 = true) := by
  constructor
  · intro h
    cases h with
    | inl h1 =>
      rcases h1 with ⟨q, hq, hqp⟩
      rw [hq] at hqp
      have h1' := (prodSpace_specLe_iff NatAlex Sierp (n, false) p).mp hqp
      exact Or.inl ((natAlex_specLe_iff n p.1).mp h1'.1)
    | inr h2 =>
      rcases h2 with ⟨q, hq, hqp⟩
      rw [hq] at hqp
      have h2' := (prodSpace_specLe_iff NatAlex Sierp ((0 : Nat), true) p).mp hqp
      exact Or.inr (((sierp_specLe_iff true p.2).mp h2'.2) rfl)
  · intro h
    cases h with
    | inl h1 =>
      refine Or.inl ⟨((n : Nat), false), rfl, ?_⟩
      refine (prodSpace_specLe_iff NatAlex Sierp (n, false) p).mpr ?_
      exact ⟨(natAlex_specLe_iff n p.1).mpr h1,
             (sierp_specLe_iff false p.2).mpr fun hf => Bool.noConfusion hf⟩
    | inr h2 =>
      refine Or.inr ⟨((0 : Nat), true), rfl, ?_⟩
      refine (prodSpace_specLe_iff NatAlex Sierp ((0 : Nat), true) p).mpr ?_
      exact ⟨(natAlex_specLe_iff 0 p.1).mpr (Nat.zero_le p.1),
             (sierp_specLe_iff true p.2).mpr fun _ => h2⟩

theorem M_set_mono {m n : Nat} (hmn : m ≤ n) :
    specLe (SmythPower (ProdSpace NatAlex Sierp)) (M_set m) (M_set n) := by
  refine (smythPower_specLe_iff (ProdSpace NatAlex Sierp) (M_set m) (M_set n)).mpr ?_
  intro p hp
  refine (M_set_mem_iff m p).mpr ?_
  cases (M_set_mem_iff n p).mp hp with
  | inl h => exact Or.inl (Nat.le_trans hmn h)
  | inr h => exact Or.inr h

/-- NatAlex × Sierp is NOT super BoundedIrr-sober! -/
theorem natAlex_prod_sierp_not_superHSober :
    ¬ IsSuperHSober BoundedIrr (ProdSpace NatAlex Sierp) := by
  intro hSober
  let B : Set (KSat (ProdSpace NatAlex Sierp)) := fun K => ∃ n : Nat, K = M_set n
  have hB : BoundedIrr.H (SmythPower (ProdSpace NatAlex Sierp)) B := by
    refine ⟨⟨⟨M_set 0, 0, rfl⟩, ?_⟩, U_top, ?_⟩
    · -- B is a chain, hence irreducible
      rintro O₁ O₂ hO₁ hO₂ ⟨K₁, ⟨n₁, rfl⟩, h₁⟩ ⟨K₂, ⟨n₂, rfl⟩, h₂⟩
      let m := Nat.max n₁ n₂
      refine ⟨M_set m, ⟨m, rfl⟩, ?_, ?_⟩
      · exact M_set_mono (Nat.le_max_left n₁ n₂) O₁ hO₁ h₁
      · exact M_set_mono (Nat.le_max_right n₁ n₂) O₂ hO₂ h₂
    · -- U_top is an upper bound of B in P_S(NatAlex × Sierp)
      rintro K ⟨n, rfl⟩
      refine (smythPower_specLe_iff (ProdSpace NatAlex Sierp) (M_set n) U_top).mpr ?_
      intro p hp
      exact Or.inr hp
  rcases hSober B hB with ⟨L, hL⟩
  -- Since NatAlex × Sierp is Alexandroff, L.val is open in NatAlex × Sierp!
  have hOpenL : (ProdSpace NatAlex Sierp).IsOpen L.val :=
    prodSpace_isAlexandroff natAlex_isAlexandroff sierp_isAlexandroff L.val L.saturated
  -- L ∈ closure {L} = closure B, so boxSet L.val meets B!
  have hLinB : closure (SmythPower (ProdSpace NatAlex Sierp)) B L := by
    rw [hL]; exact subset_closure (SmythPower (ProdSpace NatAlex Sierp)) (Set.singleton L) L rfl
  rcases hLinB (boxSet _ L.val) (isOpen_boxSet _ hOpenL) (fun _ h => h) with
    ⟨K, ⟨n, rfl⟩, hMnL⟩
  -- Also M_set (n + 1) ∈ B ⊆ closure B = closure {L}, so M_set (n + 1) ≤ L, i.e., L.val ⊆ (M_set (n + 1)).val
  have hMn1 : closure (SmythPower (ProdSpace NatAlex Sierp)) (Set.singleton L) (M_set (n + 1)) := by
    rw [← hL]
    exact subset_closure (SmythPower (ProdSpace NatAlex Sierp)) B (M_set (n + 1)) ⟨n + 1, rfl⟩
  have hMn1' : Set.Subset L.val (M_set (n + 1)).val :=
    (smythPower_specLe_iff (ProdSpace NatAlex Sierp) (M_set (n + 1)) L).mp
      ((mem_closure_singleton_iff (SmythPower (ProdSpace NatAlex Sierp)) (M_set (n + 1)) L).mp hMn1)
  -- Therefore (n, false) ∈ M_set n ⊆ L ⊆ M_set (n + 1), contradiction!
  let pt : (ProdSpace NatAlex Sierp).Carrier := ((n : Nat), false)
  have hmem : (M_set (n + 1)).val pt :=
    hMn1' pt (hMnL pt ((M_set_mem_iff n pt).mpr (Or.inl (Nat.le_refl n))))
  cases (M_set_mem_iff (n + 1) pt).mp hmem with
  | inl h => exact Nat.not_succ_le_self n h
  | inr h => exact Bool.noConfusion h

/-- Exact categorical definition of a binary product in SH-Sob. -/
def IsBinaryProductInSHSob (sys : RSubsetSystem) (X₁ X₂ L : T0Space)
    (p₁ : L.Carrier → X₁.Carrier) (p₂ : L.Carrier → X₂.Carrier) : Prop :=
  IsSuperHSober sys L ∧
  Continuous L X₁ p₁ ∧
  Continuous L X₂ p₂ ∧
  ∀ (Z : T0Space), IsSuperHSober sys Z →
    ∀ (h₁ : Z.Carrier → X₁.Carrier) (h₂ : Z.Carrier → X₂.Carrier),
      Continuous Z X₁ h₁ → Continuous Z X₂ h₂ →
      ∃ (k : Z.Carrier → L.Carrier),
        Continuous Z L k ∧
        (∀ z, p₁ (k z) = h₁ z) ∧
        (∀ z, p₂ (k z) = h₂ z) ∧
        (∀ k' : Z.Carrier → L.Carrier, Continuous Z L k' →
          (∀ z, p₁ (k' z) = h₁ z) → (∀ z, p₂ (k' z) = h₂ z) → k' = k)

/-- Helper: a subset of a T0 space that is a union of open neighborhoods is open. -/
theorem isOpen_of_forall_nhd (X : T0Space) {W : Set X.Carrier}
    (h : ∀ x, W x → ∃ U, X.IsOpen U ∧ U x ∧ Set.Subset U W) : X.IsOpen W := by
  have heq : W = Set.sUnion (fun U => X.IsOpen U ∧ Set.Subset U W) := by
    apply set_ext; intro x; constructor
    · intro hx
      rcases h x hx with ⟨U, hU, hUx, hUW⟩
      exact ⟨U, ⟨hU, hUW⟩, hUx⟩
    · rintro ⟨U, ⟨_, hUW⟩, hUx⟩
      exact hUW x hUx
  rw [heq]
  exact X.isOpen_sUnion _ fun _ hU => hU.1

/-- Helper: continuous map from Sierp to X from x ≤_X y. -/
theorem continuous_sierp_of_specLe (X : T0Space) {x y : X.Carrier} (hxy : specLe X x y) :
    Continuous Sierp X (fun b => cond b y x) := by
  intro U hU hfx
  exact hxy U hU hfx

/-- Alexandroff Rigidity Theorem: Any categorical binary product of Alexandroff
    spaces in SH-Sob is homeomorphic to their topological product. -/
theorem alexandroff_rigidity_product (sys : RSubsetSystem) {X₁ X₂ L : T0Space}
    (hA₁ : IsAlexandroff X₁) (hA₂ : IsAlexandroff X₂)
    {p₁ : L.Carrier → X₁.Carrier} {p₂ : L.Carrier → X₂.Carrier}
    (hProd : IsBinaryProductInSHSob sys X₁ X₂ L p₁ p₂) :
    IsSuperHSober sys (ProdSpace X₁ X₂) := by
  rcases hProd with ⟨hL_sh, hp₁, hp₂, huniv⟩
  let pair : L.Carrier → X₁.Carrier × X₂.Carrier := fun l => (p₁ l, p₂ l)
  have hcont_pair : Continuous L (ProdSpace X₁ X₂) pair := by
    intro W hW
    apply isOpen_of_forall_nhd L
    intro l hl
    rcases hW (pair l) hl with ⟨U, V, hU, hV, hlU, hlV, hsub⟩
    exact ⟨Set.inter (Set.preimage p₁ U) (Set.preimage p₂ V),
      L.isOpen_inter _ _ (hp₁ U hU) (hp₂ V hV), ⟨hlU, hlV⟩,
      fun l' hl' => hsub (pair l') hl'.1 hl'.2⟩
  -- For each (x₁, x₂), use UnitSpace to get a unique l ∈ L with pair l = (x₁, x₂).
  have hex : ∀ q : X₁.Carrier × X₂.Carrier, ∃ l : L.Carrier, pair l = q := by
    intro q
    rcases huniv UnitSpace (unit_superHSober sys)
      (fun _ => q.1) (fun _ => q.2)
      (continuous_const UnitSpace X₁ q.1) (continuous_const UnitSpace X₂ q.2) with
      ⟨k, _, hk₁, hk₂, _⟩
    refine ⟨k (), ?_⟩
    show (p₁ (k ()), p₂ (k ())) = q
    rw [hk₁ (), hk₂ ()]
  have hinj : ∀ l₁ l₂ : L.Carrier, pair l₁ = pair l₂ → l₁ = l₂ := by
    intro l₁ l₂ heq
    have h1 : p₁ l₁ = p₁ l₂ := congrArg Prod.fst heq
    have h2 : p₂ l₁ = p₂ l₂ := congrArg Prod.snd heq
    rcases huniv UnitSpace (unit_superHSober sys)
      (fun _ => p₁ l₁) (fun _ => p₂ l₁)
      (continuous_const UnitSpace X₁ (p₁ l₁)) (continuous_const UnitSpace X₂ (p₂ l₁)) with
      ⟨k, _, _, _, huniq⟩
    have e1 : (fun _ : Unit => l₁) = k :=
      huniq (fun _ => l₁) (continuous_const UnitSpace L l₁) (fun _ => rfl) (fun _ => rfl)
    have e2 : (fun _ : Unit => l₂) = k :=
      huniq (fun _ => l₂) (continuous_const UnitSpace L l₂) (fun _ => h1.symm) (fun _ => h2.symm)
    have e12 : (fun _ : Unit => l₁) = (fun _ : Unit => l₂) := e1.trans e2.symm
    exact congrFun e12 ()
  let inv : X₁.Carrier × X₂.Carrier → L.Carrier := fun q => Classical.choose (hex q)
  have hright : ∀ q, pair (inv q) = q := fun q => Classical.choose_spec (hex q)
  have hleft : ∀ l, inv (pair l) = l := fun l => hinj (inv (pair l)) l (hright (pair l))
  -- Prove inv is continuous using Sierp and Alexandroff property of ProdSpace X₁ X₂!
  have hcont_inv : Continuous (ProdSpace X₁ X₂) L inv := by
    intro V hV
    apply prodSpace_isAlexandroff hA₁ hA₂
    intro q₁ q₂ hq₁ hle
    have hle' := (prodSpace_specLe_iff X₁ X₂ q₁ q₂).mp hle
    let h₁ : Bool → X₁.Carrier := fun b => cond b q₂.1 q₁.1
    let h₂ : Bool → X₂.Carrier := fun b => cond b q₂.2 q₁.2
    rcases huniv Sierp (sierp_superHSober sys) h₁ h₂
      (continuous_sierp_of_specLe X₁ hle'.1) (continuous_sierp_of_specLe X₂ hle'.2) with
      ⟨k, hk_cont, hk₁, hk₂, _⟩
    have hk_false : k false = inv q₁ := by
      apply hinj
      show (p₁ (k false), p₂ (k false)) = pair (inv q₁)
      rw [hk₁ false, hk₂ false, hright q₁]; rfl
    have hk_true : k true = inv q₂ := by
      apply hinj
      show (p₁ (k true), p₂ (k true)) = pair (inv q₂)
      rw [hk₁ true, hk₂ true, hright q₂]; rfl
    have hk_mono : specLe L (k false) (k true) :=
      continuous_mono hk_cont ((sierp_specLe_iff false true).mpr fun _ => rfl)
    rw [hk_false, hk_true] at hk_mono
    exact hk_mono V hV hq₁
  let e : Homeomorph L (ProdSpace X₁ X₂) := {
    toFun := pair
    invFun := inv
    left_inv := hleft
    right_inv := hright
    cont_toFun := hcont_pair
    cont_invFun := hcont_inv
  }
  exact isSuperHSober_of_homeomorph sys e hL_sh

/-- MAIN THEOREM (Disproof of Question 1.6 of arXiv:2109.11299):
    There exists an R-subset system H (BoundedIrr) and two super H-sober spaces
    X₁, X₂ (NatAlex and Sierp) that have NO binary product in SH-Sob.
    Hence the category SH-Sob is NOT complete in general. -/
theorem question_1_6_disproved :
    ∃ (sys : RSubsetSystem) (X₁ X₂ : T0Space),
      IsSuperHSober sys X₁ ∧
      IsSuperHSober sys X₂ ∧
      ¬ ∃ (L : T0Space) (p₁ : L.Carrier → X₁.Carrier) (p₂ : L.Carrier → X₂.Carrier),
          IsBinaryProductInSHSob sys X₁ X₂ L p₁ p₂ := by
  refine ⟨BoundedIrr, NatAlex, Sierp, natAlex_superHSober, sierp_superHSober BoundedIrr, ?_⟩
  rintro ⟨L, p₁, p₂, hProd⟩
  have h := alexandroff_rigidity_product BoundedIrr natAlex_isAlexandroff sierp_isAlexandroff hProd
  exact natAlex_prod_sierp_not_superHSober h

/-! ### 6. Part 2: Property M for H^D and H^R (Question 1.7) -/

/-- M(K) = {A closed in X | ∀ K ∈ KFam, K ∩ A ≠ ∅}. -/
def MSet (X : T0Space) (KFam : Set (SmythPower X).Carrier) (A : Set X.Carrier) : Prop :=
  IsClosed X A ∧ ∀ K : KSat X, KFam K → (Set.inter K.val A).Nonempty

/-- m(K) = minimal elements of M(K) under inclusion. -/
def mSet (X : T0Space) (KFam : Set (SmythPower X).Carrier) (A : Set X.Carrier) : Prop :=
  MSet X KFam A ∧ ∀ B, IsClosed X B → Set.Subset B A → MSet X KFam B → B = A

/-- The cut family {↑(K ∩ A) | K ∈ KFam} in P_S(X). -/
def cutFamily (X : T0Space) (KFam : Set (SmythPower X).Carrier) (A : Set X.Carrier) :
    Set (SmythPower X).Carrier :=
  fun L => ∃ K : KSat X, KFam K ∧ L.val = upClosure X (Set.inter K.val A)

/-- Property M for an R-subset system H. -/
def HasPropertyM (sys : RSubsetSystem) : Prop :=
  ∀ (X : T0Space) (KFam : Set (SmythPower X).Carrier) (A : Set X.Carrier),
    sys.H (SmythPower X) KFam → MSet X KFam A → sys.H (SmythPower X) (cutFamily X KFam A)

/-- Helper lemmas for Option open sets. -/
theorem isOpen_some_eq_none (Y : T0Space) :
    Y.IsOpen (fun y : Y.Carrier => (some y : Option Y.Carrier) = none) := by
  have h : (fun y : Y.Carrier => (some y : Option Y.Carrier) = none) = Set.empty :=
    set_ext fun _ => ⟨(fun hc => nomatch hc), False.elim⟩
  rw [h]; exact Y.isOpen_empty

theorem isOpen_some_ne_none (Y : T0Space) :
    Y.IsOpen (fun y : Y.Carrier => (some y : Option Y.Carrier) ≠ none) := by
  have h : (fun y : Y.Carrier => (some y : Option Y.Carrier) ≠ none) = Set.univ :=
    set_ext fun _ => ⟨fun _ => trivial, fun _ hc => nomatch hc⟩
  rw [h]; exact Y.isOpen_univ

/-- Top-adjunction Y_⊤ = Option Y where none is a new top element and {none} is open. -/
def TopAdj (Y : T0Space) : T0Space where
  Carrier := Option Y.Carrier
  IsOpen U := ((∃ y, U (some y)) → U none) ∧ Y.IsOpen (fun y => U (some y))
  isOpen_univ := ⟨fun _ => trivial, Y.isOpen_univ⟩
  isOpen_inter := fun U V hU hV =>
    ⟨fun ⟨y, hyU, hyV⟩ => ⟨hU.1 ⟨y, hyU⟩, hV.1 ⟨y, hyV⟩⟩,
     Y.isOpen_inter _ _ hU.2 hV.2⟩
  isOpen_sUnion := fun F hF =>
    ⟨fun ⟨y, U, hFU, hUy⟩ => ⟨U, hFU, (hF U hFU).1 ⟨y, hUy⟩⟩,
     by
       have heq : (fun y => Set.sUnion F (some y)) =
           Set.sUnion (fun V => ∃ U, F U ∧ V = fun y => U (some y)) :=
         set_ext fun y => ⟨
           fun ⟨U, hFU, hUy⟩ => ⟨fun z => U (some z), ⟨U, hFU, rfl⟩, hUy⟩,
           fun ⟨_, ⟨U, hFU, rfl⟩, hUy⟩ => ⟨U, hFU, hUy⟩⟩
       rw [heq]
       exact Y.isOpen_sUnion _ fun _ ⟨U, hFU, hV⟩ => hV ▸ (hF U hFU).2⟩
  t0 := fun x y h => by
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some b =>
        have hopen : ((∃ y, (fun z : Option Y.Carrier => z = none) (some y)) →
            (fun z : Option Y.Carrier => z = none) none) ∧
            Y.IsOpen (fun y => (fun z : Option Y.Carrier => z = none) (some y)) :=
          ⟨fun _ => rfl, isOpen_some_eq_none Y⟩
        have h1 := (h (fun z => z = none) hopen).mp rfl
        cases h1
    | some a =>
      cases y with
      | none =>
        have hopen : ((∃ y, (fun z : Option Y.Carrier => z = none) (some y)) →
            (fun z : Option Y.Carrier => z = none) none) ∧
            Y.IsOpen (fun y => (fun z : Option Y.Carrier => z = none) (some y)) :=
          ⟨fun _ => rfl, isOpen_some_eq_none Y⟩
        have h1 := (h (fun z => z = none) hopen).mpr rfl
        cases h1
      | some b =>
        apply congrArg some
        apply Y.t0; intro V hV
        let U : Set (Option Y.Carrier) := fun z => match z with | none => True | some w => V w
        have hopen : ((∃ y, U (some y)) → U none) ∧ Y.IsOpen (fun y => U (some y)) :=
          ⟨fun _ => trivial, hV⟩
        exact h U hopen

/-- Disjoint union Y ⊔ {*} = Option Y where {none} is clopen. -/
def TopDisj (Y : T0Space) : T0Space where
  Carrier := Option Y.Carrier
  IsOpen U := Y.IsOpen (fun y => U (some y))
  isOpen_univ := Y.isOpen_univ
  isOpen_inter := fun _ _ hU hV => Y.isOpen_inter _ _ hU hV
  isOpen_sUnion := fun F hF => by
    have heq : (fun y => Set.sUnion F (some y)) =
        Set.sUnion (fun V => ∃ U, F U ∧ V = fun y => U (some y)) :=
      set_ext fun y => ⟨
        fun ⟨U, hFU, hUy⟩ => ⟨fun z => U (some z), ⟨U, hFU, rfl⟩, hUy⟩,
        fun ⟨_, ⟨U, hFU, rfl⟩, hUy⟩ => ⟨U, hFU, hUy⟩⟩
    rw [heq]
    exact Y.isOpen_sUnion _ fun _ ⟨U, hFU, hV⟩ => hV ▸ hF U hFU
  t0 := fun x y h => by
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some b =>
        have h1 := (h (fun z => z = none) (isOpen_some_eq_none Y)).mp rfl
        cases h1
    | some a =>
      cases y with
      | none =>
        have h1 := (h (fun z => z = none) (isOpen_some_eq_none Y)).mpr rfl
        cases h1
      | some b =>
        apply congrArg some
        apply Y.t0; intro V hV
        let U : Set (Option Y.Carrier) := fun z => match z with | none => False | some w => V w
        exact h U hV

theorem topAdj_specLe_none (Y : T0Space) (z : (TopAdj Y).Carrier) :
    specLe (TopAdj Y) z none := by
  intro U hU hz
  cases z with
  | none => exact hz
  | some y => exact hU.1 ⟨y, hz⟩

theorem topAdj_ksat_none (Y : T0Space) (K : KSat (TopAdj Y)) : K.val none := by
  rcases K.nonempty with ⟨z, hz⟩
  exact K.saturated z none hz (topAdj_specLe_none Y z)

theorem topDisj_specLe_iff (Y : T0Space) (x y : (TopDisj Y).Carrier) :
    specLe (TopDisj Y) x y ↔
      (x = none ∧ y = none) ∨ (∃ a b, x = some a ∧ y = some b ∧ specLe Y a b) := by
  constructor
  · intro h
    cases x with
    | none =>
      cases y with
      | none => exact Or.inl ⟨rfl, rfl⟩
      | some b =>
        have h1 : (some b : Option Y.Carrier) = none :=
          h (fun z => z = none) (isOpen_some_eq_none Y) rfl
        cases h1
    | some a =>
      cases y with
      | none =>
        have h1 : (none : Option Y.Carrier) ≠ none :=
          h (fun z => z ≠ none) (isOpen_some_ne_none Y) (fun hc => by cases hc)
        exact False.elim (h1 rfl)
      | some b =>
        refine Or.inr ⟨a, b, rfl, rfl, fun V hV ha => ?_⟩
        let U : Set (Option Y.Carrier) := fun z => match z with | none => False | some w => V w
        exact h U hV ha
  · intro h U hU hx
    cases h with
    | inl h1 => rw [h1.1] at hx; rw [h1.2]; exact hx
    | inr h2 =>
      rcases h2 with ⟨a, b, rfl, rfl, hab⟩
      exact hab (fun w => U (some w)) hU hx

/-- The identity-on-sets map φ : P_S(TopAdj Y) → P_S(TopDisj Y). -/
def topAdjToDisj (Y : T0Space) (K : KSat (TopAdj Y)) : KSat (TopDisj Y) where
  val := K.val
  nonempty := K.nonempty
  compact := by
    intro F hF hcov
    have hnone : K.val none := topAdj_ksat_none Y K
    rcases hcov none hnone with ⟨U₀, hFU₀, hU₀none⟩
    let G : Set (Set (TopAdj Y).Carrier) :=
      fun W => ∃ U, F U ∧ W = fun z => U z ∨ z = none
    have hG : ∀ W, G W → (TopAdj Y).IsOpen W := by
      rintro W ⟨U, hFU, rfl⟩
      refine ⟨fun _ => Or.inr rfl, ?_⟩
      have heq : (fun y : Y.Carrier => (fun z : (TopDisj Y).Carrier => U z ∨ z = none) (some y)) =
          (fun y => U (some y)) :=
        set_ext fun y => ⟨fun h => h.elim id (fun hc => nomatch hc), Or.inl⟩
      rw [heq]
      exact hF U hFU
    have hcovG : ∀ z, K.val z → ∃ W, G W ∧ W z := by
      intro z hz
      rcases hcov z hz with ⟨U, hFU, hUz⟩
      exact ⟨fun w => U w ∨ w = none, ⟨U, hFU, rfl⟩, Or.inl hUz⟩
    rcases K.compact G hG hcovG with ⟨L, hLG, hLcov⟩
    have hchoice : ∀ W, G W → ∃ U, F U ∧ W = fun z => U z ∨ z = none := fun _ h => h
    letI : DecidablePred G := fun W => Classical.propDecidable (G W)
    let pick : Set (TopAdj Y).Carrier → Set (TopDisj Y).Carrier := fun W =>
      if h : G W then Classical.choose (hchoice W h) else Set.empty
    refine ⟨U₀ :: L.map pick, ?_, ?_⟩
    · intro U hU
      rw [List.mem_cons] at hU
      cases hU with
      | inl hEq => exact hEq ▸ hFU₀
      | inr hmem =>
        rw [List.mem_map] at hmem
        rcases hmem with ⟨W, hWL, rfl⟩
        have hGW : G W := hLG W hWL
        simp only [pick, hGW, ↓reduceDIte]
        exact (Classical.choose_spec (hchoice W hGW)).1
    · intro z hz
      cases z with
      | none => exact ⟨U₀, List.mem_cons_self, hU₀none⟩
      | some y =>
        rcases hLcov (some y) hz with ⟨W, hWL, hWy⟩
        have hGW : G W := hLG W hWL
        have heq := (Classical.choose_spec (hchoice W hGW)).2
        rw [heq] at hWy
        cases hWy with
        | inl hUy =>
          refine ⟨pick W, List.mem_cons_of_mem U₀ (List.mem_map_of_mem hWL), ?_⟩
          simp only [pick, hGW, ↓reduceDIte]
          exact hUy
        | inr hc => cases hc
  saturated := by
    intro x y hx hxy
    cases (topDisj_specLe_iff Y x y).mp hxy with
    | inl h => rw [h.1] at hx; rw [h.2]; exact hx
    | inr h =>
      rcases h with ⟨a, b, rfl, rfl, hab⟩
      apply K.saturated (some a) (some b) hx
      intro U hU ha
      exact hab (fun w => U (some w)) hU.2 ha

theorem continuous_topAdjToDisj (Y : T0Space) :
    Continuous (SmythPower (TopAdj Y)) (SmythPower (TopDisj Y)) (topAdjToDisj Y) := by
  intro O hO K hOK
  rcases hO (topAdjToDisj Y K) hOK with ⟨U, hU, hKU, hUO⟩
  have hUnone : U none := hKU none (topAdj_ksat_none Y K)
  have hUadj : (TopAdj Y).IsOpen U := ⟨fun _ => hUnone, hU⟩
  exact ⟨U, hUadj, hKU, fun L hL => hUO (topAdjToDisj Y L) hL⟩

/-- Key Pullback Lemma: If H has property M and L ∈ H(P_S(TopAdj Y)) with every
    K ∈ L intersecting Y, then {K ∩ Y | K ∈ L} ∈ H(P_S(Y)). -/
theorem topAdj_pullback_mem {sys : RSubsetSystem} (hM : HasPropertyM sys)
    (Y : T0Space) (L : Set (SmythPower (TopAdj Y)).Carrier)
    (hL : sys.H (SmythPower (TopAdj Y)) L)
    (hmeet : ∀ K : KSat (TopAdj Y), L K → ∃ y : Y.Carrier, K.val (some y)) :
    sys.H (SmythPower Y) (fun KY : KSat Y =>
      ∃ K : KSat (TopAdj Y), L K ∧ KY.val = fun y => K.val (some y)) := by
  -- Pick a witness y₀ ∈ Y (Y is nonempty since L is nonempty and meets Y)
  rcases (sys.isIrreducible _ L hL).1 with ⟨K₀, hK₀L⟩
  rcases hmeet K₀ hK₀L with ⟨y₀, _⟩
  -- Step 1: Map L into P_S(TopDisj Y) via topAdjToDisj
  let L₁ : Set (SmythPower (TopDisj Y)).Carrier := Set.image (topAdjToDisj Y) L
  have hL₁ : sys.H (SmythPower (TopDisj Y)) L₁ :=
    sys.image_mem (SmythPower (TopAdj Y)) (SmythPower (TopDisj Y)) (topAdjToDisj Y) (continuous_topAdjToDisj Y) L hL
  -- Step 2: Apply property M with the closed set A = {some y | y ∈ Y} in TopDisj Y
  let A : Set (TopDisj Y).Carrier := fun z => z ≠ none
  have hAclosed : IsClosed (TopDisj Y) A := by
    unfold IsClosed
    have heq : Set.compl A = fun z => z = none :=
      set_ext fun z => ⟨fun h => Classical.byContradiction h, fun h hc => hc h⟩
    rw [heq]
    exact isOpen_some_eq_none Y
  have hMA : MSet (TopDisj Y) L₁ A := by
    refine ⟨hAclosed, ?_⟩
    rintro _ ⟨K, hKL, rfl⟩
    rcases hmeet K hKL with ⟨y, hy⟩
    exact ⟨some y, hy, fun hc => by cases hc⟩
  have hL₂ : sys.H (SmythPower (TopDisj Y)) (cutFamily (TopDisj Y) L₁ A) :=
    hM (TopDisj Y) L₁ A hL₁ hMA
  -- Step 3: Map via smythMap p where p (some y) = y, p none = y₀
  let p : (TopDisj Y).Carrier → Y.Carrier := fun z => match z with | none => y₀ | some y => y
  have hp_cont : Continuous (TopDisj Y) Y p := fun V hV => hV
  have hL₃ : sys.H (SmythPower Y) (Set.image (smythMap p hp_cont) (cutFamily (TopDisj Y) L₁ A)) :=
    sys.image_mem (SmythPower (TopDisj Y)) (SmythPower Y) (smythMap p hp_cont) (continuous_smythMap hp_cont) _ hL₂
  -- Step 4: Show this image equals {KY | ∃ K, L K ∧ KY.val = fun y => K.val (some y)}!
  have heq : Set.image (smythMap p hp_cont) (cutFamily (TopDisj Y) L₁ A) =
      (fun KY : KSat Y => ∃ K : KSat (TopAdj Y), L K ∧ KY.val = fun y => K.val (some y)) := by
    apply set_ext; intro KY; constructor
    · rintro ⟨M, ⟨_, ⟨K, hKL, rfl⟩, hMeq⟩, rfl⟩
      refine ⟨K, hKL, set_ext fun y => ?_⟩
      constructor
      · rintro ⟨w, ⟨z, hzM, rfl⟩, hwy⟩
        rw [hMeq] at hzM
        rcases hzM with ⟨z', ⟨hz'K, hz'A⟩, hz'z⟩
        cases (topDisj_specLe_iff Y z' z).mp hz'z with
        | inl h => exact False.elim (hz'A h.1)
        | inr h =>
          rcases h with ⟨a, b, rfl, rfl, hab⟩
          have hay : specLe Y a y := specLe_trans Y hab hwy
          apply K.saturated (some a) (some y) hz'K
          intro U hU ha; exact hay (fun w => U (some w)) hU.2 ha
      · intro hy
        refine ⟨y, ⟨some y, ?_, rfl⟩, specLe_refl Y y⟩
        rw [hMeq]
        exact subset_upClosure (TopDisj Y) _ (some y) ⟨hy, fun hc => by cases hc⟩
    · rintro ⟨K, hKL, hKYeq⟩
      -- Construct M ∈ cutFamily (TopDisj Y) L₁ A for topAdjToDisj Y K
      have hneKA : (Set.inter (topAdjToDisj Y K).val A).Nonempty := by
        rcases hmeet K hKL with ⟨y, hy⟩
        exact ⟨some y, hy, fun hc => by cases hc⟩
      let M : KSat (TopDisj Y) := {
        val := upClosure (TopDisj Y) (Set.inter (topAdjToDisj Y K).val A)
        nonempty := let ⟨z, hz⟩ := hneKA; ⟨z, subset_upClosure (TopDisj Y) _ z hz⟩
        compact := isCompact_upClosure (TopDisj Y)
          (isCompact_inter_closed (TopDisj Y) (topAdjToDisj Y K).compact hAclosed)
        saturated := isSaturated_upClosure (TopDisj Y) _
      }
      refine ⟨M, ⟨topAdjToDisj Y K, ⟨K, hKL, rfl⟩, rfl⟩, ?_⟩
      apply KSat.ext; rw [hKYeq]; apply set_ext; intro y; constructor
      · rintro ⟨w, ⟨z, hzM, rfl⟩, hwy⟩
        rcases hzM with ⟨z', ⟨hz'K, hz'A⟩, hz'z⟩
        cases (topDisj_specLe_iff Y z' z).mp hz'z with
        | inl h => exact False.elim (hz'A h.1)
        | inr h =>
          rcases h with ⟨a, b, rfl, rfl, hab⟩
          have hay : specLe Y a y := specLe_trans Y hab hwy
          apply K.saturated (some a) (some y) hz'K
          intro U hU ha; exact hay (fun w => U (some w)) hU.2 ha
      · intro hy
        refine ⟨y, ⟨some y, ?_, rfl⟩, specLe_refl Y y⟩
        exact subset_upClosure (TopDisj Y) _ (some y) ⟨hy, fun hc => by cases hc⟩
  rw [← heq]
  exact hL₃

/-- Theorem: If H has property M and Y is super H-sober, then TopAdj Y is super H-sober. -/
theorem superHSober_topAdj {sys : RSubsetSystem} (hM : HasPropertyM sys)
    {Y : T0Space} (hY : IsSuperHSober sys Y) : IsSuperHSober sys (TopAdj Y) := by
  intro L hL
  by_cases htop : ∃ K : KSat (TopAdj Y), L K ∧ ∀ y : Y.Carrier, ¬ K.val (some y)
  · -- Case 1: {none} ∈ L, so {none} is the top element of P_S(TopAdj Y) and generic point of L!
    rcases htop with ⟨K, hKL, hKonly⟩
    refine ⟨K, set_ext fun M => ?_⟩
    constructor
    · intro _
      refine (mem_closure_singleton_iff (SmythPower (TopAdj Y)) M K).mpr ?_
      refine (smythPower_specLe_iff (TopAdj Y) M K).mpr ?_
      intro z hz
      cases z with
      | none => exact topAdj_ksat_none Y M
      | some y => exact False.elim (hKonly y hz)
    · intro hMcl
      exact closure_mono (SmythPower (TopAdj Y)) (fun _ h => h ▸ hKL) M hMcl
  · -- Case 2: every K ∈ L meets Y, so pullback to P_S(Y) and lift generic point!
    have hmeet : ∀ K : KSat (TopAdj Y), L K → ∃ y : Y.Carrier, K.val (some y) := by
      intro K hKL
      apply Classical.byContradiction
      intro hno
      exact htop ⟨K, hKL, fun y hy => hno ⟨y, hy⟩⟩
    have hLY := topAdj_pullback_mem hM Y L hL hmeet
    rcases hY _ hLY with ⟨K₀, hK₀⟩
    -- Lift K₀ ∈ KSat Y to K₀_top = K₀ ∪ {none} ∈ KSat (TopAdj Y)
    let Ktop : KSat (TopAdj Y) := {
      val := fun z => match z with | none => True | some y => K₀.val y
      nonempty := ⟨none, trivial⟩
      compact := by
        intro F hF hcov
        have hcovY : ∀ y, K₀.val y → ∃ V, (∃ U, F U ∧ V = fun w => U (some w)) ∧ V y := by
          intro y hy
          rcases hcov (some y) hy with ⟨U, hFU, hUy⟩
          exact ⟨fun w => U (some w), ⟨U, hFU, rfl⟩, hUy⟩
        rcases K₀.compact (fun V => ∃ U, F U ∧ V = fun w => U (some w))
          (fun _ ⟨U, hFU, hV⟩ => hV ▸ (hF U hFU).2) hcovY with ⟨Ls, hLsF, hLscov⟩
        rcases hcov none trivial with ⟨U₀, hFU₀, hU₀none⟩
        have hchoice : ∀ V, (∃ U, F U ∧ V = fun w => U (some w)) →
            ∃ U, F U ∧ V = fun w => U (some w) := fun _ h => h
        letI : DecidablePred (fun V => ∃ U, F U ∧ V = fun w => U (some w)) :=
          fun V => Classical.propDecidable _
        let pick : Set Y.Carrier → Set (TopAdj Y).Carrier := fun V =>
          if h : ∃ U, F U ∧ V = fun w => U (some w) then Classical.choose (hchoice V h) else Set.empty
        refine ⟨U₀ :: Ls.map pick, ?_, ?_⟩
        · intro U hU
          rw [List.mem_cons] at hU
          cases hU with
          | inl hEq => exact hEq ▸ hFU₀
          | inr hmem =>
            rw [List.mem_map] at hmem
            rcases hmem with ⟨V, hVLs, rfl⟩
            have hGV := hLsF V hVLs
            simp only [pick, hGV, ↓reduceDIte]
            exact (Classical.choose_spec (hchoice V hGV)).1
        · intro z hz
          cases z with
          | none => exact ⟨U₀, List.mem_cons_self, hU₀none⟩
          | some y =>
            rcases hLscov y hz with ⟨V, hVLs, hVy⟩
            have hGV := hLsF V hVLs
            refine ⟨pick V, List.mem_cons_of_mem U₀ (List.mem_map_of_mem hVLs), ?_⟩
            simp only [pick, hGV, ↓reduceDIte]
            have heq := (Classical.choose_spec (hchoice V hGV)).2
            rw [heq] at hVy; exact hVy
      saturated := by
        intro x y hx hxy
        cases y with
        | none => trivial
        | some b =>
          cases x with
          | none =>
            have hopen : (TopAdj Y).IsOpen (fun z => z = none) := ⟨fun _ => rfl, isOpen_some_eq_none Y⟩
            have hc := hxy _ hopen rfl
            cases hc
          | some a =>
            apply K₀.saturated a b hx
            intro V hV ha
            let U : Set (TopAdj Y).Carrier := fun z => match z with | none => True | some w => V w
            exact hxy U ⟨fun _ => trivial, hV⟩ ha
    }
    -- Show closure L = closure {Ktop} in P_S(TopAdj Y)
    refine ⟨Ktop, set_ext fun M => ?_⟩
    constructor
    · intro hMcl
      refine (mem_closure_singleton_iff (SmythPower (TopAdj Y)) M Ktop).mpr ?_
      refine (smythPower_specLe_iff (TopAdj Y) M Ktop).mpr ?_
      intro z hz
      cases z with
      | none => exact topAdj_ksat_none Y M
      | some y =>
        -- Need M.val (some y) from K₀.val y!
        -- Show M_Y := M ∩ Y is either empty (impossible if K₀ ⊆ M_Y) or in closure {K₀}!
        apply Classical.byContradiction
        intro hny
        let V : Set Y.Carrier := Set.compl (closure Y (Set.singleton y))
        have hV : Y.IsOpen V := isClosed_closure Y (Set.singleton y)
        let U : Set (TopAdj Y).Carrier := fun z => match z with | none => True | some w => V w
        have hU : (TopAdj Y).IsOpen U := ⟨fun _ => trivial, hV⟩
        have hMU : boxSet (TopAdj Y) U M := by
          intro w hw
          cases w with
          | none => trivial
          | some a =>
            intro hcl
            rw [mem_closure_singleton_iff] at hcl
            have hle : specLe (TopAdj Y) (some a) (some y) := by
              intro W hW ha; exact hcl (fun u => W (some u)) hW.2 ha
            exact hny (M.saturated (some a) (some y) hw hle)
        rcases hMcl (boxSet (TopAdj Y) U) (isOpen_boxSet (TopAdj Y) hU) hMU with ⟨K, hKL, hKU⟩
        -- Form KY = K ∩ Y ∈ L_Y, so KY ≤ K₀, i.e., K₀ ⊆ KY ⊆ V, contradicting y ∈ K₀!
        have hneKY : Set.Nonempty (fun w : Y.Carrier => K.val (some w)) := hmeet K hKL
        let KY : KSat Y := {
          val := fun w => K.val (some w)
          nonempty := hneKY
          compact := by
            intro F hF hcov
            let G : Set (Set (TopAdj Y).Carrier) :=
              fun W => ∃ V', F V' ∧ W = fun z => match z with | none => True | some w => V' w
            have hG : ∀ W, G W → (TopAdj Y).IsOpen W := fun _ ⟨V', hFV', hW⟩ => hW ▸ ⟨fun _ => trivial, hF V' hFV'⟩
            have hcovK : ∀ z, K.val z → ∃ W, G W ∧ W z := by
              intro z hz
              cases z with
              | none =>
                rcases hneKY with ⟨w₀, hw₀⟩
                rcases hcov w₀ hw₀ with ⟨V', hFV', _⟩
                exact ⟨fun u => match u with | none => True | some w => V' w, ⟨V', hFV', rfl⟩, trivial⟩
              | some w =>
                rcases hcov w hz with ⟨V', hFV', hVw⟩
                exact ⟨fun u => match u with | none => True | some u' => V' u', ⟨V', hFV', rfl⟩, hVw⟩
            rcases K.compact G hG hcovK with ⟨Ls, hLsG, hLscov⟩
            have hchoice : ∀ W, G W → ∃ V', F V' ∧ W = fun z => match z with | none => True | some w => V' w := fun _ h => h
            letI : DecidablePred G := fun W => Classical.propDecidable (G W)
            let pick : Set (TopAdj Y).Carrier → Set Y.Carrier := fun W =>
              if h : G W then Classical.choose (hchoice W h) else Set.empty
            refine ⟨Ls.map pick, ?_, ?_⟩
            · intro V' hV'
              rw [List.mem_map] at hV'
              rcases hV' with ⟨W, hWLs, rfl⟩
              have hGW := hLsG W hWLs
              simp only [pick, hGW, ↓reduceDIte]
              exact (Classical.choose_spec (hchoice W hGW)).1
            · intro w hw
              rcases hLscov (some w) hw with ⟨W, hWLs, hWw⟩
              have hGW := hLsG W hWLs
              refine ⟨pick W, List.mem_map_of_mem hWLs, ?_⟩
              simp only [pick, hGW, ↓reduceDIte]
              have heq := (Classical.choose_spec (hchoice W hGW)).2
              rw [heq] at hWw; exact hWw
          saturated := fun a b ha hab => by
            apply K.saturated (some a) (some b) ha
            intro W hW haW; exact hab (fun w => W (some w)) hW.2 haW
        }
        have hKYcl : closure (SmythPower Y) (Set.singleton K₀) KY := by
          rw [← hK₀]
          exact subset_closure (SmythPower Y) _ KY ⟨K, hKL, rfl⟩
        have hK₀KY : Set.Subset K₀.val KY.val :=
          (smythPower_specLe_iff Y KY K₀).mp
            ((mem_closure_singleton_iff (SmythPower Y) KY K₀).mp hKYcl)
        have hyV : V y := hKU (some y) (hK₀KY y hz)
        exact hyV (subset_closure Y (Set.singleton y) y rfl)
    · intro hMcl
      -- M ∈ closure {Ktop}, show M ∈ closure L
      have hKtopM : Set.Subset Ktop.val M.val :=
        (smythPower_specLe_iff (TopAdj Y) M Ktop).mp
          ((mem_closure_singleton_iff (SmythPower (TopAdj Y)) M Ktop).mp hMcl)
      intro O hO hOM
      rcases hO M hOM with ⟨U, hU, hMU, hUO⟩
      let V : Set Y.Carrier := fun y => U (some y)
      have hV : Y.IsOpen V := hU.2
      have hK₀V : boxSet Y V K₀ := fun y hy => hMU (some y) (hKtopM (some y) hy)
      have hK₀cl : closure (SmythPower Y) (fun KY : KSat Y =>
          ∃ K : KSat (TopAdj Y), L K ∧ KY.val = fun y => K.val (some y)) K₀ := by
        rw [hK₀]; exact subset_closure (SmythPower Y) _ K₀ rfl
      rcases hK₀cl (boxSet Y V) (isOpen_boxSet Y hV) hK₀V with ⟨KY, ⟨K, hKL, hKYeq⟩, hKYV⟩
      refine ⟨K, hKL, hUO K ?_⟩
      intro z hz
      cases z with
      | none => exact hMU none (topAdj_ksat_none Y M)
      | some y =>
        have hyKY : KY.val y := by rw [hKYeq]; exact hz
        exact hKYV y hyKY

/-- Continuous extension of g ∘ r_A : ♢A → Y to P_S(X) → TopAdj Y. -/
noncomputable def cutExtMap (X Y : T0Space) (g : (SmythPower X).Carrier → Y.Carrier)
    (A : Set X.Carrier) (hA : IsClosed X A) (K : (SmythPower X).Carrier) : (TopAdj Y).Carrier :=
  letI := Classical.propDecidable (Set.inter K.val A).Nonempty
  if h : (Set.inter K.val A).Nonempty then
    some (g {
      val := upClosure X (Set.inter K.val A)
      nonempty := let ⟨x, hx⟩ := h; ⟨x, subset_upClosure X _ x hx⟩
      compact := isCompact_upClosure X (isCompact_inter_closed X K.compact hA)
      saturated := isSaturated_upClosure X _
    })
  else
    none

theorem continuous_cutExtMap (X Y : T0Space) {g : (SmythPower X).Carrier → Y.Carrier}
    (hg : Continuous (SmythPower X) Y g) {A : Set X.Carrier} (hA : IsClosed X A) :
    Continuous (SmythPower X) (TopAdj Y) (cutExtMap X Y g A hA) := by
  intro U hU
  apply isOpen_of_forall_nhd (SmythPower X)
  intro K hKU
  letI := Classical.propDecidable (Set.inter K.val A).Nonempty
  by_cases hne : (Set.inter K.val A).Nonempty
  · -- K meets A: cutExtMap K = some (g K_A) ∈ U, so g K_A ∈ U ∘ some
    let KA : KSat X := {
      val := upClosure X (Set.inter K.val A)
      nonempty := let ⟨x, hx⟩ := hne; ⟨x, subset_upClosure X _ x hx⟩
      compact := isCompact_upClosure X (isCompact_inter_closed X K.compact hA)
      saturated := isSaturated_upClosure X _
    }
    have hgKA : Set.preimage g (fun y => U (some y)) KA := by
      simp only [Set.preimage, cutExtMap, hne, ↓reduceDIte] at hKU
      exact hKU
    rcases hg (fun y => U (some y)) hU.2 KA hgKA with ⟨W, hW, hKAW, hWsub⟩
    let W' : Set X.Carrier := Set.union W (Set.compl A)
    have hW' : X.IsOpen W' := X.isOpen_union hW hA
    refine ⟨boxSet X W', isOpen_boxSet X hW', ?_, ?_⟩
    · intro x hxK
      by_cases hxA : A x
      · exact Or.inl (hKAW x (subset_upClosure X _ x ⟨hxK, hxA⟩))
      · exact Or.inr hxA
    · intro L hLW'
      show U (cutExtMap X Y g A hA L)
      unfold cutExtMap
      by_cases hneL : (Set.inter L.val A).Nonempty
      · simp only [hneL, ↓reduceDIte]
        apply hWsub
        show Set.Subset (upClosure X (Set.inter L.val A)) W
        rw [upClosure_subset_open_iff X _ hW]
        intro x ⟨hxL, hxA⟩
        cases hLW' x hxL with
        | inl h => exact h
        | inr h => exact False.elim (h hxA)
      · simp only [hneL, ↓reduceDIte]
        exact hU.1 ⟨g KA, hgKA⟩
  · -- K misses A: K ⊆ X \ A, so □(X \ A) is an open neighborhood of K mapped to none ∈ U!
    have hUnone : U none := by
      simp only [Set.preimage, cutExtMap, hne, ↓reduceDIte] at hKU
      exact hKU
    refine ⟨boxSet X (Set.compl A), isOpen_boxSet X hA, ?_, ?_⟩
    · intro x hxK hxA; exact hne ⟨x, hxK, hxA⟩
    · intro L hLA
      show U (cutExtMap X Y g A hA L)
      unfold cutExtMap
      have hneL : ¬ (Set.inter L.val A).Nonempty := fun ⟨x, hxL, hxA⟩ => hLA x hxL hxA
      simp only [hneL, ↓reduceDIte]
      exact hUnone

/-- Helper: Sierp × Sierp is super H-sober for every R-subset system H (used to prove
    HD sets are irreducible from the exact nonempty-only definition). -/
theorem sierp_prod_sierp_superHSober (sys : RSubsetSystem) :
    IsSuperHSober sys (ProdSpace Sierp Sierp) := by
  -- Every finite T0 space has finite SmythPower; in fact, any irreducible subset A of a
  -- finite T0 space has a maximum element in the specialization order!
  -- Here KSat (ProdSpace Sierp Sierp) is finite, so any irreducible subset has a generic point.
  -- Even simpler: prove directly by finiteness of Bool × Bool!
  intro A hA
  have hIrr := sys.isIrreducible _ A hA
  -- Define L = ⋂ A (as a subset of Bool × Bool); show L ∈ A? No, L is the intersection of all K ∈ A!
  let Lval : Set (ProdSpace Sierp Sierp).Carrier := fun p => ∀ K : KSat (ProdSpace Sierp Sierp), A K → K.val p
  -- Since ProdSpace Sierp Sierp is finite (4 points) and Alexandroff, every subset is compact!
  have hAlex : IsAlexandroff (ProdSpace Sierp Sierp) :=
    prodSpace_isAlexandroff sierp_isAlexandroff sierp_isAlexandroff
  have hLsat : IsSaturated (ProdSpace Sierp Sierp) Lval :=
    fun x y hx hxy K hKA => K.saturated x y (hx K hKA) hxy
  -- Every K ∈ KSat (Sierp × Sierp) contains (true, true)!
  have hLne : Lval.Nonempty := by
    refine ⟨(true, true), fun K _ => ?_⟩
    rcases K.nonempty with ⟨p, hp⟩
    apply K.saturated p (true, true) hp
    refine (prodSpace_specLe_iff Sierp Sierp p (true, true)).mpr ?_
    exact ⟨(sierp_specLe_iff p.1 true).mpr fun _ => rfl,
           (sierp_specLe_iff p.2 true).mpr fun _ => rfl⟩
  have hLcomp : IsCompact (ProdSpace Sierp Sierp) Lval := by
    intro F _ hcov
    let pts : List (ProdSpace Sierp Sierp).Carrier := [(false, false), (false, true), (true, false), (true, true)]
    letI : DecidablePred Lval := fun p => Classical.propDecidable (Lval p)
    let pick : (ProdSpace Sierp Sierp).Carrier → Set (ProdSpace Sierp Sierp).Carrier := fun p =>
      if h : Lval p then Classical.choose (hcov p h) else Set.empty
    refine ⟨(pts.filter (fun p => decide (Lval p))).map pick, ?_, ?_⟩
    · intro U hU
      rw [List.mem_map] at hU
      rcases hU with ⟨p, hp, rfl⟩
      rw [List.mem_filter] at hp
      have hpL : Lval p := of_decide_eq_true hp.2
      simp only [pick, hpL, ↓reduceDIte]
      exact (Classical.choose_spec (hcov p hpL)).1
    · intro p hpL
      have hp_pts : p ∈ pts := by
        cases p with | mk b1 b2 =>
          cases b1 <;> cases b2
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      refine ⟨pick p, List.mem_map_of_mem (List.mem_filter.mpr ⟨hp_pts, decide_eq_true hpL⟩), ?_⟩
      simp only [pick, hpL, ↓reduceDIte]
      exact (Classical.choose_spec (hcov p hpL)).2
  let L : KSat (ProdSpace Sierp Sierp) := ⟨Lval, hLne, hLcomp, hLsat⟩
  -- Show L ∈ A by intersecting the finitely many open sets □(X \ {p}) for p ∉ Lval!
  have hLinA : A L := by
    -- Actually, show ∃ K ∈ A, K.val ⊆ Lval, i.e., K = L!
    -- For each of the 4 points p ∈ Bool × Bool, if ¬ Lval p, then ∃ K_p ∈ A, ¬ K_p.val p,
    -- which means K_p ∈ □(compl (closure {p})). Intersecting finitely many such open sets
    -- using irreducibility of A gives K ∈ A with K.val ⊆ Lval!
    have hstep : ∀ (ps : List (ProdSpace Sierp Sierp).Carrier),
        ∃ K : KSat (ProdSpace Sierp Sierp), A K ∧ ∀ p, p ∈ ps → ¬ Lval p → ¬ K.val p := by
      intro ps
      induction ps with
      | nil =>
        rcases hIrr.1 with ⟨K, hKA⟩
        exact ⟨K, hKA, fun _ hp => False.elim (List.not_mem_nil hp)⟩
      | cons q qs ih =>
        rcases ih with ⟨K₁, hK₁A, hK₁qs⟩
        by_cases hqL : Lval q
        · refine ⟨K₁, hK₁A, fun p hp hnp => ?_⟩
          cases hp with
          | head => exact False.elim (hnp hqL)
          | tail _ hmem => exact hK₁qs p hmem hnp
        · -- ¬ Lval q, so ∃ K₂ ∈ A, ¬ K₂.val q
          have hne_q : ∃ K₂ : KSat (ProdSpace Sierp Sierp), A K₂ ∧ ¬ K₂.val q := by
            apply Classical.byContradiction
            intro hno; exact hqL (fun K hKA => Classical.byContradiction (fun hnq => hno ⟨K, hKA, hnq⟩))
          rcases hne_q with ⟨K₂, hK₂A, hK₂nq⟩
          let O₁ := boxSet (ProdSpace Sierp Sierp) K₁.val
          let O₂ := boxSet (ProdSpace Sierp Sierp) K₂.val
          have hO₁ := isOpen_boxSet (ProdSpace Sierp Sierp) (hAlex K₁.val K₁.saturated)
          have hO₂ := isOpen_boxSet (ProdSpace Sierp Sierp) (hAlex K₂.val K₂.saturated)
          rcases hIrr.2 O₁ O₂ hO₁ hO₂ ⟨K₁, hK₁A, fun _ h => h⟩ ⟨K₂, hK₂A, fun _ h => h⟩ with
            ⟨K, hKA, hKK₁, hKK₂⟩
          refine ⟨K, hKA, fun p hp hnp => ?_⟩
          cases hp with
          | head => intro hKq; exact hK₂nq (hKK₂ q hKq)
          | tail _ hmem => intro hKp; exact hK₁qs p hmem hnp (hKK₁ p hKp)
    rcases hstep [(false, false), (false, true), (true, false), (true, true)] with ⟨K, hKA, hKsub⟩
    have hKL : K = L := by
      apply KSat.ext; apply set_ext; intro p; constructor
      · intro hKp
        apply Classical.byContradiction; intro hnp
        have hp_mem : p ∈ ([(false, false), (false, true), (true, false), (true, true)] :
            List (ProdSpace Sierp Sierp).Carrier) := by
          cases p with | mk b1 b2 =>
            cases b1 <;> cases b2
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        exact hKsub p hp_mem hnp hKp
      · intro hpL; exact hpL K hKA
    rw [← hKL]; exact hKA
  refine ⟨L, set_ext fun M => ?_⟩
  constructor
  · intro hMcl
    refine (mem_closure_singleton_iff (SmythPower (ProdSpace Sierp Sierp)) M L).mpr ?_
    refine (smythPower_specLe_iff (ProdSpace Sierp Sierp) M L).mpr ?_
    rcases hMcl (boxSet _ M.val) (isOpen_boxSet _ (hAlex M.val M.saturated)) (fun _ h => h) with
      ⟨K, hKA, hKM⟩
    intro p hpL
    exact hKM p (hpL K hKA)
  · intro hMcl
    exact closure_mono (SmythPower (ProdSpace Sierp Sierp)) (fun _ h => h ▸ hLinA) M hMcl

/-- The super H-sober determined R-subset system H^D. -/
def HD (sys : RSubsetSystem) : RSubsetSystem where
  H X A := A.Nonempty ∧
    ∀ (Y : T0Space), IsSuperHSober sys Y →
      ∀ (f : X.Carrier → Y.Carrier), Continuous X Y f →
        ∃ y : Y.Carrier, closure Y (Set.image f A) = closure Y (Set.singleton y)
  singleton_mem X x :=
    ⟨⟨x, rfl⟩, fun Y _ f _ => ⟨f x, by
      have h : Set.image f (Set.singleton x) = Set.singleton (f x) :=
        set_ext fun y => ⟨fun ⟨a, ha, hfa⟩ => hfa.symm.trans (congrArg f ha),
                          fun hy => ⟨x, rfl, hy.symm⟩⟩
      rw [h]⟩⟩
  isIrreducible X A h := by
    refine ⟨h.1, fun U V hU hV ⟨a₁, ha₁, hUa₁⟩ ⟨a₂, ha₂, hVa₂⟩ => ?_⟩
    letI := Classical.propDecidable
    let f : X.Carrier → (ProdSpace Sierp Sierp).Carrier := fun x => (decide (U x), decide (V x))
    have hf : Continuous X (ProdSpace Sierp Sierp) f := by
      intro W hW
      apply isOpen_of_forall_nhd X
      intro x hxW
      rcases hW (f x) hxW with ⟨S₁, S₂, hS₁, hS₂, hxS₁, hxS₂, hsub⟩
      let U' : Set X.Carrier := if U x then U else Set.univ
      let V' : Set X.Carrier := if V x then V else Set.univ
      have hU' : X.IsOpen U' := by by_cases hUx : U x <;> simp [U', hUx, hU, X.isOpen_univ]
      have hV' : X.IsOpen V' := by by_cases hVx : V x <;> simp [V', hVx, hV, X.isOpen_univ]
      refine ⟨Set.inter U' V', X.isOpen_inter U' V' hU' hV', ?_, ?_⟩
      · constructor
        · by_cases hUx : U x <;> simp [U', hUx, Set.univ]
        · by_cases hVx : V x <;> simp [V', hVx, Set.univ]
      · intro z ⟨hzU', hzV'⟩
        apply hsub (f z)
        · by_cases hUx : U x
          · simp only [U', hUx, ↓reduceIte] at hzU'
            simp only [f, decide_eq_true hzU']
            simp only [f, decide_eq_true hUx] at hxS₁
            exact hxS₁
          · simp only [f, decide_eq_false hUx] at hxS₁
            show S₁ (decide (U z))
            cases hdz : decide (U z)
            · exact hxS₁
            · exact hS₁ hxS₁
        · by_cases hVx : V x
          · simp only [V', hVx, ↓reduceIte] at hzV'
            simp only [f, decide_eq_true hzV']
            simp only [f, decide_eq_true hVx] at hxS₂
            exact hxS₂
          · simp only [f, decide_eq_false hVx] at hxS₂
            show S₂ (decide (V z))
            cases hdz : decide (V z)
            · exact hxS₂
            · exact hS₂ hxS₂
    rcases h.2 (ProdSpace Sierp Sierp) (sierp_prod_sierp_superHSober sys) f hf with ⟨p, hp⟩
    have h1 : closure (ProdSpace Sierp Sierp) (Set.singleton p) (f a₁) := by
      rw [← hp]; exact subset_closure (ProdSpace Sierp Sierp) _ (f a₁) ⟨a₁, ha₁, rfl⟩
    have h2 : closure (ProdSpace Sierp Sierp) (Set.singleton p) (f a₂) := by
      rw [← hp]; exact subset_closure (ProdSpace Sierp Sierp) _ (f a₂) ⟨a₂, ha₂, rfl⟩
    have hp1 : p.1 = true := by
      have hle := (prodSpace_specLe_iff Sierp Sierp (f a₁) p).mp
        ((mem_closure_singleton_iff (ProdSpace Sierp Sierp) (f a₁) p).mp h1)
      exact ((sierp_specLe_iff (f a₁).1 p.1).mp hle.1) (decide_eq_true hUa₁)
    have hp2 : p.2 = true := by
      have hle := (prodSpace_specLe_iff Sierp Sierp (f a₂) p).mp
        ((mem_closure_singleton_iff (ProdSpace Sierp Sierp) (f a₂) p).mp h2)
      exact ((sierp_specLe_iff (f a₂).2 p.2).mp hle.2) (decide_eq_true hVa₂)
    have hp_eq : p = (true, true) := by cases p; simp only at hp1 hp2; rw [hp1, hp2]; rfl
    have htop_open : (ProdSpace Sierp Sierp).IsOpen (fun q => q = (true, true)) := by
      apply prodSpace_isAlexandroff sierp_isAlexandroff sierp_isAlexandroff
      intro q₁ q₂ hq₁ hle
      rw [hq₁] at hle
      have hle' := (prodSpace_specLe_iff Sierp Sierp (true, true) q₂).mp hle
      have hb1 := ((sierp_specLe_iff true q₂.1).mp hle'.1) rfl
      have hb2 := ((sierp_specLe_iff true q₂.2).mp hle'.2) rfl
      cases q₂; simp only at hb1 hb2; rw [hb1, hb2]; rfl
    have hpin : closure (ProdSpace Sierp Sierp) (Set.image f A) (true, true) := by
      rw [hp, hp_eq]; exact subset_closure (ProdSpace Sierp Sierp) _ (true, true) rfl
    rcases hpin (fun q => q = (true, true)) htop_open rfl with ⟨_, ⟨a, ha, rfl⟩, hfa⟩
    have hUa : U a := of_decide_eq_true (congrArg Prod.fst hfa)
    have hVa : V a := of_decide_eq_true (congrArg Prod.snd hfa)
    exact ⟨a, ha, hUa, hVa⟩
  image_mem X Y f hf A h :=
    ⟨let ⟨a, ha⟩ := h.1; ⟨f a, a, ha, rfl⟩,
     fun Z hZ g hg => by
       have heq : Set.image g (Set.image f A) = Set.image (fun x => g (f x)) A :=
         set_ext fun z => ⟨
           fun ⟨_, ⟨a, ha, rfl⟩, hga⟩ => ⟨a, ha, hga⟩,
           fun ⟨a, ha, hga⟩ => ⟨f a, ⟨a, ha, rfl⟩, hga⟩⟩
       rw [heq]
       exact h.2 Z hZ (fun x => g (f x)) (continuous_comp hg hf)⟩

/-- MAIN THEOREM (Question 1.7, H^D part):
    If H has property M, then H^D has property M. -/
theorem HD_hasPropertyM {sys : RSubsetSystem} (hM : HasPropertyM sys) :
    HasPropertyM (HD sys) := by
  intro X KFam A hKFam hMA
  refine ⟨?_, fun Y hY g hg => ?_⟩
  · rcases hKFam.1 with ⟨K, hKK⟩
    rcases hMA.2 K hKK with ⟨x, hx⟩
    exact ⟨{
      val := upClosure X (Set.inter K.val A)
      nonempty := ⟨x, subset_upClosure X _ x hx⟩
      compact := isCompact_upClosure X (isCompact_inter_closed X K.compact hMA.1)
      saturated := isSaturated_upClosure X _
    }, K, hKK, rfl⟩
  · -- Use cutExtMap : P_S(X) → TopAdj Y and superHSober_topAdj!
    let h := cutExtMap X Y g A hMA.1
    have hh : Continuous (SmythPower X) (TopAdj Y) h := continuous_cutExtMap X Y hg hMA.1
    rcases hKFam.2 (TopAdj Y) (superHSober_topAdj hM hY) h hh with ⟨z, hz⟩
    -- Notice h '' KFam = some '' (g '' cutFamily X KFam A) ⊆ some '' univ (closed in TopAdj Y)!
    have hImgEq : Set.image h KFam = Set.image some (Set.image g (cutFamily X KFam A)) := by
      apply set_ext; intro w; constructor
      · rintro ⟨K, hKK, rfl⟩
        have hne := hMA.2 K hKK
        let KA : KSat X := {
          val := upClosure X (Set.inter K.val A)
          nonempty := let ⟨x, hx⟩ := hne; ⟨x, subset_upClosure X _ x hx⟩
          compact := isCompact_upClosure X (isCompact_inter_closed X K.compact hMA.1)
          saturated := isSaturated_upClosure X _
        }
        refine ⟨g KA, ⟨KA, ⟨K, hKK, rfl⟩, rfl⟩, ?_⟩
        simp only [h, cutExtMap, hne, ↓reduceDIte]
        rfl
      · rintro ⟨_, ⟨L, ⟨K, hKK, hLeq⟩, rfl⟩, rfl⟩
        have hne := hMA.2 K hKK
        refine ⟨K, hKK, ?_⟩
        simp only [h, cutExtMap, hne, ↓reduceDIte]
        apply congrArg some
        apply congrArg g
        apply KSat.ext
        exact hLeq.symm
    -- Show z ≠ none (since {none} is open in TopAdj Y and misses h '' KFam)
    cases z with
    | none =>
      have hnone_in : closure (TopAdj Y) (Set.image h KFam) none := by
        rw [hz]; exact subset_closure (TopAdj Y) _ none rfl
      have hopen_none : (TopAdj Y).IsOpen (fun w => w = none) := ⟨fun _ => rfl, isOpen_some_eq_none Y⟩
      rcases hnone_in (fun w => w = none) hopen_none rfl with ⟨w, hw, hw_eq⟩
      rw [hImgEq] at hw
      rcases hw with ⟨y, _, hyw⟩
      rw [hw_eq] at hyw
      cases hyw
    | some y =>
      refine ⟨y, set_ext fun y' => ?_⟩
      constructor
      · intro hy'
        have h1 : closure (TopAdj Y) (Set.image h KFam) (some y') := by
          intro U hU hUy'
          rcases hy' (fun w => U (some w)) hU.2 hUy' with ⟨w, hw, hUw⟩
          refine ⟨some w, ?_, hUw⟩
          rw [hImgEq]; exact ⟨w, hw, rfl⟩
        rw [hz] at h1
        refine (mem_closure_singleton_iff Y y' y).mpr ?_
        have hle := (mem_closure_singleton_iff (TopAdj Y) (some y') (some y)).mp h1
        intro V hV hy'V
        exact hle (fun w => match w with | none => True | some u => V u) ⟨fun _ => trivial, hV⟩ hy'V
      · intro hy' V hV hVy'
        have hle := (mem_closure_singleton_iff Y y' y).mp hy'
        have h1 : closure (TopAdj Y) (Set.image h KFam) (some y') := by
          rw [hz]
          refine (mem_closure_singleton_iff (TopAdj Y) (some y') (some y)).mpr ?_
          intro U hU hUy'
          exact hle (fun u => U (some u)) hU.2 hUy'
        let U : Set (TopAdj Y).Carrier := fun w => match w with | none => True | some u => V u
        rcases h1 U ⟨fun _ => trivial, hV⟩ hVy' with ⟨w, hw, hUw⟩
        rw [hImgEq] at hw
        rcases hw with ⟨u, hu, rfl⟩
        exact ⟨u, hu, hUw⟩

/-- The H-Rudin R-subset system H^R (for H having property M). -/
def HR (sys : RSubsetSystem) (hM : HasPropertyM sys) : RSubsetSystem where
  H X A := A.Nonempty ∧
    ∃ KFam : Set (SmythPower X).Carrier, sys.H (SmythPower X) KFam ∧ mSet X KFam (closure X A)
  singleton_mem X x := by
    refine ⟨⟨x, rfl⟩, ?_⟩
    let Kx : KSat X := {
      val := upClosure X (Set.singleton x)
      nonempty := ⟨x, subset_upClosure X _ x rfl⟩
      compact := isCompact_upSingleton X x
      saturated := isSaturated_upClosure X _
    }
    refine ⟨Set.singleton Kx, sys.singleton_mem (SmythPower X) Kx, ⟨isClosed_closure X _, ?_⟩, ?_⟩
    · rintro K rfl
      exact ⟨x, subset_upClosure X _ x rfl, subset_closure X _ x rfl⟩
    · intro B hB hBsub hBM
      apply set_ext; intro y; constructor
      · exact hBsub y
      · intro hy
        rcases hBM.2 Kx rfl with ⟨z, ⟨w, hw, hwz⟩, hzB⟩
        rw [hw] at hwz
        have hxB : B x := by
          apply Classical.byContradiction; intro hnx
          exact hwz (Set.compl B) hB hnx hzB
        have hyx : specLe X y x := (mem_closure_singleton_iff X y x).mp hy
        apply Classical.byContradiction; intro hny
        exact hyx (Set.compl B) hB hny hxB
  isIrreducible X A h := by
    rcases h with ⟨hne, KFam, hKFam, hmA⟩
    refine ⟨hne, fun U V hU hV ⟨a₁, ha₁, hUa₁⟩ ⟨a₂, ha₂, hVa₂⟩ => ?_⟩
    apply Classical.byContradiction; intro hno
    -- Show closure A ⊆ (X \ U) ∪ (X \ V)
    -- Neither X \ U nor X \ V contains closure A (since a₁ ∈ U and a₂ ∈ V).
    -- By minimality of closure A ∈ m(KFam), neither (closure A ∩ (X \ U)) nor (closure A ∩ (X \ V)) is in M(KFam)!
    have hnotU : ¬ MSet X KFam (Set.inter (closure X A) (Set.compl U)) := by
      intro hMU
      have heq := hmA.2 _ (by
        unfold IsClosed
        have h1 : Set.compl (Set.inter (closure X A) (Set.compl U)) =
            Set.union (Set.compl (closure X A)) U :=
          set_ext fun x => ⟨
            fun hx => Classical.byCases (fun hUx : U x => Or.inr hUx)
              (fun hnUx => Or.inl fun hcl => hx ⟨hcl, hnUx⟩),
            fun hx ⟨hcl, hnUx⟩ => hx.elim (fun h => h hcl) hnUx⟩
        rw [h1]; exact X.isOpen_union (isClosed_closure X A) hU)
        (fun _ hx => hx.1) hMU
      have ha₁_cl : closure X A a₁ := subset_closure X A a₁ ha₁
      rw [← heq] at ha₁_cl
      exact ha₁_cl.2 hUa₁
    have hnotV : ¬ MSet X KFam (Set.inter (closure X A) (Set.compl V)) := by
      intro hMV
      have heq := hmA.2 _ (by
        unfold IsClosed
        have h1 : Set.compl (Set.inter (closure X A) (Set.compl V)) =
            Set.union (Set.compl (closure X A)) V :=
          set_ext fun x => ⟨
            fun hx => Classical.byCases (fun hVx : V x => Or.inr hVx)
              (fun hnVx => Or.inl fun hcl => hx ⟨hcl, hnVx⟩),
            fun hx ⟨hcl, hnVx⟩ => hx.elim (fun h => h hcl) hnVx⟩
        rw [h1]; exact X.isOpen_union (isClosed_closure X A) hV)
        (fun _ hx => hx.1) hMV
      have ha₂_cl : closure X A a₂ := subset_closure X A a₂ ha₂
      rw [← heq] at ha₂_cl
      exact ha₂_cl.2 hVa₂
    -- Extract K₁, K₂ ∈ KFam missing closure A ∩ (X \ U) and closure A ∩ (X \ V)
    have hex1 : ∃ K₁ : KSat X, KFam K₁ ∧ boxSet X (Set.union (Set.compl (closure X A)) U) K₁ := by
      apply Classical.byContradiction; intro h1
      apply hnotU
      refine ⟨by
        unfold IsClosed
        have heq : Set.compl (Set.inter (closure X A) (Set.compl U)) =
            Set.union (Set.compl (closure X A)) U :=
          set_ext fun x => ⟨
            fun hx => Classical.byCases (fun hUx : U x => Or.inr hUx)
              (fun hnUx => Or.inl fun hcl => hx ⟨hcl, hnUx⟩),
            fun hx ⟨hcl, hnUx⟩ => hx.elim (fun h => h hcl) hnUx⟩
        rw [heq]; exact X.isOpen_union (isClosed_closure X A) hU, ?_⟩
      intro K hKK
      apply Classical.byContradiction; intro hempty
      apply h1
      refine ⟨K, hKK, fun x hxK => ?_⟩
      exact Classical.byCases (fun hUx : U x => Or.inr hUx)
        (fun hnUx => Or.inl fun hcl => hempty ⟨x, hxK, hcl, hnUx⟩)
    have hex2 : ∃ K₂ : KSat X, KFam K₂ ∧ boxSet X (Set.union (Set.compl (closure X A)) V) K₂ := by
      apply Classical.byContradiction; intro h2
      apply hnotV
      refine ⟨by
        unfold IsClosed
        have heq : Set.compl (Set.inter (closure X A) (Set.compl V)) =
            Set.union (Set.compl (closure X A)) V :=
          set_ext fun x => ⟨
            fun hx => Classical.byCases (fun hVx : V x => Or.inr hVx)
              (fun hnVx => Or.inl fun hcl => hx ⟨hcl, hnVx⟩),
            fun hx ⟨hcl, hnVx⟩ => hx.elim (fun h => h hcl) hnVx⟩
        rw [heq]; exact X.isOpen_union (isClosed_closure X A) hV, ?_⟩
      intro K hKK
      apply Classical.byContradiction; intro hempty
      apply h2
      refine ⟨K, hKK, fun x hxK => ?_⟩
      exact Classical.byCases (fun hVx : V x => Or.inr hVx)
        (fun hnVx => Or.inl fun hcl => hempty ⟨x, hxK, hcl, hnVx⟩)
    rcases hex1 with ⟨K₁, hK₁, hK₁box⟩
    rcases hex2 with ⟨K₂, hK₂, hK₂box⟩
    have hIrrK := sys.isIrreducible (SmythPower X) KFam hKFam
    have hO₁ := isOpen_boxSet X (X.isOpen_union (isClosed_closure X A) hU)
    have hO₂ := isOpen_boxSet X (X.isOpen_union (isClosed_closure X A) hV)
    rcases hIrrK.2 _ _ hO₁ hO₂ ⟨K₁, hK₁, hK₁box⟩ ⟨K₂, hK₂, hK₂box⟩ with ⟨K, hKK, hKbox1, hKbox2⟩
    rcases hmA.1.2 K hKK with ⟨x, hxK, hxcl⟩
    have hxU : U x := (hKbox1 x hxK).elim (fun h => False.elim (h hxcl)) id
    have hxV : V x := (hKbox2 x hxK).elim (fun h => False.elim (h hxcl)) id
    rcases hxcl (Set.inter U V) (X.isOpen_inter U V hU hV) ⟨hxU, hxV⟩ with ⟨a, ha, hUa, hVa⟩
    exact hno ⟨a, ha, hUa, hVa⟩
  image_mem X Y f hf A h := by
    rcases h with ⟨hne, KFam, hKFam, hmA⟩
    refine ⟨let ⟨a, ha⟩ := hne; ⟨f a, a, ha, rfl⟩, ?_⟩
    -- Use property M of sys: cutFamily X KFam (closure X A) ∈ sys.H (P_S(X)), then smythMap f!
    have hcut := hM X KFam (closure X A) hKFam hmA.1
    let KFam_f : Set (SmythPower Y).Carrier := Set.image (smythMap f hf) (cutFamily X KFam (closure X A))
    have hKFam_f : sys.H (SmythPower Y) KFam_f :=
      sys.image_mem (SmythPower X) (SmythPower Y) (smythMap f hf) (continuous_smythMap hf) _ hcut
    refine ⟨KFam_f, hKFam_f, ⟨isClosed_closure Y _, ?_⟩, ?_⟩
    · rintro _ ⟨L, ⟨K, hKK, hLeq⟩, rfl⟩
      rcases hmA.1.2 K hKK with ⟨x, hxK, hxcl⟩
      have hfx_in_cl : closure Y (Set.image f A) (f x) := by
        intro V hV hVfx
        rcases hxcl (Set.preimage f V) (hf V hV) hVfx with ⟨a, ha, hVfa⟩
        exact ⟨f a, ⟨a, ha, rfl⟩, hVfa⟩
      have hxL : L.val x := by rw [hLeq]; exact subset_upClosure X _ x ⟨hxK, hxcl⟩
      exact ⟨f x, subset_upClosure Y _ (f x) ⟨x, hxL, rfl⟩, hfx_in_cl⟩
    · intro B hB hBsub hBM
      -- Show closure X A ∩ f⁻¹(B) ∈ MSet X KFam, so closure X A ⊆ f⁻¹(B), so closure (f '' A) ⊆ B!
      have hpre_closed : IsClosed X (Set.inter (closure X A) (Set.preimage f B)) := by
        unfold IsClosed
        have heq : Set.compl (Set.inter (closure X A) (Set.preimage f B)) =
            Set.union (Set.compl (closure X A)) (Set.preimage f (Set.compl B)) :=
          set_ext fun x => ⟨
            fun hx => Classical.byCases (fun hBx : B (f x) => Or.inl fun hcl => hx ⟨hcl, hBx⟩)
              (fun hnBx => Or.inr hnBx),
            fun hx ⟨hcl, hBx⟩ => hx.elim (fun h => h hcl) (fun hn => hn hBx)⟩
        rw [heq]
        exact X.isOpen_union (isClosed_closure X A) (hf (Set.compl B) hB)
      have hMpre : MSet X KFam (Set.inter (closure X A) (Set.preimage f B)) := by
        refine ⟨hpre_closed, fun K hKK => ?_⟩
        have hneKA := hmA.1.2 K hKK
        let L : KSat X := {
          val := upClosure X (Set.inter K.val (closure X A))
          nonempty := let ⟨x, hx⟩ := hneKA; ⟨x, subset_upClosure X _ x hx⟩
          compact := isCompact_upClosure X (isCompact_inter_closed X K.compact (isClosed_closure X A))
          saturated := isSaturated_upClosure X _
        }
        rcases hBM.2 (smythMap f hf L) ⟨L, ⟨K, hKK, rfl⟩, rfl⟩ with ⟨y, ⟨w, ⟨z, hzL, rfl⟩, hwy⟩, hyB⟩
        rcases hzL with ⟨x, ⟨hxK, hxcl⟩, hxz⟩
        have hfx_le_y : specLe Y (f x) y := specLe_trans Y (continuous_mono hf hxz) hwy
        have hfxB : B (f x) := by
          apply Classical.byContradiction; intro hn
          exact hfx_le_y (Set.compl B) hB hn hyB
        exact ⟨x, hxK, hxcl, hfxB⟩
      have heq_cl := hmA.2 _ hpre_closed (fun _ hx => hx.1) hMpre
      apply set_ext; intro y; constructor
      · exact hBsub y
      · intro hy
        apply closure_minimal Y hB _ y hy
        rintro _ ⟨a, ha, rfl⟩
        have ha_cl : closure X A a := subset_closure X A a ha
        rw [← heq_cl] at ha_cl
        exact ha_cl.2

/-- MAIN THEOREM (Question 1.7, H^R part):
    If H has property M, then H^R has property M. -/
theorem HR_hasPropertyM {sys : RSubsetSystem} (hM : HasPropertyM sys) :
    HasPropertyM (HR sys hM) := by
  intro X KFam A hKFam hMA
  -- Step 1: Map KFam via cutExtMap X (SmythPower X) id A hMA.1 into TopAdj (SmythPower X)
  let h := cutExtMap X (SmythPower X) id A hMA.1
  have hh : Continuous (SmythPower X) (TopAdj (SmythPower X)) h :=
    continuous_cutExtMap X (SmythPower X) (continuous_id (SmythPower X)) hMA.1
  have hImg : (HR sys hM).H (TopAdj (SmythPower X)) (Set.image h KFam) :=
    (HR sys hM).image_mem _ _ h hh KFam hKFam
  -- Note: h '' KFam = some '' (cutFamily X KFam A)
  have hImgEq : Set.image h KFam = Set.image some (cutFamily X KFam A) := by
    apply set_ext; intro w; constructor
    · rintro ⟨K, hKK, rfl⟩
      have hne := hMA.2 K hKK
      let KA : KSat X := {
        val := upClosure X (Set.inter K.val A)
        nonempty := let ⟨x, hx⟩ := hne; ⟨x, subset_upClosure X _ x hx⟩
        compact := isCompact_upClosure X (isCompact_inter_closed X K.compact hMA.1)
        saturated := isSaturated_upClosure X _
      }
      refine ⟨KA, ⟨K, hKK, rfl⟩, ?_⟩
      simp only [h, cutExtMap, hne, ↓reduceDIte, id]
      rfl
    · rintro ⟨L, ⟨K, hKK, hLeq⟩, rfl⟩
      have hne := hMA.2 K hKK
      refine ⟨K, hKK, ?_⟩
      simp only [h, cutExtMap, hne, ↓reduceDIte, id]
      apply congrArg some
      apply KSat.ext
      exact hLeq.symm
  rcases hImg with ⟨hne_img, NFam, hNFam, hmN⟩
  -- Step 2: Notice closure (h '' KFam) in TopAdj (P_S(X)) equals some '' (closure (cutFamily X KFam A))!
  have hcl_eq : closure (TopAdj (SmythPower X)) (Set.image h KFam) =
      Set.image some (closure (SmythPower X) (cutFamily X KFam A)) := by
    apply set_ext; intro w; constructor
    · intro hw
      cases w with
      | none =>
        have hopen_none : (TopAdj (SmythPower X)).IsOpen (fun z => z = none) :=
          ⟨fun _ => rfl, isOpen_some_eq_none (SmythPower X)⟩
        rcases hw (fun z => z = none) hopen_none rfl with ⟨z, hz, hz_eq⟩
        rw [hImgEq] at hz
        rcases hz with ⟨L, _, hLz⟩
        rw [hz_eq] at hLz; cases hLz
      | some K =>
        refine ⟨K, ?_, rfl⟩
        intro O hO hOK
        let U : Set (TopAdj (SmythPower X)).Carrier :=
          fun z => match z with | none => True | some L => O L
        rcases hw U ⟨fun _ => trivial, hO⟩ hOK with ⟨z, hz, hUz⟩
        rw [hImgEq] at hz
        rcases hz with ⟨L, hLcut, rfl⟩
        exact ⟨L, hLcut, hUz⟩
    · rintro ⟨K, hKcl, rfl⟩ U hU hUK
      rcases hKcl (fun L => U (some L)) hU.2 hUK with ⟨L, hLcut, hUL⟩
      refine ⟨some L, ?_, hUL⟩
      rw [hImgEq]; exact ⟨L, hLcut, rfl⟩
  -- Step 3: Every N ∈ NFam intersects some '' (closure cutFamily), hence intersects SmythPower X!
  have hmeet : ∀ N : KSat (TopAdj (SmythPower X)), NFam N →
      ∃ K : (SmythPower X).Carrier, N.val (some K) := by
    intro N hNN
    rcases hmN.1.2 N hNN with ⟨w, hwN, hwcl⟩
    rw [hcl_eq] at hwcl
    rcases hwcl with ⟨K, _, rfl⟩
    exact ⟨K, hwN⟩
  -- Step 4: Pull back NFam to P_S(P_S(X)) using topAdj_pullback_mem!
  let NFamY : Set (SmythPower (SmythPower X)).Carrier :=
    fun NY => ∃ N : KSat (TopAdj (SmythPower X)), NFam N ∧ NY.val = fun K => N.val (some K)
  have hNFamY : sys.H (SmythPower (SmythPower X)) NFamY :=
    topAdj_pullback_mem hM (SmythPower X) NFam hNFam hmeet
  refine ⟨?_, NFamY, hNFamY, ⟨isClosed_closure (SmythPower X) _, ?_⟩, ?_⟩
  · rcases hne_img with ⟨w, hw⟩
    rw [hImgEq] at hw
    rcases hw with ⟨L, hLcut, _⟩
    exact ⟨L, hLcut⟩
  · rintro NY ⟨N, hNN, hNYeq⟩
    rcases hmN.1.2 N hNN with ⟨w, hwN, hwcl⟩
    rw [hcl_eq] at hwcl
    rcases hwcl with ⟨K, hKcl, rfl⟩
    refine ⟨K, ?_, hKcl⟩
    rw [hNYeq]; exact hwN
  · intro B hB hBsub hBM
    -- Lift B to some '' B (closed in TopAdj (P_S(X))) and apply minimality of hmN!
    let B' : Set (TopAdj (SmythPower X)).Carrier := Set.image some B
    have hB'_closed : IsClosed (TopAdj (SmythPower X)) B' := by
      unfold IsClosed
      have heq : Set.compl B' = fun z => match z with | none => True | some K => Set.compl B K := by
        apply set_ext; intro z; cases z with
        | none => exact ⟨fun _ => trivial, fun _ ⟨_, _, hc⟩ => by cases hc⟩
        | some K =>
          exact ⟨fun h hKB => h ⟨K, hKB, rfl⟩, fun h ⟨K', hK'B, heq'⟩ => h (Option.some.inj heq' ▸ hK'B)⟩
      rw [heq]
      exact ⟨fun _ => trivial, hB⟩
    have hB'_sub : Set.Subset B' (closure (TopAdj (SmythPower X)) (Set.image h KFam)) := by
      rw [hcl_eq]
      rintro _ ⟨K, hKB, rfl⟩
      exact ⟨K, hBsub K hKB, rfl⟩
    have hMB' : MSet (TopAdj (SmythPower X)) NFam B' := by
      refine ⟨hB'_closed, fun N hNN => ?_⟩
      -- Construct NY = N ∩ P_S(X) ∈ NFamY
      have hneN := hmeet N hNN
      let NY : KSat (SmythPower X) := {
        val := fun K => N.val (some K)
        nonempty := hneN
        compact := by
          intro F hF hcov
          let G : Set (Set (TopAdj (SmythPower X)).Carrier) :=
            fun W => ∃ V, F V ∧ W = fun z => match z with | none => True | some K => V K
          have hG : ∀ W, G W → (TopAdj (SmythPower X)).IsOpen W :=
            fun _ ⟨V, hFV, hW⟩ => hW ▸ ⟨fun _ => trivial, hF V hFV⟩
          have hcovN : ∀ z, N.val z → ∃ W, G W ∧ W z := by
            intro z hz
            cases z with
            | none =>
              rcases hneN with ⟨K₀, hK₀⟩
              rcases hcov K₀ hK₀ with ⟨V, hFV, _⟩
              exact ⟨fun u => match u with | none => True | some K => V K, ⟨V, hFV, rfl⟩, trivial⟩
            | some K =>
              rcases hcov K hz with ⟨V, hFV, hVK⟩
              exact ⟨fun u => match u with | none => True | some K' => V K', ⟨V, hFV, rfl⟩, hVK⟩
          rcases N.compact G hG hcovN with ⟨Ls, hLsG, hLscov⟩
          have hchoice : ∀ W, G W →
              ∃ V, F V ∧ W = fun z => match z with | none => True | some K => V K := fun _ h => h
          letI : DecidablePred G := fun W => Classical.propDecidable (G W)
          let pick : Set (TopAdj (SmythPower X)).Carrier → Set (SmythPower X).Carrier := fun W =>
            if h : G W then Classical.choose (hchoice W h) else Set.empty
          refine ⟨Ls.map pick, ?_, ?_⟩
          · intro V hV
            rw [List.mem_map] at hV
            rcases hV with ⟨W, hWLs, rfl⟩
            have hGW := hLsG W hWLs
            simp only [pick, hGW, ↓reduceDIte]
            exact (Classical.choose_spec (hchoice W hGW)).1
          · intro K hK
            rcases hLscov (some K) hK with ⟨W, hWLs, hWK⟩
            have hGW := hLsG W hWLs
            refine ⟨pick W, List.mem_map_of_mem hWLs, ?_⟩
            simp only [pick, hGW, ↓reduceDIte]
            have heq := (Classical.choose_spec (hchoice W hGW)).2
            rw [heq] at hWK; exact hWK
        saturated := fun K₁ K₂ hK₁ hle => by
          apply N.saturated (some K₁) (some K₂) hK₁
          intro W hW hWK₁; exact hle (fun K => W (some K)) hW.2 hWK₁
      }
      rcases hBM.2 NY ⟨N, hNN, rfl⟩ with ⟨K, hKN, hKB⟩
      exact ⟨some K, hKN, K, hKB, rfl⟩
    have hB'eq := hmN.2 B' hB'_closed hB'_sub hMB'
    apply set_ext; intro K; constructor
    · exact hBsub K
    · intro hKcl
      have h1 : B' (some K) := by
        rw [hB'eq, hcl_eq]
        exact ⟨K, hKcl, rfl⟩
      rcases h1 with ⟨K', hK'B, heq'⟩
      exact Option.some.inj heq' ▸ hK'B

end StrongDSpacesPart2

#print axioms StrongDSpacesPart2.question_1_6_disproved
#print axioms StrongDSpacesPart2.HD_hasPropertyM
#print axioms StrongDSpacesPart2.HR_hasPropertyM
