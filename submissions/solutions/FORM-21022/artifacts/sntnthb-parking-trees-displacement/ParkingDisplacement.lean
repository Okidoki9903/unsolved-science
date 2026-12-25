/-
  ParkingDisplacement.lean
  Standalone pure Lean 4 (v4.36.0, Init-only, zero external imports) formalization
  resolving Open Problem (4) of Lackner & Panholzer (2016) as highlighted in
  A. Srakar (2025), "Short survey of results and open problems for parking
  problems on random trees" (arXiv:2505.15826, Sections 3 and 5):
  Total and individual displacements for tree and mapping parking functions.
-/

set_option autoImplicit false

namespace ParkingDisplacement

open Classical

noncomputable section

/-! ### Section 1: Finite List Utilities and Canonical Enumerations -/

def Nodup {α : Type} : List α → Prop
  | [] => True
  | a :: l => a ∉ l ∧ Nodup l

theorem nodup_nil {α : Type} : Nodup ([] : List α) := trivial

theorem nodup_cons {α : Type} {a : α} {l : List α} :
    Nodup (a :: l) ↔ a ∉ l ∧ Nodup l := Iff.rfl

theorem nodup_singleton {α : Type} (a : α) : Nodup [a] := ⟨by simp, trivial⟩

theorem nodup_map {α β : Type} {f : α → β} (hf : ∀ x y, f x = f y → x = y) :
    ∀ {l : List α}, Nodup l → Nodup (l.map f)
  | [], _ => trivial
  | a :: l, ⟨ha, hl⟩ => by
    refine ⟨?_, nodup_map hf hl⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨b, hb, hfb⟩
    exact ha (hf b a hfb ▸ hb)

theorem nodup_append {α : Type} : ∀ {l₁ l₂ : List α},
    Nodup l₁ → Nodup l₂ → (∀ x, x ∈ l₁ → x ∉ l₂) → Nodup (l₁ ++ l₂)
  | [], _, _, h₂, _ => h₂
  | a :: l₁, l₂, ⟨ha, h₁⟩, h₂, hdisj => by
    refine ⟨?_, nodup_append h₁ h₂ (fun x hx => hdisj x (List.mem_cons_of_mem a hx))⟩
    intro hmem
    have hmem' : a ∈ l₁ ++ l₂ := hmem
    rw [List.mem_append] at hmem'
    rcases hmem' with h | h
    · exact ha h
    · exact hdisj a (List.mem_cons_self ..) h

theorem nodup_flatMap {α β : Type} {f : α → List β} :
    ∀ {l : List α}, Nodup l →
      (∀ a ∈ l, Nodup (f a)) →
      (∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ y, y ∈ f a → y ∉ f b) →
      Nodup (l.flatMap f)
  | [], _, _, _ => trivial
  | a :: l, ⟨ha, hl⟩, hnf, hdisj => by
    simp only [List.flatMap_cons]
    refine nodup_append
      (hnf a (List.mem_cons_self ..))
      (nodup_flatMap hl
        (fun x hx => hnf x (List.mem_cons_of_mem a hx))
        (fun x hx y hy hxy => hdisj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hxy))
      ?_
    intro y hy hmem
    rw [List.mem_flatMap] at hmem
    rcases hmem with ⟨b, hb, hyb⟩
    have hab : a ≠ b := fun h => ha (h ▸ hb)
    exact hdisj a (List.mem_cons_self ..) b (List.mem_cons_of_mem a hb) hab y hy hyb

theorem nodup_filter {α : Type} (p : α → Bool) :
    ∀ {l : List α}, Nodup l → Nodup (l.filter p)
  | [], _ => trivial
  | a :: l, ⟨ha, hl⟩ => by
    simp only [List.filter_cons]
    cases hpa : p a
    · exact nodup_filter p hl
    · refine ⟨?_, nodup_filter p hl⟩
      intro hmem
      exact ha (List.mem_filter.mp hmem).1

def sumList {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | a :: l => f a + sumList f l

theorem sumList_nil {α : Type} (f : α → Nat) : sumList f [] = 0 := rfl

theorem sumList_cons {α : Type} (f : α → Nat) (a : α) (l : List α) :
    sumList f (a :: l) = f a + sumList f l := rfl

theorem sumList_append {α : Type} (f : α → Nat) :
    ∀ (l₁ l₂ : List α), sumList f (l₁ ++ l₂) = sumList f l₁ + sumList f l₂
  | [], l₂ => by simp [sumList]
  | a :: l₁, l₂ => by
    simp only [List.cons_append, sumList, sumList_append f l₁ l₂, Nat.add_assoc]

theorem sumList_map {α β : Type} (f : β → Nat) (g : α → β) :
    ∀ (l : List α), sumList f (l.map g) = sumList (fun x => f (g x)) l
  | [] => rfl
  | a :: l => by simp [sumList, sumList_map f g l]

theorem sumList_flatMap {α β : Type} (f : β → Nat) (g : α → List β) :
    ∀ (l : List α), sumList f (l.flatMap g) = sumList (fun x => sumList f (g x)) l
  | [] => rfl
  | a :: l => by
    simp only [List.flatMap_cons, sumList_append, sumList, sumList_flatMap f g l]

theorem sumList_congr {α : Type} {f g : α → Nat} :
    ∀ {l : List α}, (∀ x ∈ l, f x = g x) → sumList f l = sumList g l
  | [], _ => rfl
  | a :: l, h => by
    simp only [sumList]
    rw [h a (List.mem_cons_self ..), sumList_congr (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem sumList_const {α : Type} (c : Nat) :
    ∀ (l : List α), sumList (fun _ => c) l = l.length * c
  | [] => by simp [sumList]
  | a :: l => by
    simp only [sumList, List.length_cons, sumList_const c l]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem sumList_mul_left {α : Type} (c : Nat) (f : α → Nat) :
    ∀ (l : List α), sumList (fun x => c * f x) l = c * sumList f l
  | [] => by simp [sumList]
  | a :: l => by
    simp only [sumList, sumList_mul_left c f l, Nat.mul_add]

theorem sumList_add {α : Type} (f g : α → Nat) :
    ∀ (l : List α), sumList (fun x => f x + g x) l = sumList f l + sumList g l
  | [] => rfl
  | a :: l => by
    simp only [sumList, sumList_add f g l]
    omega

theorem sumList_comm {α β : Type} (f : α → β → Nat) :
    ∀ (la : List α) (lb : List β),
      sumList (fun a => sumList (fun b => f a b) lb) la =
      sumList (fun b => sumList (fun a => f a b) la) lb
  | [], lb => by
    simp only [sumList]
    induction lb with
    | nil => rfl
    | cons b lb ih =>
      rw [sumList_cons, Nat.zero_add, ← ih]
  | a :: la, lb => by
    simp only [sumList, sumList_comm f la lb, sumList_add]

theorem sumList_ite_eq {α : Type} (P : α → Prop) [DecidablePred P] :
    ∀ (l : List α),
      sumList (fun x => if P x then 1 else 0) l = (l.filter (fun x => decide (P x))).length
  | [] => rfl
  | a :: l => by
    simp only [sumList, List.filter_cons]
    by_cases h : P a
    · simp [h, sumList_ite_eq P l, Nat.add_comm]
    · simp [h, sumList_ite_eq P l]

theorem length_filter_eq_sumList {α : Type} (p : α → Bool) (l : List α) :
    (l.filter p).length = sumList (fun x => if p x then 1 else 0) l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.filter_cons, sumList]
    cases p a <;> simp [ih, Nat.add_comm]

theorem countP_eq_length_filter {α : Type} (p : α → Bool) (l : List α) :
    l.countP p = (l.filter p).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.countP_cons, List.filter_cons]
    cases p a <;> simp [ih]

theorem length_eq_of_nodup_equiv {α : Type} :
    ∀ {l₁ l₂ : List α}, Nodup l₁ → Nodup l₂ → (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁.length = l₂.length := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ _ _ h
    cases l₂ with
    | nil => rfl
    | cons b lb =>
      have := (h b).mpr (List.mem_cons_self ..)
      cases this
  | cons a l₁ ih =>
    intro l₂ ⟨ha, hl₁⟩ hl₂ h
    have ha₂ : a ∈ l₂ := (h a).mp (List.mem_cons_self ..)
    have hsplit : ∃ u v, l₂ = u ++ a :: v := List.mem_iff_append.mp ha₂
    rcases hsplit with ⟨u, v, rfl⟩
    have hnd_uv : Nodup (u ++ v) := by
      clear ih h ha₂ hl₁ ha
      induction u with
      | nil => exact hl₂.2
      | cons x u ihu =>
        rcases hl₂ with ⟨hx, hrest⟩
        refine ⟨?_, ihu hrest⟩
        intro hmem
        apply hx
        have hmem' : x ∈ u ++ v := hmem
        rw [List.mem_append] at hmem'
        change x ∈ u ++ a :: v
        rw [List.mem_append]
        rcases hmem' with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (List.mem_cons_of_mem a h2)
    have ha_not_uv : a ∉ u ++ v := by
      clear ih h ha₂ hl₁ ha hnd_uv
      induction u with
      | nil => exact hl₂.1
      | cons x u ihu =>
        rcases hl₂ with ⟨hx, hrest⟩
        intro hmem
        simp only [List.cons_append, List.mem_cons] at hmem
        rcases hmem with rfl | hmem'
        · apply hx
          exact List.mem_append_right u (List.mem_cons_self ..)
        · exact ihu hrest hmem'
    have heq : ∀ x, x ∈ l₁ ↔ x ∈ u ++ v := by
      intro x
      constructor
      · intro hx
        have hx2 := (h x).mp (List.mem_cons_of_mem a hx)
        rw [List.mem_append, List.mem_cons] at hx2
        rcases hx2 with h1 | rfl | h2
        · exact List.mem_append_left v h1
        · exact False.elim (ha hx)
        · exact List.mem_append_right u h2
      · intro hx
        have hxa : x ≠ a := fun hEq => ha_not_uv (hEq ▸ hx)
        have hx2 : x ∈ u ++ a :: v := by
          rw [List.mem_append] at hx ⊢
          rcases hx with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (List.mem_cons_of_mem a h2)
        have hx1 := (h x).mpr hx2
        simp only [List.mem_cons] at hx1
        exact hx1.resolve_left hxa
    have hlen := ih hl₁ hnd_uv heq
    simp only [List.length_cons, List.length_append] at hlen ⊢
    omega

theorem sumList_eq_of_nodup_equiv {α : Type} (f : α → Nat) :
    ∀ {l₁ l₂ : List α}, Nodup l₁ → Nodup l₂ → (∀ x, x ∈ l₁ ↔ x ∈ l₂) →
      sumList f l₁ = sumList f l₂ := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ _ _ h
    cases l₂ with
    | nil => rfl
    | cons b lb =>
      have := (h b).mpr (List.mem_cons_self ..)
      cases this
  | cons a l₁ ih =>
    intro l₂ ⟨ha, hl₁⟩ hl₂ h
    have ha₂ : a ∈ l₂ := (h a).mp (List.mem_cons_self ..)
    rcases List.mem_iff_append.mp ha₂ with ⟨u, v, rfl⟩
    have hnd_uv : Nodup (u ++ v) := by
      clear ih h ha₂ hl₁ ha
      induction u with
      | nil => exact hl₂.2
      | cons x u ihu =>
        rcases hl₂ with ⟨hx, hrest⟩
        refine ⟨?_, ihu hrest⟩
        intro hmem
        apply hx
        have hmem' : x ∈ u ++ v := hmem
        rw [List.mem_append] at hmem'
        change x ∈ u ++ a :: v
        rw [List.mem_append]
        rcases hmem' with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (List.mem_cons_of_mem a h2)
    have ha_not_uv : a ∉ u ++ v := by
      clear ih h ha₂ hl₁ ha hnd_uv
      induction u with
      | nil => exact hl₂.1
      | cons x u ihu =>
        rcases hl₂ with ⟨hx, hrest⟩
        intro hmem
        simp only [List.cons_append, List.mem_cons] at hmem
        rcases hmem with rfl | hmem'
        · exact hx (List.mem_append_right u (List.mem_cons_self ..))
        · exact ihu hrest hmem'
    have heq : ∀ x, x ∈ l₁ ↔ x ∈ u ++ v := by
      intro x
      constructor
      · intro hx
        have hx2 := (h x).mp (List.mem_cons_of_mem a hx)
        rw [List.mem_append, List.mem_cons] at hx2
        rcases hx2 with h1 | rfl | h2
        · exact List.mem_append_left v h1
        · exact False.elim (ha hx)
        · exact List.mem_append_right u h2
      · intro hx
        have hxa : x ≠ a := fun hEq => ha_not_uv (hEq ▸ hx)
        have hx2 : x ∈ u ++ a :: v := by
          rw [List.mem_append] at hx ⊢
          rcases hx with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (List.mem_cons_of_mem a h2)
        exact (List.mem_cons.mp ((h x).mpr hx2)).resolve_left hxa
    have hs := ih hl₁ hnd_uv heq
    simp only [sumList, sumList_append] at hs ⊢
    omega

theorem length_eq_of_bijection {α β : Type} {la : List α} {lb : List β}
    (hla : Nodup la) (hlb : Nodup lb)
    (f : α → β)
    (hmem : ∀ a ∈ la, f a ∈ lb)
    (hinj : ∀ a₁ ∈ la, ∀ a₂ ∈ la, f a₁ = f a₂ → a₁ = a₂)
    (hsurj : ∀ b ∈ lb, ∃ a ∈ la, f a = b) :
    la.length = lb.length := by
  have hnd_map : Nodup (la.map f) := by
    clear hmem hsurj hlb
    induction la with
    | nil => trivial
    | cons a l ih =>
      rcases hla with ⟨ha, hl⟩
      refine ⟨?_, ih hl (fun x hx y hy => hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))⟩
      intro hm
      rw [List.mem_map] at hm
      rcases hm with ⟨b, hb, hfb⟩
      have hba := hinj b (List.mem_cons_of_mem a hb) a (List.mem_cons_self ..) hfb
      exact ha (hba ▸ hb)
  have heq : ∀ b, b ∈ la.map f ↔ b ∈ lb := by
    intro b
    constructor
    · intro hb
      rw [List.mem_map] at hb
      rcases hb with ⟨a, ha, rfl⟩
      exact hmem a ha
    · intro hb
      rw [List.mem_map]
      exact hsurj b hb
  rw [← List.length_map (f := f)]
  exact length_eq_of_nodup_equiv hnd_map hlb heq

/-! Canonical enumeration of `Fin n` and `Fin m → Fin n` -/

def allFin : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => ⟨0, Nat.zero_lt_succ n⟩ :: (allFin n).map Fin.succ

theorem length_allFin (n : Nat) : (allFin n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [allFin, ih]

theorem mem_allFin {n : Nat} (x : Fin n) : x ∈ allFin n := by
  induction n with
  | zero => exact Fin.elim0 x
  | succ n ih =>
    cases x using Fin.cases with
    | zero => exact List.mem_cons_self ..
    | succ y =>
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨y, ih y, rfl⟩)

theorem nodup_allFin (n : Nat) : Nodup (allFin n) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨?_, nodup_map (fun x y h => Fin.succ_inj.mp h) ih⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨y, _, hy⟩
    exact absurd (congrArg Fin.val hy) (Nat.succ_ne_zero y.val)

def extendFin {α : Type} {m : Nat} (v : α) (g : Fin m → α) : Fin (m + 1) → α :=
  fun i => if h : i.val < m then g ⟨i.val, h⟩ else v

def restrictFin {α : Type} {m : Nat} (f : Fin (m + 1) → α) : Fin m → α :=
  fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩

theorem extendFin_last {α : Type} {m : Nat} (v : α) (g : Fin m → α) :
    extendFin v g ⟨m, Nat.lt_succ_self m⟩ = v := by
  simp [extendFin]

theorem extendFin_cast {α : Type} {m : Nat} (v : α) (g : Fin m → α) (i : Fin m) :
    extendFin v g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = g i := by
  simp [extendFin, i.isLt]

theorem extendFin_inj {α : Type} {m : Nat} {v₁ v₂ : α} {g₁ g₂ : Fin m → α}
    (h : extendFin v₁ g₁ = extendFin v₂ g₂) : v₁ = v₂ ∧ g₁ = g₂ := by
  constructor
  · have h1 := congrFun h ⟨m, Nat.lt_succ_self m⟩
    simpa [extendFin] using h1
  · funext i
    have h2 := congrFun h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    simpa [extendFin, i.isLt] using h2

theorem extendFin_restrict {α : Type} {m : Nat} (f : Fin (m + 1) → α) :
    extendFin (f ⟨m, Nat.lt_succ_self m⟩) (restrictFin f) = f := by
  funext i
  simp only [extendFin, restrictFin]
  split
  · rfl
  · rename_i h
    have hi : i = ⟨m, Nat.lt_succ_self m⟩ := by
      apply Fin.ext
      dsimp
      have := i.isLt
      omega
    rw [hi]

def allFuns (n : Nat) : (m : Nat) → List (Fin m → Fin n)
  | 0 => [fun x => Fin.elim0 x]
  | m + 1 => (allFin n).flatMap fun v => (allFuns n m).map (extendFin v)

theorem mem_allFuns {n m : Nat} (f : Fin m → Fin n) : f ∈ allFuns n m := by
  induction m with
  | zero =>
    simp only [allFuns, List.mem_singleton]
    funext x
    exact Fin.elim0 x
  | succ m ih =>
    simp only [allFuns, List.mem_flatMap, List.mem_map]
    refine ⟨f ⟨m, Nat.lt_succ_self m⟩, mem_allFin _, restrictFin f, ih (restrictFin f),
      extendFin_restrict f⟩

theorem nodup_allFuns (n m : Nat) : Nodup (allFuns n m) := by
  induction m with
  | zero => exact ⟨by simp, trivial⟩
  | succ m ih =>
    refine nodup_flatMap (nodup_allFin n) ?_ ?_
    · intro v _
      exact nodup_map (fun g₁ g₂ h => (extendFin_inj h).2) ih
    · intro v₁ _ v₂ _ hne f hf₁ hf₂
      rw [List.mem_map] at hf₁ hf₂
      rcases hf₁ with ⟨g₁, _, rfl⟩
      rcases hf₂ with ⟨g₂, _, hEq⟩
      exact hne (extendFin_inj hEq).1.symm

theorem length_allFuns (n m : Nat) : (allFuns n m).length = n ^ m := by
  induction m with
  | zero => simp [allFuns]
  | succ m ih =>
    simp only [allFuns, List.length_flatMap, List.length_map, ih]
    have hsum : (List.map (fun _ : Fin n => n ^ m) (allFin n)).sum = n * n ^ m := by
      have : ∀ (l : List (Fin n)), (l.map (fun _ => n ^ m)).sum = l.length * n ^ m := by
        intro l
        induction l with
        | nil => simp
        | cons _ t iht => simp [iht, Nat.add_mul, Nat.add_comm]
      rw [this, length_allFin]
    rw [hsum, Nat.pow_succ, Nat.mul_comm]

def allMappings (n : Nat) : List (Fin n → Fin n) := allFuns n n

/-! ### Section 2: Rooted Forests and Rooted Trees -/

def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => iter f k (f x)

theorem iter_zero {α : Type} (f : α → α) (x : α) : iter f 0 x = x := rfl

theorem iter_succ {α : Type} (f : α → α) (k : Nat) (x : α) :
    iter f (k + 1) x = iter f k (f x) := rfl

theorem iter_succ_right {α : Type} (f : α → α) :
    ∀ (k : Nat) (x : α), iter f (k + 1) x = f (iter f k x)
  | 0, _ => rfl
  | k + 1, x => by
    simp only [iter_succ]
    exact iter_succ_right f k (f x)

theorem iter_add {α : Type} (f : α → α) :
    ∀ (a b : Nat) (x : α), iter f (a + b) x = iter f b (iter f a x)
  | 0, _, _ => by simp [iter]
  | a + 1, b, x => by
    rw [Nat.succ_add, iter_succ, iter_succ]
    exact iter_add f a b (f x)

theorem iter_fixed {α : Type} (f : α → α) {x : α} (hx : f x = x) :
    ∀ k, iter f k x = x
  | 0 => rfl
  | k + 1 => by rw [iter_succ, hx, iter_fixed f hx k]

def IsRootedForest {n : Nat} (F : Fin n → Fin n) : Prop :=
  ∀ x : Fin n, F (iter F n x) = iter F n x

def compRoot {n : Nat} (F : Fin n → Fin n) (x : Fin n) : Fin n :=
  iter F n x

def roots {n : Nat} (F : Fin n → Fin n) : List (Fin n) :=
  (allFin n).filter (fun x => decide (F x = x))

def IsRootedTree {n : Nat} (T : Fin n → Fin n) : Prop :=
  ∃ r : Fin n, ∀ x : Fin n, iter T n x = r

theorem compRoot_fixed {n : Nat} {F : Fin n → Fin n} (hF : IsRootedForest F) (x : Fin n) :
    F (compRoot F x) = compRoot F x := hF x

theorem compRoot_step {n : Nat} {F : Fin n → Fin n} (hF : IsRootedForest F) (x : Fin n) :
    compRoot F (F x) = compRoot F x := by
  unfold compRoot
  rw [← iter_succ, iter_succ_right, hF x]

theorem compRoot_iter {n : Nat} {F : Fin n → Fin n} (hF : IsRootedForest F) (x : Fin n) :
    ∀ k, compRoot F (iter F k x) = compRoot F x
  | 0 => rfl
  | k + 1 => by rw [iter_succ, compRoot_iter hF (F x) k, compRoot_step hF x]

theorem compRoot_of_fixed {n : Nat} {F : Fin n → Fin n} {r : Fin n} (hr : F r = r) :
    compRoot F r = r := iter_fixed F hr n

theorem mem_roots {n : Nat} {F : Fin n → Fin n} {r : Fin n} :
    r ∈ roots F ↔ F r = r := by
  simp [roots, mem_allFin]

theorem nodup_roots {n : Nat} (F : Fin n → Fin n) : Nodup (roots F) :=
  nodup_filter _ (nodup_allFin n)

theorem isRootedForest_of_tree {n : Nat} {T : Fin n → Fin n} (hT : IsRootedTree T) :
    IsRootedForest T := by
  rcases hT with ⟨r, hr⟩
  intro x
  rw [hr x]
  have h1 : T r = iter T (n + 1) r := by
    rw [iter_succ_right, hr r]
  rw [h1, iter_succ, hr (T r)]

theorem tree_root_fixed {n : Nat} {T : Fin n → Fin n} {r : Fin n}
    (hr : ∀ x : Fin n, iter T n x = r) : T r = r := by
  have h1 : T r = iter T (n + 1) r := by rw [iter_succ_right, hr r]
  rw [h1, iter_succ, hr (T r)]

theorem tree_root_unique {n : Nat} {T : Fin n → Fin n} {r : Fin n}
    (hr : ∀ x : Fin n, iter T n x = r) {y : Fin n} (hy : T y = y) : y = r := by
  have := hr y
  rw [iter_fixed T hy n] at this
  exact this

/-! Pigeonhole principle on `Fin n`: a function with no nontrivial cycle is a rooted forest -/

theorem pigeonhole_fin {n : Nat} (g : Fin (n + 1) → Fin n) :
    ∃ i j : Fin (n + 1), i.val < j.val ∧ g i = g j := by
  induction n with
  | zero => exact Fin.elim0 (g ⟨0, Nat.zero_lt_succ 0⟩)
  | succ n ih =>
    let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    by_cases hex : ∃ i j : Fin (n + 2), i.val < j.val ∧ g i = last ∧ g j = last
    · rcases hex with ⟨i, j, hij, hi, hj⟩
      exact ⟨i, j, hij, hi.trans hj.symm⟩
    · -- At most one index maps to `last`; drop it (or drop index `n+1` if none maps to `last`)
      by_cases h1 : ∃ k : Fin (n + 2), g k = last
      · rcases h1 with ⟨k, hk⟩
        have huniq : ∀ i : Fin (n + 2), g i = last → i = k := by
          intro i hi
          exact Classical.byContradiction fun hne => by
            rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
            · exact hex ⟨i, k, hlt, hi, hk⟩
            · exact hex ⟨k, i, hgt, hk, hi⟩
        let skip : Fin (n + 1) → Fin (n + 2) := fun i =>
          if h : i.val < k.val then ⟨i.val, Nat.lt_trans h k.isLt⟩
          else ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
        have hskip_ne : ∀ i : Fin (n + 1), skip i ≠ k := by
          intro i hEq
          simp only [skip] at hEq
          split at hEq
          · rename_i hlt
            have hv : i.val = k.val := congrArg Fin.val hEq
            omega
          · rename_i hge
            have hv : i.val + 1 = k.val := congrArg Fin.val hEq
            omega
        have hskip_lt : ∀ i j : Fin (n + 1), i.val < j.val → (skip i).val < (skip j).val := by
          intro i j hij
          simp only [skip]
          split <;> split <;> dsimp <;> omega
        let g' : Fin (n + 1) → Fin n := fun i =>
          ⟨(g (skip i)).val, by
            have hne : g (skip i) ≠ last := fun h => hskip_ne i (huniq (skip i) h)
            have hlt := (g (skip i)).isLt
            have hval : (g (skip i)).val ≠ n := fun hv => hne (Fin.ext hv)
            omega⟩
        rcases ih g' with ⟨i, j, hij, hg'⟩
        refine ⟨skip i, skip j, hskip_lt i j hij, ?_⟩
        have hv : (g' i).val = (g' j).val := congrArg Fin.val hg'
        exact Fin.ext hv
      · let g' : Fin (n + 1) → Fin n := fun i =>
          ⟨(g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val, by
            have hne : g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ≠ last := fun h => h1 ⟨_, h⟩
            have hlt := (g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).isLt
            have hval : (g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val ≠ n := fun hv => hne (Fin.ext hv)
            omega⟩
        rcases ih g' with ⟨i, j, hij, hg'⟩
        refine ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, hij, ?_⟩
        have hv : (g' i).val = (g' j).val := congrArg Fin.val hg'
        exact Fin.ext hv

theorem isRootedForest_of_no_nontrivial_cycle {n : Nat} {F : Fin n → Fin n}
    (hno : ∀ (x : Fin n) (L : Nat), L ≥ 1 → iter F L x = x → F x = x) :
    IsRootedForest F := by
  intro x
  let seq : Fin (n + 1) → Fin n := fun i => iter F i.val x
  rcases pigeonhole_fin seq with ⟨i, j, hij, heq⟩
  have hL : j.val - i.val ≥ 1 := by omega
  have hcyc : iter F (j.val - i.val) (iter F i.val x) = iter F i.val x := by
    rw [← iter_add, Nat.add_sub_cancel' (Nat.le_of_lt hij)]
    exact heq.symm
  have hfix : F (iter F i.val x) = iter F i.val x := hno (iter F i.val x) (j.val - i.val) hL hcyc
  have hle : i.val ≤ n := by omega
  have hEq : iter F n x = iter F i.val x := by
    have h1 := iter_add F i.val (n - i.val) x
    rw [Nat.add_sub_cancel' hle, iter_fixed F hfix (n - i.val)] at h1
    exact h1
  rw [hEq]
  exact hfix

/-! ### Section 3: Pitman's Rooted Forest Extension Theorem -/

def Extends {n : Nat} (g F : Fin n → Fin n) : Prop :=
  ∀ v : Fin n, F v ≠ v → g v = F v

def update {n : Nat} (F : Fin n → Fin n) (r v : Fin n) : Fin n → Fin n :=
  fun x => if x = r then v else F x

theorem update_self {n : Nat} (F : Fin n → Fin n) (r v : Fin n) :
    update F r v r = v := by simp [update]

theorem update_ne {n : Nat} (F : Fin n → Fin n) {r x : Fin n} (v : Fin n) (h : x ≠ r) :
    update F r v x = F x := by simp [update, h]

theorem extends_refl {n : Nat} (F : Fin n → Fin n) : Extends F F :=
  fun _ _ => rfl

theorem extends_update {n : Nat} {g F : Fin n → Fin n} {r v : Fin n}
    (hext : Extends g F) (hg : g r = v) : Extends g (update F r v) := by
  intro x hx
  by_cases hxr : x = r
  · subst hxr
    rw [update_self, hg]
  · rw [update_ne F v hxr] at hx ⊢
    exact hext x hx

theorem extends_trans_update {n : Nat} {F G : Fin n → Fin n} {r v : Fin n}
    (hr : F r = r) (hext : Extends G (update F r v)) : Extends G F := by
  intro x hx
  have hxr : x ≠ r := fun h => hx (h ▸ hr)
  have hx' : update F r v x ≠ x := by rwa [update_ne F v hxr]
  have := hext x hx'
  rwa [update_ne F v hxr] at this

/-! Part 3A: Counting mappings extending a given forest `F` -/

theorem count_mappings_agree_outside {n : Nat} :
    ∀ (R : List (Fin n)), Nodup R →
      ∀ (F : Fin n → Fin n),
        ((allMappings n).filter (fun g => decide (∀ v : Fin n, v ∉ R → g v = F v))).length =
        n ^ R.length := by
  intro R
  induction R with
  | nil =>
    intro _ F
    have heq : (allMappings n).filter (fun g => decide (∀ v : Fin n, v ∉ ([] : List (Fin n)) → g v = F v)) =
        (allMappings n).filter (fun g => decide (g = F)) := by
      congr 1; funext g
      by_cases h : g = F
      · subst h; simp
      · have hne : ¬ (∀ v : Fin n, v ∉ ([] : List (Fin n)) → g v = F v) := fun ha =>
          h (funext fun v => ha v (by simp))
        rw [decide_eq_false hne, decide_eq_false h]
    have hlen : ((allMappings n).filter (fun g => decide (g = F))).length = 1 := by
      have hnd := nodup_filter (fun g => decide (g = F)) (nodup_allFuns n n)
      have heqL : ∀ g, g ∈ (allMappings n).filter (fun g => decide (g = F)) ↔ g ∈ [F] := by
        intro g
        simp [allMappings, mem_allFuns]
      exact length_eq_of_nodup_equiv hnd (nodup_singleton F) heqL
    rw [heq, hlen]
    rfl
  | cons r R' ih =>
    intro ⟨hr, hndR'⟩ F
    -- Partition by the value v = g r
    have hsum :
        ((allMappings n).filter (fun g => decide (∀ w : Fin n, w ∉ r :: R' → g w = F w))).length =
        sumList (fun v : Fin n =>
          ((allMappings n).filter (fun g => decide (∀ w : Fin n, w ∉ R' → g w = update F r v w))).length)
          (allFin n) := by
      rw [length_filter_eq_sumList]
      have hinner : ∀ v : Fin n,
          ((allMappings n).filter (fun g => decide (∀ w : Fin n, w ∉ R' → g w = update F r v w))).length =
          sumList (fun g => if decide (∀ w : Fin n, w ∉ R' → g w = update F r v w) then 1 else 0)
            (allMappings n) := fun v => length_filter_eq_sumList _ _
      rw [sumList_congr (fun v _ => hinner v), sumList_comm]
      apply sumList_congr
      intro g _
      by_cases houtside : ∀ w : Fin n, w ∉ r :: R' → g w = F w
      · have hL : (if decide (∀ w : Fin n, w ∉ r :: R' → g w = F w) = true then 1 else 0) = 1 := by
          rw [decide_eq_true houtside]; rfl
        rw [hL]
        have hR : sumList (fun v : Fin n =>
            if decide (∀ w : Fin n, w ∉ R' → g w = update F r v w) = true then 1 else 0) (allFin n) =
            ((allFin n).filter (fun v => decide (v = g r))).length := by
          rw [length_filter_eq_sumList]
          apply sumList_congr
          intro v _
          by_cases hv : v = g r
          · subst hv
            have hall : ∀ w : Fin n, w ∉ R' → g w = update F r (g r) w := by
              intro w hw
              by_cases hwr : w = r
              · subst hwr; simp [update]
              · rw [update_ne F _ hwr]
                exact houtside w (fun hm => by
                  rcases List.mem_cons.mp hm with rfl | hm'
                  · exact hwr rfl
                  · exact hw hm')
            rw [decide_eq_true hall, decide_eq_true rfl]
          · have hnot : ¬ (∀ w : Fin n, w ∉ R' → g w = update F r v w) := by
              intro ha
              have := ha r hr
              rw [update_self] at this
              exact hv this.symm
            rw [decide_eq_false hnot, decide_eq_false hv]
        rw [hR]
        have h1 : ((allFin n).filter (fun v => decide (v = g r))).length = 1 := by
          refine length_eq_of_nodup_equiv (nodup_filter _ (nodup_allFin n)) (nodup_singleton (g r)) ?_
          intro v
          simp [mem_allFin]
        exact h1.symm
      · have hL : (if decide (∀ w : Fin n, w ∉ r :: R' → g w = F w) = true then 1 else 0) = 0 := by
          rw [decide_eq_false houtside]; rfl
        rw [hL]
        symm
        have hall0 : ∀ v ∈ allFin n,
            (if decide (∀ w : Fin n, w ∉ R' → g w = update F r v w) = true then 1 else 0) = 0 := by
          intro v _
          have hnot : ¬ (∀ w : Fin n, w ∉ R' → g w = update F r v w) := by
            intro ha
            apply houtside
            intro w hw
            have hwr : w ≠ r := fun h => hw (h ▸ List.mem_cons_self ..)
            have hwR' : w ∉ R' := fun h => hw (List.mem_cons_of_mem r h)
            have := ha w hwR'
            rwa [update_ne F v hwr] at this
          rw [decide_eq_false hnot]; rfl
        rw [sumList_congr hall0, sumList_const, Nat.mul_zero]
    rw [hsum]
    have hih : ∀ v ∈ allFin n,
        ((allMappings n).filter (fun g => decide (∀ w : Fin n, w ∉ R' → g w = update F r v w))).length =
        n ^ R'.length := fun v _ => ih hndR' (update F r v)
    rw [sumList_congr hih, sumList_const, length_allFin, List.length_cons, Nat.pow_succ, Nat.mul_comm]

theorem count_mappings_extending {n : Nat} (F : Fin n → Fin n) :
    ((allMappings n).filter (fun g => decide (Extends g F))).length = n ^ (roots F).length := by
  have heq : (allMappings n).filter (fun g => decide (Extends g F)) =
      (allMappings n).filter (fun g => decide (∀ v : Fin n, v ∉ roots F → g v = F v)) := by
    congr 1; funext g
    have hiff : Extends g F ↔ (∀ v : Fin n, v ∉ roots F → g v = F v) := by
      constructor
      · intro h v hv
        exact h v (fun hfix => hv (mem_roots.mpr hfix))
      · intro h v hne
        exact h v (fun hmem => hne (mem_roots.mp hmem))
    by_cases hp : Extends g F
    · rw [decide_eq_true hp, decide_eq_true (hiff.mp hp)]
    · have hq : ¬ (∀ v : Fin n, v ∉ roots F → g v = F v) := fun h => hp (hiff.mpr h)
      rw [decide_eq_false hp, decide_eq_false hq]
  rw [heq]
  exact count_mappings_agree_outside (roots F) (nodup_roots F) F

/-! Part 3B: Pitman's Refining-Chain Double Counting for Rooted Trees Extending `F` -/

def fact : Nat → Nat
  | 0 => 1
  | k + 1 => (k + 1) * fact k

theorem fact_pos : ∀ k, 0 < fact k
  | 0 => Nat.zero_lt_one
  | k + 1 => Nat.mul_pos (Nat.succ_pos k) (fact_pos k)

theorem roots_pos_of_forest {n : Nat} (hn : 0 < n) {F : Fin n → Fin n} (hF : IsRootedForest F) :
    0 < (roots F).length := by
  have hmem : compRoot F ⟨0, hn⟩ ∈ roots F := mem_roots.mpr (hF ⟨0, hn⟩)
  cases h : roots F with
  | nil => rw [h] at hmem; cases hmem
  | cons _ _ => exact Nat.succ_pos _

theorem iter_update_before_hit {n : Nat} (F : Fin n → Fin n) (r v : Fin n) :
    ∀ (k : Nat) (x : Fin n),
      (∀ j, j < k → iter (update F r v) j x ≠ r) →
      iter (update F r v) k x = iter F k x
  | 0, _, _ => rfl
  | k + 1, x, h => by
    have hx : x ≠ r := h 0 (Nat.zero_lt_succ k)
    rw [iter_succ, update_ne F v hx, iter_succ]
    apply iter_update_before_hit F r v k (F x)
    intro j hj
    have h1 := h (j + 1) (Nat.succ_lt_succ hj)
    rwa [iter_succ, update_ne F v hx] at h1

theorem exists_min_nat (P : Nat → Prop) :
    ∀ k, (∃ m, m ≤ k ∧ P m) → ∃ j, j ≤ k ∧ P j ∧ ∀ i, i < j → ¬ P i := by
  intro k
  induction k with
  | zero =>
    rintro ⟨m, hm, hpm⟩
    have hm0 : m = 0 := Nat.le_zero.mp hm
    subst hm0
    exact ⟨0, Nat.le_refl 0, hpm, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ k ih =>
    intro hex
    by_cases hle : ∃ m, m ≤ k ∧ P m
    · rcases ih hle with ⟨j, hjk, hpj, hmin⟩
      exact ⟨j, Nat.le_succ_of_le hjk, hpj, hmin⟩
    · rcases hex with ⟨m, hmk, hpm⟩
      have hm : m = k + 1 := by
        cases Nat.lt_or_eq_of_le hmk with
        | inl hlt => exact False.elim (hle ⟨m, Nat.le_of_lt_succ hlt, hpm⟩)
        | inr heq => exact heq
      subst hm
      exact ⟨k + 1, Nat.le_refl _, hpm, fun i hi hpi => hle ⟨i, Nat.le_of_lt_succ hi, hpi⟩⟩

theorem isRootedForest_update {n : Nat} {F : Fin n → Fin n} (hF : IsRootedForest F)
    {r v : Fin n} (hr : F r = r) (hcomp : compRoot F v ≠ r) :
    IsRootedForest (update F r v) := by
  apply isRootedForest_of_no_nontrivial_cycle
  intro x L hL hcyc
  -- Suppose x has a cycle of length L ≥ 1 under F' := update F r v
  let F' := update F r v
  by_cases hhit : ∃ j, j ≤ L ∧ iter F' j x = r
  · -- The cycle visits r, so r itself is on the cycle: iter F' L r = r!
    rcases hhit with ⟨j, hjL, hjr⟩
    have hr_cyc : iter F' L r = r := by
      have h1 : iter F' L (iter F' j x) = iter F' j (iter F' L x) := by
        rw [← iter_add, ← iter_add, Nat.add_comm]
      rw [hjr, hcyc] at h1
      exact h1.trans hjr
    -- L ≥ 1, so iter F' (L - 1) v = r
    have hvr : iter F' (L - 1) v = r := by
      have hL1 : L = (L - 1) + 1 := by omega
      have h2 := hr_cyc
      rw [hL1, iter_succ] at h2
      have hFr : F' r = v := update_self F r v
      rwa [hFr] at h2
    -- Take the first step j0 ≤ L - 1 where iter F' j0 v = r
    rcases exists_min_nat (fun j => iter F' j v = r) (L - 1) ⟨L - 1, Nat.le_refl _, hvr⟩ with
      ⟨j0, _, hj0, hmin⟩
    have hF_hit : iter F j0 v = r := by
      rw [← iter_update_before_hit F r v j0 v hmin]
      exact hj0
    have hcr : compRoot F v = r := by
      rw [← compRoot_iter hF v j0, hF_hit, compRoot_of_fixed hr]
    exact False.elim (hcomp hcr)
  · -- The cycle never visits r, so it is a cycle in F!
    have hno_r : ∀ j, j < L → iter F' j x ≠ r := fun j hj hEq => hhit ⟨j, Nat.le_of_lt hj, hEq⟩
    have hx_ne : x ≠ r := hno_r 0 (by omega)
    have hF_cyc : iter F L x = x := by
      rw [← iter_update_before_hit F r v L x hno_r]
      exact hcyc
    -- Since F is a rooted forest, iter F n x is fixed, and by cycling around L we get F x = x
    have hfix_x : F x = x := by
      -- iter F (n * L) x = x, and since n * L ≥ n (as L ≥ 1), iter F (n * L) x = compRoot F x
      have hmul : ∀ q, iter F (q * L) x = x := by
        intro q
        induction q with
        | zero => simp [iter]
        | succ q ihq =>
          rw [Nat.succ_mul, iter_add, ihq, hF_cyc]
      have hge : n ≤ n * L := Nat.le_mul_of_pos_right n hL
      have h1 := iter_add F n (n * L - n) x
      rw [Nat.add_sub_cancel' hge, hmul n, iter_fixed F (hF x) (n * L - n)] at h1
      rw [h1]
      exact hF x
    show update F r v x = x
    rw [update_ne F v hx_ne, hfix_x]

theorem roots_update_length {n : Nat} {F : Fin n → Fin n} (_hF : IsRootedForest F)
    {r v : Fin n} (hr : F r = r) (hcomp : compRoot F v ≠ r) :
    (roots (update F r v)).length + 1 = (roots F).length := by
  have hvr : v ≠ r := fun h => hcomp (by rw [h]; exact compRoot_of_fixed hr)
  have hnd1 := nodup_roots (update F r v)
  have hnd2 : Nodup (r :: roots (update F r v)) := by
    refine ⟨?_, hnd1⟩
    intro hm
    have hfix := mem_roots.mp hm
    rw [update_self] at hfix
    exact hvr hfix
  have heq : ∀ x : Fin n, x ∈ r :: roots (update F r v) ↔ x ∈ roots F := by
    intro x
    simp only [List.mem_cons, mem_roots]
    constructor
    · rintro (rfl | hx)
      · exact hr
      · by_cases hxr : x = r
        · subst hxr; exact hr
        · rwa [update_ne F v hxr] at hx
    · intro hx
      by_cases hxr : x = r
      · exact Or.inl hxr
      · exact Or.inr (by rw [update_ne F v hxr]; exact hx)
  have hlen := length_eq_of_nodup_equiv hnd2 (nodup_roots F) heq
  simpa [List.length_cons] using hlen

def allChains (n : Nat) : Nat → List (List (Fin n × Fin n))
  | 0 => [[]]
  | t + 1 =>
    (allFin n).flatMap fun r =>
      (allFin n).flatMap fun v =>
        (allChains n t).map fun rest => (r, v) :: rest

theorem nodup_allChains (n : Nat) : ∀ t, Nodup (allChains n t)
  | 0 => ⟨by simp, trivial⟩
  | t + 1 => by
    refine nodup_flatMap (nodup_allFin n) ?_ ?_
    · intro r _
      refine nodup_flatMap (nodup_allFin n) ?_ ?_
      · intro v _
        exact nodup_map (fun a b h => List.cons.inj h |>.2) (nodup_allChains n t)
      · intro v₁ _ v₂ _ hne es h1 h2
        rw [List.mem_map] at h1 h2
        rcases h1 with ⟨_, _, rfl⟩
        rcases h2 with ⟨_, _, hEq⟩
        have hp := (List.cons.inj hEq).1
        exact hne (Prod.mk.inj hp).2.symm
    · intro r₁ _ r₂ _ hne es h1 h2
      rw [List.mem_flatMap] at h1 h2
      rcases h1 with ⟨v₁, _, hm1⟩
      rcases h2 with ⟨v₂, _, hm2⟩
      rw [List.mem_map] at hm1 hm2
      rcases hm1 with ⟨_, _, rfl⟩
      rcases hm2 with ⟨_, _, hEq⟩
      have hp := (List.cons.inj hEq).1
      exact hne (Prod.mk.inj hp).1.symm

theorem mem_allChains {n : Nat} : ∀ {t : Nat} (es : List (Fin n × Fin n)),
    es.length = t → es ∈ allChains n t
  | 0, [], _ => List.mem_cons_self ..
  | 0, _ :: _, h => by simp at h
  | t + 1, [], h => by simp at h
  | t + 1, (r, v) :: rest, h => by
    simp only [allChains, List.mem_flatMap, List.mem_map]
    exact ⟨r, mem_allFin r, v, mem_allFin v, rest, mem_allChains rest (Nat.succ.inj h), rfl⟩

def IsChain {n : Nat} : Nat → (Fin n → Fin n) → List (Fin n × Fin n) → Prop
  | 0, _, es => es = []
  | _ + 1, _, [] => False
  | t + 1, F, (r, v) :: rest =>
      F r = r ∧ compRoot F v ≠ r ∧ IsChain t (update F r v) rest

def applyChain {n : Nat} (F : Fin n → Fin n) : List (Fin n × Fin n) → (Fin n → Fin n)
  | [] => F
  | (r, v) :: rest => applyChain (update F r v) rest

theorem isChain_length {n : Nat} :
    ∀ {t : Nat} {F : Fin n → Fin n} {es : List (Fin n × Fin n)},
      IsChain t F es → es.length = t
  | 0, _, _, rfl => rfl
  | _ + 1, _, [], h => False.elim h
  | t + 1, F, (_, _) :: rest, ⟨_, _, hrest⟩ => by
    simp only [List.length_cons, isChain_length hrest]

theorem applyChain_forest_and_roots {n : Nat} :
    ∀ {t : Nat} {F : Fin n → Fin n} {es : List (Fin n × Fin n)},
      IsRootedForest F → IsChain t F es →
      IsRootedForest (applyChain F es) ∧
      (roots (applyChain F es)).length + t = (roots F).length ∧
      Extends (applyChain F es) F
  | 0, F, _, hF, rfl => ⟨hF, rfl, extends_refl F⟩
  | _ + 1, _, [], _, h => False.elim h
  | t + 1, F, (r, v) :: rest, hF, ⟨hr, hcomp, hrest⟩ => by
    have hF' := isRootedForest_update hF hr hcomp
    have hlen' := roots_update_length hF hr hcomp
    rcases applyChain_forest_and_roots hF' hrest with ⟨hFT, hlenT, hextT⟩
    refine ⟨hFT, by dsimp [applyChain]; omega, extends_trans_update hr hextT⟩

theorem isRootedTree_of_roots_length_one {n : Nat} {F : Fin n → Fin n}
    (hF : IsRootedForest F) (hlen : (roots F).length = 1) : IsRootedTree F := by
  cases hr : roots F with
  | nil => rw [hr] at hlen; simp at hlen
  | cons r rest =>
    have hrest : rest = [] := by
      rw [hr] at hlen
      cases rest with
      | nil => rfl
      | cons _ _ => simp at hlen
    subst hrest
    refine ⟨r, fun x => ?_⟩
    have hmem : compRoot F x ∈ roots F := mem_roots.mpr (hF x)
    rw [hr, List.mem_singleton] at hmem
    exact hmem

/-! Way 2: Counting all refining chains of length `t` from a rooted forest `F` with `t + 1` roots -/

theorem count_chains_way2 {n : Nat} :
    ∀ (t : Nat) (F : Fin n → Fin n),
      IsRootedForest F → (roots F).length = t + 1 →
      ((allChains n t).filter (fun es => decide (IsChain t F es))).length = fact t * n ^ t := by
  intro t
  induction t with
  | zero =>
    intro F _ _
    simp [allChains, IsChain, fact]
  | succ t ih =>
    intro F hF hlen
    rw [length_filter_eq_sumList]
    simp only [allChains, sumList_flatMap, sumList_map]
    -- Inner sum over rest ∈ allChains n t
    have hinner : ∀ (r v : Fin n),
        sumList (fun rest => if decide (IsChain (t + 1) F ((r, v) :: rest)) then 1 else 0) (allChains n t) =
        if F r = r ∧ compRoot F v ≠ r then fact t * n ^ t else 0 := by
      intro r v
      by_cases hrv : F r = r ∧ compRoot F v ≠ r
      · rw [show (if F r = r ∧ compRoot F v ≠ r then fact t * n ^ t else 0) = fact t * n ^ t from by simp [hrv]]
        have hcongr : ∀ rest ∈ allChains n t,
            (if decide (IsChain (t + 1) F ((r, v) :: rest)) = true then 1 else 0) =
            (if decide (IsChain t (update F r v) rest) = true then 1 else 0) := by
          intro rest _
          have hiff : IsChain (t + 1) F ((r, v) :: rest) ↔ IsChain t (update F r v) rest :=
            ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨hrv.1, hrv.2, h⟩⟩
          by_cases hc : IsChain t (update F r v) rest
          · rw [decide_eq_true (hiff.mpr hc), decide_eq_true hc]
          · rw [decide_eq_false (fun h => hc (hiff.mp h)), decide_eq_false hc]
        rw [sumList_congr hcongr, ← length_filter_eq_sumList]
        have hF' := isRootedForest_update hF hrv.1 hrv.2
        have hlen' : (roots (update F r v)).length = t + 1 := by
          have := roots_update_length hF hrv.1 hrv.2
          omega
        exact ih (update F r v) hF' hlen'
      · simp only [hrv, ite_false]
        have hcongr : ∀ rest ∈ allChains n t,
            (if decide (IsChain (t + 1) F ((r, v) :: rest)) = true then 1 else 0) = 0 := by
          intro rest _
          have hnot : ¬ IsChain (t + 1) F ((r, v) :: rest) := fun ⟨h1, h2, _⟩ => hrv ⟨h1, h2⟩
          rw [decide_eq_false hnot]; rfl
        rw [sumList_congr hcongr, sumList_const, Nat.mul_zero]
    have hstep1 :
        sumList (fun r => sumList (fun v =>
          sumList (fun rest => if decide (IsChain (t + 1) F ((r, v) :: rest)) then 1 else 0)
            (allChains n t)) (allFin n)) (allFin n) =
        sumList (fun r => sumList (fun v =>
          if F r = r ∧ compRoot F v ≠ r then fact t * n ^ t else 0) (allFin n)) (allFin n) := by
      apply sumList_congr
      intro r _
      apply sumList_congr
      intro v _
      exact hinner r v
    rw [hstep1]
    -- Factor out (fact t * n ^ t) and swap sums over r and v!
    have hfactor :
        sumList (fun r => sumList (fun v =>
          if F r = r ∧ compRoot F v ≠ r then fact t * n ^ t else 0) (allFin n)) (allFin n) =
        (fact t * n ^ t) *
        sumList (fun r => sumList (fun v =>
          if F r = r ∧ compRoot F v ≠ r then 1 else 0) (allFin n)) (allFin n) := by
      rw [← sumList_mul_left]
      apply sumList_congr; intro r _
      rw [← sumList_mul_left]
      apply sumList_congr; intro v _
      split <;> simp
    rw [hfactor, sumList_comm]
    -- For each fixed v ∈ allFin n, the number of r ∈ allFin n with F r = r ∧ compRoot F v ≠ r is t + 1!
    have hcount_r : ∀ v ∈ allFin n,
        sumList (fun r => if F r = r ∧ compRoot F v ≠ r then 1 else 0) (allFin n) = t + 1 := by
      intro v _
      have heq1 : sumList (fun r => if F r = r ∧ compRoot F v ≠ r then 1 else 0) (allFin n) =
          ((allFin n).filter (fun r => decide (F r = r ∧ compRoot F v ≠ r))).length := by
        rw [length_filter_eq_sumList]
        apply sumList_congr; intro r _
        by_cases h : F r = r ∧ compRoot F v ≠ r <;> simp [h]
      rw [heq1]
      have hnd_sub := nodup_filter (fun r => decide (F r = r ∧ compRoot F v ≠ r)) (nodup_allFin n)
      have hnd_cons : Nodup (compRoot F v :: (allFin n).filter (fun r => decide (F r = r ∧ compRoot F v ≠ r))) := by
        refine ⟨?_, hnd_sub⟩
        intro hm
        have := (List.mem_filter.mp hm).2
        simp at this
      have heq_roots : ∀ r : Fin n,
          r ∈ compRoot F v :: (allFin n).filter (fun r => decide (F r = r ∧ compRoot F v ≠ r)) ↔
          r ∈ roots F := by
        intro r
        simp only [List.mem_cons, List.mem_filter, mem_allFin, true_and, decide_eq_true_eq, mem_roots]
        constructor
        · rintro (rfl | ⟨hr, _⟩)
          · exact hF v
          · exact hr
        · intro hr
          by_cases hrv : compRoot F v = r
          · exact Or.inl hrv.symm
          · exact Or.inr ⟨hr, hrv⟩
      have hlen2 := length_eq_of_nodup_equiv hnd_cons (nodup_roots F) heq_roots
      simp only [List.length_cons, hlen] at hlen2
      omega
    rw [sumList_congr hcount_r, sumList_const, length_allFin]
    -- Now (fact t * n^t) * (n * (t + 1)) = fact (t + 1) * n^(t + 1)
    simp only [fact, Nat.pow_succ]
    ac_rfl

/-! Way 1: Counting refining chains ending at a fixed rooted tree `T` extending `F` -/

def allListsOfLen (n : Nat) : Nat → List (List (Fin n))
  | 0 => [[]]
  | t + 1 => (allFin n).flatMap fun x => (allListsOfLen n t).map fun rest => x :: rest

theorem nodup_allListsOfLen (n : Nat) : ∀ t, Nodup (allListsOfLen n t)
  | 0 => nodup_singleton []
  | t + 1 => by
    refine nodup_flatMap (nodup_allFin n) ?_ ?_
    · intro x _
      exact nodup_map (fun a b h => (List.cons.inj h).2) (nodup_allListsOfLen n t)
    · intro x₁ _ x₂ _ hne l h1 h2
      rw [List.mem_map] at h1 h2
      rcases h1 with ⟨_, _, rfl⟩
      rcases h2 with ⟨_, _, hEq⟩
      exact hne (List.cons.inj hEq).1.symm

theorem mem_allListsOfLen {n : Nat} : ∀ {t : Nat} (l : List (Fin n)),
    l.length = t → l ∈ allListsOfLen n t
  | 0, [], _ => List.mem_cons_self ..
  | 0, _ :: _, h => by simp at h
  | t + 1, [], h => by simp at h
  | t + 1, x :: rest, h => by
    simp only [allListsOfLen, List.mem_flatMap, List.mem_map]
    exact ⟨x, mem_allFin x, rest, mem_allListsOfLen rest (Nat.succ.inj h), rfl⟩

def IsPermOf {α : Type} (L p : List α) : Prop :=
  p.length = L.length ∧ Nodup p ∧ ∀ x, x ∈ p ↔ x ∈ L

theorem length_filter_ne_of_mem {n : Nat} {L : List (Fin n)} (hnd : Nodup L)
    {r : Fin n} (hr : r ∈ L) :
    (L.filter (fun x => decide (x ≠ r))).length + 1 = L.length := by
  have hnd_f := nodup_filter (fun x => decide (x ≠ r)) hnd
  have hnd_c : Nodup (r :: L.filter (fun x => decide (x ≠ r))) := by
    refine ⟨?_, hnd_f⟩
    intro hm
    have := (List.mem_filter.mp hm).2
    simp at this
  have heq : ∀ x, x ∈ r :: L.filter (fun x => decide (x ≠ r)) ↔ x ∈ L := by
    intro x
    simp only [List.mem_cons, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro (rfl | ⟨hx, _⟩)
      · exact hr
      · exact hx
    · intro hx
      by_cases hxr : x = r
      · exact Or.inl hxr
      · exact Or.inr ⟨hx, hxr⟩
  have := length_eq_of_nodup_equiv hnd_c hnd heq
  simpa [List.length_cons] using this

theorem count_perms_of_nodup {n : Nat} :
    ∀ (t : Nat) (L : List (Fin n)), Nodup L → L.length = t →
      ((allListsOfLen n t).filter (fun p => decide (IsPermOf L p))).length = fact t := by
  intro t
  induction t with
  | zero =>
    intro L _ hlen
    cases L with
    | nil =>
      have h1 : IsPermOf ([] : List (Fin n)) [] := ⟨rfl, trivial, fun _ => Iff.rfl⟩
      simp [allListsOfLen, h1, fact]
    | cons _ _ => simp at hlen
  | succ t ih =>
    intro L hnd hlen
    rw [length_filter_eq_sumList]
    simp only [allListsOfLen, sumList_flatMap, sumList_map]
    have hinner : ∀ x : Fin n,
        sumList (fun rest => if decide (IsPermOf L (x :: rest)) = true then 1 else 0) (allListsOfLen n t) =
        if x ∈ L then fact t else 0 := by
      intro x
      by_cases hx : x ∈ L
      · simp only [hx, ite_true]
        let L' := L.filter (fun y => decide (y ≠ x))
        have hnd' : Nodup L' := nodup_filter _ hnd
        have hlen' : L'.length = t := by
          have := length_filter_ne_of_mem hnd hx
          dsimp only [L']
          omega
        have hcongr : ∀ rest ∈ allListsOfLen n t,
            (if decide (IsPermOf L (x :: rest)) = true then 1 else 0) =
            (if decide (IsPermOf L' rest) = true then 1 else 0) := by
          intro rest _
          have hiff : IsPermOf L (x :: rest) ↔ IsPermOf L' rest := by
            constructor
            · rintro ⟨hl, ⟨hxr, hnd_r⟩, hmem⟩
              refine ⟨by simp only [List.length_cons] at hl; omega, hnd_r, ?_⟩
              intro y
              simp only [L', List.mem_filter, decide_eq_true_eq]
              constructor
              · intro hy
                have hyx : y ≠ x := fun h => hxr (h ▸ hy)
                exact ⟨(hmem y).mp (List.mem_cons_of_mem x hy), hyx⟩
              · rintro ⟨hyL, hyx⟩
                have := (hmem y).mpr hyL
                exact (List.mem_cons.mp this).resolve_left hyx
            · rintro ⟨hl, hnd_r, hmem⟩
              refine ⟨by simp only [List.length_cons]; omega, ⟨?_, hnd_r⟩, ?_⟩
              · intro hxr
                have := (hmem x).mp hxr
                simp [L'] at this
              · intro y
                simp only [List.mem_cons]
                constructor
                · rintro (rfl | hy)
                  · exact hx
                  · exact (List.mem_filter.mp ((hmem y).mp hy)).1
                · intro hyL
                  by_cases hyx : y = x
                  · exact Or.inl hyx
                  · exact Or.inr ((hmem y).mpr (List.mem_filter.mpr ⟨hyL, decide_eq_true hyx⟩))
          by_cases hp : IsPermOf L' rest
          · rw [decide_eq_true (hiff.mpr hp), decide_eq_true hp]
          · rw [decide_eq_false (fun h => hp (hiff.mp h)), decide_eq_false hp]
        rw [sumList_congr hcongr, ← length_filter_eq_sumList]
        exact ih L' hnd' hlen'
      · simp only [hx, ite_false]
        have hcongr : ∀ rest ∈ allListsOfLen n t,
            (if decide (IsPermOf L (x :: rest)) = true then 1 else 0) = 0 := by
          intro rest _
          have hnot : ¬ IsPermOf L (x :: rest) := fun ⟨_, _, hmem⟩ =>
            hx ((hmem x).mp (List.mem_cons_self ..))
          rw [decide_eq_false hnot]; rfl
        rw [sumList_congr hcongr, sumList_const, Nat.mul_zero]
    rw [sumList_congr (fun x _ => hinner x)]
    have hmul : sumList (fun x => if x ∈ L then fact t else 0) (allFin n) =
        fact t * ((allFin n).filter (fun x => decide (x ∈ L))).length := by
      rw [length_filter_eq_sumList, ← sumList_mul_left]
      apply sumList_congr; intro x _
      by_cases hx : x ∈ L
      · simp [hx]
      · simp [hx]
    rw [hmul]
    have hlenL : ((allFin n).filter (fun x => decide (x ∈ L))).length = L.length := by
      refine length_eq_of_nodup_equiv (nodup_filter _ (nodup_allFin n)) hnd ?_
      intro x; simp [mem_allFin]
    rw [hlenL, hlen, fact, Nat.mul_comm]

theorem iter_eq_of_extends_before_fixed {n : Nat} {T F : Fin n → Fin n}
    (hext : Extends T F) :
    ∀ (k : Nat) (x : Fin n), ∃ j, j ≤ k ∧ iter T j x = iter F k x
  | 0, x => ⟨0, Nat.le_refl 0, rfl⟩
  | k + 1, x => by
    by_cases hx : F x = x
    · refine ⟨0, Nat.zero_le _, ?_⟩
      rw [iter_zero, iter_fixed F hx (k + 1)]
    · have hTx : T x = F x := hext x hx
      rcases iter_eq_of_extends_before_fixed hext k (F x) with ⟨j, hjk, hj⟩
      refine ⟨j + 1, Nat.succ_le_succ hjk, ?_⟩
      rw [iter_succ, hTx, iter_succ, hj]

theorem compRoot_ne_of_extends_tree {n : Nat} {T F : Fin n → Fin n}
    (hT : IsRootedForest T) (hext : Extends T F) {r : Fin n} (hTr : T r ≠ r) :
    compRoot F (T r) ≠ r := by
  intro hEq
  rcases iter_eq_of_extends_before_fixed hext n (T r) with ⟨j, _, hj⟩
  have hcyc : iter T (j + 1) r = r := by
    rw [iter_succ, hj]
    exact hEq
  -- Since T is a rooted forest, a cycle of length j + 1 ≥ 1 at r forces T r = r
  have hmul : ∀ q, iter T (q * (j + 1)) r = r := by
    intro q
    induction q with
    | zero => simp [iter]
    | succ q ihq => rw [Nat.succ_mul, iter_add, ihq, hcyc]
  have hge : n ≤ n * (j + 1) := Nat.le_mul_of_pos_right n (Nat.succ_pos j)
  have h1 := iter_add T n (n * (j + 1) - n) r
  rw [Nat.add_sub_cancel' hge, hmul n, iter_fixed T (hT r) (n * (j + 1) - n)] at h1
  have hfix : T r = r := by rw [h1]; exact hT r
  exact hTr hfix

theorem isChain_of_perm_to_tree {n : Nat} {T : Fin n → Fin n} {r0 : Fin n}
    (hTr0 : ∀ x : Fin n, iter T n x = r0) :
    ∀ (t : Nat) (F : Fin n → Fin n) (p : List (Fin n)),
      IsRootedForest F → Extends T F →
      IsPermOf ((roots F).filter (fun r => decide (r ≠ r0))) p →
      p.length = t →
      IsChain t F (p.map (fun r => (r, T r))) ∧
      applyChain F (p.map (fun r => (r, T r))) = T := by
  intro t
  induction t with
  | zero =>
    intro F p hF hext hperm hlen
    cases p with
    | nil =>
      refine ⟨rfl, ?_⟩
      funext x
      by_cases hx : F x = x
      · by_cases hxr : x = r0
        · subst hxr
          exact hx.trans (tree_root_fixed hTr0).symm
        · have hm : x ∈ (roots F).filter (fun r => decide (r ≠ r0)) :=
            List.mem_filter.mpr ⟨mem_roots.mpr hx, decide_eq_true hxr⟩
          have := (hperm.2.2 x).mpr hm
          cases this
      · exact (hext x hx).symm
    | cons _ _ => simp at hlen
  | succ t ih =>
    intro F p hF hext hperm hlen
    cases p with
    | nil => simp at hlen
    | cons r rest =>
      have hr_mem : r ∈ (roots F).filter (fun x => decide (x ≠ r0)) :=
        (hperm.2.2 r).mp (List.mem_cons_self ..)
      have hr_fix : F r = r := mem_roots.mp (List.mem_filter.mp hr_mem).1
      have hr_ne : r ≠ r0 := decide_eq_true_eq.mp (List.mem_filter.mp hr_mem).2
      have hTr_ne : T r ≠ r := fun hfix => hr_ne (tree_root_unique hTr0 hfix)
      have hT_forest : IsRootedForest T := isRootedForest_of_tree ⟨r0, hTr0⟩
      have hcomp : compRoot F (T r) ≠ r := compRoot_ne_of_extends_tree hT_forest hext hTr_ne
      let F' := update F r (T r)
      have hF' : IsRootedForest F' := isRootedForest_update hF hr_fix hcomp
      have hext' : Extends T F' := extends_update hext rfl
      have hperm' : IsPermOf ((roots F').filter (fun x => decide (x ≠ r0))) rest := by
        rcases hperm with ⟨hl, ⟨hnot, hnd_rest⟩, hmem⟩
        have hroots_eq : ∀ x, x ∈ (roots F').filter (fun y => decide (y ≠ r0)) ↔
            x ∈ ((roots F).filter (fun y => decide (y ≠ r0))).filter (fun y => decide (y ≠ r)) := by
          intro x
          simp only [List.mem_filter, mem_roots, decide_eq_true_eq]
          constructor
          · rintro ⟨hxF', hxr0⟩
            have hxr : x ≠ r := by
              intro hEq; subst hEq; dsimp only [F'] at hxF'; rw [update_self] at hxF'; exact hTr_ne hxF'
            dsimp only [F'] at hxF'; rw [update_ne F (T r) hxr] at hxF'
            exact ⟨⟨hxF', hxr0⟩, hxr⟩
          · rintro ⟨⟨hxF, hxr0⟩, hxr⟩
            exact ⟨by dsimp only [F']; rw [update_ne F (T r) hxr]; exact hxF, hxr0⟩
        have hlen_f' : ((roots F').filter (fun x => decide (x ≠ r0))).length = rest.length := by
          have h1 := length_eq_of_nodup_equiv
            (nodup_filter _ (nodup_roots F'))
            (nodup_filter _ (nodup_filter _ (nodup_roots F))) hroots_eq
          have h2 := length_filter_ne_of_mem (nodup_filter _ (nodup_roots F)) hr_mem
          simp only [List.length_cons] at hl
          omega
        refine ⟨hlen_f'.symm, hnd_rest, ?_⟩
        intro x
        rw [hroots_eq x, List.mem_filter, decide_eq_true_eq]
        constructor
        · intro hx
          have hxr : x ≠ r := fun h => hnot (h ▸ hx)
          exact ⟨(hmem x).mp (List.mem_cons_of_mem r hx), hxr⟩
        · rintro ⟨hx, hxr⟩
          exact (List.mem_cons.mp ((hmem x).mpr hx)).resolve_left hxr
      rcases ih F' rest hF' hext' hperm' (Nat.succ.inj hlen) with ⟨hch, happ⟩
      exact ⟨⟨hr_fix, hcomp, hch⟩, happ⟩

theorem perm_of_isChain_to_tree {n : Nat} {T : Fin n → Fin n} {r0 : Fin n}
    (hTr0 : ∀ x : Fin n, iter T n x = r0) :
    ∀ (t : Nat) (F : Fin n → Fin n) (es : List (Fin n × Fin n)),
      IsRootedForest F → IsChain t F es → applyChain F es = T →
      IsPermOf ((roots F).filter (fun r => decide (r ≠ r0))) (es.map Prod.fst) ∧
      es = (es.map Prod.fst).map (fun r => (r, T r)) := by
  intro t
  induction t with
  | zero =>
    intro F es hF hch happ
    cases hch
    have hFT : F = T := happ
    subst hFT
    have hnil : (roots F).filter (fun r => decide (r ≠ r0)) = [] := by
      cases hf : (roots F).filter (fun r => decide (r ≠ r0)) with
      | nil => rfl
      | cons r _ =>
        have hm : r ∈ (roots F).filter (fun r => decide (r ≠ r0)) := by rw [hf]; exact List.mem_cons_self ..
        have hfix : F r = r := mem_roots.mp (List.mem_filter.mp hm).1
        have hne : r ≠ r0 := decide_eq_true_eq.mp (List.mem_filter.mp hm).2
        exact False.elim (hne (tree_root_unique hTr0 hfix))
    rw [hnil]
    exact ⟨⟨rfl, trivial, fun _ => Iff.rfl⟩, rfl⟩
  | succ t ih =>
    intro F es hF hch happ
    cases es with
    | nil => exact False.elim hch
    | cons e rest =>
      rcases e with ⟨r, v⟩
      rcases hch with ⟨hr_fix, hcomp, hch_rest⟩
      let F' := update F r v
      have hF' : IsRootedForest F' := isRootedForest_update hF hr_fix hcomp
      have hvr : v ≠ r := fun h => hcomp (by rw [h]; exact compRoot_of_fixed hr_fix)
      have hext_rest : Extends T F' := by
        rw [← happ]
        exact (applyChain_forest_and_roots hF' hch_rest).2.2
      have hTr_eq : T r = v := by
        have hF'r : F' r ≠ r := by dsimp only [F']; rw [update_self]; exact hvr
        have := hext_rest r hF'r
        dsimp only [F'] at this
        rwa [update_self] at this
      have hr_ne : r ≠ r0 := by
        intro hEq; subst hEq
        exact hvr (hTr_eq.symm.trans (tree_root_fixed hTr0))
      rcases ih F' rest hF' hch_rest happ with ⟨⟨hl_r, hnd_r, hmem_r⟩, hmap_r⟩
      have hr_not_in_rest : r ∉ rest.map Prod.fst := by
        intro hm
        have h1 := (hmem_r r).mp hm
        have hfix' : F' r = r := mem_roots.mp (List.mem_filter.mp h1).1
        dsimp only [F'] at hfix'; rw [update_self] at hfix'
        exact hvr hfix'
      have hroots_eq : ∀ x, x ∈ r :: (roots F').filter (fun y => decide (y ≠ r0)) ↔
          x ∈ (roots F).filter (fun y => decide (y ≠ r0)) := by
        intro x
        simp only [List.mem_cons, List.mem_filter, mem_roots, decide_eq_true_eq]
        constructor
        · rintro (rfl | ⟨hxF', hxr0⟩)
          · exact ⟨hr_fix, hr_ne⟩
          · have hxr : x ≠ r := fun h => by
              subst h; dsimp only [F'] at hxF'; rw [update_self] at hxF'; exact hvr hxF'
            dsimp only [F'] at hxF'; rw [update_ne F v hxr] at hxF'
            exact ⟨hxF', hxr0⟩
        · rintro ⟨hxF, hxr0⟩
          by_cases hxr : x = r
          · exact Or.inl hxr
          · exact Or.inr ⟨by dsimp only [F']; rw [update_ne F v hxr]; exact hxF, hxr0⟩
      have hlen_eq : (r :: (roots F').filter (fun y => decide (y ≠ r0))).length =
          ((roots F).filter (fun y => decide (y ≠ r0))).length := by
        refine length_eq_of_nodup_equiv ⟨?_, nodup_filter _ (nodup_roots F')⟩
          (nodup_filter _ (nodup_roots F)) hroots_eq
        intro hm
        have hfix' : F' r = r := mem_roots.mp (List.mem_filter.mp hm).1
        dsimp only [F'] at hfix'; rw [update_self] at hfix'
        exact hvr hfix'
      constructor
      · refine ⟨by simp only [List.map_cons, List.length_cons] at hlen_eq ⊢; omega,
          ⟨hr_not_in_rest, hnd_r⟩, ?_⟩
        intro x
        rw [← hroots_eq x]
        simp only [List.map_cons, List.mem_cons, hmem_r x]
      · simp only [List.map_cons, hTr_eq]
        exact congrArg ((r, v) :: ·) hmap_r

theorem count_chains_to_tree {n : Nat} {t : Nat} {F T : Fin n → Fin n}
    (hF : IsRootedForest F) (hlen : (roots F).length = t + 1)
    (hT : IsRootedTree T) (hext : Extends T F) :
    ((allChains n t).filter (fun es => decide (IsChain t F es ∧ applyChain F es = T))).length =
    fact t := by
  rcases hT with ⟨r0, hTr0⟩
  have hr0_F : r0 ∈ roots F := by
    rw [mem_roots]
    by_cases hfix : F r0 = r0
    · exact hfix
    · have := hext r0 hfix
      rw [tree_root_fixed hTr0] at this
      exact False.elim (hfix this.symm)
  let nonRootF := (roots F).filter (fun r => decide (r ≠ r0))
  have hnd_nr : Nodup nonRootF := nodup_filter _ (nodup_roots F)
  have hlen_nr : nonRootF.length = t := by
    have := length_filter_ne_of_mem (nodup_roots F) hr0_F
    dsimp only [nonRootF]
    omega
  rw [← count_perms_of_nodup t nonRootF hnd_nr hlen_nr]
  symm
  refine length_eq_of_bijection
    (nodup_filter _ (nodup_allListsOfLen n t))
    (nodup_filter _ (nodup_allChains n t))
    (fun p => p.map (fun r => (r, T r)))
    ?_ ?_ ?_
  · intro p hp
    have hperm : IsPermOf nonRootF p := decide_eq_true_eq.mp (List.mem_filter.mp hp).2
    have hplen : p.length = t := hperm.1.trans hlen_nr
    have hch := isChain_of_perm_to_tree hTr0 t F p hF hext hperm hplen
    refine List.mem_filter.mpr ⟨mem_allChains _ (by simp [hplen]), decide_eq_true hch⟩
  · intro p₁ _ p₂ _ hEq
    have h1 := congrArg (List.map Prod.fst) hEq
    have hmap : ∀ (p : List (Fin n)), (p.map (fun r => (r, T r))).map Prod.fst = p := by
      intro p; induction p with | nil => rfl | cons x xs ih => simp [ih]
    rwa [hmap p₁, hmap p₂] at h1
  · intro es hes
    have ⟨hch, happ⟩ := decide_eq_true_eq.mp (List.mem_filter.mp hes).2
    rcases perm_of_isChain_to_tree hTr0 t F es hF hch happ with ⟨hperm, hmap⟩
    refine ⟨es.map Prod.fst, ?_, hmap.symm⟩
    refine List.mem_filter.mpr ⟨mem_allListsOfLen _ (by rw [List.length_map, isChain_length hch]),
      decide_eq_true hperm⟩

/-! Pitman's Rooted Forest Extension Theorem -/

theorem count_trees_extending {n : Nat} (hn : 0 < n) {F : Fin n → Fin n} (hF : IsRootedForest F) :
    ((allMappings n).filter (fun T => decide (IsRootedTree T ∧ Extends T F))).length =
    n ^ ((roots F).length - 1) := by
  have hk_pos : 0 < (roots F).length := roots_pos_of_forest hn hF
  let t := (roots F).length - 1
  have hlen : (roots F).length = t + 1 := by omega
  -- Way 2: total chains of length t from F is fact t * n ^ t
  have hway2 := count_chains_way2 t F hF hlen
  -- Way 1: partition chains by T = applyChain F es
  have hway1 :
      ((allChains n t).filter (fun es => decide (IsChain t F es))).length =
      fact t * ((allMappings n).filter (fun T => decide (IsRootedTree T ∧ Extends T F))).length := by
    rw [length_filter_eq_sumList]
    have hpart : ∀ es ∈ allChains n t,
        (if decide (IsChain t F es) = true then 1 else 0) =
        sumList (fun T => if decide (IsChain t F es ∧ applyChain F es = T) = true then 1 else 0)
          ((allMappings n).filter (fun T => decide (IsRootedTree T ∧ Extends T F))) := by
      intro es _
      by_cases hch : IsChain t F es
      · rw [decide_eq_true hch]
        have ⟨hFT, hlenT, hextT⟩ := applyChain_forest_and_roots hF hch
        have htreeT : IsRootedTree (applyChain F es) :=
          isRootedTree_of_roots_length_one hFT (by omega)
        have hmemT : applyChain F es ∈ (allMappings n).filter (fun T => decide (IsRootedTree T ∧ Extends T F)) :=
          List.mem_filter.mpr ⟨mem_allFuns _, decide_eq_true ⟨htreeT, hextT⟩⟩
        have hfilt :
            sumList (fun T => if decide (IsChain t F es ∧ applyChain F es = T) = true then 1 else 0)
              ((allMappings n).filter (fun T => decide (IsRootedTree T ∧ Extends T F))) =
            (((allMappings n).filter (fun T => decide (IsRootedTree T ∧ Extends T F))).filter
              (fun T => decide (T = applyChain F es))).length := by
          rw [length_filter_eq_sumList]
          apply sumList_congr; intro T _
          by_cases hEq : T = applyChain F es
          · subst hEq; rw [decide_eq_true ⟨hch, rfl⟩, decide_eq_true rfl]
          · have hne : ¬ (IsChain t F es ∧ applyChain F es = T) := fun ⟨_, h⟩ => hEq h.symm
            rw [decide_eq_false hne, decide_eq_false hEq]
        rw [hfilt]
        have h1 : (((allMappings n).filter (fun T => decide (IsRootedTree T ∧ Extends T F))).filter
            (fun T => decide (T = applyChain F es))).length = 1 := by
          refine length_eq_of_nodup_equiv
            (nodup_filter _ (nodup_filter _ (nodup_allFuns n n)))
            (nodup_singleton (applyChain F es)) ?_
          intro T
          simp only [List.mem_filter, List.mem_singleton, decide_eq_true_eq]
          constructor
          · rintro ⟨_, rfl⟩; rfl
          · rintro rfl; exact ⟨⟨mem_allFuns _, htreeT, hextT⟩, rfl⟩
        exact h1.symm
      · rw [decide_eq_false hch]
        have h0 : ∀ T ∈ (allMappings n).filter (fun T => decide (IsRootedTree T ∧ Extends T F)),
            (if decide (IsChain t F es ∧ applyChain F es = T) = true then 1 else 0) = 0 := by
          intro T _
          have hnot : ¬ (IsChain t F es ∧ applyChain F es = T) := fun ⟨h, _⟩ => hch h
          rw [decide_eq_false hnot]; rfl
        rw [sumList_congr h0, sumList_const, Nat.mul_zero]; rfl
    rw [sumList_congr hpart, sumList_comm]
    have hinner : ∀ T ∈ (allMappings n).filter (fun T => decide (IsRootedTree T ∧ Extends T F)),
        sumList (fun es => if decide (IsChain t F es ∧ applyChain F es = T) = true then 1 else 0)
          (allChains n t) = fact t := by
      intro T hT
      rw [← length_filter_eq_sumList]
      have ⟨htree, hext⟩ := decide_eq_true_eq.mp (List.mem_filter.mp hT).2
      exact count_chains_to_tree hF hlen htree hext
    rw [sumList_congr hinner, sumList_const, Nat.mul_comm]
  have heq : fact t * ((allMappings n).filter (fun T => decide (IsRootedTree T ∧ Extends T F))).length =
      fact t * n ^ t := hway1.symm.trans hway2
  exact Nat.mul_left_cancel (fact_pos t) heq

theorem count_mappings_eq_n_mul_trees_extending {n : Nat} (hn : 0 < n)
    {F : Fin n → Fin n} (hF : IsRootedForest F) :
    ((allMappings n).filter (fun g => decide (Extends g F))).length =
    n * ((allMappings n).filter (fun T => decide (IsRootedTree T ∧ Extends T F))).length := by
  rw [count_mappings_extending F, count_trees_extending hn hF]
  have hk_pos : 0 < (roots F).length := roots_pos_of_forest hn hF
  have hpow : n ^ (roots F).length = n * n ^ ((roots F).length - 1) := by
    let k := (roots F).length - 1
    have h1 : (roots F).length = k + 1 := by omega
    rw [h1, Nat.add_sub_cancel, Nat.pow_succ, Nat.mul_comm]
  exact hpow

/-! ### Section 4: The Parking Process, Used-Edge Acyclicity, and Unused-Edge Invariance -/

def findSpot {n : Nat} (f : Fin n → Fin n) (occ : Fin n → Bool) :
    Nat → Fin n → Nat → (Fin n → Bool) → Option (Fin n × Nat × (Fin n → Bool))
  | 0, _, _, _ => none
  | fuel + 1, cur, d, used =>
    if !occ cur then
      some (cur, d, used)
    else
      let nxt := f cur
      if nxt = cur then none
      else findSpot f occ fuel nxt (d + 1) (fun v => used v || decide (v = cur))

structure ParkState (n : Nat) where
  occ : Fin n → Bool
  used : Fin n → Bool

def parkStep {n : Nat} (f : Fin n → Fin n) (st : ParkState n) (pref : Fin n) :
    Option (ParkState n × Fin n × Nat) :=
  match findSpot f st.occ n pref 0 st.used with
  | none => none
  | some (pos, d, used') =>
    some (⟨fun v => st.occ v || decide (v = pos), used'⟩, pos, d)

def parkPrefix {n m : Nat} (f : Fin n → Fin n) (s : Fin m → Fin n) :
    (k : Nat) → k ≤ m → Option (ParkState n × (Fin k → Fin n) × (Fin k → Nat))
  | 0, _ => some (⟨fun _ => false, fun _ => false⟩, fun i => Fin.elim0 i, fun i => Fin.elim0 i)
  | k + 1, hk =>
    match parkPrefix f s k (Nat.le_of_succ_le hk) with
    | none => none
    | some (st, pos, disps) =>
      match parkStep f st (s ⟨k, hk⟩) with
      | none => none
      | some (st', p, d) =>
        some (st', extendFin p pos, extendFin d disps)

def parkSeq {n m : Nat} (f : Fin n → Fin n) (s : Fin m → Fin n) :
    Option (ParkState n × (Fin m → Fin n) × (Fin m → Nat)) :=
  parkPrefix f s m (Nat.le_refl m)

def totDisp {m : Nat} (disps : Fin m → Nat) : Nat :=
  sumList disps (allFin m)

def usedForest {n : Nat} (f : Fin n → Fin n) (used : Fin n → Bool) : Fin n → Fin n :=
  fun v => if used v then f v else v

/-! Properties of `findSpot` -/

theorem findSpot_spec {n : Nat} (f : Fin n → Fin n) (occ : Fin n → Bool) :
    ∀ (fuel : Nat) (cur : Fin n) (d : Nat) (used : Fin n → Bool)
      (pos : Fin n) (d' : Nat) (used' : Fin n → Bool),
      findSpot f occ fuel cur d used = some (pos, d', used') →
      occ pos = false ∧
      (∀ v, used v = true → used' v = true) ∧
      (∀ v, used' v = true → used v = true ∨ (occ v = true ∧ f v ≠ v))
  | 0, _, _, _, _, _, _, h => by simp [findSpot] at h
  | fuel + 1, cur, d, used, pos, d', used', h => by
    simp only [findSpot] at h
    cases hocc : occ cur
    · simp only [hocc, Bool.not_false, ite_true, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      exact ⟨hocc, fun _ hv => hv, fun _ hv => Or.inl hv⟩
    · simp only [hocc, Bool.not_true] at h
      by_cases hfix : f cur = cur
      · simp [hfix] at h
      · simp only [hfix, ite_false] at h
        rcases findSpot_spec f occ fuel (f cur) (d + 1)
          (fun v => used v || decide (v = cur)) pos d' used' h with ⟨hp, hmono, hnew⟩
        refine ⟨hp, fun v hv => hmono v (by simp [hv]), fun v hv => ?_⟩
        rcases hnew v hv with h1 | h2
        · simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
          rcases h1 with h1a | rfl
          · exact Or.inl h1a
          · exact Or.inr ⟨hocc, hfix⟩
        · exact Or.inr h2

theorem findSpot_none_of_all_occ_orbit {n : Nat} (f : Fin n → Fin n) (occ : Fin n → Bool) :
    ∀ (fuel : Nat) (cur : Fin n) (d : Nat) (used : Fin n → Bool),
      (∀ j, occ (iter f j cur) = true) →
      findSpot f occ fuel cur d used = none
  | 0, _, _, _, _ => rfl
  | fuel + 1, cur, d, used, hall => by
    simp only [findSpot]
    have h0 : occ cur = true := hall 0
    simp only [h0, Bool.not_true]
    by_cases hfix : f cur = cur
    · simp [hfix]
    · simp only [hfix, ite_false]
      exact findSpot_none_of_all_occ_orbit f occ fuel (f cur) (d + 1) _ (fun j => hall (j + 1))

theorem findSpot_newly_used_reached {n : Nat} (f : Fin n → Fin n) (occ : Fin n → Bool) :
    ∀ (fuel : Nat) (cur : Fin n) (d : Nat) (used : Fin n → Bool)
      (pos : Fin n) (d' : Nat) (used' : Fin n → Bool) (v : Fin n),
      findSpot f occ fuel cur d used = some (pos, d', used') →
      used v = false → used' v = true →
      ∃ fuel' d'' used'', findSpot f occ fuel' v d'' used'' = some (pos, d', used')
  | 0, _, _, _, _, _, _, _, h, _, _ => by simp [findSpot] at h
  | fuel + 1, cur, d, used, pos, d', used', v, h, hvu, hvu' => by
    simp only [findSpot] at h
    cases hocc : occ cur
    · simp only [hocc, Bool.not_false, ite_true, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      rw [hvu] at hvu'; cases hvu'
    · simp only [hocc, Bool.not_true] at h
      by_cases hfix : f cur = cur
      · simp [hfix] at h
      · simp only [hfix, ite_false] at h
        by_cases hvc : v = cur
        · subst hvc
          refine ⟨fuel + 1, d, used, ?_⟩
          simp only [findSpot, hocc, Bool.not_true, ite_false, hfix]
          exact h
        · have hvu1 : (used v || decide (v = cur)) = false := by simp [hvu, hvc]
          exact findSpot_newly_used_reached f occ fuel (f cur) (d + 1)
            (fun w => used w || decide (w = cur)) pos d' used' v h hvu1 hvu'

theorem findSpot_congr {n : Nat} (f g : Fin n → Fin n) (occ : Fin n → Bool) :
    ∀ (fuel : Nat) (cur : Fin n) (d : Nat) (used : Fin n → Bool)
      (pos : Fin n) (d' : Nat) (used' : Fin n → Bool),
      findSpot f occ fuel cur d used = some (pos, d', used') →
      (∀ v, used' v = true → g v = f v) →
      findSpot g occ fuel cur d used = some (pos, d', used')
  | 0, _, _, _, _, _, _, h, _ => by simp [findSpot] at h
  | fuel + 1, cur, d, used, pos, d', used', h, hagree => by
    simp only [findSpot] at h ⊢
    cases hocc : occ cur
    · simpa [hocc] using h
    · simp only [hocc, Bool.not_true] at h ⊢
      by_cases hfix : f cur = cur
      · simp [hfix] at h
      · simp only [hfix, ite_false] at h
        have hcur_used' : used' cur = true := by
          have ⟨_, hmono, _⟩ := findSpot_spec f occ fuel (f cur) (d + 1)
            (fun v => used v || decide (v = cur)) pos d' used' h
          exact hmono cur (by simp)
        have hgc : g cur = f cur := hagree cur hcur_used'
        rw [hgc]
        simp only [hfix, ite_false]
        exact findSpot_congr f g occ fuel (f cur) (d + 1)
          (fun v => used v || decide (v = cur)) pos d' used' h hagree

/-! Theorem 1: Used-Edge Forest Acyclicity and Unused-Edge Invariance -/

theorem parkPrefix_invariants {n m : Nat} (f : Fin n → Fin n) (s : Fin m → Fin n) :
    ∀ (k : Nat) (hk : k ≤ m) (st : ParkState n) (pos : Fin k → Fin n) (disps : Fin k → Nat),
      parkPrefix f s k hk = some (st, pos, disps) →
      (∀ v, st.used v = true → st.occ v = true ∧ f v ≠ v) ∧
      (∀ x L, L ≥ 1 → (∀ j, st.used (iter f j x) = true) → iter f L x ≠ x) := by
  intro k
  induction k with
  | zero =>
    intro hk st pos disps h
    simp only [parkPrefix] at h
    have h1 := (Prod.mk.inj (Option.some.inj h)).1
    subst h1
    refine ⟨fun v hv => (by cases hv), fun x L _ hall => ?_⟩
    have := hall 0
    cases this
  | succ k ih =>
    intro hk st' pos' disps' h
    simp only [parkPrefix] at h
    cases hp : parkPrefix f s k (Nat.le_of_succ_le hk) with
    | none => rw [hp] at h; cases h
    | some prev =>
      rcases prev with ⟨st, pos, disps⟩
      rw [hp] at h; dsimp only at h
      cases hstep : parkStep f st (s ⟨k, hk⟩) with
      | none => rw [hstep] at h; cases h
      | some res =>
        rcases res with ⟨st1, p, d⟩
        rw [hstep] at h; dsimp only at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨h1, _, _⟩
        subst h1
        rcases ih (Nat.le_of_succ_le hk) st pos disps hp with ⟨hinv_occ, hinv_nocyc⟩
        simp only [parkStep] at hstep
        cases hfs : findSpot f st.occ n (s ⟨k, hk⟩) 0 st.used with
        | none => rw [hfs] at hstep; cases hstep
        | some fsr =>
          rcases fsr with ⟨p1, d1, used'⟩
          rw [hfs] at hstep; dsimp only at hstep
          simp only [Option.some.injEq, Prod.mk.injEq] at hstep
          rcases hstep with ⟨h2, h3, h4⟩
          subst h2; subst h3; subst h4
          rcases findSpot_spec f st.occ n (s ⟨k, hk⟩) 0 st.used p1 d1 used' hfs with
            ⟨_, _, hnew⟩
          -- Every vertex in used' ALREADY had st.occ = true and f v ≠ v!
          have hall_prev_occ : ∀ v, used' v = true → st.occ v = true ∧ f v ≠ v := by
            intro v hv
            rcases hnew v hv with hold | hcur
            · exact hinv_occ v hold
            · exact hcur
          constructor
          · intro v hv
            rcases hall_prev_occ v hv with ⟨hocc, hne⟩
            exact ⟨by simp [hocc], hne⟩
          · intro x L hL hall_u hcyc
            -- If every vertex on the orbit was already in st.used, contradict IH!
            by_cases hold : ∀ j, st.used (iter f j x) = true
            · exact hinv_nocyc x L hL hold hcyc
            · -- Otherwise some j0 has st.used (iter f j0 x) = false and used' (iter f j0 x) = true
              have hex : ∃ j0, st.used (iter f j0 x) = false := by
                exact Classical.byContradiction fun hno =>
                  hold fun j => Classical.byContradiction fun hf =>
                    hno ⟨j, Bool.eq_false_iff.mpr hf⟩
              rcases hex with ⟨j0, hj0_false⟩
              have hj0_true : used' (iter f j0 x) = true := hall_u j0
              rcases findSpot_newly_used_reached f st.occ n (s ⟨k, hk⟩) 0 st.used
                p1 d1 used' (iter f j0 x) hfs hj0_false hj0_true with
                ⟨fuel', d'', used'', hreach⟩
              have horbit_occ : ∀ r, st.occ (iter f r (iter f j0 x)) = true := by
                intro r
                rw [← iter_add]
                exact (hall_prev_occ _ (hall_u (j0 + r))).1
              have hnone := findSpot_none_of_all_occ_orbit f st.occ fuel' (iter f j0 x) d'' used'' horbit_occ
              rw [hnone] at hreach
              cases hreach

theorem usedForest_isRootedForest {n m : Nat} {f : Fin n → Fin n} {s : Fin m → Fin n}
    {st : ParkState n} {pos : Fin m → Fin n} {disps : Fin m → Nat}
    (h : parkSeq f s = some (st, pos, disps)) :
    IsRootedForest (usedForest f st.used) := by
  rcases parkPrefix_invariants f s m (Nat.le_refl m) st pos disps h with ⟨hocc, hnocyc⟩
  apply isRootedForest_of_no_nontrivial_cycle
  intro x L hL hcyc
  -- Suppose usedForest f st.used x ≠ x; then st.used x = true and every vertex on the cycle has st.used = true
  by_cases hx : st.used x = true
  · -- Show every iter (usedForest f st.used) j x has st.used = true and equals iter f j x
    have hstep : ∀ j, st.used (iter f j x) = true ∧ iter (usedForest f st.used) j x = iter f j x := by
      -- If any step hits an unused vertex, it becomes fixed forever, contradicting hx and hcyc!
      intro j
      induction j with
      | zero => exact ⟨hx, rfl⟩
      | succ j ihj =>
        rcases ihj with ⟨hu, heq⟩
        have hstep1 : iter (usedForest f st.used) (j + 1) x = iter f (j + 1) x := by
          rw [iter_succ_right, heq, iter_succ_right]
          simp [usedForest, hu]
        refine ⟨?_, hstep1⟩
        exact Classical.byContradiction fun hnot => by
          have huf : st.used (iter f (j + 1) x) = false := Bool.eq_false_iff.mpr hnot
          have hfix_j : usedForest f st.used (iter f (j + 1) x) = iter f (j + 1) x := by
            simp [usedForest, huf]
          -- Since iter (usedForest ...) L x = x, repeating L enough times gets back to x,
          -- so x = iter f (j + 1) x, contradicting hx and huf!
          have hmul : ∀ q, iter (usedForest f st.used) (q * L) x = x := by
            intro q
            induction q with
            | zero => simp [iter]
            | succ q ihq => rw [Nat.succ_mul, iter_add, ihq, hcyc]
          have hge : j + 1 ≤ (j + 1) * L := Nat.le_mul_of_pos_right (j + 1) hL
          have h1 := iter_add (usedForest f st.used) (j + 1) ((j + 1) * L - (j + 1)) x
          rw [Nat.add_sub_cancel' hge, hmul (j + 1), hstep1,
            iter_fixed (usedForest f st.used) hfix_j ((j + 1) * L - (j + 1))] at h1
          rw [← h1] at huf
          rw [hx] at huf
          cases huf
    have hall_u : ∀ j, st.used (iter f j x) = true := fun j => (hstep j).1
    have hf_cyc : iter f L x = x := (hstep L).2.symm.trans hcyc
    exact False.elim (hnocyc x L hL hall_u hf_cyc)
  · have hxf : st.used x = false := Bool.eq_false_iff.mpr hx
    simp [usedForest, hxf]

theorem parkPrefix_congr {n m : Nat} (f g : Fin n → Fin n) (s : Fin m → Fin n) :
    ∀ (k : Nat) (hk : k ≤ m) (st : ParkState n) (pos : Fin k → Fin n) (disps : Fin k → Nat),
      parkPrefix f s k hk = some (st, pos, disps) →
      (∀ v, st.used v = true → g v = f v) →
      parkPrefix g s k hk = some (st, pos, disps) := by
  intro k
  induction k with
  | zero =>
    intro hk st pos disps h _
    exact h
  | succ k ih =>
    intro hk st' pos' disps' h hagree
    simp only [parkPrefix] at h ⊢
    cases hp : parkPrefix f s k (Nat.le_of_succ_le hk) with
    | none => rw [hp] at h; cases h
    | some prev =>
      rcases prev with ⟨st, pos, disps⟩
      rw [hp] at h; dsimp only at h
      cases hstep : parkStep f st (s ⟨k, hk⟩) with
      | none => rw [hstep] at h; cases h
      | some res =>
        rcases res with ⟨st1, p, d⟩
        rw [hstep] at h; dsimp only at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨h1, h2, h3⟩
        subst h1; subst h2; subst h3
        simp only [parkStep] at hstep
        cases hfs : findSpot f st.occ n (s ⟨k, hk⟩) 0 st.used with
        | none => rw [hfs] at hstep; cases hstep
        | some fsr =>
          rcases fsr with ⟨p1, d1, used'⟩
          rw [hfs] at hstep; dsimp only at hstep
          simp only [Option.some.injEq, Prod.mk.injEq] at hstep
          rcases hstep with ⟨h4, h5, h6⟩
          subst h4; subst h5; subst h6
          have ⟨_, hmono, _⟩ := findSpot_spec f st.occ n (s ⟨k, hk⟩) 0 st.used p1 d1 used' hfs
          have hprev := ih (Nat.le_of_succ_le hk) st pos disps hp (fun v hv => hagree v (hmono v hv))
          rw [hprev]
          have hfs_g := findSpot_congr f g st.occ n (s ⟨k, hk⟩) 0 st.used p1 d1 used' hfs hagree
          simp only [parkStep, hfs_g]

theorem parkSeq_of_extends_usedForest {n m : Nat} {f g : Fin n → Fin n} {s : Fin m → Fin n}
    {st : ParkState n} {pos : Fin m → Fin n} {disps : Fin m → Nat}
    (h : parkSeq f s = some (st, pos, disps))
    (hext : Extends g (usedForest f st.used)) :
    parkSeq g s = some (st, pos, disps) ∧ usedForest g st.used = usedForest f st.used := by
  have ⟨hocc, _⟩ := parkPrefix_invariants f s m (Nat.le_refl m) st pos disps h
  have hagree : ∀ v, st.used v = true → g v = f v := by
    intro v hv
    have hne : f v ≠ v := (hocc v hv).2
    have huf_ne : usedForest f st.used v ≠ v := by simp [usedForest, hv, hne]
    have := hext v huf_ne
    simpa [usedForest, hv] using this
  refine ⟨parkPrefix_congr f g s m (Nat.le_refl m) st pos disps h hagree, ?_⟩
  funext v
  cases hv : st.used v
  · simp [usedForest, hv]
  · simp [usedForest, hv, hagree v hv]

theorem extends_usedForest_self {n : Nat} (f : Fin n → Fin n) (used : Fin n → Bool) :
    Extends f (usedForest f used) := by
  intro v hne
  cases hv : used v
  · simp [usedForest, hv] at hne
  · simp [usedForest, hv]

/-! ### Section 5: Main Theorem — Exact n-to-1 Joint Individual & Total Displacement Equivalence -/

def IsCanonicalForest {n m : Nat} (F : Fin n → Fin n) (s : Fin m → Fin n)
    (P : (Fin m → Nat) → Prop) : Prop :=
  ∃ st pos disps, parkSeq F s = some (st, pos, disps) ∧
    usedForest F st.used = F ∧ P disps

theorem fiber_characterization {n m : Nat} (F g : Fin n → Fin n) (s : Fin m → Fin n)
    (P : (Fin m → Nat) → Prop)
    (hcan : IsCanonicalForest F s P) :
    (∃ st pos disps, parkSeq g s = some (st, pos, disps) ∧
      usedForest g st.used = F ∧ P disps) ↔ Extends g F := by
  rcases hcan with ⟨st0, pos0, disps0, hpark0, huf0, hP0⟩
  constructor
  · rintro ⟨st, pos, disps, _, rfl, _⟩
    exact extends_usedForest_self g st.used
  · intro hext
    have hext' : Extends g (usedForest F st0.used) := by rwa [huf0]
    rcases parkSeq_of_extends_usedForest hpark0 hext' with ⟨hpark_g, huf_g⟩
    exact ⟨st0, pos0, disps0, hpark_g, huf_g.trans huf0, hP0⟩

def mapPFCountPred (n m : Nat) (P : (Fin m → Nat) → Prop) : Nat :=
  sumList (fun s : Fin m → Fin n =>
    ((allMappings n).filter (fun f =>
      decide (∃ st pos disps, parkSeq f s = some (st, pos, disps) ∧ P disps))).length)
    (allFuns n m)

def treePFCountPred (n m : Nat) (P : (Fin m → Nat) → Prop) : Nat :=
  sumList (fun s : Fin m → Fin n =>
    ((allMappings n).filter (fun T =>
      decide (IsRootedTree T ∧ ∃ st pos disps, parkSeq T s = some (st, pos, disps) ∧ P disps))).length)
    (allFuns n m)

/-- Master Theorem: For EVERY n ≥ 1, EVERY m ≥ 0, and EVERY predicate P on the
    individual displacement vector `disps : Fin m → Nat`, the number of (n, m)-mapping
    parking functions satisfying P is EXACTLY `n` times the number of (n, m)-tree
    parking functions satisfying P. -/
theorem mapPFCountPred_eq_n_mul_treePFCountPred {n m : Nat} (hn : 0 < n)
    (P : (Fin m → Nat) → Prop) :
    mapPFCountPred n m P = n * treePFCountPred n m P := by
  unfold mapPFCountPred treePFCountPred
  rw [← sumList_mul_left]
  apply sumList_congr
  intro s _
  -- For fixed s, partition both mappings and rooted trees by their canonical used-edge forest F!
  let canonList := (allMappings n).filter (fun F => decide (IsCanonicalForest F s P))
  have hmap_part :
      ((allMappings n).filter (fun f =>
        decide (∃ st pos disps, parkSeq f s = some (st, pos, disps) ∧ P disps))).length =
      sumList (fun F => ((allMappings n).filter (fun f => decide (Extends f F))).length) canonList := by
    rw [length_filter_eq_sumList]
    have hsplit : ∀ f ∈ allMappings n,
        (if decide (∃ st pos disps, parkSeq f s = some (st, pos, disps) ∧ P disps) = true then 1 else 0) =
        sumList (fun F => if decide (Extends f F) = true then 1 else 0) canonList := by
      intro f _
      by_cases hf : ∃ st pos disps, parkSeq f s = some (st, pos, disps) ∧ P disps
      · rw [decide_eq_true hf]
        rcases hf with ⟨st, pos, disps, hpark, hP⟩
        let F0 := usedForest f st.used
        have hcan0 : IsCanonicalForest F0 s P := by
          have hself := extends_usedForest_self f st.used
          -- F0 extends itself; wait: parkSeq F0 s = some (st, pos, disps) via parkSeq_of_extends_usedForest!
          have hext_F0 : Extends F0 (usedForest f st.used) := extends_refl F0
          rcases parkSeq_of_extends_usedForest hpark hext_F0 with ⟨hpF0, hufF0⟩
          exact ⟨st, pos, disps, hpF0, hufF0, hP⟩
        have hF0_mem : F0 ∈ canonList :=
          List.mem_filter.mpr ⟨mem_allFuns F0, decide_eq_true hcan0⟩
        -- Show F0 is the UNIQUE F ∈ canonList with Extends f F!
        have huniq : ∀ F ∈ canonList, Extends f F ↔ F = F0 := by
          intro F hF
          have hcanF : IsCanonicalForest F s P := decide_eq_true_eq.mp (List.mem_filter.mp hF).2
          constructor
          · intro hextF
            rcases (fiber_characterization F f s P hcanF).mpr hextF with
              ⟨st', pos', disps', hpark', huf', _⟩
            rw [hpark] at hpark'
            simp only [Option.some.injEq, Prod.mk.injEq] at hpark'
            rcases hpark' with ⟨rfl, _, _⟩
            exact huf'.symm
          · rintro rfl
            exact extends_usedForest_self f st.used
        have hfilt :
            sumList (fun F => if decide (Extends f F) = true then 1 else 0) canonList =
            (canonList.filter (fun F => decide (F = F0))).length := by
          rw [length_filter_eq_sumList]
          apply sumList_congr; intro F hF
          by_cases hEq : F = F0
          · rw [decide_eq_true ((huniq F hF).mpr hEq), decide_eq_true hEq]
          · rw [decide_eq_false (fun h => hEq ((huniq F hF).mp h)), decide_eq_false hEq]
        rw [hfilt]
        have h1 : (canonList.filter (fun F => decide (F = F0))).length = 1 := by
          refine length_eq_of_nodup_equiv
            (nodup_filter _ (nodup_filter _ (nodup_allFuns n n)))
            (nodup_singleton F0) ?_
          intro F
          simp only [List.mem_filter, List.mem_singleton, decide_eq_true_eq]
          constructor
          · rintro ⟨_, rfl⟩; rfl
          · rintro rfl; exact ⟨⟨mem_allFuns F0, hcan0⟩, rfl⟩
        exact h1.symm
      · rw [decide_eq_false hf]
        have h0 : ∀ F ∈ canonList, (if decide (Extends f F) = true then 1 else 0) = 0 := by
          intro F hF
          have hcanF : IsCanonicalForest F s P := decide_eq_true_eq.mp (List.mem_filter.mp hF).2
          have hnot : ¬ Extends f F := by
            intro hextF
            rcases (fiber_characterization F f s P hcanF).mpr hextF with
              ⟨st', pos', disps', hpark', _, hP'⟩
            exact hf ⟨st', pos', disps', hpark', hP'⟩
          rw [decide_eq_false hnot]; rfl
        rw [sumList_congr h0, sumList_const, Nat.mul_zero]; rfl
    rw [sumList_congr hsplit, sumList_comm]
    apply sumList_congr; intro F _
    exact (length_filter_eq_sumList _ _).symm
  have htree_part :
      ((allMappings n).filter (fun T =>
        decide (IsRootedTree T ∧ ∃ st pos disps, parkSeq T s = some (st, pos, disps) ∧ P disps))).length =
      sumList (fun F => ((allMappings n).filter (fun T => decide (IsRootedTree T ∧ Extends T F))).length) canonList := by
    rw [length_filter_eq_sumList]
    have hsplit : ∀ T ∈ allMappings n,
        (if decide (IsRootedTree T ∧ ∃ st pos disps, parkSeq T s = some (st, pos, disps) ∧ P disps) = true then 1 else 0) =
        sumList (fun F => if decide (IsRootedTree T ∧ Extends T F) = true then 1 else 0) canonList := by
      intro T _
      by_cases hT : IsRootedTree T ∧ ∃ st pos disps, parkSeq T s = some (st, pos, disps) ∧ P disps
      · rw [decide_eq_true hT]
        rcases hT with ⟨htree, st, pos, disps, hpark, hP⟩
        let F0 := usedForest T st.used
        have hcan0 : IsCanonicalForest F0 s P := by
          rcases parkSeq_of_extends_usedForest hpark (extends_refl F0) with ⟨hpF0, hufF0⟩
          exact ⟨st, pos, disps, hpF0, hufF0, hP⟩
        have hF0_mem : F0 ∈ canonList :=
          List.mem_filter.mpr ⟨mem_allFuns F0, decide_eq_true hcan0⟩
        have huniq : ∀ F ∈ canonList, (IsRootedTree T ∧ Extends T F) ↔ F = F0 := by
          intro F hF
          have hcanF : IsCanonicalForest F s P := decide_eq_true_eq.mp (List.mem_filter.mp hF).2
          constructor
          · rintro ⟨_, hextF⟩
            rcases (fiber_characterization F T s P hcanF).mpr hextF with
              ⟨st', pos', disps', hpark', huf', _⟩
            rw [hpark] at hpark'
            simp only [Option.some.injEq, Prod.mk.injEq] at hpark'
            rcases hpark' with ⟨rfl, _, _⟩
            exact huf'.symm
          · rintro rfl
            exact ⟨htree, extends_usedForest_self T st.used⟩
        have hfilt :
            sumList (fun F => if decide (IsRootedTree T ∧ Extends T F) = true then 1 else 0) canonList =
            (canonList.filter (fun F => decide (F = F0))).length := by
          rw [length_filter_eq_sumList]
          apply sumList_congr; intro F hF
          by_cases hEq : F = F0
          · rw [decide_eq_true ((huniq F hF).mpr hEq), decide_eq_true hEq]
          · rw [decide_eq_false (fun h => hEq ((huniq F hF).mp h)), decide_eq_false hEq]
        rw [hfilt]
        have h1 : (canonList.filter (fun F => decide (F = F0))).length = 1 := by
          refine length_eq_of_nodup_equiv
            (nodup_filter _ (nodup_filter _ (nodup_allFuns n n)))
            (nodup_singleton F0) ?_
          intro F
          simp only [List.mem_filter, List.mem_singleton, decide_eq_true_eq]
          constructor
          · rintro ⟨_, rfl⟩; rfl
          · rintro rfl; exact ⟨⟨mem_allFuns F0, hcan0⟩, rfl⟩
        exact h1.symm
      · rw [decide_eq_false hT]
        have h0 : ∀ F ∈ canonList, (if decide (IsRootedTree T ∧ Extends T F) = true then 1 else 0) = 0 := by
          intro F hF
          have hcanF : IsCanonicalForest F s P := decide_eq_true_eq.mp (List.mem_filter.mp hF).2
          have hnot : ¬ (IsRootedTree T ∧ Extends T F) := by
            rintro ⟨htree, hextF⟩
            rcases (fiber_characterization F T s P hcanF).mpr hextF with
              ⟨st', pos', disps', hpark', _, hP'⟩
            exact hT ⟨htree, st', pos', disps', hpark', hP'⟩
          rw [decide_eq_false hnot]; rfl
        rw [sumList_congr h0, sumList_const, Nat.mul_zero]; rfl
    rw [sumList_congr hsplit, sumList_comm]
    apply sumList_congr; intro F _
    exact (length_filter_eq_sumList _ _).symm
  rw [hmap_part, htree_part, ← sumList_mul_left]
  apply sumList_congr
  intro F hF
  have hcanF : IsCanonicalForest F s P := decide_eq_true_eq.mp (List.mem_filter.mp hF).2
  rcases hcanF with ⟨st, pos, disps, hpark, huf, _⟩
  have hforest : IsRootedForest F := by
    rw [← huf]
    exact usedForest_isRootedForest hpark
  exact count_mappings_eq_n_mul_trees_extending hn hforest

/-! Corollaries of the Master Theorem -/

/-- Exact n-to-1 Joint Individual Displacement Distribution Equivalence -/
def mapPFCountWithDisp (n m : Nat) (d : Fin m → Nat) : Nat :=
  mapPFCountPred n m (fun disps => disps = d)

def treePFCountWithDisp (n m : Nat) (d : Fin m → Nat) : Nat :=
  treePFCountPred n m (fun disps => disps = d)

theorem mapPFCountWithDisp_eq_n_mul_treePFCountWithDisp {n m : Nat} (hn : 0 < n)
    (d : Fin m → Nat) :
    mapPFCountWithDisp n m d = n * treePFCountWithDisp n m d :=
  mapPFCountPred_eq_n_mul_treePFCountPred hn (fun disps => disps = d)

/-- Exact n-to-1 Total Displacement Distribution Equivalence: D^{map}_{n,m}(q) = n * D^{tree}_{n,m}(q) -/
def mapPFCountWithTotDisp (n m D : Nat) : Nat :=
  mapPFCountPred n m (fun disps => totDisp disps = D)

def treePFCountWithTotDisp (n m D : Nat) : Nat :=
  treePFCountPred n m (fun disps => totDisp disps = D)

theorem mapPFCountWithTotDisp_eq_n_mul_treePFCountWithTotDisp {n m : Nat} (hn : 0 < n) (D : Nat) :
    mapPFCountWithTotDisp n m D = n * treePFCountWithTotDisp n m D :=
  mapPFCountPred_eq_n_mul_treePFCountPred hn (fun disps => totDisp disps = D)

/-- Lackner–Panholzer Theorem 4.4: M_{n,m} = n * F_{n,m} -/
def mapPFCount (n m : Nat) : Nat :=
  mapPFCountPred n m (fun _ => True)

def treePFCount (n m : Nat) : Nat :=
  treePFCountPred n m (fun _ => True)

theorem mapPFCount_eq_n_mul_treePFCount {n m : Nat} (hn : 0 < n) :
    mapPFCount n m = n * treePFCount n m :=
  mapPFCountPred_eq_n_mul_treePFCountPred hn (fun _ => True)

/-- Total Displacement Sums: D^{map}_{n,m} = n * D^{tree}_{n,m} -/
def optTotDisp {n m : Nat} :
    Option (ParkState n × (Fin m → Fin n) × (Fin m → Nat)) → Nat
  | none => 0
  | some (_, _, disps) => totDisp disps

def mapTotalDispSum (n m : Nat) : Nat :=
  sumList (fun s : Fin m → Fin n =>
    sumList (fun f : Fin n → Fin n => optTotDisp (parkSeq f s)) (allMappings n)) (allFuns n m)

def treeTotalDispSum (n m : Nat) : Nat :=
  sumList (fun s : Fin m → Fin n =>
    sumList (fun T : Fin n → Fin n =>
      if IsRootedTree T then optTotDisp (parkSeq T s) else 0) (allMappings n)) (allFuns n m)

theorem findSpot_disp_bound {n : Nat} (f : Fin n → Fin n) (occ : Fin n → Bool) :
    ∀ (fuel : Nat) (cur : Fin n) (d : Nat) (used : Fin n → Bool)
      (pos : Fin n) (d' : Nat) (used' : Fin n → Bool),
      findSpot f occ fuel cur d used = some (pos, d', used') →
      d' < d + fuel
  | 0, _, _, _, _, _, _, h => by simp [findSpot] at h
  | fuel + 1, cur, d, used, pos, d', used', h => by
    simp only [findSpot] at h
    cases hocc : occ cur
    · simp only [hocc, Bool.not_false, ite_true, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      omega
    · simp only [hocc, Bool.not_true] at h
      by_cases hfix : f cur = cur
      · simp [hfix] at h
      · simp only [hfix, ite_false] at h
        have := findSpot_disp_bound f occ fuel (f cur) (d + 1) _ pos d' used' h
        omega

theorem parkPrefix_disp_bound {n m : Nat} (f : Fin n → Fin n) (s : Fin m → Fin n) :
    ∀ (k : Nat) (hk : k ≤ m) (st : ParkState n) (pos : Fin k → Fin n) (disps : Fin k → Nat),
      parkPrefix f s k hk = some (st, pos, disps) →
      ∀ i : Fin k, disps i < n := by
  intro k
  induction k with
  | zero => intro _ _ _ _ _ i; exact Fin.elim0 i
  | succ k ih =>
    intro hk st' pos' disps' h i
    simp only [parkPrefix] at h
    cases hp : parkPrefix f s k (Nat.le_of_succ_le hk) with
    | none => rw [hp] at h; cases h
    | some prev =>
      rcases prev with ⟨st, pos, disps⟩
      rw [hp] at h; dsimp only at h
      cases hstep : parkStep f st (s ⟨k, hk⟩) with
      | none => rw [hstep] at h; cases h
      | some res =>
        rcases res with ⟨st1, p, d⟩
        rw [hstep] at h; dsimp only at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨h1, h2, h3⟩
        subst h1; subst h2; subst h3
        simp only [extendFin]
        split
        · rename_i hi
          exact ih (Nat.le_of_succ_le hk) st pos disps hp ⟨i.val, hi⟩
        · simp only [parkStep] at hstep
          cases hfs : findSpot f st.occ n (s ⟨k, hk⟩) 0 st.used with
          | none => rw [hfs] at hstep; cases hstep
          | some fsr =>
            rcases fsr with ⟨p1, d1, used'⟩
            rw [hfs] at hstep; dsimp only at hstep
            simp only [Option.some.injEq, Prod.mk.injEq] at hstep
            rcases hstep with ⟨h4, h5, h6⟩
            subst h4; subst h5; subst h6
            have := findSpot_disp_bound f st.occ n (s ⟨k, hk⟩) 0 st.used p1 d1 used' hfs
            omega

theorem totDisp_le_mul {n m : Nat} {f : Fin n → Fin n} {s : Fin m → Fin n}
    {st : ParkState n} {pos : Fin m → Fin n} {disps : Fin m → Nat}
    (h : parkSeq f s = some (st, pos, disps)) :
    totDisp disps ≤ m * n := by
  have hb := parkPrefix_disp_bound f s m (Nat.le_refl m) st pos disps h
  have hle : ∀ (l : List (Fin m)), sumList disps l ≤ l.length * n := by
    intro l
    induction l with
    | nil => simp [sumList]
    | cons a l ihl =>
      simp only [sumList, List.length_cons, Nat.add_mul, Nat.one_mul]
      have ha := hb a
      omega
  have := hle (allFin m)
  rwa [length_allFin] at this

theorem sum_eq_sum_by_val {α : Type} (l : List α) (g : α → Nat) (B : Nat)
    (hb : ∀ x ∈ l, g x ≤ B) :
    sumList g l = sumList (fun v : Fin (B + 1) => v.val * (l.filter (fun x => decide (g x = v.val))).length) (allFin (B + 1)) := by
  have hinner : ∀ v ∈ allFin (B + 1),
      v.val * (l.filter (fun x => decide (g x = v.val))).length =
      sumList (fun x => if g x = v.val then v.val else 0) l := by
    intro v _
    rw [length_filter_eq_sumList, ← sumList_mul_left]
    apply sumList_congr; intro x _
    by_cases h : g x = v.val <;> simp [h]
  rw [sumList_congr hinner, sumList_comm]
  apply sumList_congr
  intro x hx
  have hxb : g x < B + 1 := Nat.lt_succ_of_le (hb x hx)
  let v0 : Fin (B + 1) := ⟨g x, hxb⟩
  have hsum_v :
      sumList (fun v : Fin (B + 1) => if g x = v.val then v.val else 0) (allFin (B + 1)) =
      g x * ((allFin (B + 1)).filter (fun v => decide (v = v0))).length := by
    rw [length_filter_eq_sumList, ← sumList_mul_left]
    apply sumList_congr; intro v _
    by_cases hEq : v = v0
    · subst hEq; simp [v0]
    · have hne : g x ≠ v.val := fun hv => hEq (Fin.ext hv.symm)
      simp [hEq, hne]
  rw [hsum_v]
  have h1 : ((allFin (B + 1)).filter (fun v => decide (v = v0))).length = 1 := by
    refine length_eq_of_nodup_equiv (nodup_filter _ (nodup_allFin (B + 1))) (nodup_singleton v0) ?_
    intro v; simp [mem_allFin]
  rw [h1, Nat.mul_one]

/-- Exact n-to-1 Total Displacement Sum Theorem: D^{map}_{n,m} = n * D^{tree}_{n,m} -/
theorem mapTotalDispSum_eq_n_mul_treeTotalDispSum {n m : Nat} (hn : 0 < n) :
    mapTotalDispSum n m = n * treeTotalDispSum n m := by
  let B := m * n
  have hmap_decomp : mapTotalDispSum n m =
      sumList (fun v : Fin (B + 1) => v.val * mapPFCountWithTotDisp n m v.val) (allFin (B + 1)) := by
    unfold mapTotalDispSum mapPFCountWithTotDisp mapPFCountPred
    have h1 :
        sumList (fun v : Fin (B + 1) => v.val * sumList (fun s : Fin m → Fin n =>
          ((allMappings n).filter (fun f =>
            decide (∃ st pos disps, parkSeq f s = some (st, pos, disps) ∧ totDisp disps = v.val))).length) (allFuns n m)) (allFin (B + 1)) =
        sumList (fun s : Fin m → Fin n =>
          sumList (fun v : Fin (B + 1) => v.val *
            ((allMappings n).filter (fun f =>
              decide (∃ st pos disps, parkSeq f s = some (st, pos, disps) ∧ totDisp disps = v.val))).length) (allFin (B + 1))) (allFuns n m) := by
      rw [← sumList_comm]
      apply sumList_congr; intro v _
      rw [← sumList_mul_left]
    rw [h1]
    apply sumList_congr; intro s _
    let g : (Fin n → Fin n) → Nat := fun f => optTotDisp (parkSeq f s)
    have hgb : ∀ f ∈ allMappings n, g f ≤ B := by
      intro f _
      dsimp only [g, optTotDisp]
      cases hp : parkSeq f s with
      | none => exact Nat.zero_le B
      | some r =>
        rcases r with ⟨st, pos, disps⟩
        exact totDisp_le_mul hp
    rw [sum_eq_sum_by_val (allMappings n) g B hgb]
    apply sumList_congr; intro v _
    by_cases hv0 : v.val = 0
    · simp [hv0]
    · congr 1
      have hfilt_eq :
          (allMappings n).filter (fun f => decide (g f = v.val)) =
          (allMappings n).filter (fun f =>
            decide (∃ st pos disps, parkSeq f s = some (st, pos, disps) ∧ totDisp disps = v.val)) := by
        congr 1; funext f
        have hiff : g f = v.val ↔ ∃ st pos disps, parkSeq f s = some (st, pos, disps) ∧ totDisp disps = v.val := by
          dsimp only [g, optTotDisp]
          cases hp : parkSeq f s with
          | none =>
            constructor
            · intro h; exact absurd h.symm hv0
            · rintro ⟨_, _, _, hc, _⟩; cases hc
          | some r =>
            rcases r with ⟨st, pos, disps⟩
            constructor
            · intro h; exact ⟨st, pos, disps, rfl, h⟩
            · rintro ⟨_, _, _, hc, h⟩
              simp only [Option.some.injEq, Prod.mk.injEq] at hc
              rcases hc with ⟨rfl, rfl, rfl⟩
              exact h
        by_cases hg : g f = v.val
        · rw [decide_eq_true hg, decide_eq_true (hiff.mp hg)]
        · rw [decide_eq_false hg, decide_eq_false (fun h => hg (hiff.mpr h))]
      rw [hfilt_eq]
  have htree_decomp : treeTotalDispSum n m =
      sumList (fun v : Fin (B + 1) => v.val * treePFCountWithTotDisp n m v.val) (allFin (B + 1)) := by
    unfold treeTotalDispSum treePFCountWithTotDisp treePFCountPred
    have h1 :
        sumList (fun v : Fin (B + 1) => v.val * sumList (fun s : Fin m → Fin n =>
          ((allMappings n).filter (fun T =>
            decide (IsRootedTree T ∧ ∃ st pos disps, parkSeq T s = some (st, pos, disps) ∧ totDisp disps = v.val))).length) (allFuns n m)) (allFin (B + 1)) =
        sumList (fun s : Fin m → Fin n =>
          sumList (fun v : Fin (B + 1) => v.val *
            ((allMappings n).filter (fun T =>
              decide (IsRootedTree T ∧ ∃ st pos disps, parkSeq T s = some (st, pos, disps) ∧ totDisp disps = v.val))).length) (allFin (B + 1))) (allFuns n m) := by
      rw [← sumList_comm]
      apply sumList_congr; intro v _
      rw [← sumList_mul_left]
    rw [h1]
    apply sumList_congr; intro s _
    let g : (Fin n → Fin n) → Nat := fun T =>
      if IsRootedTree T then optTotDisp (parkSeq T s) else 0
    have hgb : ∀ T ∈ allMappings n, g T ≤ B := by
      intro T _
      dsimp only [g, optTotDisp]
      split
      · cases hp : parkSeq T s with
        | none => exact Nat.zero_le B
        | some r =>
          rcases r with ⟨st, pos, disps⟩
          exact totDisp_le_mul hp
      · exact Nat.zero_le B
    rw [sum_eq_sum_by_val (allMappings n) g B hgb]
    apply sumList_congr; intro v _
    by_cases hv0 : v.val = 0
    · simp [hv0]
    · congr 1
      have hfilt_eq :
          (allMappings n).filter (fun T => decide (g T = v.val)) =
          (allMappings n).filter (fun T =>
            decide (IsRootedTree T ∧ ∃ st pos disps, parkSeq T s = some (st, pos, disps) ∧ totDisp disps = v.val)) := by
        congr 1; funext T
        have hiff : g T = v.val ↔
            IsRootedTree T ∧ ∃ st pos disps, parkSeq T s = some (st, pos, disps) ∧ totDisp disps = v.val := by
          dsimp only [g, optTotDisp]
          by_cases hT : IsRootedTree T
          · simp only [hT, ite_true, true_and]
            cases hp : parkSeq T s with
            | none =>
              constructor
              · intro h; exact absurd h.symm hv0
              · rintro ⟨_, _, _, hc, _⟩; cases hc
            | some r =>
              rcases r with ⟨st, pos, disps⟩
              constructor
              · intro h; exact ⟨st, pos, disps, rfl, h⟩
              · rintro ⟨_, _, _, hc, h⟩
                simp only [Option.some.injEq, Prod.mk.injEq] at hc
                rcases hc with ⟨rfl, rfl, rfl⟩
                exact h
          · simp only [hT, ite_false, false_and]
            exact ⟨fun h => absurd h.symm hv0, False.elim⟩
        by_cases hg : g T = v.val
        · rw [decide_eq_true hg, decide_eq_true (hiff.mp hg)]
        · rw [decide_eq_false hg, decide_eq_false (fun h => hg (hiff.mpr h))]
      rw [hfilt_eq]
  rw [hmap_decomp, htree_decomp, ← sumList_mul_left]
  apply sumList_congr
  intro v _
  rw [mapPFCountWithTotDisp_eq_n_mul_treePFCountWithTotDisp hn v.val]
  ac_rfl

/-! ### Section 6: Exact Tree Depth Displacement Formula -/

def depthAux {n : Nat} (T : Fin n → Fin n) : Nat → Fin n → Nat
  | 0, _ => 0
  | k + 1, x => if T x = x then 0 else depthAux T k (T x) + 1

def treeDepth {n : Nat} (T : Fin n → Fin n) (x : Fin n) : Nat :=
  depthAux T n x

theorem depthAux_fixed {n : Nat} (T : Fin n → Fin n) {r : Fin n} (hr : T r = r) :
    ∀ k, depthAux T k r = 0
  | 0 => rfl
  | k + 1 => by simp [depthAux, hr]

theorem iter_fixed_of_le_n {n : Nat} {T : Fin n → Fin n} (hT : IsRootedForest T) (x : Fin n) :
    ∃ d, d < n ∧ T (iter T d x) = iter T d x := by
  -- Consider seq : Fin (n + 1) → Fin n, i ↦ iter T i x.
  -- If iter T d x is fixed for some d < n, done. Otherwise we find a cycle, contradicting IsRootedForest.
  let seq : Fin (n + 1) → Fin n := fun i => iter T i.val x
  rcases pigeonhole_fin seq with ⟨i, j, hij, heq⟩
  have hL : j.val - i.val ≥ 1 := by omega
  have hcyc : iter T (j.val - i.val) (iter T i.val x) = iter T i.val x := by
    rw [← iter_add, Nat.add_sub_cancel' (Nat.le_of_lt hij)]
    exact heq.symm
  -- Since T is a rooted forest, a cycle at iter T i.val x forces it to be fixed!
  have hmul : ∀ q, iter T (q * (j.val - i.val)) (iter T i.val x) = iter T i.val x := by
    intro q
    induction q with
    | zero => simp [iter]
    | succ q ihq => rw [Nat.succ_mul, iter_add, ihq, hcyc]
  have hge : n ≤ n * (j.val - i.val) := Nat.le_mul_of_pos_right n hL
  have h1 := iter_add T n (n * (j.val - i.val) - n) (iter T i.val x)
  rw [Nat.add_sub_cancel' hge, hmul n, iter_fixed T (hT (iter T i.val x)) (n * (j.val - i.val) - n)] at h1
  have hfix : T (iter T i.val x) = iter T i.val x := by
    rw [h1]
    exact hT (iter T i.val x)
  exact ⟨i.val, by have := j.isLt; omega, hfix⟩

theorem depthAux_eq_of_iter_fixed {n : Nat} (T : Fin n → Fin n) :
    ∀ (d k : Nat) (x : Fin n),
      d ≤ k → T (iter T d x) = iter T d x →
      depthAux T k x = depthAux T d x
  | 0, k, x, _, hfix => by
    rw [iter_zero] at hfix
    rw [depthAux_fixed T hfix k]; rfl
  | d + 1, 0, _, hdk, _ => by omega
  | d + 1, k + 1, x, hdk, hfix => by
    simp only [depthAux]
    by_cases hx : T x = x
    · simp [hx]
    · simp only [hx, ite_false]
      rw [iter_succ] at hfix
      have := depthAux_eq_of_iter_fixed T d k (T x) (Nat.le_of_succ_le_succ hdk) hfix
      omega

theorem treeDepth_step {n : Nat} {T : Fin n → Fin n} (hT : IsRootedForest T)
    {x : Fin n} (hx : T x ≠ x) :
    treeDepth T x = treeDepth T (T x) + 1 := by
  rcases iter_fixed_of_le_n hT x with ⟨d, hdn, hfix⟩
  cases d with
  | zero => exact absurd hfix hx
  | succ d =>
    cases n with
    | zero => exact Fin.elim0 x
    | succ m =>
      unfold treeDepth
      rw [iter_succ] at hfix
      have h0 : depthAux T (m + 1) x = depthAux T m (T x) + 1 := by simp [depthAux, hx]
      have h1 := depthAux_eq_of_iter_fixed T d m (T x) (by omega) hfix
      have h2 := depthAux_eq_of_iter_fixed T d (m + 1) (T x) (by omega) hfix
      omega

theorem findSpot_treeDepth {n : Nat} {T : Fin n → Fin n} (hT : IsRootedForest T)
    (occ : Fin n → Bool) :
    ∀ (fuel : Nat) (cur : Fin n) (d : Nat) (used : Fin n → Bool)
      (pos : Fin n) (d' : Nat) (used' : Fin n → Bool),
      findSpot T occ fuel cur d used = some (pos, d', used') →
      d' + treeDepth T pos = d + treeDepth T cur
  | 0, _, _, _, _, _, _, h => by simp [findSpot] at h
  | fuel + 1, cur, d, used, pos, d', used', h => by
    simp only [findSpot] at h
    cases hocc : occ cur
    · simp only [hocc, Bool.not_false, ite_true, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      rfl
    · simp only [hocc, Bool.not_true] at h
      by_cases hfix : T cur = cur
      · simp [hfix] at h
      · simp only [hfix, ite_false] at h
        have ih := findSpot_treeDepth hT occ fuel (T cur) (d + 1) _ pos d' used' h
        have hstep := treeDepth_step hT hfix
        omega

theorem parkPrefix_treeDepth {n m : Nat} {T : Fin n → Fin n} (hT : IsRootedForest T)
    (s : Fin m → Fin n) :
    ∀ (k : Nat) (hk : k ≤ m) (st : ParkState n) (pos : Fin k → Fin n) (disps : Fin k → Nat),
      parkPrefix T s k hk = some (st, pos, disps) →
      ∀ i : Fin k, disps i + treeDepth T (pos i) = treeDepth T (s ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩) := by
  intro k
  induction k with
  | zero => intro _ _ _ _ _ i; exact Fin.elim0 i
  | succ k ih =>
    intro hk st' pos' disps' h i
    simp only [parkPrefix] at h
    cases hp : parkPrefix T s k (Nat.le_of_succ_le hk) with
    | none => rw [hp] at h; cases h
    | some prev =>
      rcases prev with ⟨st, pos, disps⟩
      rw [hp] at h; dsimp only at h
      cases hstep : parkStep T st (s ⟨k, hk⟩) with
      | none => rw [hstep] at h; cases h
      | some res =>
        rcases res with ⟨st1, p, d⟩
        rw [hstep] at h; dsimp only at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨h1, h2, h3⟩
        subst h1; subst h2; subst h3
        simp only [extendFin]
        split
        · rename_i hi
          exact ih (Nat.le_of_succ_le hk) st pos disps hp ⟨i.val, hi⟩
        · rename_i hge
          simp only [parkStep] at hstep
          cases hfs : findSpot T st.occ n (s ⟨k, hk⟩) 0 st.used with
          | none => rw [hfs] at hstep; cases hstep
          | some fsr =>
            rcases fsr with ⟨p1, d1, used'⟩
            rw [hfs] at hstep; dsimp only at hstep
            simp only [Option.some.injEq, Prod.mk.injEq] at hstep
            rcases hstep with ⟨h4, h5, h6⟩
            subst h4; subst h5; subst h6
            have hd := findSpot_treeDepth hT st.occ n (s ⟨k, hk⟩) 0 st.used p1 d1 used' hfs
            have hik : i.val = k := by have := i.isLt; omega
            have hfin : (⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ : Fin m) = ⟨k, hk⟩ := Fin.ext hik
            rw [hfin]
            omega

/-- Exact Tree Depth Total Displacement Formula:
    D(T, s) + ∑_{k} depth_T(π_s(k)) = ∑_{k} depth_T(s_k) -/
theorem totDisp_add_sum_depth_pos_eq_sum_depth_pref {n m : Nat}
    {T : Fin n → Fin n} (hT : IsRootedTree T) {s : Fin m → Fin n}
    {st : ParkState n} {pos : Fin m → Fin n} {disps : Fin m → Nat}
    (h : parkSeq T s = some (st, pos, disps)) :
    totDisp disps + sumList (fun i => treeDepth T (pos i)) (allFin m) =
    sumList (fun i => treeDepth T (s i)) (allFin m) := by
  unfold totDisp
  rw [← sumList_add]
  apply sumList_congr
  intro i _
  exact parkPrefix_treeDepth (isRootedForest_of_tree hT) s m (Nat.le_refl m) st pos disps h i

/-! ### Section 7: Cayley's Formula and Exact Closed-Form Displacement Sums for m = 0, 1, 2 -/

/-- Cayley's Formula for Rooted Labelled Trees (immediate corollary of Pitman's Theorem at F = id) -/
theorem cayley_rooted_trees {n : Nat} (hn : 0 < n) :
    ((allMappings n).filter (fun T => decide (IsRootedTree T))).length = n ^ (n - 1) := by
  let idF : Fin n → Fin n := fun x => x
  have hid_forest : IsRootedForest idF := fun x => by
    have : iter idF n x = x := iter_fixed idF rfl n
    rw [this]
  have hid_roots : (roots idF).length = n := by
    have heq : roots idF = allFin n := by
      unfold roots
      have hfilt : ∀ (l : List (Fin n)), l.filter (fun x => decide (idF x = x)) = l := by
        intro l; induction l with | nil => rfl | cons a t _ => simp [idF]
      exact hfilt (allFin n)
    rw [heq, length_allFin]
  have hpit := count_trees_extending hn hid_forest
  rw [hid_roots] at hpit
  have heq : (allMappings n).filter (fun T => decide (IsRootedTree T)) =
      (allMappings n).filter (fun T => decide (IsRootedTree T ∧ Extends T idF)) := by
    congr 1; funext T
    have hext : Extends T idF := fun v hv => absurd rfl hv
    by_cases hT : IsRootedTree T
    · rw [decide_eq_true hT, decide_eq_true ⟨hT, hext⟩]
    · rw [decide_eq_false hT, decide_eq_false (fun h => hT h.1)]
  rw [heq, hpit]

theorem treeTotalDispSum_zero (n : Nat) : treeTotalDispSum n 0 = 0 := by
  unfold treeTotalDispSum
  refine (sumList_congr fun s _ => ?_).trans (by rw [sumList_const, Nat.mul_zero])
  refine (sumList_congr fun T _ => ?_).trans (by rw [sumList_const, Nat.mul_zero])
  split
  · simp [optTotDisp, parkSeq, parkPrefix, totDisp, allFin, sumList]
  · rfl

theorem mapTotalDispSum_zero {n : Nat} (hn : 0 < n) : mapTotalDispSum n 0 = 0 := by
  rw [mapTotalDispSum_eq_n_mul_treeTotalDispSum hn, treeTotalDispSum_zero, Nat.mul_zero]

theorem treeTotalDispSum_one {n : Nat} (hn : 0 < n) : treeTotalDispSum n 1 = 0 := by
  unfold treeTotalDispSum
  refine (sumList_congr fun s _ => ?_).trans (by rw [sumList_const, Nat.mul_zero])
  refine (sumList_congr fun T _ => ?_).trans (by rw [sumList_const, Nat.mul_zero])
  split
  · cases n with
    | zero => omega
    | succ m =>
      simp [optTotDisp, parkSeq, parkPrefix, parkStep, findSpot, totDisp, allFin, sumList, extendFin]
  · rfl

theorem mapTotalDispSum_one {n : Nat} (hn : 0 < n) : mapTotalDispSum n 1 = 0 := by
  rw [mapTotalDispSum_eq_n_mul_treeTotalDispSum hn, treeTotalDispSum_one hn, Nat.mul_zero]

theorem parkSeq_two_eval {n : Nat} (hn : 0 < n) (T : Fin n → Fin n) (_hT : IsRootedTree T)
    (s : Fin 2 → Fin n) :
    optTotDisp (parkSeq T s) =
    if s ⟨1, by omega⟩ = s ⟨0, by omega⟩ ∧ T (s ⟨0, by omega⟩) ≠ s ⟨0, by omega⟩ then 1 else 0 := by
  cases n with
  | zero => omega
  | succ m =>
    let a := s ⟨0, by omega⟩
    let b := s ⟨1, by omega⟩
    have hstep0 : parkPrefix T s 1 (by omega) =
        some (⟨fun v => decide (v = a), fun _ => false⟩,
              extendFin a (fun i => Fin.elim0 i),
              extendFin 0 (fun i => Fin.elim0 i)) := by
      unfold parkPrefix
      dsimp only
      unfold parkStep findSpot
      rfl
    have hpark2 : parkSeq T s =
        match parkStep T ⟨fun v => decide (v = a), fun _ => false⟩ b with
        | none => none
        | some (st', p, d) =>
          some (st', extendFin p (extendFin a (fun i => Fin.elim0 i)),
                extendFin d (extendFin 0 (fun i => Fin.elim0 i))) := by
      rw [parkSeq, parkPrefix.eq_2, hstep0]
      dsimp only
      cases parkStep T ⟨fun v => decide (v = a), fun _ => false⟩ b <;> rfl
    rw [hpark2]
    by_cases hba : b = a
    · rw [hba]
      by_cases hfix : T a = a
      · have hnone : parkStep T ⟨fun v => decide (v = a), fun _ => false⟩ a = none := by
          simp [parkStep, findSpot, hfix]
        rw [hnone]
        dsimp only [optTotDisp]
        have hnot : ¬ (s ⟨1, by omega⟩ = s ⟨0, by omega⟩ ∧ T (s ⟨0, by omega⟩) ≠ s ⟨0, by omega⟩) :=
          fun ⟨_, hne⟩ => hne hfix
        simp only [hnot, ite_false]
      · cases m with
        | zero =>
          exfalso; apply hfix; apply Fin.ext; have h1 := (T a).isLt; have h2 := a.isLt; omega
        | succ m' =>
          have hfs : findSpot T (fun v => decide (v = a)) (m' + 2) a 0 (fun _ => false) =
              some (T a, 1, fun v => false || decide (v = a)) := by
            simp [findSpot, hfix]
          have hstep1 : parkStep T ⟨fun v => decide (v = a), fun _ => false⟩ a =
              some (⟨fun v => decide (v = a) || decide (v = T a), fun v => false || decide (v = a)⟩, T a, 1) := by
            simp [parkStep, hfs]
          rw [hstep1]
          dsimp only [optTotDisp]
          have htot : totDisp (extendFin 1 (extendFin 0 (fun i => Fin.elim0 i))) = 1 := by
            simp [totDisp, allFin, sumList, extendFin]
          rw [htot]
          have hcond : s ⟨1, by omega⟩ = s ⟨0, by omega⟩ ∧ T (s ⟨0, by omega⟩) ≠ s ⟨0, by omega⟩ :=
            ⟨hba, hfix⟩
          split
          · rfl
          · rename_i hneg; exact absurd hcond hneg
    · have hne_ba : decide (b = a) = false := decide_eq_false hba
      have hfs : findSpot T (fun v => decide (v = a)) (m + 1) b 0 (fun _ => false) =
          some (b, 0, fun _ => false) := by
        simp [findSpot, hne_ba]
      have hstep1 : parkStep T ⟨fun v => decide (v = a), fun _ => false⟩ b =
          some (⟨fun v => decide (v = a) || decide (v = b), fun _ => false⟩, b, 0) := by
        simp [parkStep, hfs]
      rw [hstep1]
      dsimp only [optTotDisp]
      have htot : totDisp (extendFin 0 (extendFin 0 (fun i => Fin.elim0 i))) = 0 := by
        simp [totDisp, allFin, sumList, extendFin]
      rw [htot]
      have hnot : ¬ (s ⟨1, by omega⟩ = s ⟨0, by omega⟩ ∧ T (s ⟨0, by omega⟩) ≠ s ⟨0, by omega⟩) :=
        fun ⟨heq, _⟩ => hba heq
      simp only [hnot, ite_false]

/-- Exact Closed-Form Total Displacement Sum for m = 2 on Rooted Trees:
    D^{tree}_{n, 2} = (n - 1) * n^(n - 1) -/
theorem treeTotalDispSum_two {n : Nat} (hn : 0 < n) :
    treeTotalDispSum n 2 = (n - 1) * n ^ (n - 1) := by
  unfold treeTotalDispSum
  rw [sumList_comm]
  have hfactor : sumList (fun T => if IsRootedTree T then n - 1 else 0) (allMappings n) =
      (n - 1) * ((allMappings n).filter (fun T => decide (IsRootedTree T))).length := by
    rw [length_filter_eq_sumList, ← sumList_mul_left]
    apply sumList_congr; intro T _
    by_cases hT : IsRootedTree T <;> simp [hT]
  refine (sumList_congr fun T _ => ?_).trans (by rw [hfactor, cayley_rooted_trees hn])
  by_cases hT : IsRootedTree T
  · simp only [hT, ite_true]
    refine (sumList_congr (l := allFuns n 2) fun s _ => parkSeq_two_eval hn T hT s).trans ?_
    simp only [allFuns, sumList_flatMap, sumList_map, sumList_cons, sumList_nil, Nat.add_zero]
    have heval : ∀ (b a : Fin n),
        (if extendFin b (extendFin a (fun x => Fin.elim0 x)) ⟨1, by omega⟩ =
            extendFin b (extendFin a (fun x => Fin.elim0 x)) ⟨0, by omega⟩ ∧
            T (extendFin b (extendFin a (fun x => Fin.elim0 x)) ⟨0, by omega⟩) ≠
            extendFin b (extendFin a (fun x => Fin.elim0 x)) ⟨0, by omega⟩
         then 1 else 0) =
        if b = a ∧ T a ≠ a then 1 else 0 := by
      intro b a
      simp [extendFin]
    have hstep : sumList (fun b => sumList (fun a =>
        if extendFin b (extendFin a (fun x => Fin.elim0 x)) ⟨1, by omega⟩ =
            extendFin b (extendFin a (fun x => Fin.elim0 x)) ⟨0, by omega⟩ ∧
            T (extendFin b (extendFin a (fun x => Fin.elim0 x)) ⟨0, by omega⟩) ≠
            extendFin b (extendFin a (fun x => Fin.elim0 x)) ⟨0, by omega⟩
        then 1 else 0) (allFin n)) (allFin n) =
        sumList (fun b => sumList (fun a => if b = a ∧ T a ≠ a then 1 else 0) (allFin n)) (allFin n) := by
      apply sumList_congr; intro b _
      apply sumList_congr; intro a _
      exact heval b a
    rw [hstep, sumList_comm]
    have hcount_b : ∀ a ∈ allFin n,
        sumList (fun b => if b = a ∧ T a ≠ a then 1 else 0) (allFin n) =
        if T a ≠ a then 1 else 0 := by
      intro a _
      by_cases hTa : T a ≠ a
      · rw [show (if T a ≠ a then 1 else 0) = 1 from by simp [hTa]]
        have hcb : ∀ b ∈ allFin n, (if b = a ∧ T a ≠ a then 1 else 0) = if b = a then 1 else 0 :=
          fun b _ => by simp [hTa]
        rw [sumList_congr hcb, sumList_ite_eq (fun b => b = a)]
        refine length_eq_of_nodup_equiv (nodup_filter _ (nodup_allFin n)) (nodup_singleton a) ?_
        intro b; simp [mem_allFin]
      · rw [show (if T a ≠ a then 1 else 0) = 0 from by simp [hTa]]
        have hcb : ∀ b ∈ allFin n, (if b = a ∧ T a ≠ a then 1 else 0) = 0 :=
          fun b _ => by simp [hTa]
        rw [sumList_congr hcb, sumList_const, Nat.mul_zero]
    rw [sumList_congr hcount_b, sumList_ite_eq (fun a => T a ≠ a)]
    rcases hT with ⟨r0, hTr0⟩
    have heq_ne : (allFin n).filter (fun a => decide (T a ≠ a)) =
        (allFin n).filter (fun a => decide (a ≠ r0)) := by
      congr 1; funext a
      have hiff : T a ≠ a ↔ a ≠ r0 :=
        ⟨fun hne hEq => hne (hEq ▸ tree_root_fixed hTr0),
         fun hne hfix => hne (tree_root_unique hTr0 hfix)⟩
      by_cases ha : a ≠ r0
      · rw [decide_eq_true (hiff.mpr ha), decide_eq_true ha]
      · rw [decide_eq_false (fun h => ha (hiff.mp h)), decide_eq_false ha]
    rw [heq_ne]
    have hlen := length_filter_ne_of_mem (nodup_allFin n) (mem_allFin r0)
    rw [length_allFin] at hlen
    omega
  · simp only [hT, ite_false]
    rw [sumList_const, Nat.mul_zero]

/-- Exact Closed-Form Total Displacement Sum for m = 2 on Mappings:
    D^{map}_{n, 2} = (n - 1) * n^n -/
theorem mapTotalDispSum_two {n : Nat} (hn : 0 < n) :
    mapTotalDispSum n 2 = (n - 1) * n ^ n := by
  rw [mapTotalDispSum_eq_n_mul_treeTotalDispSum hn, treeTotalDispSum_two hn]
  have hpow : n * ((n - 1) * n ^ (n - 1)) = (n - 1) * (n ^ (n - 1) * n) := by ac_rfl
  rw [hpow, ← Nat.pow_succ]
  have h1 : (n - 1).succ = n := by omega
  rw [h1]

/-! ### Section 8: Exact Algebraic Kernel-Method Elimination for the q-Catalytic Total Displacement EGF -/

/-- Algebraic Kernel-Method Theorem (over ℤ, hence over any commutative ring / formal power series ring):
    From the q-catalytic equation y B(y;q) = z exp(w y + B(q y;q)) - z e^{B_0}(1 - y)
    evaluated at the kernel root Y = z exp(w Y + B(Y)), its 0th, 1st, 2nd y-derivatives and
    its q-derivative at q = 1 yield:
      (1) E_0 = Y (1 - w Y),
      (2) B_Y = Y (1 + w - w Y),
      (3) Y B_{yY}^2 + 2 (w Y - 1) B_{yY} + w^2 Y = 0,
      (4) Y * ((1 - w Y)(1 - Y) D_0 - Y B_{yY}) = 0,
    so X = (1 - w Y)(1 - Y) D_0 satisfies X^2 + 2(w Y - 1) X + w^2 Y^2 = 0,
    whose unique power series root is X = 1 - w Y - √(1 - 2 w Y). -/
theorem kernel_method_algebraic_elimination
    (Y w B_Y B_yY D_0 E_0 : Int)
    (h0 : Y * B_Y = Y - E_0 * (1 - Y))
    (h1 : B_Y = w * Y + E_0)
    (h2 : 2 * B_yY = Y * (w + B_yY) * (w + B_yY))
    (hq : E_0 * (1 - Y) * D_0 = Y * Y * B_yY) :
    E_0 = Y * (1 - w * Y) ∧
    B_Y = Y * (1 + w - w * Y) ∧
    Y * B_yY * B_yY + 2 * (w * Y - 1) * B_yY + w * w * Y = 0 ∧
    Y * ((1 - w * Y) * (1 - Y) * D_0 - Y * B_yY) = 0 ∧
    (Y * B_yY) * (Y * B_yY) + 2 * (w * Y - 1) * (Y * B_yY) + (w * Y) * (w * Y) = 0 := by
  have hE0 : E_0 = Y * (1 - w * Y) := by
    have hsub : Y * (w * Y + E_0) = Y - E_0 * (1 - Y) := h1 ▸ h0
    have hlin : E_0 = Y - w * Y * Y := by
      have : Y * (w * Y + E_0) + E_0 * (1 - Y) = Y := by omega
      have hexp : Y * (w * Y + E_0) + E_0 * (1 - Y) = w * Y * Y + E_0 := by
        rw [Int.mul_add, Int.mul_sub, Int.mul_one]
        have hcomm : Y * (w * Y) = w * Y * Y := by ac_rfl
        have hcomm2 : E_0 * Y = Y * E_0 := by ac_rfl
        rw [hcomm, hcomm2]
        omega
      omega
    rw [hlin, Int.mul_sub, Int.mul_one]
    have : w * Y * Y = Y * (w * Y) := by ac_rfl
    omega
  have hBY : B_Y = Y * (1 + w - w * Y) := by
    rw [h1, hE0]
    have hL : w * Y + Y * (1 - w * Y) = Y + w * Y - Y * (w * Y) := by
      rw [Int.mul_sub, Int.mul_one]; omega
    have hR : Y * (1 + w - w * Y) = Y + w * Y - Y * (w * Y) := by
      rw [Int.mul_sub, Int.mul_add, Int.mul_one]
      have : Y * w = w * Y := by ac_rfl
      omega
    rw [hL, hR]
  have hquad : Y * B_yY * B_yY + 2 * (w * Y - 1) * B_yY + w * w * Y = 0 := by
    have hexp : Y * (w + B_yY) * (w + B_yY) =
        Y * B_yY * B_yY + 2 * (w * Y) * B_yY + w * w * Y := by
      rw [Int.mul_add Y w B_yY, Int.add_mul, Int.mul_add, Int.mul_add]
      have t1 : Y * w * w = w * w * Y := by ac_rfl
      have t2 : Y * w * B_yY = w * Y * B_yY := by ac_rfl
      have t3 : Y * B_yY * w = w * Y * B_yY := by ac_rfl
      have t4 : 2 * (w * Y) * B_yY = w * Y * B_yY + w * Y * B_yY := by
        have : (2 : Int) * (w * Y) = w * Y + w * Y := by omega
        rw [this, Int.add_mul]
      rw [t1, t2, t3, t4]
      omega
    have h2' : 2 * (w * Y - 1) * B_yY = 2 * (w * Y) * B_yY - 2 * B_yY := by
      rw [Int.mul_sub, Int.mul_one, Int.sub_mul]
    omega
  have hD0 : Y * ((1 - w * Y) * (1 - Y) * D_0 - Y * B_yY) = 0 := by
    rw [hE0] at hq
    rw [Int.mul_sub]
    have h1' : Y * ((1 - w * Y) * (1 - Y) * D_0) = Y * (1 - w * Y) * (1 - Y) * D_0 := by ac_rfl
    have h2' : Y * (Y * B_yY) = Y * Y * B_yY := by ac_rfl
    rw [h1', h2', hq]
    omega
  have hXquad : (Y * B_yY) * (Y * B_yY) + 2 * (w * Y - 1) * (Y * B_yY) + (w * Y) * (w * Y) = 0 := by
    have hmul : Y * (Y * B_yY * B_yY + 2 * (w * Y - 1) * B_yY + w * w * Y) = 0 := by
      rw [hquad, Int.mul_zero]
    have hexp : Y * (Y * B_yY * B_yY + 2 * (w * Y - 1) * B_yY + w * w * Y) =
        (Y * B_yY) * (Y * B_yY) + 2 * (w * Y - 1) * (Y * B_yY) + (w * Y) * (w * Y) := by
      rw [Int.mul_add, Int.mul_add]
      have a1 : Y * (Y * B_yY * B_yY) = (Y * B_yY) * (Y * B_yY) := by ac_rfl
      have a2 : Y * (2 * (w * Y - 1) * B_yY) = 2 * (w * Y - 1) * (Y * B_yY) := by ac_rfl
      have a3 : Y * (w * w * Y) = (w * Y) * (w * Y) := by ac_rfl
      rw [a1, a2, a3]
    omega
  exact ⟨hE0, hBY, hquad, hD0, hXquad⟩

end

end ParkingDisplacement

#print axioms ParkingDisplacement.count_mappings_extending
#print axioms ParkingDisplacement.count_trees_extending
#print axioms ParkingDisplacement.count_mappings_eq_n_mul_trees_extending
#print axioms ParkingDisplacement.usedForest_isRootedForest
#print axioms ParkingDisplacement.mapPFCountPred_eq_n_mul_treePFCountPred
#print axioms ParkingDisplacement.mapPFCountWithDisp_eq_n_mul_treePFCountWithDisp
#print axioms ParkingDisplacement.mapPFCountWithTotDisp_eq_n_mul_treePFCountWithTotDisp
#print axioms ParkingDisplacement.mapTotalDispSum_eq_n_mul_treeTotalDispSum
#print axioms ParkingDisplacement.mapPFCount_eq_n_mul_treePFCount
#print axioms ParkingDisplacement.totDisp_add_sum_depth_pos_eq_sum_depth_pref
#print axioms ParkingDisplacement.cayley_rooted_trees
#print axioms ParkingDisplacement.treeTotalDispSum_two
#print axioms ParkingDisplacement.mapTotalDispSum_two
#print axioms ParkingDisplacement.kernel_method_algebraic_elimination



