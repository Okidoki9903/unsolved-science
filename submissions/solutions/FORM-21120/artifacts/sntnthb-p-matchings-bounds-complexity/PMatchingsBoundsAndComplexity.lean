/-
  FORM-21120: P-Matchings in Graphs (arXiv:1805.03334)
  Resolution of:
    - Part I (Open Question OP-1): Sharp upper bounds on β_i(G), β_b(G) and
      sharp lower bounds on β_i^-(G), β_b^-(G) for independent and bipartite
      matchings (Definitions 4.3 and 4.4 of Fenstermacher-Ganguly-Hedetniemi-Laskar, 2018),
      with infinite tightness and separation families.
    - Part II (Open Question OP-5): Exact polynomial-time Karp reductions from
      Maximum Independent Set to β_i, β_b, β_cn, and β_on (Definitions 4.3-4.8).

  Pure Lean 4 (v4.36.0), Init-only (zero external imports), zero custom axioms.
-/

namespace PMatchings

/-! ## Section 1: Core Definitions -/

structure SimpleGraph (V : Type) where
  adj : V → V → Prop
  symm : ∀ u v, adj u v → adj v u
  loopless : ∀ u, ¬ adj u u

def IsIndepSet {V : Type} (G : SimpleGraph V) (S : List V) : Prop :=
  S.Nodup ∧ ∀ u ∈ S, ∀ v ∈ S, ¬ G.adj u v

def IsClique {V : Type} (G : SimpleGraph V) (K : List V) : Prop :=
  K.Nodup ∧ ∀ u ∈ K, ∀ v ∈ K, u ≠ v → G.adj u v

def verts {V : Type} (M : List (V × V)) : List V :=
  M.flatMap (fun e => [e.1, e.2])

def IsMatching {V : Type} (G : SimpleGraph V) (M : List (V × V)) : Prop :=
  (∀ e ∈ M, G.adj e.1 e.2) ∧ (verts M).Nodup

def IsInducedMatching {V : Type} (G : SimpleGraph V) (M : List (V × V)) : Prop :=
  IsMatching G M ∧
  ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ →
    ¬ G.adj e₁.1 e₂.1 ∧ ¬ G.adj e₁.1 e₂.2 ∧ ¬ G.adj e₁.2 e₂.1 ∧ ¬ G.adj e₁.2 e₂.2

/-- Definition 4.3 (arXiv:1805.03334): A matching M is independent if it has an
    orientation (X, Y) such that X is an independent set. -/
def IsIndepMatching {V : Type} (G : SimpleGraph V) (M : List (V × V)) : Prop :=
  IsMatching G M ∧
  ∃ X : V → Prop,
    (∀ e ∈ M, (X e.1 ∧ ¬ X e.2) ∨ (X e.2 ∧ ¬ X e.1)) ∧
    (∀ u ∈ verts M, ∀ v ∈ verts M, X u → X v → ¬ G.adj u v)

/-- Definition 4.4 (arXiv:1805.03334): A matching M is bipartite if it has an
    orientation (X, Y) such that both X and Y are independent sets. -/
def IsBipMatching {V : Type} (G : SimpleGraph V) (M : List (V × V)) : Prop :=
  IsMatching G M ∧
  ∃ X : V → Prop,
    (∀ e ∈ M, (X e.1 ∧ ¬ X e.2) ∨ (X e.2 ∧ ¬ X e.1)) ∧
    (∀ u ∈ verts M, ∀ v ∈ verts M, X u → X v → ¬ G.adj u v) ∧
    (∀ u ∈ verts M, ∀ v ∈ verts M, ¬ X u → ¬ X v → ¬ G.adj u v)

def IsMaximalIndepMatching {V : Type} (G : SimpleGraph V) (M : List (V × V)) : Prop :=
  IsIndepMatching G M ∧ ∀ e : V × V, ¬ IsIndepMatching G (e :: M)

def IsMaximalBipMatching {V : Type} (G : SimpleGraph V) (M : List (V × V)) : Prop :=
  IsBipMatching G M ∧ ∀ e : V × V, ¬ IsBipMatching G (e :: M)

/-- Definition 4.6 (arXiv:1805.03334): Open neighborhood adjacency of edges. -/
def OnbrAdj {V : Type} (G : SimpleGraph V) (e₁ e₂ : V × V) : Prop :=
  ∃ w : V, G.adj w e₁.1 ∧ G.adj w e₁.2 ∧ G.adj w e₂.1 ∧ G.adj w e₂.2

/-- Definition 4.5 (arXiv:1805.03334): Closed neighborhood adjacency of edges. -/
def CnbrAdj {V : Type} (G : SimpleGraph V) (e₁ e₂ : V × V) : Prop :=
  ∃ w : V,
    (w = e₁.1 ∨ G.adj w e₁.1) ∧ (w = e₁.2 ∨ G.adj w e₁.2) ∧
    (w = e₂.1 ∨ G.adj w e₂.1) ∧ (w = e₂.2 ∨ G.adj w e₂.2)

/-- Definition 4.7 (arXiv:1805.03334): onbr matching. -/
def IsOnbrMatching {V : Type} (G : SimpleGraph V) (M : List (V × V)) : Prop :=
  IsMatching G M ∧ ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ¬ OnbrAdj G e₁ e₂

/-- Definition 4.8 (arXiv:1805.03334): cnbr matching. -/
def IsCnbrMatching {V : Type} (G : SimpleGraph V) (M : List (V × V)) : Prop :=
  IsMatching G M ∧ ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ¬ CnbrAdj G e₁ e₂

/-- Decision predicates for independence number and P-matching numbers. -/
def HasIndepSet {V : Type} (G : SimpleGraph V) (k : Nat) : Prop :=
  ∃ S : List V, IsIndepSet G S ∧ S.length = k

def HasIndepMatching {V : Type} (G : SimpleGraph V) (k : Nat) : Prop :=
  ∃ M : List (V × V), IsIndepMatching G M ∧ M.length = k

def HasBipMatching {V : Type} (G : SimpleGraph V) (k : Nat) : Prop :=
  ∃ M : List (V × V), IsBipMatching G M ∧ M.length = k

def HasOnbrMatching {V : Type} (G : SimpleGraph V) (k : Nat) : Prop :=
  ∃ M : List (V × V), IsOnbrMatching G M ∧ M.length = k

def HasCnbrMatching {V : Type} (G : SimpleGraph V) (k : Nat) : Prop :=
  ∃ M : List (V × V), IsCnbrMatching G M ∧ M.length = k

/-- Upper bound predicate: β₀(G) ≤ b. -/
def Beta0Le {V : Type} (G : SimpleGraph V) (b : Nat) : Prop :=
  ∀ S : List V, IsIndepSet G S → S.length ≤ b

/-! ## Section 2: List, Nodup, and Counting Helpers -/

theorem verts_nil {V : Type} : verts ([] : List (V × V)) = [] := rfl

theorem verts_cons {V : Type} (e : V × V) (M : List (V × V)) :
    verts (e :: M) = e.1 :: e.2 :: verts M := rfl

theorem verts_length {V : Type} (M : List (V × V)) :
    (verts M).length = 2 * M.length := by
  induction M with
  | nil => rfl
  | cons e tl ih =>
    rw [verts_cons, List.length_cons, List.length_cons, List.length_cons, ih]
    omega

theorem mem_verts_iff {V : Type} {M : List (V × V)} {v : V} :
    v ∈ verts M ↔ ∃ e ∈ M, v = e.1 ∨ v = e.2 := by
  induction M with
  | nil => simp [verts]
  | cons e tl ih =>
    rw [verts_cons, List.mem_cons, List.mem_cons, ih]
    constructor
    · intro h
      rcases h with rfl | rfl | ⟨e', he', hv⟩
      · exact ⟨e, List.mem_cons_self, Or.inl rfl⟩
      · exact ⟨e, List.mem_cons_self, Or.inr rfl⟩
      · exact ⟨e', List.mem_cons_of_mem e he', hv⟩
    · rintro ⟨e', he', hv⟩
      rcases List.mem_cons.mp he' with rfl | he'
      · rcases hv with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨e', he', hv⟩)

theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ (l₁ l₂ : List α), l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length := by
  intro l₁
  induction l₁ with
  | nil => intro _ _ _; simp
  | cons a tl ih =>
    intro l₂ hnd hsub
    have ha : a ∈ l₂ := hsub a List.mem_cons_self
    have hnd_pair := List.nodup_cons.mp hnd
    have hnot : a ∉ tl := hnd_pair.1
    have hnd_tl : tl.Nodup := hnd_pair.2
    have hsub' : ∀ x ∈ tl, x ∈ l₂.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => hnot (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
    have hle := ih (l₂.erase a) hnd_tl hsub'
    have herase : (l₂.erase a).length + 1 = l₂.length := by
      rw [List.length_erase_of_mem ha]
      have hpos : 0 < l₂.length := List.length_pos_of_mem ha
      omega
    simp only [List.length_cons]
    omega

theorem nodup_append_of_disjoint {α : Type} {l₁ l₂ : List α}
    (h₁ : l₁.Nodup) (h₂ : l₂.Nodup) (hdisj : ∀ x ∈ l₁, x ∉ l₂) :
    (l₁ ++ l₂).Nodup := by
  rw [List.nodup_append]
  exact ⟨h₁, h₂, fun a ha b hb hab => hdisj a ha (hab ▸ hb)⟩

theorem nodup_filter {α : Type} (p : α → Bool) {l : List α} (h : l.Nodup) :
    (l.filter p).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a tl ih =>
    have h1 := List.nodup_cons.mp h
    cases hp : p a
    · simp [hp, ih h1.2]
    · simp only [List.filter_cons, hp, ↓reduceIte, List.nodup_cons]
      exact ⟨fun hmem => h1.1 (List.mem_filter.mp hmem).1, ih h1.2⟩

theorem length_filter_add_not {α : Type} (p : α → Bool) (l : List α) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    cases hpa : p a <;> simp [hpa] <;> omega

theorem fin_list_nodup (n : Nat) : (List.finRange n).Nodup :=
  List.nodup_finRange n

theorem mem_finRange_all {n : Nat} (v : Fin n) : v ∈ List.finRange n :=
  List.mem_finRange v

theorem nodup_length_le_fin {n : Nat} (l : List (Fin n)) (hnd : l.Nodup) :
    l.length ≤ n := by
  have h := nodup_length_le_of_subset l (List.finRange n) hnd (fun x _ => mem_finRange_all x)
  simpa [List.length_finRange] using h

theorem filter_length_le_of_imp {α : Type} (p q : α → Bool) (l : List α)
    (h : ∀ x ∈ l, p x = true → q x = true) :
    (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    have ihtl := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    cases hpa : p a
    · cases hqa : q a <;> simp [hpa, hqa] <;> omega
    · have hqa : q a = true := h a List.mem_cons_self hpa
      simp [hpa, hqa]
      omega

theorem sum_map_le {α : Type} (f g : α → Nat) (l : List α) (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    have ha := h a List.mem_cons_self
    have ihtl := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    simp only [List.map_cons, List.sum_cons]
    omega

theorem sum_map_const {α : Type} (c : Nat) (l : List α) :
    (l.map (fun _ => c)).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.add_mul, Nat.one_mul]
    omega

/-- Double counting on lists: sum over x ∈ A of |{y ∈ B | R x y}| equals
    sum over y ∈ B of |{x ∈ A | R x y}|. -/
theorem double_count {α β : Type} (R : α → β → Bool) (A : List α) (B : List β) :
    (A.map (fun x => (B.filter (fun y => R x y)).length)).sum =
    (B.map (fun y => (A.filter (fun x => R x y)).length)).sum := by
  induction A with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    symm
    have : (B.map (fun y => (List.filter (fun x => R x y) ([] : List α)).length)) =
           B.map (fun _ => 0) := by rfl
    rw [this, sum_map_const]
    simp
  | cons a tl iha =>
    simp only [List.map_cons, List.sum_cons, iha]
    clear iha
    induction B with
    | nil => simp
    | cons b tlb ihb =>
      cases hr : R a b <;> simp [hr] <;> omega

theorem length_le_sum_of_exists {α β : Type} (R : α → β → Bool) (A : List α) (B : List β)
    (h : ∀ y ∈ B, ∃ x ∈ A, R x y = true) :
    B.length ≤ (A.map (fun x => (B.filter (fun y => R x y)).length)).sum := by
  rw [double_count R A B]
  have h1 : ∀ y ∈ B, 1 ≤ (A.filter (fun x => R x y)).length := by
    intro y hy
    rcases h y hy with ⟨x, hxA, hR⟩
    have hmem : x ∈ A.filter (fun x => R x y) := List.mem_filter.mpr ⟨hxA, hR⟩
    exact List.length_pos_of_mem hmem
  have h2 := sum_map_le (fun _ => 1) (fun y => (A.filter (fun x => R x y)).length) B h1
  simpa [sum_map_const] using h2

/-! ## Section 3: Hierarchy and Sharp Upper Bounds (OP-1) -/

theorem induced_implies_bip {V : Type} (G : SimpleGraph V) (M : List (V × V))
    (h : IsInducedMatching G M) : IsBipMatching G M := by
  refine ⟨h.1, fun v => ∃ e ∈ M, v = e.1, ?_, ?_, ?_⟩
  · intro e he
    left
    refine ⟨⟨e, he, rfl⟩, ?_⟩
    rintro ⟨e', he', heq⟩
    have hmatch := h.1
    clear h
    induction M with
    | nil => cases he
    | cons a tl ih =>
      have hnd := hmatch.2
      rw [verts_cons] at hnd
      have h1 := List.nodup_cons.mp hnd
      have h2 := List.nodup_cons.mp h1.2
      rcases List.mem_cons.mp he with rfl | hetl
      · rcases List.mem_cons.mp he' with rfl | he'tl
        · exact G.loopless e'.1 (heq ▸ hmatch.1 e' List.mem_cons_self)
        · apply h2.1
          rw [heq]
          exact mem_verts_iff.mpr ⟨e', he'tl, Or.inl rfl⟩
      · rcases List.mem_cons.mp he' with rfl | he'tl
        · apply h1.1
          rw [← heq]
          exact List.mem_cons_of_mem e'.2 (mem_verts_iff.mpr ⟨e, hetl, Or.inr rfl⟩)
        · exact ih hetl he'tl ⟨fun x hx => hmatch.1 x (List.mem_cons_of_mem a hx), h2.2⟩
  · intro u _ v _ ⟨e₁, he₁, hu⟩ ⟨e₂, he₂, hv⟩ hadj
    subst hu; subst hv
    by_cases hsame : e₁ = e₂
    · subst hsame; exact G.loopless e₁.1 hadj
    · exact (h.2 e₁ he₁ e₂ he₂ hsame).1 hadj
  · intro u hu v hv hnu hnv hadj
    rcases mem_verts_iff.mp hu with ⟨e₁, he₁, hu₁ | hu₂⟩
    · exact hnu ⟨e₁, he₁, hu₁⟩
    · rcases mem_verts_iff.mp hv with ⟨e₂, he₂, hv₁ | hv₂⟩
      · exact hnv ⟨e₂, he₂, hv₁⟩
      · subst hu₂; subst hv₂
        by_cases hsame : e₁ = e₂
        · subst hsame; exact G.loopless e₁.2 hadj
        · exact (h.2 e₁ he₁ e₂ he₂ hsame).2.2.2 hadj

theorem bip_implies_indep {V : Type} (G : SimpleGraph V) (M : List (V × V))
    (h : IsBipMatching G M) : IsIndepMatching G M := by
  rcases h with ⟨hm, X, hpart, hindX, _⟩
  exact ⟨hm, X, hpart, hindX⟩

theorem indep_implies_matching {V : Type} (G : SimpleGraph V) (M : List (V × V))
    (h : IsIndepMatching G M) : IsMatching G M :=
  h.1

theorem cnbr_implies_onbr {V : Type} (G : SimpleGraph V) (M : List (V × V))
    (h : IsCnbrMatching G M) : IsOnbrMatching G M := by
  refine ⟨h.1, fun e₁ he₁ e₂ he₂ hne hon => h.2 e₁ he₁ e₂ he₂ hne ?_⟩
  rcases hon with ⟨w, h1, h2, h3, h4⟩
  exact ⟨w, Or.inr h1, Or.inr h2, Or.inr h3, Or.inr h4⟩

/-- Exact characterization: M is a bipartite matching iff ⟨M⟩ is 2-colorable. -/
theorem bip_matching_iff_two_colorable {V : Type} (G : SimpleGraph V) (M : List (V × V)) :
    IsBipMatching G M ↔
      IsMatching G M ∧
      ∃ c : V → Bool, ∀ u ∈ verts M, ∀ v ∈ verts M, G.adj u v → c u ≠ c v := by
  classical
  constructor
  · rintro ⟨hm, X, _, hindX, hindY⟩
    refine ⟨hm, fun v => decide (X v), ?_⟩
    intro u hu v hv hadj heq
    dsimp only at heq
    by_cases hXu : X u
    · have hXv : X v := by
        have : decide (X v) = true := by rw [← heq]; simp [hXu]
        exact of_decide_eq_true this
      exact hindX u hu v hv hXu hXv hadj
    · have hXv : ¬ X v := by
        have : decide (X v) = false := by rw [← heq]; simp [hXu]
        exact of_decide_eq_false this
      exact hindY u hu v hv hXu hXv hadj
  · rintro ⟨hm, c, hc⟩
    refine ⟨hm, fun v => c v = true, ?_, ?_, ?_⟩
    · intro e he
      have hadj := hm.1 e he
      have h1 : e.1 ∈ verts M := mem_verts_iff.mpr ⟨e, he, Or.inl rfl⟩
      have h2 : e.2 ∈ verts M := mem_verts_iff.mpr ⟨e, he, Or.inr rfl⟩
      have hne := hc e.1 h1 e.2 h2 hadj
      cases hc1 : c e.1 <;> cases hc2 : c e.2
      · exact absurd (hc1.trans hc2.symm) hne
      · exact Or.inr ⟨hc2, by simp [hc1]⟩
      · exact Or.inl ⟨hc1, by simp [hc2]⟩
      · exact absurd (hc1.trans hc2.symm) hne
    · intro u hu v hv hcu hcv hadj
      exact hc u hu v hv hadj (hcu.trans hcv.symm)
    · intro u hu v hv hcu hcv hadj
      have h1 : c u = false := by cases h : c u <;> simp_all
      have h2 : c v = false := by cases h : c v <;> simp_all
      exact hc u hu v hv hadj (h1.trans h2.symm)

/-- Extract the independent side X of an independent matching as a Nodup list of length |M|. -/
noncomputable def pickSide {V : Type} (X : V → Prop) [DecidablePred X] : List (V × V) → List V
  | [] => []
  | e :: tl => (if X e.1 then e.1 else e.2) :: pickSide X tl

theorem pickSide_length {V : Type} (X : V → Prop) [DecidablePred X] (M : List (V × V)) :
    (pickSide X M).length = M.length := by
  induction M with
  | nil => rfl
  | cons e tl ih => simp [pickSide, ih]

theorem pickSide_mem_verts {V : Type} (X : V → Prop) [DecidablePred X]
    {M : List (V × V)} {v : V} (hv : v ∈ pickSide X M) : v ∈ verts M := by
  induction M with
  | nil => cases hv
  | cons e tl ih =>
    simp only [pickSide, List.mem_cons] at hv
    rw [verts_cons]
    rcases hv with rfl | htl
    · split
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem e.1 List.mem_cons_self
    · exact List.mem_cons_of_mem e.1 (List.mem_cons_of_mem e.2 (ih htl))

theorem pickSide_nodup {V : Type} (X : V → Prop) [DecidablePred X]
    {M : List (V × V)} (hnd : (verts M).Nodup) : (pickSide X M).Nodup := by
  induction M with
  | nil => exact List.nodup_nil
  | cons e tl ih =>
    rw [verts_cons] at hnd
    have h1 := List.nodup_cons.mp hnd
    have h2 := List.nodup_cons.mp h1.2
    rw [pickSide, List.nodup_cons]
    refine ⟨?_, ih h2.2⟩
    intro hmem
    have hmv := pickSide_mem_verts X hmem
    split at hmv
    · exact h1.1 (List.mem_cons_of_mem e.2 hmv)
    · exact h2.1 hmv

theorem pickSide_holds {V : Type} (X : V → Prop) [DecidablePred X]
    {M : List (V × V)} (hpart : ∀ e ∈ M, (X e.1 ∧ ¬ X e.2) ∨ (X e.2 ∧ ¬ X e.1))
    {v : V} (hv : v ∈ pickSide X M) : X v := by
  induction M with
  | nil => cases hv
  | cons e tl ih =>
    simp only [pickSide, List.mem_cons] at hv
    rcases hv with rfl | htl
    · rcases hpart e List.mem_cons_self with ⟨h1, _⟩ | ⟨h2, hn1⟩
      · simp [h1]
      · simp [hn1, h2]
    · exact ih (fun e' he' => hpart e' (List.mem_cons_of_mem e he')) htl

/-- Sharp upper bound: β_i(G) ≤ β_0(G). -/
theorem indep_matching_le_beta0 {V : Type} (G : SimpleGraph V) (M : List (V × V)) (b : Nat)
    (hM : IsIndepMatching G M) (hb : Beta0Le G b) : M.length ≤ b := by
  classical
  rcases hM with ⟨hm, X, hpart, hindX⟩
  have hS : IsIndepSet G (pickSide X M) := by
    refine ⟨pickSide_nodup X hm.2, ?_⟩
    intro u hu v hv
    exact hindX u (pickSide_mem_verts X hu) v (pickSide_mem_verts X hv)
      (pickSide_holds X hpart hu) (pickSide_holds X hpart hv)
  have hle := hb (pickSide X M) hS
  rwa [pickSide_length] at hle

/-- Sharp upper bound: 2 * β_i(G) ≤ n. -/
theorem indep_matching_le_half_order {n : Nat} (G : SimpleGraph (Fin n)) (M : List (Fin n × Fin n))
    (hM : IsIndepMatching G M) : 2 * M.length ≤ n := by
  have h := nodup_length_le_fin (verts M) hM.1.2
  rwa [verts_length] at h

/-- Helper: an independent set intersects any clique in at most 1 vertex. -/
theorem indep_inter_clique_le_one {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (S K : List V) (hS : IsIndepSet G S) (hK : IsClique G K) :
    (S.filter (fun v => v ∈ K)).length ≤ 1 := by
  have hnd : (S.filter (fun v => v ∈ K)).Nodup := nodup_filter _ hS.1
  cases h : S.filter (fun v => v ∈ K) with
  | nil => simp
  | cons a tl =>
    cases tl with
    | nil => simp
    | cons b tl' =>
      exfalso
      have ha : a ∈ S.filter (fun v => v ∈ K) := by rw [h]; exact List.mem_cons_self
      have hb : b ∈ S.filter (fun v => v ∈ K) := by
        rw [h]; exact List.mem_cons_of_mem a List.mem_cons_self
      have hne : a ≠ b := by
        rw [h] at hnd
        have h1 := List.nodup_cons.mp hnd
        intro heq; subst heq; exact h1.1 List.mem_cons_self
      have haS := (List.mem_filter.mp ha).1
      have haK := of_decide_eq_true (List.mem_filter.mp ha).2
      have hbS := (List.mem_filter.mp hb).1
      have hbK := of_decide_eq_true (List.mem_filter.mp hb).2
      exact hS.2 a haS b hbS (hK.2 a haK b hbK hne)

/-- Sharp clique upper bound for β_i(G): |M| + |K| ≤ n + 1 (for any clique K). -/
theorem indep_matching_clique_bound {n : Nat} (G : SimpleGraph (Fin n))
    (M : List (Fin n × Fin n)) (K : List (Fin n))
    (hM : IsIndepMatching G M) (hK : IsClique G K) :
    M.length + K.length ≤ n + 1 := by
  classical
  rcases hM with ⟨hm, X, hpart, hindX⟩
  let S := pickSide X M
  have hS : IsIndepSet G S := by
    refine ⟨pickSide_nodup X hm.2, ?_⟩
    intro u hu v hv
    exact hindX u (pickSide_mem_verts X hu) v (pickSide_mem_verts X hv)
      (pickSide_holds X hpart hu) (pickSide_holds X hpart hv)
  have hinter := indep_inter_clique_le_one G S K hS hK
  let S_out := S.filter (fun v => !(decide (v ∈ K)))
  have hpart_len : (S.filter (fun v => decide (v ∈ K))).length + S_out.length = S.length :=
    length_filter_add_not (fun v => decide (v ∈ K)) S
  have hdisj : ∀ x ∈ S_out, x ∉ K := by
    intro x hx hxK
    have h2 := (List.mem_filter.mp hx).2
    simp [hxK] at h2
  have hnd_union : (S_out ++ K).Nodup :=
    nodup_append_of_disjoint (nodup_filter _ hS.1) hK.1 hdisj
  have hle_n : (S_out ++ K).length ≤ n := nodup_length_le_fin _ hnd_union
  rw [List.length_append] at hle_n
  have hSlen : S.length = M.length := pickSide_length X M
  omega

/-- Sharp clique upper bound for β_b(G): 2 * |M| + |K| ≤ n + 2 (for any clique K). -/
theorem bip_matching_clique_bound {n : Nat} (G : SimpleGraph (Fin n))
    (M : List (Fin n × Fin n)) (K : List (Fin n))
    (hM : IsBipMatching G M) (hK : IsClique G K) :
    2 * M.length + K.length ≤ n + 2 := by
  classical
  rcases hM with ⟨hm, X, hpart, hindX, hindY⟩
  let SX := pickSide X M
  let SY := pickSide (fun v => ¬ X v) M
  have hpartY : ∀ e ∈ M, (¬ X e.1 ∧ ¬ ¬ X e.2) ∨ (¬ X e.2 ∧ ¬ ¬ X e.1) := by
    intro e he
    rcases hpart e he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, fun h => h h1⟩
    · exact Or.inl ⟨h2, fun h => h h1⟩
  have hSX : IsIndepSet G SX := by
    refine ⟨pickSide_nodup X hm.2, ?_⟩
    intro u hu v hv
    exact hindX u (pickSide_mem_verts X hu) v (pickSide_mem_verts X hv)
      (pickSide_holds X hpart hu) (pickSide_holds X hpart hv)
  have hSY : IsIndepSet G SY := by
    refine ⟨pickSide_nodup (fun v => ¬ X v) hm.2, ?_⟩
    intro u hu v hv
    exact hindY u (pickSide_mem_verts (fun v => ¬ X v) hu)
      v (pickSide_mem_verts (fun v => ¬ X v) hv)
      (pickSide_holds (fun v => ¬ X v) hpartY hu)
      (pickSide_holds (fun v => ¬ X v) hpartY hv)
  have hinterX := indep_inter_clique_le_one G SX K hSX hK
  have hinterY := indep_inter_clique_le_one G SY K hSY hK
  let SX_out := SX.filter (fun v => !(decide (v ∈ K)))
  let SY_out := SY.filter (fun v => !(decide (v ∈ K)))
  have hpartX : (SX.filter (fun v => decide (v ∈ K))).length + SX_out.length = SX.length :=
    length_filter_add_not (fun v => decide (v ∈ K)) SX
  have hpartY_len : (SY.filter (fun v => decide (v ∈ K))).length + SY_out.length = SY.length :=
    length_filter_add_not (fun v => decide (v ∈ K)) SY
  have hdisjXY : ∀ x ∈ SX_out, x ∉ SY_out := by
    intro x hxX hxY
    have h1 : X x := pickSide_holds X hpart (List.mem_filter.mp hxX).1
    have h2 : ¬ X x := pickSide_holds (fun v => ¬ X v) hpartY (List.mem_filter.mp hxY).1
    exact h2 h1
  have hndXY : (SX_out ++ SY_out).Nodup :=
    nodup_append_of_disjoint (nodup_filter _ hSX.1) (nodup_filter _ hSY.1) hdisjXY
  have hdisjK : ∀ x ∈ SX_out ++ SY_out, x ∉ K := by
    intro x hx hxK
    rcases List.mem_append.mp hx with h | h <;>
    · have h2 := (List.mem_filter.mp h).2
      simp [hxK] at h2
  have hndAll : ((SX_out ++ SY_out) ++ K).Nodup :=
    nodup_append_of_disjoint hndXY hK.1 hdisjK
  have hle_n : ((SX_out ++ SY_out) ++ K).length ≤ n := nodup_length_le_fin _ hndAll
  rw [List.length_append, List.length_append] at hle_n
  have hSXlen : SX.length = M.length := pickSide_length X M
  have hSYlen : SY.length = M.length := pickSide_length (fun v => ¬ X v) M
  omega

/-! ## Section 4: Sharp Lower Bounds on β_i^-(G) and β_b^-(G) (OP-1) -/

/-- Maximum degree upper bound predicate: every vertex has at most Δ distinct neighbors. -/
def HasMaxDegree {V : Type} (G : SimpleGraph V) (Δ : Nat) : Prop :=
  ∀ u : V, ∀ L : List V, L.Nodup → (∀ v ∈ L, G.adj u v) → L.length ≤ Δ

/-- Every vertex in verts M has a matching partner in verts M. -/
theorem exists_partner_in_verts {V : Type} {G : SimpleGraph V} {M : List (V × V)}
    (hM : IsMatching G M) {u : V} (hu : u ∈ verts M) :
    ∃ y ∈ verts M, G.adj u y := by
  rcases mem_verts_iff.mp hu with ⟨e, he, rfl | rfl⟩
  · exact ⟨e.2, mem_verts_iff.mpr ⟨e, he, Or.inr rfl⟩, hM.1 e he⟩
  · exact ⟨e.1, mem_verts_iff.mpr ⟨e, he, Or.inl rfl⟩, G.symm _ _ (hM.1 e he)⟩

/-- If u has a neighbor y outside B, then u has at most Δ - 1 neighbors in B. -/
theorem neighbors_outside_le_sub_one {V : Type} [DecidableEq V] {G : SimpleGraph V} {Δ : Nat}
    (hΔ : HasMaxDegree G Δ) {B : List V} (hB : B.Nodup)
    (u y : V) (huy : G.adj u y) (hyB : y ∉ B)
    (p : V → Bool) (hp : ∀ v, p v = true → G.adj u v) :
    (B.filter p).length ≤ Δ - 1 := by
  have hnd : (y :: B.filter p).Nodup := by
    rw [List.nodup_cons]
    exact ⟨fun hmem => hyB (List.mem_filter.mp hmem).1, nodup_filter p hB⟩
  have hadj : ∀ v ∈ y :: B.filter p, G.adj u v := by
    intro v hv
    rcases List.mem_cons.mp hv with rfl | htl
    · exact huy
    · exact hp v (List.mem_filter.mp htl).2
  have hle := hΔ u (y :: B.filter p) hnd hadj
  rw [List.length_cons] at hle
  omega

/-- Greedy independent set lemma: any Nodup vertex subset S in which every vertex
    has at most d neighbors inside S contains an independent set I ⊆ S with
    |S| ≤ (d + 1) * |I|. -/
theorem exists_indep_set_of_local_deg {V : Type} [DecidableEq V] (G : SimpleGraph V) (d : Nat) :
    ∀ (k : Nat) (S : List V), S.length ≤ k → S.Nodup →
      (∀ u ∈ S, ∀ L : List V, L.Nodup → (∀ v ∈ L, v ∈ S ∧ G.adj u v) → L.length ≤ d) →
      ∃ I : List V, IsIndepSet G I ∧ (∀ x ∈ I, x ∈ S) ∧ S.length ≤ (d + 1) * I.length := by
  classical
  intro k
  induction k with
  | zero =>
    intro S hlen _ _
    have hnil : S = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    subst hnil
    exact ⟨[], ⟨List.nodup_nil, by simp⟩, by simp, by simp⟩
  | succ k ih =>
    intro S hlen hnd hdeg
    cases S with
    | nil =>
      exact ⟨[], ⟨List.nodup_nil, by simp⟩, by simp, by simp⟩
    | cons a tl =>
      have hnd_pair := List.nodup_cons.mp hnd
      have hnot : a ∉ tl := hnd_pair.1
      have hnd_tl : tl.Nodup := hnd_pair.2
      let S' := tl.filter (fun v => !decide (G.adj a v))
      have hS'_len_le : S'.length ≤ tl.length := List.length_filter_le _ _
      have hS'_le_k : S'.length ≤ k := by
        rw [List.length_cons] at hlen
        omega
      have hS'_nd : S'.Nodup := nodup_filter _ hnd_tl
      have hS'_sub : ∀ v ∈ S', v ∈ a :: tl := fun v hv =>
        List.mem_cons_of_mem a (List.mem_filter.mp hv).1
      have hS'_deg : ∀ u ∈ S', ∀ L : List V, L.Nodup →
          (∀ v ∈ L, v ∈ S' ∧ G.adj u v) → L.length ≤ d := by
        intro u hu L hLnd hL
        exact hdeg u (hS'_sub u hu) L hLnd (fun v hv => ⟨hS'_sub v (hL v hv).1, (hL v hv).2⟩)
      rcases ih S' hS'_le_k hS'_nd hS'_deg with ⟨I', hI'_ind, hI'_sub, hI'_len⟩
      refine ⟨a :: I', ?_, ?_, ?_⟩
      · refine ⟨?_, ?_⟩
        · rw [List.nodup_cons]
          exact ⟨fun haI => hnot (List.mem_filter.mp (hI'_sub a haI)).1, hI'_ind.1⟩
        · intro u hu v hv hadj
          rcases List.mem_cons.mp hu with rfl | hu'
          · rcases List.mem_cons.mp hv with rfl | hv'
            · exact G.loopless v hadj
            · have h2 := (List.mem_filter.mp (hI'_sub v hv')).2
              simp [hadj] at h2
          · rcases List.mem_cons.mp hv with rfl | hv'
            · have h2 := (List.mem_filter.mp (hI'_sub u hu')).2
              simp [G.symm _ _ hadj] at h2
            · exact hI'_ind.2 u hu' v hv' hadj
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact List.mem_cons_self
        · exact hS'_sub x (hI'_sub x hx')
      · have hpart := length_filter_add_not (fun v => decide (G.adj a v)) tl
        have hnbr_le : (tl.filter (fun v => decide (G.adj a v))).length ≤ d := by
          apply hdeg a List.mem_cons_self _ (nodup_filter _ hnd_tl)
          intro v hv
          have hmf := List.mem_filter.mp hv
          exact ⟨List.mem_cons_of_mem a hmf.1, of_decide_eq_true hmf.2⟩
        dsimp only [S'] at hI'_len
        rw [List.length_cons, List.length_cons, Nat.mul_succ]
        omega

/-- Helper: membership characterization of pickSide X M. -/
theorem mem_pickSide_iff {V : Type} (X : V → Prop) [DecidablePred X]
    {M : List (V × V)} (hpart : ∀ e ∈ M, (X e.1 ∧ ¬ X e.2) ∨ (X e.2 ∧ ¬ X e.1))
    {v : V} : v ∈ pickSide X M ↔ v ∈ verts M ∧ X v := by
  constructor
  · intro hv
    exact ⟨pickSide_mem_verts X hv, pickSide_holds X hpart hv⟩
  · rintro ⟨hvM, hXv⟩
    induction M with
    | nil => cases hvM
    | cons hd tl ih =>
      rw [verts_cons] at hvM
      have hhd := hpart hd List.mem_cons_self
      have htl := fun e he => hpart e (List.mem_cons_of_mem hd he)
      rcases List.mem_cons.mp hvM with rfl | hrest
      · simp [pickSide, hXv]
      · rcases List.mem_cons.mp hrest with rfl | htlM
        · rcases hhd with ⟨_, hn2⟩ | ⟨_, hn1⟩
          · exact absurd hXv hn2
          · simp [pickSide, hn1]
        · exact List.mem_cons_of_mem _ (ih htl htlM)

/-- Arithmetic helper for (d+1) quadratic expansions. -/
theorem two_sq_succ (d : Nat) : 2 * (d + 1) * (d + 1) = 2 * d * d + 4 * d + 2 := by
  have h1 : 2 * (d + 1) = 2 * d + 2 := by omega
  rw [h1, Nat.mul_add, Nat.mul_one, Nat.add_mul]
  omega

/-- OP-1 Sharp Lower Bound for Maximal Independent Matchings (β_i^-):
    For every graph G of order n with max degree ≤ Δ (Δ ≥ 1), every upper bound
    β₀ ≥ β_0(G), and every maximal independent matching M,
        n ≤ β₀ + |M| * Δ. -/
theorem maximal_indep_matching_lower_bound {n Δ β₀ : Nat}
    (G : SimpleGraph (Fin n)) (M : List (Fin n × Fin n))
    (hΔ : HasMaxDegree G Δ) (hΔpos : 1 ≤ Δ) (hβ : Beta0Le G β₀)
    (hMax : IsMaximalIndepMatching G M) :
    n ≤ β₀ + M.length * Δ := by
  classical
  rcases hMax with ⟨⟨hm, X, hpart, hindX⟩, hmax⟩
  let allV := List.finRange n
  let SX := pickSide X M
  have hSX_nd : SX.Nodup := pickSide_nodup X hm.2
  have hSX_len : SX.length = M.length := pickSide_length X M
  let outside := allV.filter (fun v => !decide (v ∈ verts M))
  have hout_nd : outside.Nodup := nodup_filter _ (fin_list_nodup n)
  let R := outside.filter (fun v => decide (∃ x ∈ SX, G.adj x v))
  let U := outside.filter (fun v => !decide (∃ x ∈ SX, G.adj x v))
  have hpart_out : R.length + U.length = outside.length :=
    length_filter_add_not (fun v => decide (∃ x ∈ SX, G.adj x v)) outside
  -- Step 1: |verts M| + |outside| = n
  have hpart_all : (allV.filter (fun v => decide (v ∈ verts M))).length + outside.length = n := by
    have h := length_filter_add_not (fun v => decide (v ∈ verts M)) allV
    simpa [allV, List.length_finRange] using h
  have hverts_eq : (allV.filter (fun v => decide (v ∈ verts M))).length = (verts M).length := by
    apply Nat.le_antisymm
    · exact nodup_length_le_of_subset _ _ (nodup_filter _ (fin_list_nodup n))
        (fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2)
    · exact nodup_length_le_of_subset _ _ hm.2
        (fun x hx => List.mem_filter.mpr ⟨mem_finRange_all x, decide_eq_true hx⟩)
  -- Step 2: SX ++ U is an independent set, so |SX| + |U| ≤ β₀
  have hSXU_ind : IsIndepSet G (SX ++ U) := by
    refine ⟨nodup_append_of_disjoint hSX_nd (nodup_filter _ hout_nd) ?_, ?_⟩
    · intro x hxSX hxU
      have hout := (List.mem_filter.mp (List.mem_filter.mp hxU).1).2
      have hmv := pickSide_mem_verts X hxSX
      simp [hmv] at hout
    · intro u hu v hv hadj
      rcases List.mem_append.mp hu with huX | huU
      · rcases List.mem_append.mp hv with hvX | hvU
        · exact hindX u (pickSide_mem_verts X huX) v (pickSide_mem_verts X hvX)
            (pickSide_holds X hpart huX) (pickSide_holds X hpart hvX) hadj
        · have hno := (List.mem_filter.mp hvU).2
          have hex : ∃ x ∈ SX, G.adj x v := ⟨u, huX, hadj⟩
          simp [hex] at hno
      · rcases List.mem_append.mp hv with hvX | hvU
        · have hno := (List.mem_filter.mp huU).2
          have hex : ∃ x ∈ SX, G.adj x u := ⟨v, hvX, G.symm _ _ hadj⟩
          simp [hex] at hno
        · -- u, v ∈ U with G.adj u v: then (u, v) :: M is a larger independent matching!
          apply hmax (u, v)
          have hu_out : u ∉ verts M := by
            have h := (List.mem_filter.mp (List.mem_filter.mp huU).1).2
            intro hm'; simp [hm'] at h
          have hv_out : v ∉ verts M := by
            have h := (List.mem_filter.mp (List.mem_filter.mp hvU).1).2
            intro hm'; simp [hm'] at h
          have huv_ne : u ≠ v := fun heq => G.loopless u (heq ▸ hadj)
          refine ⟨⟨?_, ?_⟩, fun z => z = u ∨ (z ∈ verts M ∧ X z), ?_, ?_⟩
          · intro e he
            rcases List.mem_cons.mp he with rfl | heM
            · exact hadj
            · exact hm.1 e heM
          · rw [verts_cons, List.nodup_cons, List.nodup_cons]
            refine ⟨?_, hv_out, hm.2⟩
            intro hmem
            rcases List.mem_cons.mp hmem with heq | hm'
            · exact huv_ne heq
            · exact hu_out hm'
          · intro e he
            rcases List.mem_cons.mp he with rfl | heM
            · left
              refine ⟨Or.inl rfl, ?_⟩
              rintro (hvu | ⟨hvM, _⟩)
              · exact huv_ne hvu.symm
              · exact hv_out hvM
            · have h1m : e.1 ∈ verts M := mem_verts_iff.mpr ⟨e, heM, Or.inl rfl⟩
              have h2m : e.2 ∈ verts M := mem_verts_iff.mpr ⟨e, heM, Or.inr rfl⟩
              rcases hpart e heM with ⟨h1, h2⟩ | ⟨h2, h1⟩
              · left
                refine ⟨Or.inr ⟨h1m, h1⟩, ?_⟩
                rintro (heq | ⟨_, hX2⟩)
                · exact hu_out (heq ▸ h2m)
                · exact h2 hX2
              · right
                refine ⟨Or.inr ⟨h2m, h2⟩, ?_⟩
                rintro (heq | ⟨_, hX1⟩)
                · exact hu_out (heq ▸ h1m)
                · exact h1 hX1
          · intro a _ b _ hXa hXb hab
            rcases hXa with rfl | ⟨haM, haX⟩
            · rcases hXb with rfl | ⟨hbM, hbX⟩
              · exact G.loopless b hab
              · have hbSX : b ∈ SX := (mem_pickSide_iff X hpart).mpr ⟨hbM, hbX⟩
                have hno := (List.mem_filter.mp huU).2
                have hex : ∃ x ∈ SX, G.adj x a := ⟨b, hbSX, G.symm _ _ hab⟩
                simp [hex] at hno
            · rcases hXb with rfl | ⟨hbM, hbX⟩
              · have haSX : a ∈ SX := (mem_pickSide_iff X hpart).mpr ⟨haM, haX⟩
                have hno := (List.mem_filter.mp huU).2
                have hex : ∃ x ∈ SX, G.adj x b := ⟨a, haSX, hab⟩
                simp [hex] at hno
              · exact hindX a haM b hbM haX hbX hab
  have hSXU_le : SX.length + U.length ≤ β₀ := by
    have h := hβ (SX ++ U) hSXU_ind
    rwa [List.length_append] at h
  -- Step 3: |R| ≤ |SX| * (Δ - 1) by double counting
  have hR_le : R.length ≤ SX.length * (Δ - 1) := by
    have h1 := length_le_sum_of_exists (fun x y => decide (G.adj x y)) SX R (by
      intro y hy
      rcases of_decide_eq_true (List.mem_filter.mp hy).2 with ⟨x, hxSX, hadj⟩
      exact ⟨x, hxSX, decide_eq_true hadj⟩)
    have h2 : (SX.map (fun x => (R.filter (fun y => decide (G.adj x y))).length)).sum ≤
              (SX.map (fun _ => Δ - 1)).sum := by
      apply sum_map_le
      intro x hxSX
      rcases exists_partner_in_verts hm (pickSide_mem_verts X hxSX) with ⟨y, hyM, hxy⟩
      have hyR : y ∉ R := by
        intro hyR
        have h := (List.mem_filter.mp (List.mem_filter.mp hyR).1).2
        simp [hyM] at h
      exact neighbors_outside_le_sub_one hΔ (nodup_filter _ hout_nd) x y hxy hyR
        (fun z => decide (G.adj x z)) (fun z hz => of_decide_eq_true hz)
    rw [sum_map_const] at h2
    exact Nat.le_trans h1 h2
  -- Combine: n = 2|M| + |R| + |U| = (|M| + |U|) + |M| + |R| ≤ β₀ + |M| + |M|(Δ - 1) = β₀ + |M|*Δ
  have hvl := verts_length M
  have hmul : M.length + M.length * (Δ - 1) = M.length * Δ := by
    have : 1 + (Δ - 1) = Δ := by omega
    calc M.length + M.length * (Δ - 1)
        = M.length * 1 + M.length * (Δ - 1) := by rw [Nat.mul_one]
      _ = M.length * (1 + (Δ - 1)) := by rw [← Nat.mul_add]
      _ = M.length * Δ := by rw [this]
  rw [hSX_len] at hR_le hSXU_le
  omega

/-- OP-1 Sharp Lower Bound for Maximal Bipartite Matchings (β_b^-, quadratic-degree form):
    For every graph G of order n with max degree ≤ Δ (Δ ≥ 1), every upper bound
    β₀ ≥ β_0(G), and every maximal bipartite matching M,
        Δ * n ≤ Δ * β₀ + |M| * (2 * Δ^2 - 2 * Δ + 1).
    This strictly strengthens the linear bound n ≤ β₀ + |M| * (2*Δ - 1), and for
    |M| = 1, Δ ≥ 2 yields the exact tight bound n ≤ β₀ + (2*Δ - 2). -/
theorem maximal_bip_matching_lower_bound_quadratic {n Δ β₀ : Nat}
    (G : SimpleGraph (Fin n)) (M : List (Fin n × Fin n))
    (hΔ : HasMaxDegree G Δ) (hΔpos : 1 ≤ Δ) (hβ : Beta0Le G β₀)
    (hMax : IsMaximalBipMatching G M) :
    Δ * n ≤ Δ * β₀ + M.length * (2 * Δ * Δ - 2 * Δ + 1) := by
  classical
  rcases hMax with ⟨⟨hm, X, hpart, hindX, hindY⟩, hmax⟩
  let allV := List.finRange n
  let SX := pickSide X M
  let SY := pickSide (fun v => ¬ X v) M
  have hpartY : ∀ e ∈ M, (¬ X e.1 ∧ ¬ ¬ X e.2) ∨ (¬ X e.2 ∧ ¬ ¬ X e.1) := by
    intro e he
    rcases hpart e he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, fun h => h h1⟩
    · exact Or.inl ⟨h2, fun h => h h1⟩
  have hSX_len : SX.length = M.length := pickSide_length X M
  have hSY_len : SY.length = M.length := pickSide_length (fun v => ¬ X v) M
  have hSX_nd : SX.Nodup := pickSide_nodup X hm.2
  have hSY_nd : SY.Nodup := pickSide_nodup (fun v => ¬ X v) hm.2
  let outside := allV.filter (fun v => !decide (v ∈ verts M))
  have hout_nd : outside.Nodup := nodup_filter _ (fin_list_nodup n)
  let adjX : Fin n → Bool := fun v => decide (∃ x ∈ SX, G.adj x v)
  let adjY : Fin n → Bool := fun v => decide (∃ y ∈ SY, G.adj y v)
  let A := outside.filter (fun v => adjX v && !adjY v)
  let B := outside.filter (fun v => !adjX v && adjY v)
  let C := outside.filter (fun v => adjX v && adjY v)
  let U := outside.filter (fun v => !adjX v && !adjY v)
  -- Partition of outside into A, B, C, U
  have hpart_out : A.length + B.length + C.length + U.length = outside.length := by
    have h1 := length_filter_add_not adjX outside
    have h2 := length_filter_add_not adjY (outside.filter adjX)
    have h3 := length_filter_add_not adjY (outside.filter (fun v => !adjX v))
    have hA : A = (outside.filter adjX).filter (fun v => !adjY v) := by
      simp only [A, List.filter_filter]; congr 1; funext v; cases adjX v <;> cases adjY v <;> rfl
    have hC : C = (outside.filter adjX).filter adjY := by
      simp only [C, List.filter_filter]; congr 1; funext v; cases adjX v <;> cases adjY v <;> rfl
    have hB : B = (outside.filter (fun v => !adjX v)).filter adjY := by
      simp only [B, List.filter_filter]; congr 1; funext v; cases adjX v <;> cases adjY v <;> rfl
    have hU : U = (outside.filter (fun v => !adjX v)).filter (fun v => !adjY v) := by
      simp only [U, List.filter_filter]; congr 1; funext v; cases adjX v <;> cases adjY v <;> rfl
    rw [hA, hB, hC, hU]
    omega
  -- Partition of allV into verts M and outside
  have hpart_all : (verts M).length + outside.length = n := by
    have h := length_filter_add_not (fun v => decide (v ∈ verts M)) allV
    have hveq : (allV.filter (fun v => decide (v ∈ verts M))).length = (verts M).length := by
      apply Nat.le_antisymm
      · exact nodup_length_le_of_subset _ _ (nodup_filter _ (fin_list_nodup n))
          (fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2)
      · exact nodup_length_le_of_subset _ _ hm.2
          (fun x hx => List.mem_filter.mpr ⟨mem_finRange_all x, decide_eq_true hx⟩)
    rw [hveq, List.length_finRange] at h
    exact h
  -- Key maximality fact: no edge u-v outside V(M) with adjX u = false and adjY v = false
  have hno_cross : ∀ u ∈ outside, ∀ v ∈ outside,
      adjX u = false → adjY v = false → ¬ G.adj u v := by
    intro u hu v hv huX hvY hadj
    apply hmax (u, v)
    have hu_out : u ∉ verts M := by
      have h := (List.mem_filter.mp hu).2; intro hm'; simp [hm'] at h
    have hv_out : v ∉ verts M := by
      have h := (List.mem_filter.mp hv).2; intro hm'; simp [hm'] at h
    have huv_ne : u ≠ v := fun heq => G.loopless u (heq ▸ hadj)
    refine ⟨⟨?_, ?_⟩, fun z => z = u ∨ (z ∈ verts M ∧ X z), ?_, ?_, ?_⟩
    · intro e he
      rcases List.mem_cons.mp he with rfl | heM
      · exact hadj
      · exact hm.1 e heM
    · rw [verts_cons, List.nodup_cons, List.nodup_cons]
      refine ⟨?_, hv_out, hm.2⟩
      intro hmem
      rcases List.mem_cons.mp hmem with heq | hm'
      · exact huv_ne heq
      · exact hu_out hm'
    · intro e he
      rcases List.mem_cons.mp he with rfl | heM
      · left
        refine ⟨Or.inl rfl, ?_⟩
        rintro (hvu | ⟨hvM, _⟩)
        · exact huv_ne hvu.symm
        · exact hv_out hvM
      · have h1m : e.1 ∈ verts M := mem_verts_iff.mpr ⟨e, heM, Or.inl rfl⟩
        have h2m : e.2 ∈ verts M := mem_verts_iff.mpr ⟨e, heM, Or.inr rfl⟩
        rcases hpart e heM with ⟨h1, h2⟩ | ⟨h2, h1⟩
        · left; exact ⟨Or.inr ⟨h1m, h1⟩, fun h => by rcases h with rfl | ⟨_, hx⟩; exact hu_out h2m; exact h2 hx⟩
        · right; exact ⟨Or.inr ⟨h2m, h2⟩, fun h => by rcases h with rfl | ⟨_, hx⟩; exact hu_out h1m; exact h1 hx⟩
    · intro a _ b _ hXa hXb hab
      rcases hXa with rfl | ⟨haM, haX⟩
      · rcases hXb with rfl | ⟨hbM, hbX⟩
        · exact G.loopless b hab
        · have hbSX : b ∈ SX := (mem_pickSide_iff X hpart).mpr ⟨hbM, hbX⟩
          have : adjX a = true := decide_eq_true ⟨b, hbSX, G.symm _ _ hab⟩
          rw [huX] at this; cases this
      · rcases hXb with rfl | ⟨hbM, hbX⟩
        · have haSX : a ∈ SX := (mem_pickSide_iff X hpart).mpr ⟨haM, haX⟩
          have : adjX b = true := decide_eq_true ⟨a, haSX, hab⟩
          rw [huX] at this; cases this
        · exact hindX a haM b hbM haX hbX hab
    · intro a ha b hb hnXa hnXb hab
      rw [verts_cons] at ha hb
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact hnXa (Or.inl rfl)
      · rcases List.mem_cons.mp hb with rfl | hb'
        · exact hnXb (Or.inl rfl)
        · rcases List.mem_cons.mp ha' with rfl | haM
          · rcases List.mem_cons.mp hb' with rfl | hbM
            · exact G.loopless b hab
            · have hbY : ¬ X b := fun h => hnXb (Or.inr ⟨hbM, h⟩)
              have hbSY : b ∈ SY := (mem_pickSide_iff (fun z => ¬ X z) hpartY).mpr ⟨hbM, hbY⟩
              have : adjY a = true := decide_eq_true ⟨b, hbSY, G.symm _ _ hab⟩
              rw [hvY] at this; cases this
          · rcases List.mem_cons.mp hb' with rfl | hbM
            · have haY : ¬ X a := fun h => hnXa (Or.inr ⟨haM, h⟩)
              have haSY : a ∈ SY := (mem_pickSide_iff (fun z => ¬ X z) hpartY).mpr ⟨haM, haY⟩
              have : adjY b = true := decide_eq_true ⟨a, haSY, hab⟩
              rw [hvY] at this; cases this
            · exact hindY a haM b hbM (fun h => hnXa (Or.inr ⟨haM, h⟩))
                (fun h => hnXb (Or.inr ⟨hbM, h⟩)) hab
  -- Step 1: Greedy independent set I_B ⊆ B with |B| ≤ Δ * |I_B|
  have hB_deg : ∀ u ∈ B, ∀ L : List (Fin n), L.Nodup →
      (∀ v ∈ L, v ∈ B ∧ G.adj u v) → L.length ≤ Δ - 1 := by
    intro u hu L hLnd hL
    have huY : adjY u = true := by
      have h := (List.mem_filter.mp hu).2
      simp only [Bool.and_eq_true] at h; exact h.2
    rcases of_decide_eq_true huY with ⟨y, hySY, hyu⟩
    have hyB : y ∉ B := by
      intro hyB
      have hout := (List.mem_filter.mp (List.mem_filter.mp hyB).1).2
      have hmv := pickSide_mem_verts (fun z => ¬ X z) hySY
      simp [hmv] at hout
    have hnd' : (y :: L).Nodup := List.nodup_cons.mpr ⟨fun hyL => hyB (hL y hyL).1, hLnd⟩
    have hadj' : ∀ v ∈ y :: L, G.adj u v := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hvL
      · exact G.symm _ _ hyu
      · exact (hL v hvL).2
    have hle := hΔ u (y :: L) hnd' hadj'
    rw [List.length_cons] at hle
    omega
  rcases exists_indep_set_of_local_deg G (Δ - 1) B.length B (Nat.le_refl _) (nodup_filter _ hout_nd) hB_deg
    with ⟨IB, hIB_ind, hIB_sub, hIB_len⟩
  -- SX ++ U ++ IB is independent!
  have hSXUIB_ind : IsIndepSet G ((SX ++ U) ++ IB) := by
    have hU_nd : U.Nodup := nodup_filter _ hout_nd
    have hdisj_XU : ∀ x ∈ SX, x ∉ U := by
      intro x hxSX hxU
      have hout := (List.mem_filter.mp (List.mem_filter.mp hxU).1).2
      have hmv := pickSide_mem_verts X hxSX
      simp [hmv] at hout
    have hdisj_XUB : ∀ x ∈ SX ++ U, x ∉ IB := by
      intro x hx hxIB
      have hxB := hIB_sub x hxIB
      rcases List.mem_append.mp hx with hxSX | hxU
      · have hout := (List.mem_filter.mp (List.mem_filter.mp hxB).1).2
        have hmv := pickSide_mem_verts X hxSX
        simp [hmv] at hout
      · have hU2 := (List.mem_filter.mp hxU).2
        have hB2 := (List.mem_filter.mp hxB).2
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hU2 hB2
        rw [hU2.2] at hB2; cases hB2.2
    refine ⟨nodup_append_of_disjoint (nodup_append_of_disjoint hSX_nd hU_nd hdisj_XU) hIB_ind.1 hdisj_XUB, ?_⟩
    intro u hu v hv hadj
    -- Helper: any vertex in U ∪ IB has adjX = false
    have hadjX_false : ∀ w, (w ∈ U ∨ w ∈ IB) → w ∈ outside ∧ adjX w = false := by
      intro w hw
      rcases hw with hwU | hwIB
      · have h := List.mem_filter.mp hwU
        have h2 := h.2
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at h2
        exact ⟨h.1, h2.1⟩
      · have h := List.mem_filter.mp (hIB_sub w hwIB)
        have h2 := h.2
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at h2
        exact ⟨h.1, h2.1⟩
    rcases List.mem_append.mp hu with huXU | huIB
    · rcases List.mem_append.mp huXU with huX | huU
      · rcases List.mem_append.mp hv with hvXU | hvIB
        · rcases List.mem_append.mp hvXU with hvX | hvU
          · exact hindX u (pickSide_mem_verts X huX) v (pickSide_mem_verts X hvX)
              (pickSide_holds X hpart huX) (pickSide_holds X hpart hvX) hadj
          · have h := (hadjX_false v (Or.inl hvU)).2
            have : adjX v = true := decide_eq_true ⟨u, huX, hadj⟩
            rw [h] at this; cases this
        · have h := (hadjX_false v (Or.inr hvIB)).2
          have : adjX v = true := decide_eq_true ⟨u, huX, hadj⟩
          rw [h] at this; cases this
      · have hu_mf := List.mem_filter.mp huU
        have hu_p := hu_mf.2
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hu_p
        rcases List.mem_append.mp hv with hvXU | hvIB
        · rcases List.mem_append.mp hvXU with hvX | hvU
          · have : adjX u = true := decide_eq_true ⟨v, hvX, G.symm _ _ hadj⟩
            rw [hu_p.1] at this; cases this
          · have hv_mf := List.mem_filter.mp hvU
            have hv_p := hv_mf.2
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hv_p
            exact hno_cross u hu_mf.1 v hv_mf.1 hu_p.1 hv_p.2 hadj
        · have hv_out := (hadjX_false v (Or.inr hvIB))
          exact hno_cross v hv_out.1 u hu_mf.1 hv_out.2 hu_p.2 (G.symm _ _ hadj)
    · have hu_out := hadjX_false u (Or.inr huIB)
      rcases List.mem_append.mp hv with hvXU | hvIB
      · rcases List.mem_append.mp hvXU with hvX | hvU
        · have : adjX u = true := decide_eq_true ⟨v, hvX, G.symm _ _ hadj⟩
          rw [hu_out.2] at this; cases this
        · have hv_mf := List.mem_filter.mp hvU
          have hv_p := hv_mf.2
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hv_p
          exact hno_cross u hu_out.1 v hv_mf.1 hu_out.2 hv_p.2 hadj
      · exact hIB_ind.2 u huIB v hvIB hadj
  have hbound_B : SX.length + U.length + IB.length ≤ β₀ := by
    have h := hβ ((SX ++ U) ++ IB) hSXUIB_ind
    rw [List.length_append, List.length_append] at h
    exact h
  -- Step 2: Symmetrically, greedy independent set I_A ⊆ A with |A| ≤ Δ * |I_A|
  have hA_deg : ∀ u ∈ A, ∀ L : List (Fin n), L.Nodup →
      (∀ v ∈ L, v ∈ A ∧ G.adj u v) → L.length ≤ Δ - 1 := by
    intro u hu L hLnd hL
    have huX : adjX u = true := by
      have h := (List.mem_filter.mp hu).2
      simp only [Bool.and_eq_true] at h; exact h.1
    rcases of_decide_eq_true huX with ⟨x, hxSX, hxu⟩
    have hxA : x ∉ A := by
      intro hxA
      have hout := (List.mem_filter.mp (List.mem_filter.mp hxA).1).2
      have hmv := pickSide_mem_verts X hxSX
      simp [hmv] at hout
    have hnd' : (x :: L).Nodup := List.nodup_cons.mpr ⟨fun hxL => hxA (hL x hxL).1, hLnd⟩
    have hadj' : ∀ v ∈ x :: L, G.adj u v := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hvL
      · exact G.symm _ _ hxu
      · exact (hL v hvL).2
    have hle := hΔ u (x :: L) hnd' hadj'
    rw [List.length_cons] at hle
    omega
  rcases exists_indep_set_of_local_deg G (Δ - 1) A.length A (Nat.le_refl _) (nodup_filter _ hout_nd) hA_deg
    with ⟨IA, hIA_ind, hIA_sub, hIA_len⟩
  -- SY ++ U ++ IA is independent!
  have hSYUIA_ind : IsIndepSet G ((SY ++ U) ++ IA) := by
    have hU_nd : U.Nodup := nodup_filter _ hout_nd
    have hdisj_YU : ∀ y ∈ SY, y ∉ U := by
      intro y hySY hyU
      have hout := (List.mem_filter.mp (List.mem_filter.mp hyU).1).2
      have hmv := pickSide_mem_verts (fun z => ¬ X z) hySY
      simp [hmv] at hout
    have hdisj_YUA : ∀ y ∈ SY ++ U, y ∉ IA := by
      intro y hy hyIA
      have hyA := hIA_sub y hyIA
      rcases List.mem_append.mp hy with hySY | hyU
      · have hout := (List.mem_filter.mp (List.mem_filter.mp hyA).1).2
        have hmv := pickSide_mem_verts (fun z => ¬ X z) hySY
        simp [hmv] at hout
      · have hU2 := (List.mem_filter.mp hyU).2
        have hA2 := (List.mem_filter.mp hyA).2
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hU2 hA2
        rw [hU2.1] at hA2; cases hA2.1
    refine ⟨nodup_append_of_disjoint (nodup_append_of_disjoint hSY_nd hU_nd hdisj_YU) hIA_ind.1 hdisj_YUA, ?_⟩
    intro u hu v hv hadj
    have hadjY_false : ∀ w, (w ∈ U ∨ w ∈ IA) → w ∈ outside ∧ adjY w = false := by
      intro w hw
      rcases hw with hwU | hwIA
      · have h := List.mem_filter.mp hwU
        have h2 := h.2
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at h2
        exact ⟨h.1, h2.2⟩
      · have h := List.mem_filter.mp (hIA_sub w hwIA)
        have h2 := h.2
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at h2
        exact ⟨h.1, h2.2⟩
    rcases List.mem_append.mp hu with huYU | huIA
    · rcases List.mem_append.mp huYU with huY | huU
      · rcases List.mem_append.mp hv with hvYU | hvIA
        · rcases List.mem_append.mp hvYU with hvY | hvU
          · exact hindY u (pickSide_mem_verts (fun z => ¬ X z) huY)
              v (pickSide_mem_verts (fun z => ¬ X z) hvY)
              (pickSide_holds (fun z => ¬ X z) hpartY huY)
              (pickSide_holds (fun z => ¬ X z) hpartY hvY) hadj
          · have h := (hadjY_false v (Or.inl hvU)).2
            have : adjY v = true := decide_eq_true ⟨u, huY, hadj⟩
            rw [h] at this; cases this
        · have h := (hadjY_false v (Or.inr hvIA)).2
          have : adjY v = true := decide_eq_true ⟨u, huY, hadj⟩
          rw [h] at this; cases this
      · have hu_mf := List.mem_filter.mp huU
        have hu_p := hu_mf.2
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hu_p
        rcases List.mem_append.mp hv with hvYU | hvIA
        · rcases List.mem_append.mp hvYU with hvY | hvU
          · have : adjY u = true := decide_eq_true ⟨v, hvY, G.symm _ _ hadj⟩
            rw [hu_p.2] at this; cases this
          · have hv_mf := List.mem_filter.mp hvU
            have hv_p := hv_mf.2
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hv_p
            exact hno_cross u hu_mf.1 v hv_mf.1 hu_p.1 hv_p.2 hadj
        · have hv_out := hadjY_false v (Or.inr hvIA)
          exact hno_cross u hu_mf.1 v hv_out.1 hu_p.1 hv_out.2 hadj
    · have hu_out := hadjY_false u (Or.inr huIA)
      rcases List.mem_append.mp hv with hvYU | hvIA
      · rcases List.mem_append.mp hvYU with hvY | hvU
        · have : adjY u = true := decide_eq_true ⟨v, hvY, G.symm _ _ hadj⟩
          rw [hu_out.2] at this; cases this
        · have hv_mf := List.mem_filter.mp hvU
          have hv_p := hv_mf.2
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hv_p
          exact hno_cross v hv_mf.1 u hu_out.1 hv_p.1 hu_out.2 (G.symm _ _ hadj)
      · exact hIA_ind.2 u huIA v hvIA hadj
  have hbound_A : SY.length + U.length + IA.length ≤ β₀ := by
    have h := hβ ((SY ++ U) ++ IA) hSYUIA_ind
    rw [List.length_append, List.length_append] at h
    exact h
  -- Step 3: Double counting: |A| + |C| ≤ |M|*(Δ - 1) and |B| + |C| ≤ |M|*(Δ - 1)
  have hAC_le : A.length + C.length ≤ M.length * (Δ - 1) := by
    have hAC_eq : A.length + C.length = (outside.filter adjX).length := by
      have h2 := length_filter_add_not adjY (outside.filter adjX)
      have hA : A = (outside.filter adjX).filter (fun v => !adjY v) := by
        simp only [A, List.filter_filter]; congr 1; funext v; cases adjX v <;> cases adjY v <;> rfl
      have hC : C = (outside.filter adjX).filter adjY := by
        simp only [C, List.filter_filter]; congr 1; funext v; cases adjX v <;> cases adjY v <;> rfl
      rw [hA, hC]; omega
    rw [hAC_eq]
    have h1 := length_le_sum_of_exists (fun x y => decide (G.adj x y)) SX (outside.filter adjX) (by
      intro y hy
      rcases of_decide_eq_true (List.mem_filter.mp hy).2 with ⟨x, hxSX, hadj⟩
      exact ⟨x, hxSX, decide_eq_true hadj⟩)
    have h2 : (SX.map (fun x => ((outside.filter adjX).filter (fun y => decide (G.adj x y))).length)).sum ≤
              (SX.map (fun _ => Δ - 1)).sum := by
      apply sum_map_le
      intro x hxSX
      rcases exists_partner_in_verts hm (pickSide_mem_verts X hxSX) with ⟨y, hyM, hxy⟩
      have hyOut : y ∉ outside.filter adjX := by
        intro hy
        have h := (List.mem_filter.mp (List.mem_filter.mp hy).1).2
        simp [hyM] at h
      exact neighbors_outside_le_sub_one hΔ (nodup_filter _ hout_nd) x y hxy hyOut
        (fun z => decide (G.adj x z)) (fun z hz => of_decide_eq_true hz)
    rw [sum_map_const, hSX_len] at h2
    exact Nat.le_trans h1 h2
  have hBC_le : B.length + C.length ≤ M.length * (Δ - 1) := by
    have hBC_eq : B.length + C.length = (outside.filter adjY).length := by
      have h2 := length_filter_add_not adjX (outside.filter adjY)
      have hB : B = (outside.filter adjY).filter (fun v => !adjX v) := by
        simp only [B, List.filter_filter]
      have hC : C = (outside.filter adjY).filter adjX := by
        simp only [C, List.filter_filter]
      rw [hB, hC]; omega
    rw [hBC_eq]
    have h1 := length_le_sum_of_exists (fun x y => decide (G.adj x y)) SY (outside.filter adjY) (by
      intro y hy
      rcases of_decide_eq_true (List.mem_filter.mp hy).2 with ⟨x, hxSY, hadj⟩
      exact ⟨x, hxSY, decide_eq_true hadj⟩)
    have h2 : (SY.map (fun x => ((outside.filter adjY).filter (fun y => decide (G.adj x y))).length)).sum ≤
              (SY.map (fun _ => Δ - 1)).sum := by
      apply sum_map_le
      intro x hxSY
      rcases exists_partner_in_verts hm (pickSide_mem_verts (fun z => ¬ X z) hxSY) with ⟨y, hyM, hxy⟩
      have hyOut : y ∉ outside.filter adjY := by
        intro hy
        have h := (List.mem_filter.mp (List.mem_filter.mp hy).1).2
        simp [hyM] at h
      exact neighbors_outside_le_sub_one hΔ (nodup_filter _ hout_nd) x y hxy hyOut
        (fun z => decide (G.adj x z)) (fun z hz => of_decide_eq_true hz)
    rw [sum_map_const, hSY_len] at h2
    exact Nat.le_trans h1 h2
  -- Step 4: Combine algebraically!
  -- From hIB_len, hIA_len: B.length ≤ Δ * IB.length and A.length ≤ Δ * IA.length
  have hΔ_sub : Δ - 1 + 1 = Δ := by omega
  rw [hΔ_sub] at hIB_len hIA_len
  have hvl := verts_length M
  have hn_eq : n = 2 * M.length + A.length + B.length + C.length + U.length := by omega
  -- 2*Δ*(M + U) + A + B ≤ 2*Δ*β₀
  have h1 : Δ * M.length + Δ * U.length + B.length ≤ Δ * β₀ := by
    have hm1 := Nat.mul_le_mul_left Δ hbound_B
    rw [hSX_len, Nat.mul_add, Nat.mul_add] at hm1
    omega
  have h2 : Δ * M.length + Δ * U.length + A.length ≤ Δ * β₀ := by
    have hm2 := Nat.mul_le_mul_left Δ hbound_A
    rw [hSY_len, Nat.mul_add, Nat.mul_add] at hm2
    omega
  have h12 : 2 * (Δ * M.length) + 2 * (Δ * U.length) + A.length + B.length ≤ 2 * (Δ * β₀) := by omega
  -- (2*Δ - 1)*(A + B + 2*C) ≤ (2*Δ - 1)*(2*M*(Δ - 1))
  have hABC : A.length + B.length + 2 * C.length ≤ 2 * (M.length * (Δ - 1)) := by omega
  have h3 := Nat.mul_le_mul_left (2 * Δ - 1) hABC
  -- Compare 2*Δ*n with 2*Δ*β₀ + 2*M*(2*Δ^2 - 2*Δ + 1)
  have h2n : 2 * (Δ * n) =
      (2 * (Δ * M.length) + 2 * (Δ * U.length) + A.length + B.length) +
      2 * (Δ * M.length) +
      (2 * Δ - 1) * (A.length + B.length) + 2 * (Δ * C.length) := by
    have hmul_ab : (2 * Δ - 1) * (A.length + B.length) + (A.length + B.length) =
                   2 * Δ * (A.length + B.length) := by
      have : (2 * Δ - 1) + 1 = 2 * Δ := by omega
      calc (2 * Δ - 1) * (A.length + B.length) + (A.length + B.length)
          = (2 * Δ - 1) * (A.length + B.length) + 1 * (A.length + B.length) := by rw [Nat.one_mul]
        _ = ((2 * Δ - 1) + 1) * (A.length + B.length) := by rw [← Nat.add_mul]
        _ = 2 * Δ * (A.length + B.length) := by rw [this]
    have hmul_n : 2 * (Δ * n) =
        4 * (Δ * M.length) + 2 * Δ * (A.length + B.length) +
        2 * (Δ * C.length) + 2 * (Δ * U.length) := by
      have h2m : Δ * (2 * M.length) = 2 * (Δ * M.length) := by
        rw [Nat.mul_left_comm]
      have h2ab : 2 * Δ * (A.length + B.length) = 2 * (Δ * A.length) + 2 * (Δ * B.length) := by
        rw [Nat.mul_assoc, Nat.mul_add, Nat.mul_add]
      calc 2 * (Δ * n)
          = 2 * (Δ * (2 * M.length + A.length + B.length + C.length + U.length)) :=
            congrArg (fun t => 2 * (Δ * t)) hn_eq
        _ = 4 * (Δ * M.length) + 2 * Δ * (A.length + B.length) +
            2 * (Δ * C.length) + 2 * (Δ * U.length) := by
            rw [h2ab]
            repeat rw [Nat.mul_add]
            rw [h2m]
            omega
    omega
  have hC_cmp : 2 * (Δ * C.length) ≤ (2 * Δ - 1) * (2 * C.length) := by
    have hle : Δ ≤ 2 * Δ - 1 := by omega
    calc 2 * (Δ * C.length) = Δ * (2 * C.length) := by rw [Nat.mul_left_comm]
      _ ≤ (2 * Δ - 1) * (2 * C.length) := Nat.mul_le_mul_right (2 * C.length) hle
  have h3' : (2 * Δ - 1) * (A.length + B.length) + (2 * Δ - 1) * (2 * C.length) ≤
             (2 * Δ - 1) * (2 * (M.length * (Δ - 1))) := by
    rw [← Nat.mul_add]; exact h3
  have hpoly : 2 * (Δ * M.length) + (2 * Δ - 1) * (2 * (M.length * (Δ - 1))) =
               2 * (M.length * (2 * Δ * Δ - 2 * Δ + 1)) := by
    have hinner : Δ + (2 * Δ - 1) * (Δ - 1) = 2 * Δ * Δ - 2 * Δ + 1 := by
      cases Δ with
      | zero => omega
      | succ d =>
        simp only [Nat.add_sub_cancel]
        have h1 : 2 * (d + 1) - 1 = 2 * d + 1 := by omega
        rw [h1]
        have h2 : (2 * d + 1) * d = 2 * d * d + d := by
          rw [Nat.add_mul, Nat.one_mul]
        have h3 := two_sq_succ d
        omega
    calc 2 * (Δ * M.length) + (2 * Δ - 1) * (2 * (M.length * (Δ - 1)))
        = 2 * (M.length * Δ) + 2 * (M.length * ((2 * Δ - 1) * (Δ - 1))) := by
          have ha : Δ * M.length = M.length * Δ := Nat.mul_comm Δ M.length
          have hb : (2 * Δ - 1) * (2 * (M.length * (Δ - 1))) =
                    2 * (M.length * ((2 * Δ - 1) * (Δ - 1))) := by
            calc (2 * Δ - 1) * (2 * (M.length * (Δ - 1)))
                = 2 * ((2 * Δ - 1) * (M.length * (Δ - 1))) := by
                  rw [← Nat.mul_assoc, Nat.mul_comm (2 * Δ - 1) 2, Nat.mul_assoc]
              _ = 2 * (M.length * ((2 * Δ - 1) * (Δ - 1))) := by
                  congr 1
                  rw [← Nat.mul_assoc, Nat.mul_comm (2 * Δ - 1) M.length, Nat.mul_assoc]
          rw [ha, hb]
      _ = 2 * (M.length * (Δ + (2 * Δ - 1) * (Δ - 1))) := by
          rw [← Nat.mul_add, ← Nat.mul_add]
      _ = 2 * (M.length * (2 * Δ * Δ - 2 * Δ + 1)) := by rw [hinner]
  omega

/-- Corollary (linear form of OP-1 lower bound for β_b^-): n ≤ β₀ + |M| * (2*Δ - 1). -/
theorem maximal_bip_matching_lower_bound_linear {n Δ β₀ : Nat}
    (G : SimpleGraph (Fin n)) (M : List (Fin n × Fin n))
    (hΔ : HasMaxDegree G Δ) (hΔpos : 1 ≤ Δ) (hβ : Beta0Le G β₀)
    (hMax : IsMaximalBipMatching G M) :
    n ≤ β₀ + M.length * (2 * Δ - 1) := by
  have hq := maximal_bip_matching_lower_bound_quadratic G M hΔ hΔpos hβ hMax
  have hle : 2 * Δ * Δ - 2 * Δ + 1 ≤ Δ * (2 * Δ - 1) := by
    cases Δ with
    | zero => omega
    | succ d =>
      have h1 : 2 * (d + 1) - 1 = 2 * d + 1 := by omega
      rw [h1]
      have h2 : (d + 1) * (2 * d + 1) = 2 * d * d + 3 * d + 1 := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one, Nat.mul_comm d (2 * d)]
        omega
      have h3 := two_sq_succ d
      omega
  have hmul : M.length * (2 * Δ * Δ - 2 * Δ + 1) ≤ Δ * (M.length * (2 * Δ - 1)) := by
    calc M.length * (2 * Δ * Δ - 2 * Δ + 1)
        ≤ M.length * (Δ * (2 * Δ - 1)) := Nat.mul_le_mul_left M.length hle
      _ = Δ * (M.length * (2 * Δ - 1)) := by
          rw [← Nat.mul_assoc, Nat.mul_comm M.length Δ, Nat.mul_assoc]
  have hcomb : Δ * n ≤ Δ * (β₀ + M.length * (2 * Δ - 1)) := by
    rw [Nat.mul_add]; omega
  exact Nat.le_of_mul_le_mul_left hcomb hΔpos

/-- Corollary (exact bound for |M| = 1, Δ ≥ 2): n ≤ β₀ + (2*Δ - 2). -/
theorem maximal_bip_matching_size_one_bound {n Δ β₀ : Nat}
    (G : SimpleGraph (Fin n)) (M : List (Fin n × Fin n))
    (hΔ : HasMaxDegree G Δ) (hΔ2 : 2 ≤ Δ) (hβ : Beta0Le G β₀)
    (hMax : IsMaximalBipMatching G M) (h1 : M.length = 1) :
    n ≤ β₀ + (2 * Δ - 2) := by
  have hq := maximal_bip_matching_lower_bound_quadratic G M hΔ (by omega) hβ hMax
  rw [h1, Nat.one_mul] at hq
  have hmul : Δ * (2 * Δ - 2) + 1 = 2 * Δ * Δ - 2 * Δ + 1 := by
    cases Δ with
    | zero => omega
    | succ d =>
      have h2 : 2 * (d + 1) - 2 = 2 * d := by omega
      rw [h2]
      have ha : (d + 1) * (2 * d) = 2 * d * d + 2 * d := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm d (2 * d)]
      have hb := two_sq_succ d
      omega
  apply Nat.le_of_not_lt
  intro hlt
  have hge : β₀ + (2 * Δ - 2) + 1 ≤ n := by omega
  have hm := Nat.mul_le_mul_left Δ hge
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_one] at hm
  omega

/-! ## Section 4b: Infinite Tightness and Separation Families (OP-1) -/

/-- Complete graph K_n on Fin n. -/
def completeGraph (n : Nat) : SimpleGraph (Fin n) where
  adj u v := u ≠ v
  symm _ _ h := h.symm
  loopless _ h := h rfl

theorem completeGraph_beta0_le (n : Nat) : Beta0Le (completeGraph n) 1 := by
  intro S hS
  cases S with
  | nil => simp
  | cons a tl =>
    cases tl with
    | nil => simp
    | cons b tl' =>
      exfalso
      have hnd := List.nodup_cons.mp hS.1
      have hne : a ≠ b := fun h => hnd.1 (h ▸ List.mem_cons_self)
      exact hS.2 a List.mem_cons_self b (List.mem_cons_of_mem a List.mem_cons_self) hne

theorem completeGraph_max_deg (n : Nat) : HasMaxDegree (completeGraph n) (n - 1) := by
  intro u L hnd hadj
  have huL : u ∉ L := fun h => hadj u h rfl
  have hnd' : (u :: L).Nodup := List.nodup_cons.mpr ⟨huL, hnd⟩
  have hle := nodup_length_le_fin (u :: L) hnd'
  rw [List.length_cons] at hle
  omega

/-- Tightness of β_i^-(G) ≥ (n - β_0)/Δ and clique bounds on K_n (n ≥ 2). -/
theorem completeGraph_tight_witness (n : Nat) (hn : 2 ≤ n) :
    let u0 : Fin n := ⟨0, by omega⟩
    let u1 : Fin n := ⟨1, by omega⟩
    IsMaximalIndepMatching (completeGraph n) [(u0, u1)] ∧
    IsMaximalBipMatching (completeGraph n) [(u0, u1)] := by
  intro u0 u1
  have hne01 : u0 ≠ u1 := by intro h; have := congrArg Fin.val h; simp [u0, u1] at this
  have hbip : IsBipMatching (completeGraph n) [(u0, u1)] := by
    refine ⟨⟨?_, ?_⟩, fun v => v = u0, ?_, ?_, ?_⟩
    · intro e he
      rcases List.mem_cons.mp he with rfl | hnil
      · exact hne01
      · cases hnil
    · simp [verts, hne01]
    · intro e he
      rcases List.mem_cons.mp he with rfl | hnil
      · exact Or.inl ⟨rfl, hne01.symm⟩
      · cases hnil
    · intro a _ b _ ha hb hab
      exact hab (ha.trans hb.symm)
    · intro a ha b hb hna hnb hab
      simp only [verts, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_cons, List.not_mem_nil, or_false] at ha hb
      rcases ha with rfl | rfl
      · exact hna rfl
      · rcases hb with rfl | rfl
        · exact hnb rfl
        · exact hab rfl
  have hmax_ind : ∀ e : Fin n × Fin n, ¬ IsIndepMatching (completeGraph n) (e :: [(u0, u1)]) := by
    intro e hM
    have hle := indep_matching_le_beta0 (completeGraph n) (e :: [(u0, u1)]) 1 hM
      (completeGraph_beta0_le n)
    simp at hle
  exact ⟨⟨bip_implies_indep _ _ hbip, hmax_ind⟩,
    ⟨hbip, fun e hM => hmax_ind e (bip_implies_indep _ _ hM)⟩⟩

/-- Two K_D cliques on Fin (2*D) joined by a single bridge (0, D):
    order 2*D, max degree D, β₀(B_D) = 2, and [(0, D)] is a maximal bipartite matching
    of size 1, achieving exact equality 2*D = 2 + (2*D - 2) AND strictly violating
    the β_i^- bound n ≤ β₀ + |M| * Δ whenever D ≥ 3. -/
def bridgeCliques (D : Nat) : SimpleGraph (Fin (2 * D)) where
  adj u v :=
    (u.val < D ∧ v.val < D ∧ u ≠ v) ∨
    (D ≤ u.val ∧ D ≤ v.val ∧ u ≠ v) ∨
    (u.val = 0 ∧ v.val = D) ∨
    (u.val = D ∧ v.val = 0)
  symm u v h := by
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h2, h1, h3.symm⟩
    · exact Or.inr (Or.inl ⟨h2, h1, h3.symm⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨h2, h1⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))
  loopless u h := by
    rcases h with ⟨_, _, hne⟩ | ⟨_, _, hne⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hne rfl
    · exact hne rfl
    · omega
    · omega

theorem bridgeCliques_beta0_le (D : Nat) : Beta0Le (bridgeCliques D) 2 := by
  intro S hS
  let S1 := S.filter (fun v => decide (v.val < D))
  let S2 := S.filter (fun v => !decide (v.val < D))
  have hpart := length_filter_add_not (fun v : Fin (2 * D) => decide (v.val < D)) S
  have h1 : S1.length ≤ 1 := by
    cases h : S1 with
    | nil => simp
    | cons a tl =>
      cases tl with
      | nil => simp
      | cons b tl' =>
        exfalso
        have hnd : S1.Nodup := nodup_filter _ hS.1
        rw [h] at hnd
        have hne : a ≠ b := fun heq => (List.nodup_cons.mp hnd).1 (heq ▸ List.mem_cons_self)
        have ha : a ∈ S1 := by rw [h]; exact List.mem_cons_self
        have hb : b ∈ S1 := by rw [h]; exact List.mem_cons_of_mem a List.mem_cons_self
        have haS := (List.mem_filter.mp ha).1
        have haD := of_decide_eq_true (List.mem_filter.mp ha).2
        have hbS := (List.mem_filter.mp hb).1
        have hbD := of_decide_eq_true (List.mem_filter.mp hb).2
        exact hS.2 a haS b hbS (Or.inl ⟨haD, hbD, hne⟩)
  have h2 : S2.length ≤ 1 := by
    cases h : S2 with
    | nil => simp
    | cons a tl =>
      cases tl with
      | nil => simp
      | cons b tl' =>
        exfalso
        have hnd : S2.Nodup := nodup_filter _ hS.1
        rw [h] at hnd
        have hne : a ≠ b := fun heq => (List.nodup_cons.mp hnd).1 (heq ▸ List.mem_cons_self)
        have ha : a ∈ S2 := by rw [h]; exact List.mem_cons_self
        have hb : b ∈ S2 := by rw [h]; exact List.mem_cons_of_mem a List.mem_cons_self
        have haS := (List.mem_filter.mp ha).1
        have haD : D ≤ a.val := by
          have := (List.mem_filter.mp ha).2; simp only [Bool.not_eq_true', decide_eq_false_iff_not] at this; omega
        have hbS := (List.mem_filter.mp hb).1
        have hbD : D ≤ b.val := by
          have := (List.mem_filter.mp hb).2; simp only [Bool.not_eq_true', decide_eq_false_iff_not] at this; omega
        exact hS.2 a haS b hbS (Or.inr (Or.inl ⟨haD, hbD, hne⟩))
  dsimp only [S1, S2] at h1 h2
  omega

theorem bridgeCliques_max_deg (D : Nat) (hD : 1 ≤ D) : HasMaxDegree (bridgeCliques D) D := by
  intro u L hnd hadj
  by_cases hu : u.val < D
  · -- u is in first clique: all neighbors are in {v < D} ∪ {D}
    let L1 := L.filter (fun v => decide (v.val < D))
    let L2 := L.filter (fun v => !decide (v.val < D))
    have hpart := length_filter_add_not (fun v : Fin (2 * D) => decide (v.val < D)) L
    have hL1 : L1.length ≤ D - 1 := by
      have huL1 : u ∉ L1 := fun h => (bridgeCliques D).loopless u (hadj u (List.mem_filter.mp h).1)
      have hnd' : (u :: L1).Nodup := List.nodup_cons.mpr ⟨huL1, nodup_filter _ hnd⟩
      have hsub : ∀ v ∈ u :: L1, v ∈ (List.finRange (2 * D)).filter (fun x => decide (x.val < D)) := by
        intro v hv
        refine List.mem_filter.mpr ⟨mem_finRange_all v, decide_eq_true ?_⟩
        rcases List.mem_cons.mp hv with rfl | htl
        · exact hu
        · exact of_decide_eq_true (List.mem_filter.mp htl).2
      have hle := nodup_length_le_of_subset _ _ hnd' hsub
      -- Length of filter (x < D) on finRange (2*D) is ≤ D
      have hcard : ((List.finRange (2 * D)).filter (fun x => decide (x.val < D))).length ≤ D := by
        have hmap_nd : ∀ (ls : List (Fin (2 * D))), ls.Nodup →
            (∀ a ∈ ls, ∀ b ∈ ls,
              (⟨a.val % D, Nat.mod_lt _ (by omega)⟩ : Fin D) =
              ⟨b.val % D, Nat.mod_lt _ (by omega)⟩ → a = b) →
            (ls.map (fun x => (⟨x.val % D, Nat.mod_lt _ (by omega)⟩ : Fin D))).Nodup := by
          intro ls
          induction ls with
          | nil => intro _ _; exact List.nodup_nil
          | cons a tl ih =>
            intro hsrc hinj
            have h1 := List.nodup_cons.mp hsrc
            rw [List.map_cons, List.nodup_cons]
            refine ⟨?_, ih h1.2 (fun x hx y hy => hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))⟩
            intro hmem
            rcases List.mem_map.mp hmem with ⟨b, hb, heq⟩
            have hab := hinj b (List.mem_cons_of_mem a hb) a List.mem_cons_self heq
            exact h1.1 (hab ▸ hb)
        have hsrc := nodup_filter (fun x : Fin (2 * D) => decide (x.val < D)) (fin_list_nodup (2 * D))
        have hm_nd := hmap_nd _ hsrc (by
          intro a ha b hb heq
          have haD := of_decide_eq_true (List.mem_filter.mp ha).2
          have hbD := of_decide_eq_true (List.mem_filter.mp hb).2
          have hval : a.val % D = b.val % D := congrArg Fin.val heq
          rw [Nat.mod_eq_of_lt haD, Nat.mod_eq_of_lt hbD] at hval
          exact Fin.ext hval)
        have hlen := nodup_length_le_fin _ hm_nd
        simpa using hlen
      rw [List.length_cons] at hle
      omega
    have hL2 : L2.length ≤ 1 := by
      cases h : L2 with
      | nil => simp
      | cons a tl =>
        cases tl with
        | nil => simp
        | cons b tl' =>
          exfalso
          have hnd2 : L2.Nodup := nodup_filter _ hnd
          rw [h] at hnd2
          have hne : a ≠ b := fun heq => (List.nodup_cons.mp hnd2).1 (heq ▸ List.mem_cons_self)
          have ha : a ∈ L2 := by rw [h]; exact List.mem_cons_self
          have hb : b ∈ L2 := by rw [h]; exact List.mem_cons_of_mem a List.mem_cons_self
          have haD : ¬ a.val < D := by
            have := (List.mem_filter.mp ha).2; simp only [Bool.not_eq_true', decide_eq_false_iff_not] at this; exact this
          have hbD : ¬ b.val < D := by
            have := (List.mem_filter.mp hb).2; simp only [Bool.not_eq_true', decide_eq_false_iff_not] at this; exact this
          have hadjA := hadj a (List.mem_filter.mp ha).1
          have hadjB := hadj b (List.mem_filter.mp hb).1
          have ha_eq : a.val = D := by
            rcases hadjA with ⟨_, h2, _⟩ | ⟨h1, _, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ <;> omega
          have hb_eq : b.val = D := by
            rcases hadjB with ⟨_, h2, _⟩ | ⟨h1, _, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ <;> omega
          exact hne (Fin.ext (ha_eq.trans hb_eq.symm))
    dsimp only [L1, L2] at hL1 hL2
    omega
  · -- u is in second clique: symmetric!
    have huD : D ≤ u.val := by omega
    let L1 := L.filter (fun v => decide (D ≤ v.val))
    let L2 := L.filter (fun v => !decide (D ≤ v.val))
    have hpart := length_filter_add_not (fun v : Fin (2 * D) => decide (D ≤ v.val)) L
    have hL1 : L1.length ≤ D - 1 := by
      have huL1 : u ∉ L1 := fun h => (bridgeCliques D).loopless u (hadj u (List.mem_filter.mp h).1)
      have hnd' : (u :: L1).Nodup := List.nodup_cons.mpr ⟨huL1, nodup_filter _ hnd⟩
      have hsub : ∀ v ∈ u :: L1, v ∈ (List.finRange (2 * D)).filter (fun x => decide (D ≤ x.val)) := by
        intro v hv
        refine List.mem_filter.mpr ⟨mem_finRange_all v, decide_eq_true ?_⟩
        rcases List.mem_cons.mp hv with rfl | htl
        · exact huD
        · exact of_decide_eq_true (List.mem_filter.mp htl).2
      have hle := nodup_length_le_of_subset _ _ hnd' hsub
      have hcard : ((List.finRange (2 * D)).filter (fun x => decide (D ≤ x.val))).length ≤ D := by
        have hmap_nd : ∀ (ls : List (Fin (2 * D))), ls.Nodup →
            (∀ a ∈ ls, ∀ b ∈ ls,
              (⟨(a.val - D) % D, Nat.mod_lt _ (by omega)⟩ : Fin D) =
              ⟨(b.val - D) % D, Nat.mod_lt _ (by omega)⟩ → a = b) →
            (ls.map (fun x => (⟨(x.val - D) % D, Nat.mod_lt _ (by omega)⟩ : Fin D))).Nodup := by
          intro ls
          induction ls with
          | nil => intro _ _; exact List.nodup_nil
          | cons a tl ih =>
            intro hsrc hinj
            have h1 := List.nodup_cons.mp hsrc
            rw [List.map_cons, List.nodup_cons]
            refine ⟨?_, ih h1.2 (fun x hx y hy => hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))⟩
            intro hmem
            rcases List.mem_map.mp hmem with ⟨b, hb, heq⟩
            have hab := hinj b (List.mem_cons_of_mem a hb) a List.mem_cons_self heq
            exact h1.1 (hab ▸ hb)
        have hsrc := nodup_filter (fun x : Fin (2 * D) => decide (D ≤ x.val)) (fin_list_nodup (2 * D))
        have hm_nd := hmap_nd _ hsrc (by
          intro a ha b hb heq
          have haD := of_decide_eq_true (List.mem_filter.mp ha).2
          have hbD := of_decide_eq_true (List.mem_filter.mp hb).2
          have hval : (a.val - D) % D = (b.val - D) % D := congrArg Fin.val heq
          have haLt : a.val - D < D := by omega
          have hbLt : b.val - D < D := by omega
          rw [Nat.mod_eq_of_lt haLt, Nat.mod_eq_of_lt hbLt] at hval
          exact Fin.ext (by omega))
        have hlen := nodup_length_le_fin _ hm_nd
        simpa using hlen
      rw [List.length_cons] at hle
      omega
    have hL2 : L2.length ≤ 1 := by
      cases h : L2 with
      | nil => simp
      | cons a tl =>
        cases tl with
        | nil => simp
        | cons b tl' =>
          exfalso
          have hnd2 : L2.Nodup := nodup_filter _ hnd
          rw [h] at hnd2
          have hne : a ≠ b := fun heq => (List.nodup_cons.mp hnd2).1 (heq ▸ List.mem_cons_self)
          have ha : a ∈ L2 := by rw [h]; exact List.mem_cons_self
          have hb : b ∈ L2 := by rw [h]; exact List.mem_cons_of_mem a List.mem_cons_self
          have haD : a.val < D := by
            have := (List.mem_filter.mp ha).2; simp only [Bool.not_eq_true', decide_eq_false_iff_not] at this; omega
          have hbD : b.val < D := by
            have := (List.mem_filter.mp hb).2; simp only [Bool.not_eq_true', decide_eq_false_iff_not] at this; omega
          have hadjA := hadj a (List.mem_filter.mp ha).1
          have hadjB := hadj b (List.mem_filter.mp hb).1
          have ha_eq : a.val = 0 := by
            rcases hadjA with ⟨h1, _, _⟩ | ⟨_, h2, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ <;> omega
          have hb_eq : b.val = 0 := by
            rcases hadjB with ⟨h1, _, _⟩ | ⟨_, h2, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ <;> omega
          exact hne (Fin.ext (ha_eq.trans hb_eq.symm))
    dsimp only [L1, L2] at hL1 hL2
    omega

/-- Separation & Tightness Theorem for β_b^-:
    For every D ≥ 3, in B_D (order 2*D, max degree D, β₀ = 2), the single bridge edge
    M = [(0, D)] is a maximal bipartite matching of size 1.
    Thus n - β₀ = 2*D - 2 achieves equality in maximal_bip_matching_size_one_bound,
    AND n > β₀ + |M| * D (2*D > 2 + D), strictly separating β_b^- from β_i^-. -/
theorem bridgeCliques_maximal_bip_witness (D : Nat) (hD : 3 ≤ D) :
    let u0 : Fin (2 * D) := ⟨0, by omega⟩
    let uD : Fin (2 * D) := ⟨D, by omega⟩
    IsMaximalBipMatching (bridgeCliques D) [(u0, uD)] := by
  intro u0 uD
  have hne : u0 ≠ uD := by intro h; have := congrArg Fin.val h; simp [u0, uD] at this; omega
  refine ⟨⟨⟨?_, ?_⟩, fun v => v = u0, ?_, ?_, ?_⟩, ?_⟩
  · intro e he
    rcases List.mem_cons.mp he with rfl | hnil
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · cases hnil
  · simp [verts, hne]
  · intro e he
    rcases List.mem_cons.mp he with rfl | hnil
    · exact Or.inl ⟨rfl, hne.symm⟩
    · cases hnil
  · intro a _ b _ ha hb hadj
    exact (bridgeCliques D).loopless b ((ha.trans hb.symm) ▸ hadj)
  · intro a ha b hb hna hnb hadj
    simp only [verts, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl
    · exact hna rfl
    · rcases hb with rfl | rfl
      · exact hnb rfl
      · exact (bridgeCliques D).loopless uD hadj
  · -- Maximality: any edge e = (a, b) disjoint from {u0, uD} lies inside one K_D,
    -- forming a triangle with u0 or uD, impossible in a bipartite matching!
    intro e ⟨hm, X, hpart, hindX, hindY⟩
    have hadj := hm.1 e List.mem_cons_self
    have hnd := hm.2
    rw [verts_cons, verts_cons] at hnd
    have h1 := List.nodup_cons.mp hnd
    have h2 := List.nodup_cons.mp h1.2
    have ha_ne0 : e.1 ≠ u0 := fun h => h1.1 (List.mem_cons_of_mem e.2 (h ▸ List.mem_cons_self))
    have ha_neD : e.1 ≠ uD := fun h => h1.1 (List.mem_cons_of_mem e.2 (List.mem_cons_of_mem u0 (h ▸ List.mem_cons_self)))
    have hb_ne0 : e.2 ≠ u0 := fun h => h2.1 (h ▸ List.mem_cons_self)
    have hb_neD : e.2 ≠ uD := fun h => h2.1 (List.mem_cons_of_mem u0 (h ▸ List.mem_cons_self))
    have ha_mem : e.1 ∈ verts (e :: [(u0, uD)]) := by simp [verts]
    have hb_mem : e.2 ∈ verts (e :: [(u0, uD)]) := by simp [verts]
    have h0_mem : u0 ∈ verts (e :: [(u0, uD)]) := by simp [verts]
    have hD_mem : uD ∈ verts (e :: [(u0, uD)]) := by simp [verts]
    -- e.1 and e.2 cannot be connected via the bridge (since neither is u0 or uD)
    rcases hadj with ⟨haD, hbD, _⟩ | ⟨haD, hbD, _⟩ | ⟨h0, _⟩ | ⟨_, h0⟩
    · -- Both in first clique: both adjacent to u0, forming triangle {u0, e.1, e.2}!
      have h0a : (bridgeCliques D).adj u0 e.1 := Or.inl ⟨by simp [u0]; omega, haD, ha_ne0.symm⟩
      have h0b : (bridgeCliques D).adj u0 e.2 := Or.inl ⟨by simp [u0]; omega, hbD, hb_ne0.symm⟩
      rcases hpart e List.mem_cons_self with ⟨hX1, hnX2⟩ | ⟨hX2, hnX1⟩
      · by_cases hX0 : X u0
        · exact hindX u0 h0_mem e.1 ha_mem hX0 hX1 h0a
        · exact hindY u0 h0_mem e.2 hb_mem hX0 hnX2 h0b
      · by_cases hX0 : X u0
        · exact hindX u0 h0_mem e.2 hb_mem hX0 hX2 h0b
        · exact hindY u0 h0_mem e.1 ha_mem hX0 hnX1 h0a
    · -- Both in second clique: both adjacent to uD, forming triangle {uD, e.1, e.2}!
      have hDa : (bridgeCliques D).adj uD e.1 := Or.inr (Or.inl ⟨by simp [uD], haD, ha_neD.symm⟩)
      have hDb : (bridgeCliques D).adj uD e.2 := Or.inr (Or.inl ⟨by simp [uD], hbD, hb_neD.symm⟩)
      rcases hpart e List.mem_cons_self with ⟨hX1, hnX2⟩ | ⟨hX2, hnX1⟩
      · by_cases hXD : X uD
        · exact hindX uD hD_mem e.1 ha_mem hXD hX1 hDa
        · exact hindY uD hD_mem e.2 hb_mem hXD hnX2 hDb
      · by_cases hXD : X uD
        · exact hindX uD hD_mem e.2 hb_mem hXD hX2 hDb
        · exact hindY uD hD_mem e.1 ha_mem hXD hnX1 hDa
    · exact ha_ne0 (Fin.ext h0)
    · exact hb_ne0 (Fin.ext h0)

/-! ## Section 5: Exact Polynomial-Time Karp Reductions (OP-5) -/

/-- Helper: match a Nodup list S of length ≤ n bijectively into Fin n. -/
theorem exists_zip_fin {α : Type} (n : Nat) :
    ∀ (S : List α), S.length ≤ n → S.Nodup →
      ∃ pairs : List (α × Fin n),
        pairs.length = S.length ∧
        (pairs.map Prod.fst) = S ∧
        (pairs.map Prod.snd).Nodup := by
  intro S hlen _
  let idxs : List (Fin n) := (List.finRange n).take S.length
  have hidxs : idxs.length = S.length := by
    simp [idxs, List.length_take, List.length_finRange, Nat.min_eq_left hlen]
  have hzip_fst : ∀ (l₁ : List α) (l₂ : List (Fin n)), l₁.length = l₂.length →
      (l₁.zip l₂).map Prod.fst = l₁ := by
    intro l₁
    induction l₁ with
    | nil => intro l₂ _; cases l₂ <;> rfl
    | cons a tl ih =>
      intro l₂ hlen'
      cases l₂ with
      | nil => simp at hlen'
      | cons j jtl =>
        simp only [List.zip_cons_cons, List.map_cons]
        congr 1; exact ih jtl (by simpa using hlen')
  have hzip_snd : ∀ (l₁ : List α) (l₂ : List (Fin n)), l₁.length = l₂.length →
      (l₁.zip l₂).map Prod.snd = l₂ := by
    intro l₁
    induction l₁ with
    | nil => intro l₂ hlen'; cases l₂ with | nil => rfl | cons _ _ => simp at hlen'
    | cons a tl ih =>
      intro l₂ hlen'
      cases l₂ with
      | nil => simp at hlen'
      | cons j jtl =>
        simp only [List.zip_cons_cons, List.map_cons]
        congr 1; exact ih jtl (by simpa using hlen')
  refine ⟨S.zip idxs, ?_, hzip_fst S idxs hidxs.symm, ?_⟩
  · rw [List.length_zip, hidxs, Nat.min_self]
  · rw [hzip_snd S idxs hidxs.symm]
    exact List.Sublist.nodup (List.take_sublist _ _) (fin_list_nodup n)

/-! ### 5.1: Exact Karp Reduction for Independent Matching (β_i) -/

/-- Join G + K_n on Sum (Fin n) (Fin n) (order 2*n). -/
def joinClique {n : Nat} (G : SimpleGraph (Fin n)) : SimpleGraph (Sum (Fin n) (Fin n)) where
  adj u v :=
    match u, v with
    | Sum.inl x, Sum.inl y => G.adj x y
    | Sum.inr x, Sum.inr y => x ≠ y
    | Sum.inl _, Sum.inr _ => True
    | Sum.inr _, Sum.inl _ => True
  symm u v h := by
    cases u <;> cases v <;> simp_all [G.symm, Ne.symm]
  loopless u h := by
    cases u <;> simp_all [G.loopless]

/-- OP-5 Theorem 1: For every nonempty graph G of order n ≥ 1 and every k ∈ ℕ,
        HasIndepSet G k ↔ HasIndepMatching (G + K_n) k,
    i.e., β_i(G + K_n) = β_0(G). -/
theorem karp_reduction_beta_i {n : Nat} (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) (k : Nat) :
    HasIndepSet G k ↔ HasIndepMatching (joinClique G) k := by
  classical
  constructor
  · rintro ⟨S, hS, hSlen⟩
    have hle : S.length ≤ n := nodup_length_le_fin S hS.1
    rcases exists_zip_fin n S hle hS.1 with ⟨pairs, hplen, hpfst, hpsnd⟩
    let M : List (Sum (Fin n) (Fin n) × Sum (Fin n) (Fin n)) :=
      pairs.map (fun p => (Sum.inl p.1, Sum.inr p.2))
    refine ⟨M, ⟨⟨?_, ?_⟩, fun v => match v with | Sum.inl _ => True | Sum.inr _ => False, ?_, ?_⟩, ?_⟩
    · intro e he
      rcases List.mem_map.mp he with ⟨p, _, rfl⟩
      trivial
    · -- verts M is Nodup because fst is S (Nodup) and snd is Nodup, and Sum.inl ≠ Sum.inr
      have hnd_pair : (pairs.map Prod.fst).Nodup := hpfst ▸ hS.1
      clear hS hSlen hle hplen hpfst
      induction pairs with
      | nil => exact List.nodup_nil
      | cons p tl ih =>
        rw [List.map_cons] at hnd_pair hpsnd
        have h1 := List.nodup_cons.mp hnd_pair
        have h2 := List.nodup_cons.mp hpsnd
        simp only [M, List.map_cons, verts_cons, List.nodup_cons]
        refine ⟨?_, ?_, ih h2.2 h1.2⟩
        · intro hmem
          rcases List.mem_cons.mp hmem with heq | hrest
          · cases heq
          · rcases mem_verts_iff.mp hrest with ⟨e, he, hv | hv⟩
            · rcases List.mem_map.mp he with ⟨q, hq, rfl⟩
              have heq : p.1 = q.1 := Sum.inl.inj hv
              exact h1.1 (heq ▸ List.mem_map.mpr ⟨q, hq, rfl⟩)
            · rcases List.mem_map.mp he with ⟨q, _, rfl⟩
              cases hv
        · intro hmem
          rcases mem_verts_iff.mp hmem with ⟨e, he, hv | hv⟩
          · rcases List.mem_map.mp he with ⟨q, _, rfl⟩
            cases hv
          · rcases List.mem_map.mp he with ⟨q, hq, rfl⟩
            have heq : p.2 = q.2 := Sum.inr.inj hv
            exact h2.1 (heq ▸ List.mem_map.mpr ⟨q, hq, rfl⟩)
    · intro e he
      rcases List.mem_map.mp he with ⟨p, _, rfl⟩
      exact Or.inl ⟨trivial, fun h => h⟩
    · intro u hu v hv hXu hXv hadj
      cases u with
      | inr _ => exact hXu
      | inl x =>
        cases v with
        | inr _ => exact hXv
        | inl y =>
          have hxS : x ∈ S := by
            rcases mem_verts_iff.mp hu with ⟨e, he, heq | heq⟩
            · rcases List.mem_map.mp he with ⟨p, hp, rfl⟩
              have := Sum.inl.inj heq
              rw [← hpfst, this]; exact List.mem_map.mpr ⟨p, hp, rfl⟩
            · rcases List.mem_map.mp he with ⟨p, _, rfl⟩; cases heq
          have hyS : y ∈ S := by
            rcases mem_verts_iff.mp hv with ⟨e, he, heq | heq⟩
            · rcases List.mem_map.mp he with ⟨p, hp, rfl⟩
              have := Sum.inl.inj heq
              rw [← hpfst, this]; exact List.mem_map.mpr ⟨p, hp, rfl⟩
            · rcases List.mem_map.mp he with ⟨p, _, rfl⟩; cases heq
          exact hS.2 x hxS y hyS hadj
    · simp [M, hplen, hSlen]
  · rintro ⟨M, ⟨hm, X, hpart, hindX⟩, hMlen⟩
    let SX := pickSide X M
    have hSX_nd : SX.Nodup := pickSide_nodup X hm.2
    have hSX_len : SX.length = k := (pickSide_length X M).trans hMlen
    have hSX_ind : IsIndepSet (joinClique G) SX := by
      refine ⟨hSX_nd, fun u hu v hv => hindX u (pickSide_mem_verts X hu) v (pickSide_mem_verts X hv)
        (pickSide_holds X hpart hu) (pickSide_holds X hpart hv)⟩
    by_cases hright : ∃ y : Fin n, Sum.inr y ∈ SX
    · -- Any vertex in K_n is adjacent to every other vertex in G + K_n, so |SX| = 1!
      rcases hright with ⟨y, hySX⟩
      have hk1 : k = 1 := by
        cases h : SX with
        | nil => rw [h] at hySX; cases hySX
        | cons a tl =>
          cases tl with
          | nil => rw [h] at hSX_len; simpa using hSX_len.symm
          | cons b tl' =>
            exfalso
            have ha : a ∈ SX := by rw [h]; exact List.mem_cons_self
            have hb : b ∈ SX := by rw [h]; exact List.mem_cons_of_mem a List.mem_cons_self
            have hne : a ≠ b := by
              rw [h] at hSX_nd; exact fun heq => (List.nodup_cons.mp hSX_nd).1 (heq ▸ List.mem_cons_self)
            have hchoose : ∃ z ∈ SX, z ≠ Sum.inr y := by
              by_cases hay : a = Sum.inr y
              · exact ⟨b, hb, fun hby => hne (hay.trans hby.symm)⟩
              · exact ⟨a, ha, hay⟩
            rcases hchoose with ⟨z, hzSX, hzne⟩
            cases z with
            | inl x => exact hSX_ind.2 (Sum.inr y) hySX (Sum.inl x) hzSX trivial
            | inr x => exact hSX_ind.2 (Sum.inr y) hySX (Sum.inr x) hzSX (fun heq => hzne (congrArg Sum.inr heq.symm))
      subst hk1
      refine ⟨[⟨0, by omega⟩], ⟨List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, ?_⟩, rfl⟩
      intro u hu v hv hadj
      rcases List.mem_singleton.mp hu with rfl
      rcases List.mem_singleton.mp hv with rfl
      exact G.loopless _ hadj
    · -- All vertices of SX are in Sum.inl, so SX projects to an independent set of G of size k!
      have hall_left : ∀ z ∈ SX, ∃ x : Fin n, z = Sum.inl x := by
        intro z hz
        cases z with
        | inl x => exact ⟨x, rfl⟩
        | inr y => exact absurd ⟨y, hz⟩ hright
      let f : Sum (Fin n) (Fin n) → Option (Fin n) := fun z =>
        match z with | Sum.inl x => some x | Sum.inr _ => none
      let S : List (Fin n) := SX.filterMap f
      have hS_len : S.length = SX.length := by
        have haux : ∀ (L : List (Sum (Fin n) (Fin n))),
            (∀ z ∈ L, ∃ x : Fin n, z = Sum.inl x) → (L.filterMap f).length = L.length := by
          intro L
          induction L with
          | nil => intro _; rfl
          | cons a tl ih =>
            intro hall
            rcases hall a List.mem_cons_self with ⟨x, rfl⟩
            simp [f, ih (fun z hz => hall z (List.mem_cons_of_mem _ hz))]
        exact haux SX hall_left
      have hS_mem : ∀ x, x ∈ S ↔ Sum.inl x ∈ SX := by
        intro x
        simp only [S, f, List.mem_filterMap]
        constructor
        · rintro ⟨z, hz, hopt⟩
          cases z with
          | inl x' => cases hopt; exact hz
          | inr _ => cases hopt
        · intro h; exact ⟨Sum.inl x, h, rfl⟩
      have hS_nd : S.Nodup := by
        have haux : ∀ (L : List (Sum (Fin n) (Fin n))), L.Nodup →
            (∀ z ∈ L, ∃ x : Fin n, z = Sum.inl x) → (L.filterMap f).Nodup := by
          intro L
          induction L with
          | nil => intro _ _; exact List.nodup_nil
          | cons a tl ih =>
            intro hnd hall
            have h1 := List.nodup_cons.mp hnd
            rcases hall a List.mem_cons_self with ⟨x, rfl⟩
            simp only [f, List.filterMap_cons, List.nodup_cons]
            refine ⟨?_, ih h1.2 (fun z hz => hall z (List.mem_cons_of_mem _ hz))⟩
            intro hmem
            rcases List.mem_filterMap.mp hmem with ⟨z, hz, hopt⟩
            cases z with
            | inl x' => cases hopt; exact h1.1 hz
            | inr _ => cases hopt
        exact haux SX hSX_nd hall_left
      refine ⟨S, ⟨hS_nd, ?_⟩, hS_len.trans hSX_len⟩
      intro u hu v hv hadj
      exact hSX_ind.2 (Sum.inl u) ((hS_mem u).mp hu) (Sum.inl v) ((hS_mem v).mp hv) hadj

/-! ### 5.2: Exact Karp Reduction for Bipartite Matching (β_b) -/

/-- Join G + \bar{K}_n on Sum (Fin n) (Fin n) (order 2*n). -/
def joinIndep {n : Nat} (G : SimpleGraph (Fin n)) : SimpleGraph (Sum (Fin n) (Fin n)) where
  adj u v :=
    match u, v with
    | Sum.inl x, Sum.inl y => G.adj x y
    | Sum.inr _, Sum.inr _ => False
    | Sum.inl _, Sum.inr _ => True
    | Sum.inr _, Sum.inl _ => True
  symm u v h := by
    cases u <;> cases v <;> simp_all [G.symm]
  loopless u h := by
    cases u <;> simp_all [G.loopless]

/-- OP-5 Theorem 2: For every graph G of order n and every k ∈ ℕ,
        HasIndepSet G k ↔ HasBipMatching (G + \bar{K}_n) k,
    i.e., β_b(G + \bar{K}_n) = β_0(G). -/
theorem karp_reduction_beta_b {n : Nat} (G : SimpleGraph (Fin n)) (k : Nat) :
    HasIndepSet G k ↔ HasBipMatching (joinIndep G) k := by
  classical
  constructor
  · rintro ⟨S, hS, hSlen⟩
    have hle : S.length ≤ n := nodup_length_le_fin S hS.1
    rcases exists_zip_fin n S hle hS.1 with ⟨pairs, hplen, hpfst, hpsnd⟩
    let M : List (Sum (Fin n) (Fin n) × Sum (Fin n) (Fin n)) :=
      pairs.map (fun p => (Sum.inl p.1, Sum.inr p.2))
    refine ⟨M, ⟨⟨?_, ?_⟩, fun v => match v with | Sum.inl _ => True | Sum.inr _ => False, ?_, ?_, ?_⟩, ?_⟩
    · intro e he
      rcases List.mem_map.mp he with ⟨p, _, rfl⟩
      trivial
    · have hnd_pair : (pairs.map Prod.fst).Nodup := hpfst ▸ hS.1
      clear hS hSlen hle hplen hpfst
      induction pairs with
      | nil => exact List.nodup_nil
      | cons p tl ih =>
        rw [List.map_cons] at hnd_pair hpsnd
        have h1 := List.nodup_cons.mp hnd_pair
        have h2 := List.nodup_cons.mp hpsnd
        simp only [M, List.map_cons, verts_cons, List.nodup_cons]
        refine ⟨?_, ?_, ih h2.2 h1.2⟩
        · intro hmem
          rcases List.mem_cons.mp hmem with heq | hrest
          · cases heq
          · rcases mem_verts_iff.mp hrest with ⟨e, he, hv | hv⟩
            · rcases List.mem_map.mp he with ⟨q, hq, rfl⟩
              have heq : p.1 = q.1 := Sum.inl.inj hv
              exact h1.1 (heq ▸ List.mem_map.mpr ⟨q, hq, rfl⟩)
            · rcases List.mem_map.mp he with ⟨q, _, rfl⟩; cases hv
        · intro hmem
          rcases mem_verts_iff.mp hmem with ⟨e, he, hv | hv⟩
          · rcases List.mem_map.mp he with ⟨q, _, rfl⟩; cases hv
          · rcases List.mem_map.mp he with ⟨q, hq, rfl⟩
            have heq : p.2 = q.2 := Sum.inr.inj hv
            exact h2.1 (heq ▸ List.mem_map.mpr ⟨q, hq, rfl⟩)
    · intro e he
      rcases List.mem_map.mp he with ⟨p, _, rfl⟩
      exact Or.inl ⟨trivial, fun h => h⟩
    · intro u hu v hv hXu hXv hadj
      cases u with
      | inr _ => exact hXu
      | inl x =>
        cases v with
        | inr _ => exact hXv
        | inl y =>
          have hxS : x ∈ S := by
            rcases mem_verts_iff.mp hu with ⟨e, he, heq | heq⟩
            · rcases List.mem_map.mp he with ⟨p, hp, rfl⟩
              have := Sum.inl.inj heq
              rw [← hpfst, this]; exact List.mem_map.mpr ⟨p, hp, rfl⟩
            · rcases List.mem_map.mp he with ⟨p, _, rfl⟩; cases heq
          have hyS : y ∈ S := by
            rcases mem_verts_iff.mp hv with ⟨e, he, heq | heq⟩
            · rcases List.mem_map.mp he with ⟨p, hp, rfl⟩
              have := Sum.inl.inj heq
              rw [← hpfst, this]; exact List.mem_map.mpr ⟨p, hp, rfl⟩
            · rcases List.mem_map.mp he with ⟨p, _, rfl⟩; cases heq
          exact hS.2 x hxS y hyS hadj
    · intro u _ v _ hnXu hnXv hadj
      cases u with
      | inl _ => exact hnXu trivial
      | inr _ =>
        cases v with
        | inl _ => exact hnXv trivial
        | inr _ => exact hadj
    · simp [M, hplen, hSlen]
  · rintro ⟨M, ⟨hm, X, hpart, hindX, hindY⟩, hMlen⟩
    -- Project whichever side (SX or SY) lies completely inside Sum.inl!
    let SX := pickSide X M
    let SY := pickSide (fun v => ¬ X v) M
    have hpartY : ∀ e ∈ M, (¬ X e.1 ∧ ¬ ¬ X e.2) ∨ (¬ X e.2 ∧ ¬ ¬ X e.1) := by
      intro e he
      rcases hpart e he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨h2, fun h => h h1⟩
      · exact Or.inl ⟨h2, fun h => h h1⟩
    have project_left : ∀ (L : List (Sum (Fin n) (Fin n))),
        IsIndepSet (joinIndep G) L → L.length = k →
        (∀ z ∈ L, ∃ x : Fin n, z = Sum.inl x) → HasIndepSet G k := by
      intro L hL hLlen hall
      let S := L.filterMap (fun z => match z with | Sum.inl x => some x | Sum.inr _ => none)
      have hS_len : S.length = L.length := by
        clear hL hLlen
        induction L with
        | nil => rfl
        | cons a tl ih =>
          rcases hall a List.mem_cons_self with ⟨x, rfl⟩
          simp [S, ih (fun z hz => hall z (List.mem_cons_of_mem _ hz))]
      have hS_mem : ∀ x, x ∈ S ↔ Sum.inl x ∈ L := by
        intro x; simp only [S, List.mem_filterMap]
        constructor
        · rintro ⟨z, hz, hopt⟩; cases z with | inl x' => cases hopt; exact hz | inr _ => cases hopt
        · intro h; exact ⟨Sum.inl x, h, rfl⟩
      have hS_nd : S.Nodup := by
        have haux : ∀ (L' : List (Sum (Fin n) (Fin n))), L'.Nodup →
            (∀ z ∈ L', ∃ x : Fin n, z = Sum.inl x) →
            (L'.filterMap (fun z => match z with | Sum.inl x => some x | Sum.inr _ => none)).Nodup := by
          intro L'
          induction L' with
          | nil => intro _ _; exact List.nodup_nil
          | cons a tl ih =>
            intro hnd hall'
            have h1 := List.nodup_cons.mp hnd
            rcases hall' a List.mem_cons_self with ⟨x, rfl⟩
            simp only [List.filterMap_cons, List.nodup_cons]
            refine ⟨?_, ih h1.2 (fun z hz => hall' z (List.mem_cons_of_mem _ hz))⟩
            intro hmem
            rcases List.mem_filterMap.mp hmem with ⟨z, hz, hopt⟩
            cases z with | inl x' => cases hopt; exact h1.1 hz | inr _ => cases hopt
        exact haux L hL.1 hall
      exact ⟨S, ⟨hS_nd, fun u hu v hv hadj =>
        hL.2 (Sum.inl u) ((hS_mem u).mp hu) (Sum.inl v) ((hS_mem v).mp hv) hadj⟩,
        hS_len.trans hLlen⟩
    have hSX_ind : IsIndepSet (joinIndep G) SX :=
      ⟨pickSide_nodup X hm.2, fun u hu v hv =>
        hindX u (pickSide_mem_verts X hu) v (pickSide_mem_verts X hv)
          (pickSide_holds X hpart hu) (pickSide_holds X hpart hv)⟩
    have hSY_ind : IsIndepSet (joinIndep G) SY :=
      ⟨pickSide_nodup (fun v => ¬ X v) hm.2, fun u hu v hv =>
        hindY u (pickSide_mem_verts (fun v => ¬ X v) hu) v (pickSide_mem_verts (fun v => ¬ X v) hv)
          (pickSide_holds (fun v => ¬ X v) hpartY hu) (pickSide_holds (fun v => ¬ X v) hpartY hv)⟩
    by_cases hXright : ∃ y : Fin n, Sum.inr y ∈ SX
    · -- SX contains a right vertex, so SX ⊆ Sum.inr; hence every edge of M has its Y-endpoint in Sum.inl!
      rcases hXright with ⟨y0, hy0⟩
      apply project_left SY hSY_ind ((pickSide_length (fun v => ¬ X v) M).trans hMlen)
      intro z hzSY
      cases z with
      | inl x => exact ⟨x, rfl⟩
      | inr y =>
        -- z = Sum.inr y ∈ SY, so its matching partner w ∈ SX must be adjacent to Sum.inr y,
        -- hence w = Sum.inl x, contradicting that SX is independent and contains Sum.inr y0!
        exfalso
        have hzM : Sum.inr y ∈ verts M := pickSide_mem_verts (fun v => ¬ X v) hzSY
        have hnz : ¬ X (Sum.inr y) := pickSide_holds (fun v => ¬ X v) hpartY hzSY
        rcases mem_verts_iff.mp hzM with ⟨e, heM, heq | heq⟩
        · have hadj := hm.1 e heM
          rw [← heq] at hadj
          cases he2 : e.2 with
          | inr _ => rw [he2] at hadj; exact hadj
          | inl x =>
            have hXe2 : X e.2 := by
              rcases hpart e heM with ⟨h1, _⟩ | ⟨h2, _⟩
              · exact absurd (heq ▸ h1) hnz
              · exact h2
            have he2SX : Sum.inl x ∈ SX := (mem_pickSide_iff X hpart).mpr
              ⟨mem_verts_iff.mpr ⟨e, heM, Or.inr he2.symm⟩, he2 ▸ hXe2⟩
            exact hSX_ind.2 (Sum.inr y0) hy0 (Sum.inl x) he2SX trivial
        · have hadj := hm.1 e heM
          rw [← heq] at hadj
          cases he1 : e.1 with
          | inr _ => rw [he1] at hadj; exact hadj
          | inl x =>
            have hXe1 : X e.1 := by
              rcases hpart e heM with ⟨h1, _⟩ | ⟨h2, _⟩
              · exact h1
              · exact absurd (heq ▸ h2) hnz
            have he1SX : Sum.inl x ∈ SX := (mem_pickSide_iff X hpart).mpr
              ⟨mem_verts_iff.mpr ⟨e, heM, Or.inl he1.symm⟩, he1 ▸ hXe1⟩
            exact hSX_ind.2 (Sum.inr y0) hy0 (Sum.inl x) he1SX trivial
    · -- SX has no right vertex, so SX ⊆ Sum.inl directly!
      apply project_left SX hSX_ind ((pickSide_length X M).trans hMlen)
      intro z hzSX
      cases z with
      | inl x => exact ⟨x, rfl⟩
      | inr y => exact absurd ⟨y, hzSX⟩ hXright

/-! ### 5.3: Exact Karp Reduction for cnbr and onbr Matchings (β_cn, β_on) -/

/-- Five disjoint copies 5G of a graph G (vertex type Fin 5 × V). -/
def fiveCopies {V : Type} (G : SimpleGraph V) : SimpleGraph (Fin 5 × V) where
  adj u v := u.1 = v.1 ∧ G.adj u.2 v.2
  symm _ _ h := ⟨h.1.symm, G.symm _ _ h.2⟩
  loopless _ h := G.loopless _ h.2

/-- Vertex type for the polynomial-size gadget H(G') (size 2*N + N^2 + 2 = O(N^2)). -/
inductive HVert (V : Type) where
  | a : V → HVert V
  | b : V → HVert V
  | w : V → V → HVert V
  | z1 : HVert V
  | z2 : HVert V
  deriving DecidableEq

/-- The gadget graph H(G'):
    - edges (a v, b v), (z1, a v), (z2, b v) for every v ∈ V;
    - whenever G'.adj u v, w u v is adjacent to a u, b u, a v, b v, z1, z2;
    - whenever ¬ G'.adj u v, w u v is isolated. -/
def HGraph {V : Type} (G : SimpleGraph V) : SimpleGraph (HVert V) where
  adj x y :=
    match x, y with
    | HVert.a v, HVert.b v' => v = v'
    | HVert.b v, HVert.a v' => v = v'
    | HVert.z1, HVert.a _ => True
    | HVert.a _, HVert.z1 => True
    | HVert.z2, HVert.b _ => True
    | HVert.b _, HVert.z2 => True
    | HVert.w u v, HVert.a t => G.adj u v ∧ (t = u ∨ t = v)
    | HVert.a t, HVert.w u v => G.adj u v ∧ (t = u ∨ t = v)
    | HVert.w u v, HVert.b t => G.adj u v ∧ (t = u ∨ t = v)
    | HVert.b t, HVert.w u v => G.adj u v ∧ (t = u ∨ t = v)
    | HVert.w u v, HVert.z1 => G.adj u v
    | HVert.z1, HVert.w u v => G.adj u v
    | HVert.w u v, HVert.z2 => G.adj u v
    | HVert.z2, HVert.w u v => G.adj u v
    | _, _ => False
  symm x y h := by
    cases x <;> cases y <;> simp_all
  loopless x h := by
    cases x <;> exact h

/-- Forward direction: any independent set of size k in G' gives a cnbr-matching
    (and hence onbr-matching) of size k in H(G'). -/
theorem indepSet_to_cnbr {V : Type} (G : SimpleGraph V) (k : Nat)
    (h : HasIndepSet G k) : HasCnbrMatching (HGraph G) k := by
  rcases h with ⟨S, hS, hSlen⟩
  let M : List (HVert V × HVert V) := S.map (fun v => (HVert.a v, HVert.b v))
  refine ⟨M, ⟨⟨?_, ?_⟩, ?_⟩, by simp [M, hSlen]⟩
  · intro e he
    rcases List.mem_map.mp he with ⟨v, _, rfl⟩
    rfl
  · have hnd := hS.1
    clear hS hSlen
    induction S with
    | nil => exact List.nodup_nil
    | cons x tl ih =>
      have h1 := List.nodup_cons.mp hnd
      simp only [M, List.map_cons, verts_cons, List.nodup_cons]
      refine ⟨?_, ?_, ih h1.2⟩
      · intro hmem
        rcases List.mem_cons.mp hmem with heq | hrest
        · cases heq
        · rcases mem_verts_iff.mp hrest with ⟨e, he, hv | hv⟩
          · rcases List.mem_map.mp he with ⟨y, hy, rfl⟩
            cases hv; exact h1.1 hy
          · rcases List.mem_map.mp he with ⟨y, _, rfl⟩; cases hv
      · intro hmem
        rcases mem_verts_iff.mp hmem with ⟨e, he, hv | hv⟩
        · rcases List.mem_map.mp he with ⟨y, _, rfl⟩; cases hv
        · rcases List.mem_map.mp he with ⟨y, hy, rfl⟩
          cases hv; exact h1.1 hy
  · intro e₁ he₁ e₂ he₂ hne hcn
    rcases List.mem_map.mp he₁ with ⟨u, hu, rfl⟩
    rcases List.mem_map.mp he₂ with ⟨v, hv, rfl⟩
    have huv : u ≠ v := fun h => hne (by subst h; rfl)
    rcases hcn with ⟨x, h1, h2, h3, h4⟩
    cases x with
    | a t =>
      rcases h1 with h1 | h1 <;> rcases h3 with h3 | h3
      · cases h1; cases h3; exact huv rfl
      · exact h3
      · exact h1
      · exact h1
    | b t =>
      rcases h2 with h2 | h2 <;> rcases h4 with h4 | h4
      · cases h2; cases h4; exact huv rfl
      · exact h4
      · exact h2
      · exact h2
    | z1 =>
      rcases h2 with h2 | h2
      · cases h2
      · exact h2
    | z2 =>
      rcases h1 with h1 | h1
      · cases h1
      · exact h1
    | w p q =>
      have hpq : G.adj p q := by
        rcases h1 with h1 | h1
        · cases h1
        · exact h1.1
      have hu_pq : u = p ∨ u = q := by
        rcases h1 with h1 | h1
        · cases h1
        · exact h1.2
      have hv_pq : v = p ∨ v = q := by
        rcases h3 with h3 | h3
        · cases h3
        · exact h3.2
      rcases hu_pq with rfl | rfl <;> rcases hv_pq with rfl | rfl
      · exact huv rfl
      · exact hS.2 u hu v hv hpq
      · exact hS.2 u hu v hv (G.symm _ _ hpq)
      · exact huv rfl

/-- Backward direction: any onbr-matching of size m in H(G') yields an independent set
    of size k in G' with m ≤ k + 4! -/
theorem onbr_to_indepSet {V : Type} [DecidableEq V] (G : SimpleGraph V) (m : Nat)
    (h : HasOnbrMatching (HGraph G) m) :
    ∃ k : Nat, HasIndepSet G k ∧ m ≤ k + 4 := by
  rcases h with ⟨M, ⟨hm, honbr⟩, hMlen⟩
  -- Classify edges of M into 4 buckets:
  --   isAB: edges between a v and b v
  --   isWA: edges between w p q and a t
  --   isWB: edges between w p q and b t
  --   isZ1: edges incident to z1
  --   isZ2: edges incident to z2
  let isAB : HVert V × HVert V → Bool := fun e =>
    match e.1, e.2 with
    | HVert.a _, HVert.b _ => true
    | HVert.b _, HVert.a _ => true
    | _, _ => false
  let isWA : HVert V × HVert V → Bool := fun e =>
    match e.1, e.2 with
    | HVert.w _ _, HVert.a _ => true
    | HVert.a _, HVert.w _ _ => true
    | _, _ => false
  let isWB : HVert V × HVert V → Bool := fun e =>
    match e.1, e.2 with
    | HVert.w _ _, HVert.b _ => true
    | HVert.b _, HVert.w _ _ => true
    | _, _ => false
  let isZ1 : HVert V × HVert V → Bool := fun e =>
    match e.1, e.2 with
    | HVert.z1, _ => true
    | _, HVert.z1 => true
    | _, _ => false
  let isZ2 : HVert V × HVert V → Bool := fun e =>
    match e.1, e.2 with
    | HVert.z2, _ => true
    | _, HVert.z2 => true
    | _, _ => false
  have hM_nd : M.Nodup := by
    have haux : ∀ (L : List (HVert V × HVert V)), (verts L).Nodup → L.Nodup := by
      intro L
      induction L with
      | nil => intro _; exact List.nodup_nil
      | cons e tl ih =>
        intro hnd
        rw [verts_cons] at hnd
        have h1 := List.nodup_cons.mp hnd
        have h2 := List.nodup_cons.mp h1.2
        rw [List.nodup_cons]
        refine ⟨?_, ih h2.2⟩
        intro hmem
        exact h1.1 (List.mem_cons_of_mem e.2 (mem_verts_iff.mpr ⟨e, hmem, Or.inl rfl⟩))
    exact haux M hm.2
  -- Every edge of M belongs to one of the 5 buckets!
  have hcover : ∀ e ∈ M, isAB e = true ∨ isWA e = true ∨ isWB e = true ∨ isZ1 e = true ∨ isZ2 e = true := by
    intro e he
    have hadj := hm.1 e he
    rcases e with ⟨x, y⟩
    cases x <;> cases y <;> simp [HGraph] at hadj <;> simp [isAB, isWA, isWB, isZ1, isZ2]
  -- Bucket length bound: M.length ≤ sum of the 5 filtered bucket lengths
  have hsum_buckets :
      M.length ≤ (M.filter isAB).length + (M.filter isWA).length +
                 (M.filter isWB).length + (M.filter isZ1).length + (M.filter isZ2).length := by
    have haux : ∀ (L : List (HVert V × HVert V)),
        (∀ e ∈ L, isAB e = true ∨ isWA e = true ∨ isWB e = true ∨ isZ1 e = true ∨ isZ2 e = true) →
        L.length ≤ (L.filter isAB).length + (L.filter isWA).length +
                   (L.filter isWB).length + (L.filter isZ1).length + (L.filter isZ2).length := by
      intro L
      induction L with
      | nil => intro _; simp
      | cons e tl ih =>
        intro hcov
        have ihtl := ih (fun x hx => hcov x (List.mem_cons_of_mem e hx))
        have hstep : ∀ (p : HVert V × HVert V → Bool),
            (tl.filter p).length ≤ ((e :: tl).filter p).length := by
          intro p; cases hp : p e <;> simp [hp]
        have h1 := hstep isAB; have h2 := hstep isWA; have h3 := hstep isWB
        have h4 := hstep isZ1; have h5 := hstep isZ2
        rcases hcov e List.mem_cons_self with hc | hc | hc | hc | hc
        · have : ((e :: tl).filter isAB).length = (tl.filter isAB).length + 1 := by simp [hc]
          rw [List.length_cons]; omega
        · have : ((e :: tl).filter isWA).length = (tl.filter isWA).length + 1 := by simp [hc]
          rw [List.length_cons]; omega
        · have : ((e :: tl).filter isWB).length = (tl.filter isWB).length + 1 := by simp [hc]
          rw [List.length_cons]; omega
        · have : ((e :: tl).filter isZ1).length = (tl.filter isZ1).length + 1 := by simp [hc]
          rw [List.length_cons]; omega
        · have : ((e :: tl).filter isZ2).length = (tl.filter isZ2).length + 1 := by simp [hc]
          rw [List.length_cons]; omega
    exact haux M hcover
  -- Helper: two distinct edges in M with both endpoints adjacent to a common vertex z contradict onbr!
  have hle_one_of_common : ∀ (p : HVert V × HVert V → Bool) (z : HVert V),
      (∀ e ∈ M, p e = true → (HGraph G).adj z e.1 ∧ (HGraph G).adj z e.2) →
      (M.filter p).length ≤ 1 := by
    intro p z hadj_z
    cases h : M.filter p with
    | nil => simp
    | cons e₁ tl =>
      cases tl with
      | nil => simp
      | cons e₂ tl' =>
        exfalso
        have hndf := nodup_filter p hM_nd
        rw [h] at hndf
        have hne : e₁ ≠ e₂ := fun heq => (List.nodup_cons.mp hndf).1 (heq ▸ List.mem_cons_self)
        have h1 : e₁ ∈ M.filter p := by rw [h]; exact List.mem_cons_self
        have h2 : e₂ ∈ M.filter p := by rw [h]; exact List.mem_cons_of_mem e₁ List.mem_cons_self
        have hm1 := List.mem_filter.mp h1
        have hm2 := List.mem_filter.mp h2
        have hz1 := hadj_z e₁ hm1.1 hm1.2
        have hz2 := hadj_z e₂ hm2.1 hm2.2
        exact honbr e₁ hm1.1 e₂ hm2.1 hne ⟨z, hz1.1, hz1.2, hz2.1, hz2.2⟩
  -- |M.filter isWA| ≤ 1 (all inside N(z1))
  have hWA_le : (M.filter isWA).length ≤ 1 := by
    apply hle_one_of_common isWA HVert.z1
    intro e he hwa
    have hadj := hm.1 e he
    rcases e with ⟨x, y⟩
    cases x <;> cases y <;> simp [isWA] at hwa
    · exact ⟨trivial, hadj.1⟩
    · exact ⟨hadj.1, trivial⟩
  -- |M.filter isWB| ≤ 1 (all inside N(z2))
  have hWB_le : (M.filter isWB).length ≤ 1 := by
    apply hle_one_of_common isWB HVert.z2
    intro e he hwb
    have hadj := hm.1 e he
    rcases e with ⟨x, y⟩
    cases x <;> cases y <;> simp [isWB] at hwb
    · exact ⟨trivial, hadj.1⟩
    · exact ⟨hadj.1, trivial⟩
  -- Helper: at most 1 edge of M is incident to a given vertex z (since M is a matching!)
  have hle_one_incident : ∀ (p : HVert V × HVert V → Bool) (z : HVert V),
      (∀ e ∈ M, p e = true → e.1 = z ∨ e.2 = z) →
      (M.filter p).length ≤ 1 := by
    intro p z hinc
    -- Proof by induction on M: if z appears in two edges of M, verts M is not Nodup
    have haux : ∀ (L : List (HVert V × HVert V)), (verts L).Nodup →
        (∀ e ∈ L, p e = true → e.1 = z ∨ e.2 = z) → (L.filter p).length ≤ 1 := by
      intro L
      induction L with
      | nil => intro _ _; simp
      | cons e tl ih =>
        intro hnd hinc'
        rw [verts_cons] at hnd
        have h1 := List.nodup_cons.mp hnd
        have h2 := List.nodup_cons.mp h1.2
        cases hpe : p e
        · simp only [List.filter_cons, hpe]
          exact ih h2.2 (fun x hx => hinc' x (List.mem_cons_of_mem e hx))
        · simp only [List.filter_cons, hpe, ↓reduceIte, List.length_cons]
          have hz_e := hinc' e List.mem_cons_self hpe
          have htl_nil : tl.filter p = [] := by
            cases htf : tl.filter p with
            | nil => rfl
            | cons e' _ =>
              exfalso
              have he' : e' ∈ tl.filter p := by rw [htf]; exact List.mem_cons_self
              have hm' := List.mem_filter.mp he'
              have hz_e' := hinc' e' (List.mem_cons_of_mem e hm'.1) hm'.2
              have hz_tl : z ∈ verts tl := mem_verts_iff.mpr ⟨e', hm'.1, hz_e'.imp Eq.symm Eq.symm⟩
              rcases hz_e with rfl | rfl
              · exact h1.1 (List.mem_cons_of_mem e.2 hz_tl)
              · exact h2.1 hz_tl
          rw [htl_nil]; simp
    exact haux M hm.2 hinc
  have hZ1_le : (M.filter isZ1).length ≤ 1 := by
    apply hle_one_incident isZ1 HVert.z1
    intro e _ hz1
    rcases e with ⟨x, y⟩
    cases x <;> cases y <;> simp [isZ1] at hz1 <;> simp
  have hZ2_le : (M.filter isZ2).length ≤ 1 := by
    apply hle_one_incident isZ2 HVert.z2
    intro e _ hz2
    rcases e with ⟨x, y⟩
    cases x <;> cases y <;> simp [isZ2] at hz2 <;> simp
  -- Extract the independent set S from M.filter isAB!
  let getV : HVert V × HVert V → Option V := fun e =>
    match e.1, e.2 with
    | HVert.a v, HVert.b _ => some v
    | HVert.b v, HVert.a _ => some v
    | _, _ => none
  let S : List V := (M.filter isAB).filterMap getV
  have hS_len : S.length = (M.filter isAB).length := by
    have hall : ∀ e ∈ M.filter isAB, ∃ v, getV e = some v := by
      intro e he
      have hab := (List.mem_filter.mp he).2
      rcases e with ⟨x, y⟩
      cases x <;> cases y <;> simp [isAB] at hab
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
    have haux : ∀ (L : List (HVert V × HVert V)),
        (∀ e ∈ L, ∃ v, getV e = some v) → (L.filterMap getV).length = L.length := by
      intro L
      induction L with
      | nil => intro _; rfl
      | cons e tl ih =>
        intro h
        rcases h e List.mem_cons_self with ⟨v, hv⟩
        simp [hv, ih (fun x hx => h x (List.mem_cons_of_mem e hx))]
    exact haux (M.filter isAB) hall
  have hS_eq : ∀ e ∈ M.filter isAB, ∀ v, getV e = some v →
      (e = (HVert.a v, HVert.b v) ∨ e = (HVert.b v, HVert.a v)) := by
    intro e he v hv
    have hadj := hm.1 e (List.mem_filter.mp he).1
    rcases e with ⟨x, y⟩
    cases x <;> cases y <;> simp [getV] at hv
    · subst hv; change _ = _ at hadj; subst hadj; exact Or.inl rfl
    · subst hv; change _ = _ at hadj; subst hadj; exact Or.inr rfl
  have hS_nd : S.Nodup := by
    have hnd_ab : (M.filter isAB).Nodup := nodup_filter isAB hM_nd
    have hsub_ab : ∀ e ∈ M.filter isAB, e ∈ M := fun e he => (List.mem_filter.mp he).1
    have hverts_inj : ∀ e₁ ∈ M.filter isAB, ∀ e₂ ∈ M.filter isAB, ∀ v,
        getV e₁ = some v → getV e₂ = some v → e₁ = e₂ := by
      intro e₁ h1 e₂ h2 v hv1 hv2
      have hform1 := hS_eq e₁ h1 v hv1
      have hform2 := hS_eq e₂ h2 v hv2
      -- Both e₁ and e₂ contain HVert.a v; since verts M is Nodup, e₁ = e₂!
      have hpair : ∀ (L : List (HVert V × HVert V)), (verts L).Nodup →
          ∀ x ∈ L, ∀ y ∈ L, HVert.a v ∈ [x.1, x.2] → HVert.a v ∈ [y.1, y.2] → x = y := by
        intro L
        induction L with
        | nil => intro _ _ hx; cases hx
        | cons hd tl ih =>
          intro hnd x hx y hy hxv hyv
          rw [verts_cons] at hnd
          have hn1 := List.nodup_cons.mp hnd
          have hn2 := List.nodup_cons.mp hn1.2
          rcases List.mem_cons.mp hx with rfl | hxtl
          · rcases List.mem_cons.mp hy with rfl | hytl
            · rfl
            · exfalso
              have hyt : HVert.a v ∈ verts tl := by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hyv
                exact mem_verts_iff.mpr ⟨y, hytl, hyv⟩
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hxv
              rcases hxv with heq | heq
              · exact hn1.1 (List.mem_cons_of_mem x.2 (heq ▸ hyt))
              · exact hn2.1 (heq ▸ hyt)
          · rcases List.mem_cons.mp hy with rfl | hytl
            · exfalso
              have hxt : HVert.a v ∈ verts tl := by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hxv
                exact mem_verts_iff.mpr ⟨x, hxtl, hxv⟩
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hyv
              rcases hyv with heq | heq
              · exact hn1.1 (List.mem_cons_of_mem y.2 (heq ▸ hxt))
              · exact hn2.1 (heq ▸ hxt)
            · exact ih hn2.2 x hxtl y hytl hxv hyv
      apply hpair M hm.2 e₁ (hsub_ab e₁ h1) e₂ (hsub_ab e₂ h2)
      · rcases hform1 with rfl | rfl <;> simp
      · rcases hform2 with rfl | rfl <;> simp
    have haux_nd : ∀ (L : List (HVert V × HVert V)), L.Nodup →
        (∀ e₁ ∈ L, ∀ e₂ ∈ L, ∀ v, getV e₁ = some v → getV e₂ = some v → e₁ = e₂) →
        (L.filterMap getV).Nodup := by
      intro L
      induction L with
      | nil => intro _ _; exact List.nodup_nil
      | cons e tl ih =>
        intro hnd hinj
        have h1 := List.nodup_cons.mp hnd
        cases hge : getV e with
        | none =>
          simp only [List.filterMap_cons, hge]
          exact ih h1.2 (fun x hx y hy => hinj x (List.mem_cons_of_mem e hx) y (List.mem_cons_of_mem e hy))
        | some v =>
          simp only [List.filterMap_cons, hge, List.nodup_cons]
          refine ⟨?_, ih h1.2 (fun x hx y hy => hinj x (List.mem_cons_of_mem e hx) y (List.mem_cons_of_mem e hy))⟩
          intro hmem
          rcases List.mem_filterMap.mp hmem with ⟨e', he', hv'⟩
          have heq := hinj e List.mem_cons_self e' (List.mem_cons_of_mem e he') v hge hv'
          exact h1.1 (heq ▸ he')
    exact haux_nd (M.filter isAB) hnd_ab hverts_inj
  have hS_ind : IsIndepSet G S := by
    refine ⟨hS_nd, fun u hu v hv hadj => ?_⟩
    rcases List.mem_filterMap.mp hu with ⟨e₁, he₁, hv₁⟩
    rcases List.mem_filterMap.mp hv with ⟨e₂, he₂, hv₂⟩
    have hf1 := hS_eq e₁ he₁ u hv₁
    have hf2 := hS_eq e₂ he₂ v hv₂
    have huv : u ≠ v := fun h => G.loopless u (h ▸ hadj)
    have hne : e₁ ≠ e₂ := by
      intro h; subst h
      rcases hf1 with h1 | h1 <;> rcases hf2 with h2 | h2
      · cases h1.symm.trans h2; exact huv rfl
      · cases h1.symm.trans h2
      · cases h1.symm.trans h2
      · cases h1.symm.trans h2; exact huv rfl
    apply honbr e₁ (List.mem_filter.mp he₁).1 e₂ (List.mem_filter.mp he₂).1 hne
    refine ⟨HVert.w u v, ?_, ?_, ?_, ?_⟩
    · rcases hf1 with rfl | rfl <;> exact ⟨hadj, Or.inl rfl⟩
    · rcases hf1 with rfl | rfl <;> exact ⟨hadj, Or.inl rfl⟩
    · rcases hf2 with rfl | rfl <;> exact ⟨hadj, Or.inr rfl⟩
    · rcases hf2 with rfl | rfl <;> exact ⟨hadj, Or.inr rfl⟩
  exact ⟨S.length, ⟨S, hS_ind, rfl⟩, by omega⟩

/-- Independent set in 5G: forward (size 5*k) and backward (pigeonhole: m ≤ 5*k). -/
theorem indepSet_fiveCopies_fwd {V : Type} (G : SimpleGraph V) (k : Nat)
    (h : HasIndepSet G k) : HasIndepSet (fiveCopies G) (5 * k) := by
  rcases h with ⟨S, hS, hSlen⟩
  let S5 : List (Fin 5 × V) := (List.finRange 5).flatMap (fun i => S.map (fun v => (i, v)))
  refine ⟨S5, ⟨?_, ?_⟩, ?_⟩
  · -- Nodup of S5
    have haux : ∀ (I : List (Fin 5)), I.Nodup →
        (I.flatMap (fun i => S.map (fun v => (i, v)))).Nodup := by
      intro I
      induction I with
      | nil => intro _; exact List.nodup_nil
      | cons i tl ih =>
        intro hnd5
        have h1 := List.nodup_cons.mp hnd5
        rw [List.flatMap_cons]
        apply nodup_append_of_disjoint
        · have hmap : ∀ (L : List V), L.Nodup → (L.map (fun v => (i, v))).Nodup := by
            intro L
            induction L with
            | nil => intro _; exact List.nodup_nil
            | cons a stl ihs =>
              intro hndL
              have hs := List.nodup_cons.mp hndL
              rw [List.map_cons, List.nodup_cons]
              refine ⟨?_, ihs hs.2⟩
              intro hm
              rcases List.mem_map.mp hm with ⟨b, hb, heq⟩
              cases heq; exact hs.1 hb
          exact hmap S hS.1
        · exact ih h1.2
        · intro x hx htl
          rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
          rcases List.mem_flatMap.mp htl with ⟨j, hj, hmj⟩
          rcases List.mem_map.mp hmj with ⟨b, _, heq⟩
          cases heq; exact h1.1 hj
    exact haux (List.finRange 5) (fin_list_nodup 5)
  · intro u hu v hv ⟨heq, hadj⟩
    rcases List.mem_flatMap.mp hu with ⟨i, _, hui⟩
    rcases List.mem_map.mp hui with ⟨a, ha, rfl⟩
    rcases List.mem_flatMap.mp hv with ⟨j, _, hvj⟩
    rcases List.mem_map.mp hvj with ⟨b, hb, rfl⟩
    exact hS.2 a ha b hb hadj
  · have hlen : ∀ (I : List (Fin 5)),
        (I.flatMap (fun i => S.map (fun v => (i, v)))).length = I.length * S.length := by
      intro I
      induction I with
      | nil => simp
      | cons i tl ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, ih,
          Nat.add_mul, Nat.one_mul]
        omega
    simpa [S5, List.length_finRange, hSlen] using hlen (List.finRange 5)

theorem indepSet_fiveCopies_bwd {V : Type} [DecidableEq V] (G : SimpleGraph V) (m : Nat)
    (h : HasIndepSet (fiveCopies G) m) :
    ∃ k : Nat, HasIndepSet G k ∧ m ≤ 5 * k := by
  rcases h with ⟨S, hS, hSlen⟩
  let slice (i : Fin 5) : List V :=
    (S.filter (fun p => decide (p.1 = i))).map Prod.snd
  have hslice_ind : ∀ i : Fin 5, IsIndepSet G (slice i) := by
    intro i
    refine ⟨?_, ?_⟩
    · have haux : ∀ (L : List (Fin 5 × V)), L.Nodup → (∀ p ∈ L, p.1 = i) →
          (L.map Prod.snd).Nodup := by
        intro L
        induction L with
        | nil => intro _ _; exact List.nodup_nil
        | cons p tl ih =>
          intro hnd hsub
          have h1 := List.nodup_cons.mp hnd
          rw [List.map_cons, List.nodup_cons]
          refine ⟨?_, ih h1.2 (fun x hx => hsub x (List.mem_cons_of_mem p hx))⟩
          intro hmem
          rcases List.mem_map.mp hmem with ⟨q, hq, heq⟩
          have hp1 := hsub p List.mem_cons_self
          have hq1 := hsub q (List.mem_cons_of_mem p hq)
          have hpq : q = p := Prod.ext (hq1.trans hp1.symm) heq
          exact h1.1 (hpq ▸ hq)
      exact haux _ (nodup_filter _ hS.1) (fun p hp => of_decide_eq_true (List.mem_filter.mp hp).2)
    · intro u hu v hv hadj
      rcases List.mem_map.mp hu with ⟨p, hp, rfl⟩
      rcases List.mem_map.mp hv with ⟨q, hq, rfl⟩
      have hp1 := of_decide_eq_true (List.mem_filter.mp hp).2
      have hq1 := of_decide_eq_true (List.mem_filter.mp hq).2
      exact hS.2 p (List.mem_filter.mp hp).1 q (List.mem_filter.mp hq).1 ⟨hp1.trans hq1.symm, hadj⟩
  -- Sum of the 5 slice lengths equals S.length
  let i0 : Fin 5 := ⟨0, by omega⟩
  let i1 : Fin 5 := ⟨1, by omega⟩
  let i2 : Fin 5 := ⟨2, by omega⟩
  let i3 : Fin 5 := ⟨3, by omega⟩
  let i4 : Fin 5 := ⟨4, by omega⟩
  have hsum : S.length ≤
      (slice i0).length + (slice i1).length + (slice i2).length +
      (slice i3).length + (slice i4).length := by
    have haux : ∀ (L : List (Fin 5 × V)),
        L.length ≤
          (L.filter (fun p => decide (p.1 = i0))).length +
          (L.filter (fun p => decide (p.1 = i1))).length +
          (L.filter (fun p => decide (p.1 = i2))).length +
          (L.filter (fun p => decide (p.1 = i3))).length +
          (L.filter (fun p => decide (p.1 = i4))).length := by
      intro L
      induction L with
      | nil => simp
      | cons p tl ih =>
        have hstep : ∀ (j : Fin 5),
            (tl.filter (fun q => decide (q.1 = j))).length ≤
            ((p :: tl).filter (fun q => decide (q.1 = j))).length := by
          intro j; by_cases h : p.1 = j <;> simp [h]
        have h0 := hstep i0; have h1 := hstep i1; have h2 := hstep i2
        have h3 := hstep i3; have h4 := hstep i4
        have hcases : p.1 = i0 ∨ p.1 = i1 ∨ p.1 = i2 ∨ p.1 = i3 ∨ p.1 = i4 := by
          rcases p with ⟨⟨v, hv⟩, _⟩
          have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
        rcases hcases with hc | hc | hc | hc | hc
        · have : ((p :: tl).filter (fun q => decide (q.1 = i0))).length =
                 (tl.filter (fun q => decide (q.1 = i0))).length + 1 := by simp [hc]
          rw [List.length_cons]; omega
        · have : ((p :: tl).filter (fun q => decide (q.1 = i1))).length =
                 (tl.filter (fun q => decide (q.1 = i1))).length + 1 := by simp [hc]
          rw [List.length_cons]; omega
        · have : ((p :: tl).filter (fun q => decide (q.1 = i2))).length =
                 (tl.filter (fun q => decide (q.1 = i2))).length + 1 := by simp [hc]
          rw [List.length_cons]; omega
        · have : ((p :: tl).filter (fun q => decide (q.1 = i3))).length =
                 (tl.filter (fun q => decide (q.1 = i3))).length + 1 := by simp [hc]
          rw [List.length_cons]; omega
        · have : ((p :: tl).filter (fun q => decide (q.1 = i4))).length =
                 (tl.filter (fun q => decide (q.1 = i4))).length + 1 := by simp [hc]
          rw [List.length_cons]; omega
    simpa [slice, List.length_map] using haux S
  -- Pick the maximum of the 5 slices!
  let s0 := slice i0
  let s1 := slice i1
  let s2 := slice i2
  let s3 := slice i3
  let s4 := slice i4
  have hsum' : m ≤ s0.length + s1.length + s2.length + s3.length + s4.length := by
    rw [← hSlen]; exact hsum
  by_cases c0 : s0.length ≥ s1.length ∧ s0.length ≥ s2.length ∧ s0.length ≥ s3.length ∧ s0.length ≥ s4.length
  · exact ⟨s0.length, ⟨s0, hslice_ind i0, rfl⟩, by omega⟩
  · by_cases c1 : s1.length ≥ s2.length ∧ s1.length ≥ s3.length ∧ s1.length ≥ s4.length
    · exact ⟨s1.length, ⟨s1, hslice_ind i1, rfl⟩, by omega⟩
    · by_cases c2 : s2.length ≥ s3.length ∧ s2.length ≥ s4.length
      · exact ⟨s2.length, ⟨s2, hslice_ind i2, rfl⟩, by omega⟩
      · by_cases c3 : s3.length ≥ s4.length
        · exact ⟨s3.length, ⟨s3, hslice_ind i3, rfl⟩, by omega⟩
        · exact ⟨s4.length, ⟨s4, hslice_ind i4, rfl⟩, by omega⟩

/-- Monotonicity of HasIndepSet: taking a prefix of an independent set preserves independence. -/
theorem hasIndepSet_of_le {V : Type} (G : SimpleGraph V) {k k' : Nat}
    (hle : k ≤ k') (h : HasIndepSet G k') : HasIndepSet G k := by
  rcases h with ⟨S, hS, hSlen⟩
  refine ⟨S.take k, ⟨List.Sublist.nodup (List.take_sublist k S) hS.1, ?_⟩, ?_⟩
  · intro u hu v hv
    exact hS.2 u (List.Sublist.subset (List.take_sublist k S) hu)
      v (List.Sublist.subset (List.take_sublist k S) hv)
  · simp [List.length_take, hSlen, Nat.min_eq_left hle]

/-- OP-5 Theorem 3: Exact polynomial-time Karp reduction for Closed-Neighborhood Matchings (β_cn):
        HasIndepSet G k ↔ HasCnbrMatching (HGraph (fiveCopies G)) (5 * k). -/
theorem karp_reduction_beta_cn {n : Nat} (G : SimpleGraph (Fin n)) (k : Nat) :
    HasIndepSet G k ↔ HasCnbrMatching (HGraph (fiveCopies G)) (5 * k) := by
  constructor
  · intro h
    exact indepSet_to_cnbr (fiveCopies G) (5 * k) (indepSet_fiveCopies_fwd G k h)
  · intro h
    rcases h with ⟨M, hM, hMlen⟩
    rcases onbr_to_indepSet (fiveCopies G) (5 * k) ⟨M, cnbr_implies_onbr _ _ hM, hMlen⟩
      with ⟨m, hm, hle1⟩
    rcases indepSet_fiveCopies_bwd G m hm with ⟨k', hk', hle2⟩
    have hk_le : k ≤ k' := by omega
    exact hasIndepSet_of_le G hk_le hk'

/-- OP-5 Theorem 4: Exact polynomial-time Karp reduction for Open-Neighborhood Matchings (β_on):
        HasIndepSet G k ↔ HasOnbrMatching (HGraph (fiveCopies G)) (5 * k). -/
theorem karp_reduction_beta_on {n : Nat} (G : SimpleGraph (Fin n)) (k : Nat) :
    HasIndepSet G k ↔ HasOnbrMatching (HGraph (fiveCopies G)) (5 * k) := by
  constructor
  · intro h
    rcases indepSet_to_cnbr (fiveCopies G) (5 * k) (indepSet_fiveCopies_fwd G k h)
      with ⟨M, hM, hMlen⟩
    exact ⟨M, cnbr_implies_onbr _ _ hM, hMlen⟩
  · intro h
    rcases onbr_to_indepSet (fiveCopies G) (5 * k) h with ⟨m, hm, hle1⟩
    rcases indepSet_fiveCopies_bwd G m hm with ⟨k', hk', hle2⟩
    have hk_le : k ≤ k' := by omega
    exact hasIndepSet_of_le G hk_le hk'

/-! ## Section 6: Axiom Verification -/

#print axioms induced_implies_bip
#print axioms bip_implies_indep
#print axioms bip_matching_iff_two_colorable
#print axioms indep_matching_le_beta0
#print axioms indep_matching_le_half_order
#print axioms indep_matching_clique_bound
#print axioms bip_matching_clique_bound
#print axioms maximal_indep_matching_lower_bound
#print axioms maximal_bip_matching_lower_bound_quadratic
#print axioms maximal_bip_matching_lower_bound_linear
#print axioms maximal_bip_matching_size_one_bound
#print axioms completeGraph_tight_witness
#print axioms bridgeCliques_maximal_bip_witness
#print axioms karp_reduction_beta_i
#print axioms karp_reduction_beta_b
#print axioms karp_reduction_beta_cn
#print axioms karp_reduction_beta_on

end PMatchings
