import Std

namespace FractionalPacking

/-- A relation on the named slots of each ordered pair of vertices. A pair with
no constraint has the constantly true relation. Taking the complement of a
correspondence matching gives one instance of this representation. -/
abbrev Allowed (k : Nat) (V : Type _) := V → V → Fin k → Fin k → Prop

abbrev Colouring (k : Nat) (V : Type _) := V → Fin k

def Proper {k : Nat} {V : Type _} (A : Allowed k V) (c : Colouring k V) : Prop :=
  ∀ u v, A u v (c u) (c v)

/-- The list represents a rational distribution by giving equal weight to each
entry. Repeated entries are permitted. Every vertex-slot count is one `k`th of
the positive sample size. -/
def HasPacking {k : Nat} {V : Type _} (A : Allowed k V) : Prop :=
  0 < k ∧ ∃ m : Nat, 0 < m ∧ ∃ samples : List (Colouring k V),
    samples.length = k * m ∧
    (∀ c ∈ samples, Proper A c) ∧
    (∀ v a, samples.countP (fun c => c v == a) = m)

/-- A slot-preserving map from `A` to `D` pulls back any proper `D` colouring. -/
structure SlotMap {k : Nat} {V W : Type _} (A : Allowed k V) (D : Allowed k W) where
  vertex : V → W
  preserves : ∀ u v a b, D (vertex u) (vertex v) a b → A u v a b

theorem proper_pullback {k : Nat} {V W : Type _} {A : Allowed k V} {D : Allowed k W}
    (f : SlotMap A D) {c : Colouring k W} (hc : Proper D c) :
    Proper A (fun v => c (f.vertex v)) :=
  fun u v => f.preserves u v _ _ (hc (f.vertex u) (f.vertex v))

theorem packing_pullback {k : Nat} {V W : Type _} {A : Allowed k V} {D : Allowed k W}
    (f : SlotMap A D) (h : HasPacking D) : HasPacking A := by
  obtain ⟨hk, m, hm, samples, hlen, hproper, hcount⟩ := h
  let pull : Colouring k W → Colouring k V := fun c v => c (f.vertex v)
  refine ⟨hk, m, hm, samples.map pull, ?_, ?_, ?_⟩
  · simpa only [List.length_map] using hlen
  · intro c hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    exact proper_pullback f (hproper d hd)
  · intro v a
    rw [List.countP_map]
    exact hcount (f.vertex v) a

/-- A decorated retraction fixes every vertex of its image via the section. -/
structure DecoratedRetract {k : Nat} {V W : Type _} (A : Allowed k V) (D : Allowed k W) where
  retract : SlotMap A D
  sectionMap : SlotMap D A
  fixes : ∀ w, retract.vertex (sectionMap.vertex w) = w

theorem packing_retract_iff {k : Nat} {V W : Type _} {A : Allowed k V} {D : Allowed k W}
    (r : DecoratedRetract A D) : HasPacking A ↔ HasPacking D :=
  ⟨packing_pullback r.sectionMap, packing_pullback r.retract⟩

/-- A partial matching never repeats a slot at either endpoint. -/
def IsPartialMatching {k : Nat} (forbidden : Fin k → Fin k → Prop) : Prop :=
  (∀ a b c, forbidden a b → forbidden a c → b = c) ∧
  (∀ a b c, forbidden a c → forbidden b c → a = b)

def correspondenceAllowed {k : Nat} {V : Type _} (adj : V → V → Prop)
    (forbidden : V → V → Fin k → Fin k → Prop) : Allowed k V :=
  fun u v a b => adj u v → ¬ forbidden u v a b

def listAllowed {k : Nat} {V C : Type _} (adj : V → V → Prop)
    (name : V → Fin k → C) : Allowed k V :=
  correspondenceAllowed adj (fun u v a b => name u a = name v b)

theorem list_forbidden_pairs_form_matching {k : Nat} {V C : Type _}
    (name : V → Fin k → C) (hname : ∀ v, Function.Injective (name v)) (u v : V) :
    IsPartialMatching (fun a b => name u a = name v b) := by
  constructor
  · intro a b c hab hac
    exact hname v (hab.symm.trans hac)
  · intro a b c hac hbc
    exact hname u (hac.trans hbc.symm)

/-- With local slots held fixed, a palette renaming that preserves equality
across edges preserves the entire packing condition. -/
theorem packing_list_rename_iff {k : Nat} {V C D : Type _} (adj : V → V → Prop)
    (name : V → Fin k → C) (rename : V → Fin k → D)
    (heq : ∀ u v, adj u v → ∀ a b, name u a = name v b ↔ rename u a = rename v b) :
    HasPacking (listAllowed adj name) ↔ HasPacking (listAllowed adj rename) := by
  constructor
  · apply packing_pullback (f := { vertex := id, preserves := ?_ })
    intro u v a b h hadj hab
    exact h hadj ((heq u v hadj a b).mpr hab)
  · apply packing_pullback (f := { vertex := id, preserves := ?_ })
    intro u v a b h hadj hab
    exact h hadj ((heq u v hadj a b).mp hab)

/-- One sibling's permitted slot pairs. `B` holds every vertex outside the
sibling group. No edge to an unrelated outside vertex is encoded there. -/
structure CopyPattern (k : Nat) (B L : Type _) where
  fromBoundary : B → L → Fin k → Fin k → Prop
  toBoundary : L → B → Fin k → Fin k → Prop
  within : Allowed k L

/-- Assemble independent siblings on a common local vertex type. Distinct
siblings impose no constraints on each other. The boundary stays fixed. -/
def assembled {k : Nat} {B I L : Type _} (base : Allowed k B)
    (patterns : I → CopyPattern k B L) : Allowed k (B ⊕ (I × L))
  | .inl u, .inl v => base u v
  | .inl u, .inr (j, v) => (patterns j).fromBoundary u v
  | .inr (i, u), .inl v => (patterns i).toBoundary u v
  | .inr (i, u), .inr (j, v) => fun a b => i = j → (patterns i).within u v a b

def mapCopies {B I J L : Type _} (f : I → J) : B ⊕ (I × L) → B ⊕ (J × L)
  | .inl b => .inl b
  | .inr (i, v) => .inr (f i, v)

/-- A map of copy indices that preserves their patterns can fold independent
copies together. It keeps each boundary vertex and each local address fixed. -/
def copySlotMap {k : Nat} {B I J L : Type _} {base : Allowed k B}
    {full : I → CopyPattern k B L} {kept : J → CopyPattern k B L}
    (f : I → J) (hf : ∀ i, full i = kept (f i)) :
    SlotMap (assembled base full) (assembled base kept) where
  vertex := mapCopies f
  preserves := by
    intro u v a b h
    cases u with
    | inl u =>
      cases v with
      | inl v => exact h
      | inr v =>
        obtain ⟨j, v⟩ := v
        simpa only [assembled, mapCopies, hf j] using h
    | inr u =>
      obtain ⟨i, u⟩ := u
      cases v with
      | inl v => simpa only [assembled, mapCopies, hf i] using h
      | inr v =>
        obtain ⟨j, v⟩ := v
        intro sameCopy
        have hlocal := h (congrArg f sameCopy)
        simpa only [assembled, hf i] using hlocal

/-- Retain one copy for each realized pattern label. All siblings assigned the
same label are retracted onto the chosen representative. -/
def siblingRetract {k : Nat} {B I T L : Type _} (base : Allowed k B)
    (pattern : T → CopyPattern k B L) (label : I → T) (representative : T → I)
    (hrep : ∀ t, label (representative t) = t) :
    DecoratedRetract (assembled base (pattern ∘ label)) (assembled base pattern) where
  retract := copySlotMap label (fun _ => rfl)
  sectionMap := copySlotMap representative (fun t => (congrArg pattern (hrep t)).symm)
  fixes := by
    intro v
    cases v with
    | inl b => rfl
    | inr v =>
      obtain ⟨t, v⟩ := v
      change Sum.inr (label (representative t), v) = Sum.inr (t, v)
      rw [hrep]

theorem packings_same_after_sibling_collapse {k : Nat} {B I T L : Type _}
    (base : Allowed k B) (pattern : T → CopyPattern k B L) (label : I → T)
    (representative : T → I) (hrep : ∀ t, label (representative t) = t) :
    HasPacking (assembled base (pattern ∘ label)) ↔ HasPacking (assembled base pattern) :=
  packing_retract_iff (siblingRetract base pattern label representative hrep)

/-- Fill every designated address with its prescribed value, extending it
arbitrarily at addresses outside the injection's image. -/
private theorem extend_along_injection {I J T : Type _} (f : I → J)
    (hf : Function.Injective f) (values : I → T) (fallback : T) :
    ∃ extended : J → T, ∀ i, extended (f i) = values i := by
  classical
  let extended := fun j =>
    if hj : ∃ i, f i = j then values (Classical.choose hj) else fallback
  refine ⟨extended, ?_⟩
  intro i
  have hj : ∃ i', f i' = f i := ⟨i, rfl⟩
  simpa only [extended, dite_eq_left hj] using congrArg values (hf (Classical.choose_spec hj))

/-- Before any labels are assigned, retaining enough copies to place one of
every possible pattern preserves the universal packing property. `place`
embeds the retained indices into the original indices and `reserve` places the
dictionary of pattern labels in the retained set. -/
theorem universal_sibling_deletion_iff {k : Nat} {B I J T L : Type _}
    (base : Allowed k B) (pattern : T → CopyPattern k B L) (fallback : T)
    (place : J → I) (hplace : Function.Injective place)
    (reserve : T → J) (hreserve : Function.Injective reserve) :
    (∀ label : I → T, HasPacking (assembled base (pattern ∘ label))) ↔
    (∀ label : J → T, HasPacking (assembled base (pattern ∘ label))) := by
  constructor
  · intro allLarge label
    obtain ⟨extended, hext⟩ := extend_along_injection place hplace label fallback
    exact packing_pullback (copySlotMap (kept := pattern ∘ extended) place
      (fun j => (congrArg pattern (hext j)).symm))
      (allLarge extended)
  · intro allSmall label
    obtain ⟨retained, hret⟩ := extend_along_injection reserve hreserve id fallback
    let collapse := fun i => reserve (label i)
    have hc : ∀ i, (pattern ∘ label) i = (pattern ∘ retained) (collapse i) :=
      fun i => (congrArg pattern (hret (label i))).symm
    exact packing_pullback (copySlotMap collapse hc) (allSmall retained)

/-- The numerical form uses the first `r` copies as a preselected retained
set, where `t` listed pattern labels suffice for the sibling group. -/
theorem universal_fin_sibling_deletion_iff {k n r t : Nat} {B L : Type _}
    (base : Allowed k B) (pattern : Fin t → CopyPattern k B L)
    (ht : 0 < t) (htr : t ≤ r) (hrn : r ≤ n) :
    (∀ label : Fin n → Fin t, HasPacking (assembled base (pattern ∘ label))) ↔
    (∀ label : Fin r → Fin t, HasPacking (assembled base (pattern ∘ label))) :=
  universal_sibling_deletion_iff base pattern ⟨0, ht⟩
    (Fin.castLE hrn) (fun _ _ h => Fin.ext (congrArg (@Fin.val n) h))
    (Fin.castLE htr) (fun _ _ h => Fin.ext (congrArg (@Fin.val r) h))

/-- The universal property with legal patterns described by a predicate. For
example, legality can require a common graph shape and a partial matching on
each edge, or require the patterns to arise from lists on a fixed palette. -/
def AllLegalPack {k : Nat} {B L : Type _} (base : Allowed k B)
    (legal : CopyPattern k B L → Prop) (I : Type _) : Prop :=
  ∀ patterns : I → CopyPattern k B L,
    (∀ i, legal (patterns i)) → HasPacking (assembled base patterns)

private theorem legal_packing_iff_labeled {k : Nat} {B L I T : Type _}
    (base : Allowed k B) (legal : CopyPattern k B L → Prop)
    (pattern : T → CopyPattern k B L) (sound : ∀ t, legal (pattern t))
    (complete : ∀ p, legal p → ∃ t, pattern t = p) :
    AllLegalPack base legal I ↔
      ∀ label : I → T, HasPacking (assembled base (pattern ∘ label)) := by
  constructor
  · intro all label
    exact all (pattern ∘ label) (fun i => sound (label i))
  · intro all patterns hp
    let label := fun i => Classical.choose (complete (patterns i) (hp i))
    have hlabel : pattern ∘ label = patterns :=
      funext (fun i => Classical.choose_spec (complete (patterns i) (hp i)))
    simpa only [hlabel] using all label

/-- A sound and complete finite catalog certifies a fixed deletion threshold
for every legal decoration of the siblings, with the boundary held fixed. -/
theorem universal_legal_sibling_deletion_iff {k n r t : Nat} {B L : Type _}
    (base : Allowed k B) (legal : CopyPattern k B L → Prop)
    (pattern : Fin t → CopyPattern k B L) (sound : ∀ i, legal (pattern i))
    (complete : ∀ p, legal p → ∃ i, pattern i = p)
    (ht : 0 < t) (htr : t ≤ r) (hrn : r ≤ n) :
    AllLegalPack base legal (Fin n) ↔ AllLegalPack base legal (Fin r) :=
  (legal_packing_iff_labeled base legal pattern sound complete).trans
    ((universal_fin_sibling_deletion_iff base pattern ht htr hrn).trans
      (legal_packing_iff_labeled base legal pattern sound complete).symm)

end FractionalPacking
