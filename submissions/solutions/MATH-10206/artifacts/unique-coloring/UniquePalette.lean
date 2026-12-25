import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Union

namespace UniquePalette

set_option linter.unusedSectionVars false

variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]

abbrev Board (V C : Type) := V → Option C

def holes (s : Board V C) : Finset V := Finset.univ.filter (fun v => s v = none)

def used (s : Board V C) : Finset C :=
  (Finset.univ.image s).biUnion (fun o => o.toList.toFinset)

@[simp] theorem mem_used {s : Board V C} {c : C} :
    c ∈ used s ↔ ∃ v, s v = some c := by
  simp only [used, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and,
    List.mem_toFinset]
  constructor
  · rintro ⟨o, ⟨v, rfl⟩, hv⟩
    exact ⟨v, by cases he : s v <;> simp_all⟩
  · rintro ⟨v, hv⟩
    exact ⟨some c, ⟨v, hv⟩, by simp⟩

def put (s : Board V C) (v : V) (c : C) : Board V C := Function.update s v (some c)

def Ext (s : Board V C) (f : V → C) := ∀ v c, s v = some c → f v = c

def Proper (G : SimpleGraph V) (f : V → C) := ∀ ⦃v w⦄, G.Adj v w → f v ≠ f w

def ProperBoard (G : SimpleGraph V) (s : Board V C) :=
  ∀ ⦃v w c⦄, G.Adj v w → s v = some c → s w ≠ some c

def Legal (G : SimpleGraph V) (s : Board V C) (v : V) (c : C) :=
  s v = none ∧ ∀ w, G.Adj v w → s w ≠ some c

def Budget (k : Nat) (s : Board V C) (c : C) := c ∈ used s ∨ (used s).card < k

/-- Alice chooses one move. On Bob's turn at least one legal move must exist
and every legal move must preserve Alice's win. Fuel is the number of holes. -/
def Win (G : SimpleGraph V) (allow : Board V C → C → Prop) :
    Nat → Bool → Board V C → Prop
  | 0, _, s => ∀ v, s v ≠ none
  | n+1, true, s => ∃ v c, Legal G s v c ∧ allow s c ∧ Win G allow n false (put s v c)
  | n+1, false, s =>
    (∃ v c, Legal G s v c ∧ allow s c) ∧
    ∀ v c, Legal G s v c → allow s c → Win G allow n true (put s v c)

theorem ext_put {s : Board V C} {f : V → C} {v : V} {c : C}
    (hv : s v = none) (h : Ext (put s v c) f) : Ext s f := by
  intro w d hw
  have hn : w ≠ v := by rintro rfl; simp_all
  apply h w d
  simpa [put, Function.update_of_ne hn] using hw

theorem proper_put {G : SimpleGraph V} {s : Board V C} {v : V} {c : C}
    (hs : ProperBoard G s) (hl : Legal G s v c) : ProperBoard G (put s v c) := by
  intro a b d hab ha hb
  by_cases ea : a = v
  · subst a
    have eb := Ne.symm hab.ne
    simp [put] at ha
    subst d
    exact hl.2 b hab (by simpa [put, Function.update_of_ne eb] using hb)
  by_cases eb : b = v
  · subst b
    simp [put] at hb
    subst d
    exact hl.2 a hab.symm (by simpa [put, Function.update_of_ne ea] using ha)
  apply hs hab (by simpa [put, Function.update_of_ne ea] using ha)
  simpa [put, Function.update_of_ne eb] using hb

theorem used_put {s : Board V C} {v : V} {c : C} (hv : s v = none) :
    used (put s v c) = insert c (used s) := by
  ext d
  simp only [mem_used, Finset.mem_insert]
  constructor
  · rintro ⟨w, hw⟩
    by_cases h : w = v
    · subst w; exact Or.inl (by simpa [put] using hw.symm)
    · exact Or.inr ⟨w, by simpa [put, Function.update_of_ne h] using hw⟩
  · rintro (rfl | ⟨w, hw⟩)
    · exact ⟨v, by simp [put]⟩
    · have h : w ≠ v := by rintro rfl; simp_all
      exact ⟨w, by simpa [put, Function.update_of_ne h] using hw⟩

theorem cap_put {s : Board V C} {v : V} {c : C} {k : Nat}
    (hv : s v = none) (hc : (used s).card ≤ k) (ha : Budget k s c) :
    (used (put s v c)).card ≤ k := by
  rw [used_put hv]
  rcases ha with old | fresh
  · rwa [Finset.insert_eq_of_mem old]
  · exact (Finset.card_insert_le ..).trans (by omega)

theorem holes_put {s : Board V C} {v : V} {c : C} (hv : s v = none) :
    (holes (put s v c)).card + 1 = (holes s).card := by
  have eq : holes (put s v c) = (holes s).erase v := by
    ext w
    simp only [holes, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    by_cases e : w = v <;> simp_all [put, Function.update_of_ne]
  rw [eq, Finset.card_erase_of_mem (by simpa [holes] using hv)]
  have pos := Finset.card_pos.mpr (show (holes s).Nonempty from ⟨v, by simpa [holes] using hv⟩)
  omega

def Colors (f : V → C) := Finset.univ.image f

theorem extendible {G : SimpleGraph V} {k : Nat} :
    ∀ {n turn} {s : Board V C}, ProperBoard G s → (used s).card ≤ k →
    Win G (Budget k) n turn s → ∃ f, Proper G f ∧ Ext s f ∧ (Colors f).card ≤ k := by
  intro n
  induction n with
  | zero =>
    intro turn s hp hc hw
    let f : V → C := fun v => (s v).get (Option.isSome_iff_ne_none.mpr (hw v))
    have hf : ∀ v, s v = some (f v) := fun v => (Option.some_get _).symm
    refine ⟨f, ?_, ?_, ?_⟩
    · intro v w adj h; exact hp adj (hf v) ((hf w).trans (congrArg some h.symm))
    · intro v c h; exact Option.some.inj ((hf v).symm.trans h)
    · apply (Finset.card_le_card (s := Colors f) (t := used s) ?_).trans hc
      intro c h
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp h
      exact mem_used.mpr ⟨v, hf v⟩
  | succ n ih =>
    intro turn s hp hc hw
    obtain ⟨v,c,hl,ha,⟨next,hnext⟩⟩ :
        ∃ v c, Legal G s v c ∧ Budget k s c ∧ ∃ next, Win G (Budget k) n next (put s v c) := by
      cases turn with
      | true =>
        obtain ⟨v,c,hl,ha,hh⟩ := hw
        exact ⟨v,c,hl,ha,false,hh⟩
      | false =>
        obtain ⟨v,c,hl,ha⟩ := hw.1
        exact ⟨v,c,hl,ha,true,hw.2 v c hl ha⟩
    obtain ⟨f,hp',he,hc'⟩ := ih (proper_put hp hl) (cap_put hl.1 hc ha) hnext
    exact ⟨f,hp',ext_put hl.1 he,hc'⟩


/-- All proper colorings with at most k names induce the same vertex partition. -/
def UniquePartition (G : SimpleGraph V) (C : Type) [DecidableEq C] (k : Nat) :=
  ∀ f g : V → C, Proper G f → Proper G g → (Colors f).card ≤ k → (Colors g).card ≤ k →
    ∀ v w, f v = f w ↔ g v = g w

theorem used_subset {s : Board V C} {f : V → C} (he : Ext s f) : used s ⊆ Colors f := by
  intro c hc
  obtain ⟨v,hv⟩ := mem_used.mp hc
  exact Finset.mem_image.mpr ⟨v, Finset.mem_univ _, he v c hv⟩

theorem saturated_agree {G : SimpleGraph V} {k : Nat} {s : Board V C} {f g : V → C}
    (hu : UniquePartition G C k) (sat : (used s).card = k)
    (hf : Proper G f) (hg : Proper G g) (ef : Ext s f) (eg : Ext s g)
    (cf : (Colors f).card ≤ k) (cg : (Colors g).card ≤ k) : f = g := by
  have eq : used s = Colors f :=
    Finset.eq_of_subset_of_card_le (used_subset ef) (by omega)
  funext v
  have hc : f v ∈ used s := eq ▸ Finset.mem_image_of_mem f (Finset.mem_univ v)
  obtain ⟨w,hw⟩ := mem_used.mp hc
  have hfv : f v = f w := (ef w _ hw).symm
  exact ((hu f g hf hg cf cg v w).mp hfv).trans (eg w _ hw) |>.symm

/-- Each vertex can play its prescribed color, and every legal use of a
prescribed color is on a vertex of the matching color class. -/
def Protected (G : SimpleGraph V) (s : Board V C) (f : V → C) :=
  (∀ ⦃v⦄, s v = none → Legal G s v (f v)) ∧
  ∀ ⦃v c⦄, Legal G s v c → c ∈ Colors f → f v = c

theorem protected_put {G : SimpleGraph V} {s : Board V C} {f : V → C} {v : V} {c : C}
    (hp : Proper G f) (h : Protected G s f) (hl : Legal G s v c) :
    Protected G (put s v c) f := by
  have back : ∀ ⦃w d⦄, Legal G (put s v c) w d → Legal G s w d := by
    intro w d hd
    have ne : w ≠ v := by rintro rfl; simpa [put] using hd.1
    refine ⟨by simpa [put, Function.update_of_ne ne] using hd.1, ?_⟩
    intro x adjacent eq
    by_cases e : x = v
    · subst x; simp_all [Legal]
    · exact hd.2 x adjacent (by simpa [put, Function.update_of_ne e] using eq)
  constructor
  · intro w hw
    have ne : w ≠ v := by rintro rfl; simp [put] at hw
    have hws : s w = none := by simpa [put, Function.update_of_ne ne] using hw
    refine ⟨hw, ?_⟩
    intro x adjacent eq
    by_cases e : x = v
    · subst x
      have ec : c = f w := by simpa [put] using eq
      subst c
      exact hp adjacent (h.2 hl (Finset.mem_image_of_mem _ (Finset.mem_univ w))).symm
    · exact (h.1 hws).2 x adjacent (by simpa [put, Function.update_of_ne e] using eq)
  · intro w d hd
    exact h.2 (back hd)

theorem protected_win {G : SimpleGraph V} {f : V → C} (hp : Proper G f) :
    ∀ {n turn} {s : Board V C}, (holes s).card = n → Protected G s f →
      Win G (fun _ _ => True) n turn s := by
  intro n
  induction n with
  | zero =>
    intro turn s hn _ v hv
    have hm : v ∈ holes s := by simpa [holes] using hv
    exact (Finset.card_pos.mpr ⟨v,hm⟩).ne' hn
  | succ n ih =>
    intro turn s hn h
    have pos : 0 < (holes s).card := by omega
    obtain ⟨v,hv⟩ := Finset.card_pos.mp pos
    have hl := h.1 (show s v = none by simpa [holes] using hv)
    have next : ∀ w d, Legal G s w d →
        ∀ t, Win G (fun _ _ => True) n t (put s w d) := by
      intro w d hwd t
      apply ih (s := put s w d) _ (protected_put hp h hwd)
      have hh := holes_put (c := d) hwd.1
      omega
    cases turn with
    | true => exact ⟨v,f v,hl,trivial,next _ _ hl false⟩
    | false => exact ⟨⟨v,f v,hl,trivial⟩, fun w d hwd _ => next w d hwd true⟩

theorem saturated_protected {G : SimpleGraph V} {k n : Nat} {s : Board V C}
    (hu : UniquePartition G C k) (sat : (used s).card = k) (hp : ProperBoard G s)
    (win : Win G (Budget k) (n+1) false s) :
    ∃ f, Proper G f ∧ Protected G s f := by
  obtain ⟨f,hf,ef,cf⟩ := extendible hp sat.le win
  have eq : used s = Colors f :=
    Finset.eq_of_subset_of_card_le (used_subset ef) (by omega)
  refine ⟨f,hf,?_,?_⟩
  · intro v hv
    exact ⟨hv, fun w adj hw => hf adj (ef w _ hw).symm⟩
  · intro v c hl hc
    have ha : Budget k s c := Or.inl (eq.symm ▸ hc)
    obtain ⟨g,hg,eg,cg⟩ := extendible (proper_put hp hl) (cap_put hl.1 sat.le ha)
      (win.2 v c hl ha)
    have same := saturated_agree hu sat hf hg ef (ext_put hl.1 eg) cf cg
    rw [same]
    exact eg v c (by simp [put])

/-- Monotonicity from a palette of k names to the whole ambient palette. The
lower game allows at most k distinct names, chosen as play proceeds. -/
theorem lift_win {G : SimpleGraph V} {k : Nat} (hu : UniquePartition G C k) :
    ∀ {n turn} {s : Board V C}, (holes s).card = n → ProperBoard G s → (used s).card ≤ k →
      Win G (Budget k) n turn s → Win G (fun _ _ => True) n turn s := by
  intro n
  induction n with
  | zero => intro turn s _ _ _ h; exact h
  | succ n ih =>
    intro turn s hn hp hc hw
    have next : ∀ v c, Legal G s v c → Budget k s c →
        ∀ t, Win G (Budget k) n t (put s v c) →
          Win G (fun _ _ => True) n t (put s v c) := by
      intro v c hl ha t w
      apply ih (s := put s v c) _ (proper_put hp hl) (cap_put hl.1 hc ha) w
      have hh := holes_put (c := c) hl.1
      omega
    cases turn with
    | true =>
      obtain ⟨v,c,hl,ha,w⟩ := hw
      exact ⟨v,c,hl,trivial,next v c hl ha false w⟩
    | false =>
      by_cases sat : (used s).card = k
      · obtain ⟨f,hf,lock⟩ := saturated_protected hu sat hp hw
        exact protected_win hf hn lock
      · obtain ⟨v,c,hl,_⟩ := hw.1
        refine ⟨⟨v,c,hl,trivial⟩,?_⟩
        intro w d hd _
        have ha : Budget k s d := Or.inr (by omega)
        exact next w d hd ha true (hw.2 w d hd ha)

/-- The uncolored starting position of the usual Alice-first game. -/
theorem from_empty {G : SimpleGraph V} {k : Nat} (hu : UniquePartition G C k)
    (w : Win G (Budget k) (Fintype.card V) true (fun _ => (none : Option C))) :
    Win G (fun (_ : Board V C) _ => True) (Fintype.card V) true (fun _ => none) := by
  apply lift_win hu _ _ _ w
  · simp [holes]
  · simp [ProperBoard]
  · have h : used (fun (_ : V) => (none : Option C)) = ∅ := by ext c; simp
    simp [h]


/-! Transport a strategy from a fixed palette to the game with a budget of
distinct names. A newly chosen name can be swapped into an unused palette slot. -/

def rename {D : Type} (e : C ↪ D) (s : Board V C) : Board V D :=
  fun v => (s v).map e

theorem rename_used {D : Type} [Fintype D] [DecidableEq D] (e : C ↪ D) (s : Board V C) :
    used (rename e s) = (used s).map e := by
  ext d
  simp only [mem_used, Finset.mem_map]
  constructor
  · rintro ⟨v,hv⟩
    obtain ⟨c,hc,he⟩ := Option.map_eq_some_iff.mp hv
    exact ⟨c,⟨v,hc⟩,he⟩
  · rintro ⟨c,⟨v,hv⟩,rfl⟩
    exact ⟨v, by simp [rename, hv]⟩

theorem rename_legal {D : Type} (e : C ↪ D) (G : SimpleGraph V) (s : Board V C) (v c) :
    Legal G (rename e s) v (e c) ↔ Legal G s v c := by
  have eq : ∀ w, rename e s w = some (e c) ↔ s w = some c := by
    intro w
    cases h : s w <;> simp [rename, h, e.injective.eq_iff]
  have hole : rename e s v = none ↔ s v = none := by simp [rename]
  constructor
  · rintro ⟨hv, ha⟩
    exact ⟨hole.mp hv, fun w adj h => ha w adj ((eq w).mpr h)⟩
  · rintro ⟨hv, ha⟩
    exact ⟨hole.mpr hv, fun w adj h => ha w adj ((eq w).mp h)⟩

theorem rename_put {D : Type} (e : C ↪ D) (s : Board V C) (v c) :
    rename e (put s v c) = put (rename e s) v (e c) := by
  funext w
  by_cases h : w = v <;> simp [h, put, rename, Function.update_of_ne]

theorem fitted_name {k : Nat} (s : Board V (Fin k)) (e : Fin k ↪ C) (d : C)
    (ha : Budget k (rename e s) d) :
    ∃ (e' : Fin k ↪ C) (c : Fin k), e' c = d ∧ rename e' s = rename e s := by
  by_cases old : ∃ c, e c = d
  · obtain ⟨c,hc⟩ := old
    exact ⟨e,c,hc,rfl⟩
  have fresh : (used s).card < k := by
    rcases ha with hd | hh
    · rw [rename_used, Finset.mem_map] at hd
      obtain ⟨c,_,eq⟩ := hd
      exact (old ⟨c,eq⟩).elim
    · simpa [rename_used] using hh
  obtain ⟨c,hc⟩ : ∃ c : Fin k, c ∉ used s := by
    by_contra! bad
    have h : used s = Finset.univ := Finset.eq_univ_of_forall bad
    simp [h] at fresh
  let e' := e.trans (Equiv.swap (e c) d).toEmbedding
  refine ⟨e',c,by simp [e'],?_⟩
  funext v
  cases h : s v with
  | none => simp [rename, h]
  | some x =>
    have hx : e x ≠ e c := fun eq => hc (mem_used.mpr ⟨v, e.injective eq ▸ h⟩)
    have hd : e x ≠ d := fun eq => old ⟨x,eq⟩
    simp [rename, h, e', Equiv.swap_apply_of_ne_of_ne hx hd]

theorem fixed_to_budget {k : Nat} {G : SimpleGraph V} :
    ∀ {n turn} {s : Board V (Fin k)} (e : Fin k ↪ C),
    Win G (fun _ _ => True) n turn s → Win G (Budget k) n turn (rename e s) := by
  intro n
  induction n with
  | zero =>
    intro turn s e h v
    simpa [rename] using h v
  | succ n ih =>
    intro turn s e hw
    have allowed : ∀ c, Budget k (rename e s) (e c) := by
      intro c
      by_cases hc : c ∈ used s
      · exact Or.inl ((rename_used e s).symm ▸ Finset.mem_map.mpr ⟨c,hc,rfl⟩)
      · apply Or.inr
        rw [rename_used, Finset.card_map]
        have lt : used s ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr (fun h => hc (h ▸ Finset.mem_univ c))
        simpa using Finset.card_lt_card lt
    cases turn with
    | true =>
      obtain ⟨v,c,hl,_,next⟩ := hw
      refine ⟨v,e c,(rename_legal ..).mpr hl,allowed c,?_⟩
      rw [← rename_put]; exact ih e next
    | false =>
      obtain ⟨v,c,hl,_⟩ := hw.1
      refine ⟨⟨v,e c,(rename_legal ..).mpr hl,allowed c⟩,?_⟩
      intro w d legal budget
      obtain ⟨e',c',rfl,same⟩ := fitted_name s e d budget
      rw [← same] at legal ⊢
      rw [← rename_put]
      exact ih e' (hw.2 w c' ((rename_legal ..).mp legal) trivial)

/-- Alice wins the ordinary game, with a fixed, named palette of size k. -/
def AliceWins (G : SimpleGraph V) (k : Nat) :=
  Win G (fun (_ : Board V (Fin k)) _ => True) (Fintype.card V) true (fun _ => none)

/-- Palette monotonicity above k for a uniquely k-colorable graph. -/
theorem monotone_of_ambient_partition {G : SimpleGraph V} {k q : Nat} (hq : k ≤ q)
    (hu : UniquePartition G (Fin q) k) (win : AliceWins G k) : AliceWins G q := by
  apply from_empty hu
  exact fixed_to_budget (s := fun (_ : V) => (none : Option (Fin k))) (Fin.castLEEmb hq) win


/-- Compress the names of a coloring while preserving its actual partition. -/
theorem compress {k : Nat} (f : V → C) (h : (Colors f).card ≤ k) :
    ∃ f' : V → Fin k, ∀ v w, f v = f w ↔ f' v = f' w := by
  classical
  let name (v : V) : Colors f := ⟨f v, Finset.mem_image_of_mem f (Finset.mem_univ v)⟩
  let e : Colors f ↪ Fin k := (Fintype.equivFin (Colors f)).toEmbedding.trans
    (Fin.castLEEmb (by simpa using h))
  refine ⟨fun v => e (name v), ?_⟩
  intro v w
  exact (Subtype.ext_iff (a1 := name v) (a2 := name w)).symm.trans e.injective.eq_iff.symm

/-- The uniqueness hypothesis now concerns only ordinary named k-colorings.
It asserts that their partitions of the fixed vertex set all coincide. -/
theorem uniquely_colorable_monotone {G : SimpleGraph V} {k q : Nat} (hq : k ≤ q)
    (uniq : ∀ f g : V → Fin k, Proper G f → Proper G g →
      ∀ v w, f v = f w ↔ g v = g w)
    (win : AliceWins G k) : AliceWins G q := by
  apply monotone_of_ambient_partition hq _ win
  intro f g hf hg cf cg v w
  obtain ⟨f', ef⟩ := compress f cf
  obtain ⟨g', eg⟩ := compress g cg
  have hf' : Proper G f' := fun {_ _} adj eq => hf adj ((ef _ _).mpr eq)
  have hg' : Proper G g' := fun {_ _} adj eq => hg adj ((eg _ _).mpr eq)
  exact (ef v w).trans ((uniq f' g' hf' hg' v w).trans (eg v w).symm)

#print axioms uniquely_colorable_monotone
end UniquePalette
