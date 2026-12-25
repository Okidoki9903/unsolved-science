import Std

namespace PaletteGap

abbrev TypeId (s : Nat) := Fin (s+1)
abbrev Name (t : Nat) := Fin (3+t)
def ca : Name t := ⟨0,by omega⟩
def cd : Name t := ⟨1,by omega⟩
def cb : Name t := ⟨2,by omega⟩

inductive Role | special | l0 | l1 | l2 | r0 | r1 deriving DecidableEq
def right : Role → Bool | .r0 | .r1 => true | _ => false
inductive Vertex (s : Nat)
  | a | b | d
  | core (i : TypeId s) (r : Role)
  | trigger (i : TypeId s) (slot : Fin s)
  deriving DecidableEq
open Vertex

/-- All graph edges, with the two directions given explicitly. -/
def Edge : Vertex s → Vertex s → Prop
  | .a, .b | .b, .a | .a, .d | .d, .a | .b, .d | .d, .b => True
  | .d, .core .. | .core .., .d => True
  | .a, .trigger .. | .b, .trigger .. | .trigger .., .a | .trigger .., .b => True
  | .core i r, .core j u => i=j ∧ right r ≠ right u
  | .core i r, .trigger j _ | .trigger j _, .core i r => i≠j ∧ r≠.special
  | _, _ => False

theorem edgeSymm {u v : Vertex s} (h : Edge u v) : Edge v u := by
  cases u <;> cases v <;> simp_all [Edge,Ne.symm,eq_comm]

abbrev Entry (s t : Nat) := Vertex s × Name t
abbrev Board (s t : Nat) := List (Entry s t)
def Legal (p : Board s t) (v : Vertex s) (c : Name t) :=
  (∀ d, (v,d) ∉ p) ∧ ∀ w, (w,c) ∈ p → ¬ Edge v w

def slots (p : Board s t) (i : TypeId s) : List (Fin s) :=
  p.filterMap (fun x => match x.1 with
    | .trigger j u => if j=i then some u else none
    | _ => none)

private theorem slotMem {p : Board s t} {i u c} (h : (trigger i u,c) ∈ p) :
    u ∈ slots p i := by
  exact List.mem_filterMap.mpr ⟨_,h,by simp⟩

def bNames (p : Board s t) : List (Name t) := p.filterMap (fun x =>
  if x.1=.b then some x.2 else none)
def guards (p : Board s t) : List (Name t) := ca :: cd :: bNames p

private theorem bSeen {p : Board s t} {c} : c ∈ bNames p ↔ (b,c) ∈ p := by
  constructor
  · intro h
    obtain ⟨⟨v,d⟩,hm,h⟩ := List.mem_filterMap.mp h
    change (if v=b then some d else none)=some c at h
    split at h <;> simp_all
  · intro h
    exact List.mem_filterMap.mpr ⟨_,h,by simp⟩

private theorem missing {k : Nat} (l : List (Fin k)) (h : l.length < k) :
    ∃ x, x ∉ l := by
  apply Classical.byContradiction
  intro he
  have sub : List.finRange k ⊆ l := by
    intro x _
    exact Classical.byContradiction (fun hn => he ⟨x,hn⟩)
  have z := (List.nodup_finRange k).length_le_of_subset sub
  rw [List.length_finRange] at z
  omega

/-- The invariant immediately after Bob's latest trigger, or at a prefix. -/
structure Ready (p : Board s t) (names : List (Name t)) (types : List (TypeId s)) : Prop where
  anchors : (a,ca) ∈ p ∧ (d,cd) ∈ p
  distinct : names.Nodup
  protects : cd ∉ names
  bBound : (bNames p).length ≤ 1
  covers : ∀ v c, (v,c) ∈ p → c ∈ guards p ∨ c ∈ names
  load : ∀ i, (slots p i).length ≤ names.length
  equalLength : types.length=names.length
  touched : ∀ i r c, (core i r,c) ∈ p → i ∈ types
  origin : ∀ c ∈ names, ∃ i ∈ types, ∃ u, (trigger i u,c) ∈ p
  atD : ∀ c, (d,c) ∈ p → c=cd

def short (s t : Nat) : Board s t := [(d,cd),(a,ca)]
def long (s t : Nat) : Board s t := [(d,cd),(b,cb),(a,ca)]

theorem shortReady (s t : Nat) : Ready (short s t) [] [] := by
  constructor <;> simp [short,ca,cd,guards,bNames,slots]
  intro v c h
  rcases h with ⟨_,rfl⟩|⟨_,rfl⟩ <;> simp

theorem longReady (s t : Nat) : Ready (long s t) [] [] := by
  constructor <;> simp [long,ca,cb,cd,guards,bNames,slots]
  intro v c h
  rcases h with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩ <;> simp

def after (p : Board s t) : Option (Entry s t) → Board s t
  | none => p
  | some m => m :: p
def Valid (p : Board s t) : Option (Entry s t) → Prop
  | none => True
  | some (v,c) => Legal p v c
def fits (i : TypeId s) : Option (Entry s t) → Prop
  | some (.core j _,_) => i=j
  | some (.trigger j _,_) => i≠j
  | _ => True

private theorem fitExists (act : Option (Entry s t)) (pos : 0<s) : ∃ i, fits i act := by
  let zero : TypeId s := ⟨0,by omega⟩
  let one : TypeId s := ⟨1,by omega⟩
  have ne : zero≠one := by intro e; have := congrArg Fin.val e; simp [zero,one] at this
  cases act with
  | none => exact ⟨zero,trivial⟩
  | some m =>
    rcases m with ⟨v,c⟩
    cases v with
    | core j _ => exact ⟨j,rfl⟩
    | trigger j _ =>
      by_cases h : zero=j
      · exact ⟨one,fun e => ne (h.trans e.symm)⟩
      · exact ⟨zero,h⟩
    | _ => exact ⟨zero,trivial⟩

private theorem oldMem {p : Board s t} {act x} (h : x ∈ p) : x ∈ after p act := by
  cases act <;> simp [after,h]

private theorem oldGuard {p : Board s t} {act c} (h : c ∈ guards p) :
    c ∈ guards (after p act) := by
  simp only [guards,List.mem_cons] at h ⊢
  exact h.imp_right (fun hh => hh.imp_right (fun z => bSeen.mpr (oldMem (bSeen.mp z))))

private theorem newBBound {p : Board s t} {act} (hb : (bNames p).length≤1)
    (ha : Valid p act) : (bNames (after p act)).length≤1 := by
  cases act with
  | none => exact hb
  | some m =>
    rcases m with ⟨v,c⟩
    by_cases hv : v=b
    · subst v
      have empty : bNames p=[] := List.eq_nil_iff_forall_not_mem.mpr
        (fun x h => ha.1 x (bSeen.mp h))
      change ((c :: bNames p).length ≤ 1)
      simp [empty]
    · simpa [after,bNames,hv] using hb

private theorem loads {p : Board s t} {act : Option (Entry s t)} (i : TypeId s)
    (hf : fits i act) :
    slots (after p act) i=slots p i ∧
    ∀ j, (slots (after p act) j).length ≤ (slots p j).length+1 := by
  cases act with
  | none => simp [after]
  | some m =>
    rcases m with ⟨v,c⟩
    cases v <;> try simp [slots,after]
    case trigger j u =>
      change i≠j at hf
      constructor
      · simp [Ne.symm hf]
      · intro l
        by_cases eq : j=l <;> simp [eq]

private theorem coveredColor {p : Board s t} {names types act i} (inv : Ready p names types)
    (ha : Valid p act) (hf : fits i act) (hr : names.length<t) :
    ∃ c, c ∉ guards (after p act) ∧ c ∉ names ∧
      (∀ u w, (w,c) ∈ after p act → ¬ Edge (trigger i u) w) ∧
      (∀ v d, (v,d) ∈ after p act → d ∈ guards (after p act) ∨ d ∈ c::names) := by
  let p' := after p act
  let kept := guards p' ++ names
  have old {v d} (h : (v,d) ∈ p) : d ∈ kept := by
    exact List.mem_append.mpr ((inv.covers v d h).imp oldGuard id)
  by_cases allKept : ∀ v d, (v,d) ∈ p' → d ∈ kept
  · have len : kept.length < 3+t := by
      have h := newBBound inv.bBound ha
      simp only [kept,p',guards,List.length_append,List.length_cons]
      omega
    obtain ⟨c,hc⟩ := missing kept len
    have ne := mt List.mem_append.mpr hc
    refine ⟨c,fun z => ne (.inl z),fun z => ne (.inr z),?_,?_⟩
    · intro u w hw
      exact False.elim (hc (allKept w c hw))
    · intro v d hd
      exact (List.mem_append.mp (allKept v d hd)).imp_right (fun z => List.mem_cons_of_mem _ z)
  · obtain ⟨v,d,hm,hn⟩ : ∃ v d, (v,d) ∈ p' ∧ d ∉ kept := by
      exact Classical.byContradiction (fun h => allKept (fun v d m =>
        Classical.byContradiction (fun e => h ⟨v,d,m,e⟩)))
    have ne := mt List.mem_append.mpr hn
    refine ⟨d,fun z => ne (.inl z),fun z => ne (.inr z),?_,?_⟩
    · intro u w hw
      cases act with
      | none => exact False.elim (hn (old hm))
      | some m =>
        rcases m with ⟨x,y⟩
        change (v,d) ∈ (x,y)::p at hm
        change (w,d) ∈ (x,y)::p at hw
        rcases List.mem_cons.mp hm with e|h
        · cases e
          rcases List.mem_cons.mp hw with e|h
          · cases e
            cases v with
            | a => exact False.elim (ha.1 ca inv.anchors.1)
            | b => exact False.elim (ne (.inl (by simp [p',after,guards,bNames])))
            | d => simp [Edge]
            | core j r => exact fun e => e.1 (Eq.symm hf)
            | trigger j slot => simp [Edge]
          · exact False.elim (hn (old h))
        · exact False.elim (hn (old h))
    · intro w z h
      by_cases h0 : z ∈ kept
      · exact (List.mem_append.mp h0).imp_right (fun h => List.mem_cons_of_mem _ h)
      · have eq : z=d := by
          cases act with
          | none => exact False.elim (h0 (old h))
          | some m =>
            rcases List.mem_cons.mp hm with em|om
            · rcases List.mem_cons.mp h with em'|om'
              · exact congrArg Prod.snd (em'.trans em.symm)
              · exact False.elim (h0 (old om'))
            · exact False.elim (hn (old om))
        exact Or.inr (List.mem_cons.mpr (.inl eq))

/-- For every legal Alice action, or for Bob's initial turn with no Alice
action, Bob has an actual legal trigger move preserving all phase invariants. -/
theorem round {p : Board s t} {names types} (inv : Ready p names types)
    (act : Option (Entry s t)) (ha : Valid p act)
    (hr : names.length<t) (ht : t≤s) :
    ∃ i u c, fits i act ∧ Legal (after p act) (trigger i u) c ∧
      Ready ((trigger i u,c)::after p act) (c::names) (i::types) := by
  obtain ⟨i,hi⟩ := fitExists act (by omega)
  obtain ⟨same,bound⟩ := loads i hi
  have cap := inv.load i
  obtain ⟨u,unused⟩ := missing (slots (after p act) i) (by rw [same]; omega)
  obtain ⟨c,guardNew,nameNew,allowed,cover⟩ := coveredColor inv ha hi hr
  refine ⟨i,u,c,hi,⟨fun d h => unused (slotMem h),allowed u⟩,?_⟩
  let p' := after p act
  have bEq : bNames ((trigger i u,c)::p')=bNames p' := by simp [bNames]
  have gEq : guards ((trigger i u,c)::p')=guards p' := by simp only [guards,bEq]
  refine ⟨⟨.tail _ (oldMem inv.anchors.1),.tail _ (oldMem inv.anchors.2)⟩,
      List.nodup_cons.mpr ⟨nameNew,inv.distinct⟩,?_,?_,?_,?_,by simp [inv.equalLength],?_,?_,?_⟩
  · simp only [List.mem_cons,not_or]
    exact ⟨fun e => guardNew (by simp [guards,e]),inv.protects⟩
  · rw [bEq]
    exact newBBound inv.bBound ha
  · intro v d m
    rw [gEq]
    rcases List.mem_cons.mp m with e|h
    · cases e
      exact Or.inr (.head _)
    · exact cover v d h
  · intro j
    by_cases eq : j=i
    · subst j
      have h : slots ((trigger i u,c)::p') i = u::slots p' i := by simp [slots]
      rw [h]
      change (slots (after p act) i).length+1≤names.length+1
      rw [same]
      omega
    · have h : slots ((trigger i u,c)::p') j = slots p' j := by simp [slots,Ne.symm eq]
      rw [h]
      have := bound j
      have := inv.load j
      change (slots (after p act) j).length≤names.length+1
      omega
  · intro j r d m
    have m' : (core j r,d) ∈ p' := (List.mem_cons.mp m).resolve_left (by simp)
    cases act with
    | none => exact .tail _ (inv.touched _ _ _ m')
    | some a =>
      rcases List.mem_cons.mp m' with e|h
      · subst a
        exact List.mem_cons.mpr (.inl (Eq.symm hi))
      · exact .tail _ (inv.touched _ _ _ h)
  · intro d hd
    rcases List.mem_cons.mp hd with rfl|h
    · exact ⟨i,.head _,u,.head _⟩
    · obtain ⟨j,hj,w,hw⟩ := inv.origin _ h
      exact ⟨j,.tail _ hj,w,.tail _ (oldMem hw)⟩
  · intro z hz
    have m : (d,z) ∈ after p act := (List.mem_cons.mp hz).resolve_left (by simp)
    cases act with
    | none => exact inv.atD _ m
    | some e =>
      rcases List.mem_cons.mp m with er|old
      · subst e
        exact False.elim (ha.1 cd inv.anchors.2)
      · exact inv.atD _ old

def BlankCore (p : Board s t) (h : TypeId s) :=
  ∀ r c, (core h r,c) ∉ p
def External (h : TypeId s) : Vertex s → Prop
  | .core i _ => i≠h
  | _ => True
def OuterName (p : Board s t) (h : TypeId s) (r : Role) (c : Name t) :=
  ∀ w, External h w → (w,c) ∈ p → ¬Edge (core h r) w

private theorem ordinaryBoundary (h : TypeId s) (r u : Role) (hr : r≠.special)
    (hu : u≠.special) (w : Vertex s) (hw : External h w) :
    Edge (core h r) w ↔ Edge (core h u) w := by
  cases w with
  | core j v => change j≠h at hw; simp [Edge,Ne.symm hw]
  | a | b | d => simp [Edge]
  | trigger j n => simp [Edge,hr,hu]

def shared (p : Board s t) (h : TypeId s) := OuterName p h .l0

theorem ordinarySame {p : Board s t} {h r c} (hr : r≠.special) :
    OuterName p h r c ↔ shared p h c := by
  unfold shared OuterName
  constructor <;> intro z w hw m e
  · exact z w hw m ((ordinaryBoundary _ _ _ hr (by decide : Role.l0≠.special) _ hw).mpr e)
  · exact z w hw m ((ordinaryBoundary _ _ _ hr (by decide : Role.l0≠.special) _ hw).mp e)

private theorem atMostTwo {l : List (Fin q)} (hn : l.Nodup) (hl : l.length+2=q)
    (a b c : Fin q) (ma : a ∉ l) (mb : b ∉ l) (mc : c ∉ l) :
    a=b ∨ a=c ∨ b=c := by
  by_cases ab : a=b
  · exact .inl ab
  by_cases ac : a=c
  · exact .inr (.inl ac)
  by_cases bc : b=c
  · exact .inr (.inr bc)
  have nd : (a::b::c::l).Nodup := by simp [ab,ac,bc,ma,mb,mc,hn]
  have z := nd.length_le_of_subset (l₂ := List.finRange q) (fun x _ => List.mem_finRange x)
  simp only [List.length_cons,List.length_finRange] at z
  omega

/-- The selected core and its shared colors are properties of the literal
board after t trigger replies, including every play Alice made. -/
theorem target {p : Board s t} {names types} (inv : Ready p names types)
    (done : names.length=t) (pos : 0<t) (ht : t≤s) :
    ∃ h, BlankCore p h ∧
      (∀ a b c, shared p h a → shared p h b → shared p h c → a=b ∨ a=c ∨ b=c) ∧
      ∃ x, x ∈ names ∧ OuterName p h .special x ∧ ¬shared p h x := by
  obtain ⟨h,untouched⟩ := missing types (by rw [inv.equalLength,done]; omega)
  have blank : BlankCore p h := fun r c hc => untouched (inv.touched _ _ _ hc)
  have blocked (c) (m : c ∈ cd::names) : ¬shared p h c := by
    intro available
    rcases List.mem_cons.mp m with rfl|hm
    · exact available .d trivial inv.anchors.2 trivial
    · obtain ⟨i,hi,u,hu⟩ := inv.origin c hm
      exact available (trigger i u) trivial hu ⟨fun eq => untouched (eq ▸ hi),by decide⟩
  refine ⟨h,blank,?_,?_⟩
  · intro a b c ma mb mc
    apply atMostTwo (List.nodup_cons.mpr ⟨inv.protects,inv.distinct⟩)
      (by simp [done]; omega)
    all_goals exact fun m => blocked _ m (by assumption)
  · cases he : names with
    | nil => simp [he] at done; omega
    | cons x xs =>
      have hm : x ∈ names := by simp [he]
      refine ⟨x,.head _,?_,blocked _ (.tail _ hm)⟩
      intro w hw hx
      cases w with
      | d =>
        intro _
        exact inv.protects ((inv.atD _ hx) ▸ hm)
      | core i r => change i≠h at hw; simp [Edge,Ne.symm hw]
      | trigger i u => simp [Edge]
      | a | b => simp [Edge]

def Blank (p : Board s t) (v : Vertex s) := ∀ c, (v,c) ∉ p
def Coloring (f : Vertex s → Name t) := ∀ v w, Edge v w → f v ≠ f w
def Extends (f : Vertex s → Name t) (p : Board s t) := ∀ v c, (v,c) ∈ p → f v=c
def Possible (p : Board s t) := ∃ f, Coloring f ∧ Extends f p
def Full (p : Board s t) := ∀ v, ∃ c, (v,c) ∈ p

/-- Ordinary game with one unit of fuel for each remaining vertex. The
terminal board must admit a proper coloring extending all its entries. -/
def Win : Nat → Bool → Board s t → Prop
  | 0, _, p => Full p ∧ Possible p
  | n+1, true, p => ∃ v c, Legal p v c ∧ Win n false ((v,c)::p)
  | n+1, false, p => (∃ v c, Legal p v c) ∧
      ∀ v c, Legal p v c → Win n true ((v,c)::p)

private theorem playPath {p : Board s t} (win : Win (k+1) turn p) :
    ∃ v c, Legal p v c ∧ Win k (!turn) ((v,c)::p) := by
  cases turn with
  | true => exact win
  | false => obtain ⟨⟨v,c,m⟩,all⟩ := win; exact ⟨v,c,m,all _ _ m⟩

private theorem possibleOfWin {p : Board s t} (win : Win k turn p) : Possible p := by
  induction k generalizing p turn with
  | zero => exact win.2
  | succ k ih =>
    obtain ⟨v,c,_,next⟩ := playPath win
    obtain ⟨f,good,ex⟩ := ih next
    exact ⟨f,good,fun v c h => ex _ _ (.tail _ h)⟩

private theorem blankAfter {p : Board s t} {w v c} :
    Blank ((v,c)::p) w ↔ w≠v ∧ Blank p w := by
  constructor
  · intro b
    exact ⟨fun eq => b c (eq ▸ List.Mem.head _),fun x m => b x (.tail _ m)⟩
  · rintro ⟨ne,b⟩ x m
    rcases List.mem_cons.mp m with eq|h
    · exact ne (congrArg Prod.fst eq)
    · exact b x h

private theorem remaining {p : Board s t} (win : Win k turn p) :
    ∃ l : List (Vertex s), l.Nodup ∧ l.length=k ∧ ∀ v, v ∈ l ↔ Blank p v := by
  induction k generalizing p turn with
  | zero =>
    refine ⟨[],by simp,rfl,fun v => ⟨by simp,?_⟩⟩
    intro bl
    obtain ⟨c,hm⟩ := win.1 v
    exact False.elim (bl c hm)
  | succ k ih =>
    obtain ⟨v,c,m,next⟩ := playPath win
    obtain ⟨l,nd,len,mem⟩ := ih next
    have old : Blank p v := m.1
    have gone : v ∉ l := fun h => ((blankAfter.mp ((mem _).mp h)).1 rfl)
    refine ⟨v::l,List.nodup_cons.mpr ⟨gone,nd⟩,by simp [len],?_⟩
    intro w
    rw [List.mem_cons,mem,blankAfter]
    by_cases eq : w=v <;> simp_all

private theorem outerOfColoring {p : Board s t} {f} (good : Coloring f)
    (ex : Extends f p) (h : TypeId s) (r : Role) : OuterName p h r (f (core h r)) := by
  intro w _ hw e
  exact (good _ _ e) (ex _ _ hw).symm

private theorem outerCons {p : Board s t} {h r c} {m : Entry s t} :
    OuterName (m::p) h r c → OuterName p h r c :=
  fun z w hw hm => z w hw (.tail _ hm)

private theorem legalFromColoring {p : Board s t} {f} (good : Coloring f)
    (ex : Extends f p) {v} (bv : Blank p v) : Legal p v (f v) := by
  exact ⟨bv,fun w m e => good _ _ e (ex _ _ m).symm⟩

/-- The uncolored ordinary part of the chosen core only has two exterior
names. Its special vertex can be blank or carry a name outside the pair. -/
structure Trap (p : Board s t) (h : TypeId s) (A B : Name t) : Prop where
  different : A≠B
  cap : ∀ c, shared p h c → c=A ∨ c=B
  blank : ∀ r, r≠Role.special → Blank p (core h r)
  special : ∀ c, (core h .special,c) ∈ p → c≠A ∧ c≠B

private theorem trapNames {p : Board s t} {h A B} (tr : Trap p h A B)
    (possible : Possible p) : shared p h A ∧ shared p h B := by
  obtain ⟨f,good,ex⟩ := possible
  let v := core h .l0
  let w := core h .r0
  have a : shared p h (f v) := outerOfColoring good ex h .l0
  have b : shared p h (f w) := (ordinarySame (by decide)).mp (outerOfColoring good ex h .r0)
  have ne := good v w (by exact ⟨rfl,by decide⟩)
  rcases tr.cap _ a with ea|ea <;> rcases tr.cap _ b with eb|eb <;> grind

private theorem sidePair (r : Role) : ∃ u w : Role, u≠.special ∧ w≠.special ∧ u≠r ∧
    right u=right r ∧ right w≠right r := by
  cases r <;> first
    | exact ⟨.l0,.r0,by decide,by decide,by decide,by decide,by decide⟩
    | exact ⟨.l1,.r0,by decide,by decide,by decide,by decide,by decide⟩
    | exact ⟨.r0,.l0,by decide,by decide,by decide,by decide,by decide⟩
    | exact ⟨.r1,.l0,by decide,by decide,by decide,by decide,by decide⟩

private theorem ordinaryLegal {p : Board s t} {h A B} (tr : Trap p h A B)
    {r b} (hr : r≠.special) (hb : b=A ∨ b=B) (allowed : shared p h b) :
    Legal p (core h r) b := by
  refine ⟨tr.blank r hr,?_⟩
  intro w m e
  have z := (ordinarySame hr).mpr allowed
  cases w with
  | core i u =>
    by_cases eq : i=h
    · subst i
      by_cases su : u=.special
      · subst u
        obtain ⟨na,nb⟩ := tr.special b m
        exact hb.elim na nb
      · exact tr.blank _ su b m
    · exact z (core i u) eq m e
  | a => exact z .a trivial m e
  | b => exact z .b trivial m e
  | d => exact z .d trivial m e
  | trigger i u => exact z (trigger i u) trivial m e

private theorem punish {p : Board s t} {h A B} (tr : Trap p h A B) (pos : Possible p)
    (r : Role) (c : Name t) (picked : c=A ∨ c=B) (k : Nat) :
    ¬Win k false ((core h r,c)::p) := by
  obtain ⟨aa,bb⟩ := trapNames tr pos
  obtain ⟨d,dc,which,av⟩ : ∃ d, d≠c ∧ (d=A ∨ d=B) ∧ shared p h d := by
    rcases picked with rfl|rfl
    · exact ⟨B,Ne.symm tr.different,.inr rfl,bb⟩
    · exact ⟨A,tr.different,.inl rfl,aa⟩
  obtain ⟨u,w,us,ws,ur,eq,opp⟩ := sidePair r
  have move := ordinaryLegal tr us which av
  have m : Legal ((core h r,c)::p) (core h u) d := by
    refine ⟨blankAfter.mpr ⟨by simpa using ur,move.1⟩,?_⟩
    intro z mem
    rcases List.mem_cons.mp mem with e|old
    · exact False.elim (dc (congrArg Prod.snd e))
    · exact move.2 z old
  intro win
  cases k with
  | zero =>
    obtain ⟨z,mz⟩ := win.1 (core h u)
    exact m.1 z mz
  | succ k =>
    obtain ⟨f,good,ex⟩ := possibleOfWin (win.2 _ _ m)
    have ex0 : Extends f p := fun v x hx => ex v x (.tail _ (.tail _ hx))
    have color := tr.cap _ ((ordinarySame ws).mp (outerOfColoring good ex0 h w))
    have n1 := good (core h w) (core h r) ⟨rfl,opp⟩
    have n2 := good (core h w) (core h u) ⟨rfl,by rwa [eq]⟩
    rw [ex _ _ (.tail _ (.head _))] at n1
    rw [ex _ _ (.head _)] at n2
    rcases color with e|e <;> rcases picked with e'|e' <;> rcases which with e''|e'' <;> grind

private theorem extNe {h : TypeId s} {v r} (hv : External h v) : core h r≠v := by
  rintro rfl
  exact hv rfl

private theorem splitVertex (v : Vertex s) (h : TypeId s) :
    External h v ∨ ∃ r, v=core h r := by
  cases v with
  | core i r =>
    by_cases eq : i=h
    · exact .inr ⟨r,by rw [eq]⟩
    · exact .inl eq
  | a | b | d | trigger _ _ => exact .inl trivial

private theorem trapOutside {p : Board s t} {h A B} (tr : Trap p h A B)
    {v c} (outside : External h v) : Trap ((v,c)::p) h A B := by
  refine ⟨tr.different, fun y hy => tr.cap _ (outerCons hy),
    fun r nr => blankAfter.mpr ⟨extNe outside,tr.blank r nr⟩,?_⟩
  intro y m
  exact tr.special _ ((List.mem_cons.mp m).resolve_left (fun e => extNe outside (congrArg Prod.fst e)))

private theorem trapSpecial {p : Board s t} {h A B} (tr : Trap p h A B)
    {x} (xa : x≠A) (xb : x≠B) : Trap ((core h .special,x)::p) h A B := by
  refine ⟨tr.different,fun y hy => tr.cap _ (outerCons hy),fun r nr =>
    blankAfter.mpr ⟨by simp [nr],tr.blank r nr⟩,?_⟩
  intro y my
  rcases List.mem_cons.mp my with e|old
  · cases e
    exact ⟨xa,xb⟩
  · exact tr.special _ old

private def five (h : TypeId s) : List (Vertex s) :=
  [core h .l0,core h .l1,core h .l2,core h .r0,core h .r1]

private theorem outsideBlank {p : Board s t} {h A B turn k}
    (tr : Trap p h A B) (occupied : ¬Blank p (core h .special))
    (win : Win k turn p) (even : k%2=0) : ∃ v, External h v ∧ Blank p v := by
  obtain ⟨l,nd,len,mem⟩ := remaining win
  apply Classical.byContradiction
  intro no
  have contain : l ⊆ five h := by
    intro v mv
    have bv := (mem v).mp mv
    rcases splitVertex v h with ext|⟨r,rfl⟩
    · exact False.elim (no ⟨v,ext,bv⟩)
    · cases r <;> simp_all [five]
  have includeAll : five h ⊆ l := by
    intro v mv
    apply (mem v).mpr
    simp [five] at mv
    rcases mv with rfl|rfl|rfl|rfl|rfl <;> exact tr.blank _ (by decide)
  have lower := (show (five h).Nodup by simp [five]).length_le_of_subset includeAll
  have upper := nd.length_le_of_subset contain
  simp only [five,List.length_cons,List.length_nil] at lower upper
  omega

private theorem playedCap {p : Board s t} {h A B} (tr : Trap p h A B)
    {r c} (nr : r≠.special) (legal : Legal p (core h r) c) : c=A ∨ c=B := by
  apply tr.cap _ ((ordinarySame nr).mp ?_)
  exact fun w _ m => legal.2 w m

/-- Once the special vertex is filled and Alice moves at odd remaining
rank, the ordinary five vertices force a two-color loss against every
possible sequence of exterior moves. -/
theorem fiveLose {p : Board s t} {h A B} (tr : Trap p h A B)
    (used : ¬Blank p (core h .special)) (odd : k%2=1) : ¬Win k true p := by
  intro win
  have pos := possibleOfWin win
  cases k with
  | zero => contradiction
  | succ k =>
    obtain ⟨v,c,legal,child⟩ := win
    rcases splitVertex v h with ext|⟨r,rfl⟩
    · have tr' := trapOutside (c:=c) tr ext
      have used' : ¬Blank ((v,c)::p) (core h .special) := fun bl => used (blankAfter.mp bl).2
      obtain ⟨w,ext',bw⟩ := outsideBlank tr' used' child (by omega)
      obtain ⟨f,good,ex⟩ := possibleOfWin child
      have m := legalFromColoring good ex bw
      cases k with
      | zero =>
        obtain ⟨d,md⟩ := child.1 w
        exact bw d md
      | succ k =>
        have tr'' := trapOutside (c:=f w) tr' ext'
        have used'' : ¬Blank ((w,f w)::(v,c)::p) (core h .special) :=
          fun bl => used' (blankAfter.mp bl).2
        exact fiveLose tr'' used'' (by omega) (child.2 _ _ m)
    · by_cases rs : r=.special
      · subst r
        exact used legal.1
      · exact punish tr pos r c (playedCap tr rs legal) k child
termination_by k

private theorem specialLegal {p : Board s t} {h c} (blank : BlankCore p h)
    (allowed : OuterName p h .special c) : Legal p (core h .special) c := by
  refine ⟨blank _ ,?_⟩
  intro w m
  rcases splitVertex w h with ext|⟨r,rfl⟩
  · exact allowed w ext m
  · exact False.elim (blank _ _ m)

private theorem noSpecialEdge {v : Vertex s} {h} (ext : External h v) (nd : v≠.d) :
    ¬Edge (core h .special) v := by
  cases v with
  | core i r => change i≠h at ext; simp [Edge,Ne.symm ext]
  | _ => simp_all [Edge]

/-- Every Alice-winning continuation contradicts the literal target and its
boundary; the special vertex may be filled by either player's next move. -/
theorem targetLoses {p : Board s t} {h} (blank : BlankCore p h)
    (cap : ∀ a b c, shared p h a → shared p h b → shared p h c → a=b ∨ a=c ∨ b=c)
    {x} (allowed : OuterName p h .special x) (notShared : ¬shared p h x)
    (anchor : (d,cd) ∈ p) (odd : k%2=1) : ¬Win k true p := by
  intro win
  have pos := possibleOfWin win
  obtain ⟨f,good,ex⟩ := pos
  let A := f (core h .l0)
  let B := f (core h .r0)
  have ne : A≠B := good _ _ ⟨rfl,by decide⟩
  have aa : shared p h A := outerOfColoring good ex h .l0
  have bb : shared p h B := (ordinarySame (by decide)).mp (outerOfColoring good ex h .r0)
  have tr : Trap p h A B := ⟨ne,fun c hc => (cap c A B hc aa bb).imp_right
    (fun z => z.resolve_right ne),fun r _ => blank r, fun c m => False.elim (blank _ _ m)⟩
  have xa : x≠A := fun e => notShared (e ▸ aa)
  have xb : x≠B := fun e => notShared (e ▸ bb)
  cases k with
  | zero => contradiction
  | succ k =>
    obtain ⟨v,c,legal,child⟩ := win
    rcases splitVertex v h with ext|⟨r,rfl⟩
    · have notD : v≠.d := fun e => legal.1 cd (e ▸ anchor)
      have sm := specialLegal blank allowed
      have m : Legal ((v,c)::p) (core h .special) x := by
        refine ⟨blankAfter.mpr ⟨extNe ext,sm.1⟩,?_⟩
        intro z mz
        rcases List.mem_cons.mp mz with e|old
        · cases e
          exact noSpecialEdge ext notD
        · exact sm.2 z old
      cases k with
      | zero =>
        obtain ⟨z,hz⟩ := child.1 (core h .special)
        exact m.1 z hz
      | succ k =>
        have tr' := trapSpecial (trapOutside (c:=c) tr ext) xa xb
        exact fiveLose tr' (fun z => z x (.head _)) (by omega) (child.2 _ _ m)
    · by_cases picked : c=A ∨ c=B
      · exact punish tr ⟨f,good,ex⟩ r c picked k child
      · have spec : r=.special := Classical.byContradiction (fun nr => picked (playedCap tr nr legal))
        subst r
        have tr' := trapSpecial tr (fun e => picked (.inl e)) (fun e => picked (.inr e))
        have used : ¬Blank ((core h .special,c)::p) (core h .special) := fun z => z c (.head _)
        obtain ⟨w,ext,bw⟩ := outsideBlank tr' used child (by omega)
        obtain ⟨g,gp,gx⟩ := possibleOfWin child
        have m := legalFromColoring gp gx bw
        cases k with
        | zero =>
          obtain ⟨z,hz⟩ := child.1 w
          exact bw z hz
        | succ k =>
          exact fiveLose (trapOutside (c:=g w) tr' ext) (fun z => used (blankAfter.mp z).2)
            (by omega) (child.2 _ _ m)

private theorem phaseLose {p : Board s t} {names types}
    (inv : Ready p names types) (ht : t≤s) (pos : 0<t) (len : names.length≤t)
    (room : 2*(t-names.length)≤k) (odd : k%2=1) : ¬Win k true p := by
  by_cases done : names.length=t
  · obtain ⟨h,blank,cap,x,_,allowed,notShared⟩ := target inv done pos ht
    exact targetLoses blank cap allowed notShared inv.anchors.2 odd
  · have hr : names.length<t := by omega
    intro win
    obtain ⟨n,rfl⟩ : ∃ n, k=n+2 := ⟨k-2,by omega⟩
    obtain ⟨v,c,legal,next⟩ := win
    obtain ⟨i,u,y,_,m,inv'⟩ := round inv (some (v,c)) legal hr ht
    have tail := next.2 (trigger i u) y m
    apply phaseLose inv' ht pos (by simp; omega) (by simp; omega) (by omega) tail
termination_by t-names.length
decreasing_by simp; omega

def order (s : Nat) := 3+6*(s+1)+s*(s+1)

theorem oddOrder (s : Nat) : order s%2=1 := by
  have ev : s*(s+1)%2=0 := by
    rw [Nat.mul_mod]
    rcases (show s%2=0 ∨ s%2=1 by omega) with h|h <;>
      simp [h,Nat.add_mod]
  unfold order
  omega

theorem shortOpening (s t : Nat) :
    Legal ([] : Board s t) a ca ∧ Legal [(a,ca)] (d : Vertex s) (cd : Name t) := by
  simp [Legal,Edge,ca,cd]

theorem longOpening (s t : Nat) :
    Legal ([] : Board s t) a ca ∧ Legal [(a,ca)] (b : Vertex s) (cb : Name t) ∧
    Legal [(b,cb),(a,ca)] (d : Vertex s) (cd : Name t) := by
  simp [Legal,Edge,ca,cb,cd]

/-- Bob wins at each of the t additional names, with either prescribed
opening, on the same graph fixed by s. The short opening leaves Alice to
move and the long one leaves Bob to move. -/
theorem bothLarge (s t : Nat) (pos : 0<t) (ht : t≤s) :
    ¬Win (order s-2) true (short s t) ∧ ¬Win (order s-3) false (long s t) := by
  have parity := oddOrder s
  have big : 3+6*(s+1)≤order s := Nat.le_add_right _ _
  constructor
  · apply phaseLose (shortReady s t) ht pos (by simp) (by simp; omega) (by omega)
  · have eq : order s-3=(order s-4)+1 := by omega
    rw [eq]
    intro win
    obtain ⟨i,u,c,_,m,inv⟩ := round (longReady s t) none trivial (by simpa) ht
    exact phaseLose inv ht pos (by simp; omega) (by simp; omega) (by omega) (win.2 _ _ m)

end PaletteGap

namespace PaletteGap
open Vertex

private def value (side : Bool) : Name 0 := if side then cb else ca
private def plan (o : TypeId s → Bool) : Vertex s → Name 0
  | .a => ca
  | .b => cb
  | .d | .trigger .. => cd
  | .core i r => value (right r != o i)

private theorem valueNotD (v : Bool) : value v ≠ cd := by cases v <;> decide
private theorem valueInj (v w : Bool) (e : value v=value w) : v=w := by
  cases v <;> cases w <;> first | rfl | exact False.elim (by contradiction)

private theorem planProper (o : TypeId s → Bool) : Coloring (plan o) := by
  intro v w e
  cases v <;> cases w <;> simp [Edge] at e <;> simp only [plan] <;> try
    first | contradiction | exact valueNotD _ | exact Ne.symm (valueNotD _) | decide
  case core.core i r j u =>
    obtain ⟨rfl,diff⟩ := e
    intro eq
    have := valueInj _ _ eq
    cases hi : o i <;> simp_all

private theorem smallNames (c : Name 0) : c=ca ∨ c=cb ∨ c=cd := by
  have := c.isLt
  rcases (show c.val=0 ∨ c.val=2 ∨ c.val=1 by omega) with h|h|h
  · exact .inl (Fin.ext h)
  · exact .inr (.inl (Fin.ext h))
  · exact .inr (.inr (Fin.ext h))

inductive Group (s : Nat) | anchor | triggers | body (i : TypeId s) deriving DecidableEq
def group : Vertex s → Group s
  | .core i _ => .body i
  | .trigger .. => .triggers
  | _ => .anchor
private def row (vs : List (Vertex s)) (g : Group s) :=
  vs.filter (fun v => decide (group v=g))

private structure LowBoard (p : Board s 0) (o : TypeId s → Bool) : Prop where
  anchors : (a,ca) ∈ p ∧ (b,cb) ∈ p ∧ (d,cd) ∈ p
  respects : Extends (plan o) p
  started : ∀ i, BlankCore p i ∨ ∀ v : Bool, ∃ r c,
    right r=v ∧ (core i r,c) ∈ p

private structure Rows (p : Board s 0) (vs : List (Vertex s)) : Prop where
  nd : vs.Nodup
  exactMem : ∀ v, v ∈ vs ↔ Blank p v
  even : ∀ g, (row vs g).length%2=0

private theorem extendAdd {p : Board s t} {f v} (ex : Extends f p) :
    Extends f ((v,f v)::p) := by
  intro u c h
  rcases List.mem_cons.mp h with e|m
  · cases e; rfl
  · exact ex u c m

private theorem legalPaint {p : Board s 0} {o v} (ex : Extends (plan o) p)
    (bl : Blank p v) : Legal p v (plan o v) :=
  ⟨bl,fun _ m e => planProper o _ _ e (ex _ _ m).symm⟩

private theorem lowBlankAfter {p : Board s 0} {v c w} :
    Blank ((v,c)::p) w ↔ w≠v ∧ Blank p w := by
  constructor
  · intro h
    exact ⟨fun eq => h c (eq ▸ List.Mem.head _),fun z m => h z (.tail _ m)⟩
  · rintro ⟨ne,h⟩ z m
    exact (List.mem_cons.mp m).elim (fun e => ne (congrArg Prod.fst e)) (h z)

private theorem rowMem {vs : List (Vertex s)} {g v} :
    v ∈ row vs g ↔ v ∈ vs ∧ group v=g := by simp [row]

private theorem mate {p : Board s 0} {vs} (rs : Rows p vs) {v} (bv : Blank p v) :
    ∃ w, w≠v ∧ group w=group v ∧ Blank p w := by
  let l := row vs (group v)
  have mv : v ∈ l := rowMem.mpr ⟨(rs.exactMem v).mpr bv,rfl⟩
  have nd : l.Nodup := rs.nd.filter _
  have ev := rs.even (group v)
  change l.length%2=0 at ev
  have pos := List.length_pos_of_mem mv
  have len := List.length_erase_of_mem mv
  have ht : (l.erase v).length>0 := by omega
  obtain ⟨w,mw⟩ := List.exists_mem_of_length_pos ht
  obtain ⟨ne,mem⟩ := nd.mem_erase_iff.mp mw
  obtain ⟨invs,eq⟩ := rowMem.mp mem
  exact ⟨w,ne,eq,(rs.exactMem _).mp invs⟩

private theorem rowReply {p : Board s 0} {vs} (rs : Rows p vs) {v w c z}
    (ne : w≠v) (same : group w=group v) (bv : Blank p v) (bw : Blank p w) :
    Rows ((w,z)::(v,c)::p) ((vs.erase v).erase w) ∧
    ((vs.erase v).erase w).length+2=vs.length := by
  have mv := (rs.exactMem _).mpr bv
  have mw := (rs.exactMem _).mpr bw
  have mw' := rs.nd.mem_erase_iff.mpr ⟨ne,mw⟩
  refine ⟨⟨(rs.nd.erase _).erase _,?_,?_⟩,?_⟩
  · intro u
    rw [(rs.nd.erase _).mem_erase_iff,rs.nd.mem_erase_iff,rs.exactMem,lowBlankAfter,lowBlankAfter]
  · intro g
    change (((vs.erase v).erase w).filter _).length%2=0
    rw [←List.erase_filter,←List.erase_filter]
    change (((row vs g).erase v).erase w).length%2=0
    by_cases eq : group v=g
    · have vr := rowMem.mpr ⟨mv,eq⟩
      have wr := rowMem.mpr ⟨mw,same.trans eq⟩
      have nd : (row vs g).Nodup := rs.nd.filter _
      have wr' := nd.mem_erase_iff.mpr ⟨ne,wr⟩
      have := List.length_erase_of_mem vr
      have := List.length_erase_of_mem wr'
      have := rs.even g
      omega
    · have vr : v ∉ row vs g := fun h => eq (rowMem.mp h).2
      have wr : w ∉ row vs g := fun h => eq (same.symm.trans (rowMem.mp h).2)
      simpa [List.erase_of_not_mem vr,List.erase_of_not_mem wr] using rs.even g
  · have := List.length_erase_of_mem mv
    have := List.length_erase_of_mem mw'
    have := List.length_pos_of_mem mv
    have := List.length_pos_of_mem mw'
    omega

private def Seeded (p : Board s 0) (i : TypeId s) := ∀ v : Bool, ∃ r c,
    right r=v ∧ (core i r,c) ∈ p

private theorem seedsPersist {p : Board s 0} {i} (h : Seeded p i) (x y : Entry s 0) :
    Seeded (y::x::p) i := by
  intro side
  obtain ⟨r,c,eq,m⟩ := h side
  exact ⟨r,c,eq,.tail _ (.tail _ m)⟩

private theorem repair {p : Board s 0} {o o' v w c z}
    (lb : LowBoard p o) (ex : Extends (plan o') ((w,z)::(v,c)::p))
    (same : group w=group v)
    (seed : ∀ i, group v=.body i → Seeded ((w,z)::(v,c)::p) i) :
    LowBoard ((w,z)::(v,c)::p) o' := by
  refine ⟨⟨.tail _ (.tail _ lb.anchors.1),.tail _ (.tail _ lb.anchors.2.1),
    .tail _ (.tail _ lb.anchors.2.2)⟩,ex,?_⟩
  intro i
  by_cases matchGroup : group v=.body i
  · exact .inr (seed i matchGroup)
  rcases lb.started i with blank|started
  · refine .inl (fun r => lowBlankAfter.mpr ⟨?_,lowBlankAfter.mpr ⟨?_,blank r⟩⟩)
    · intro eq
      exact matchGroup (same ▸ (congrArg group eq.symm))
    · exact fun eq => matchGroup (congrArg group eq.symm)
  · exact .inr (seedsPersist started _ _)

private def Reply (p : Board s 0) (vs : List (Vertex s)) (v : Vertex s) (c : Name 0) :=
  ∃ w z, Legal ((v,c)::p) w z ∧ ∃ (o' : TypeId s → Bool) (ys : List (Vertex s)),
    LowBoard ((w,z)::(v,c)::p) o' ∧ Rows ((w,z)::(v,c)::p) ys ∧ ys.length+2=vs.length

private theorem forcedReply {p : Board s 0} {vs o v c} (lb : LowBoard p o)
    (rs : Rows p vs) (legal : Legal p v c)
    (agrees : c=plan o v) (seed : ∀ i, group v=.body i → Seeded p i) : Reply p vs v c := by
  subst c
  obtain ⟨w,ne,same,bw⟩ := mate rs legal.1
  have ex := extendAdd (v:=v) lb.respects
  have response := legalPaint ex (lowBlankAfter.mpr ⟨ne,bw⟩)
  obtain ⟨next,size⟩ := rowReply (c:=plan o v) (z:=plan o w) rs ne same legal.1 bw
  exact ⟨w,_,response,o,_,repair lb (extendAdd ex) same
    (fun i hi => seedsPersist (seed i hi) _ _),next,size⟩

private theorem opposite (r : Role) : ∃ u, right u=(!right r) := by
  cases r <;> first | exact ⟨.l0,rfl⟩ | exact ⟨.r0,rfl⟩

private theorem setOrientation (side : Bool) (c : Name 0) (notD : c≠cd) :
    ∃ bit, value (side != bit)=c := by
  rcases smallNames c with rfl|rfl|bad
  · exact ⟨side,by cases side <;> rfl⟩
  · exact ⟨!side,by cases side <;> rfl⟩
  · exact False.elim (notD bad)

private theorem seededChoice {p : Board s 0} {i r c o} (lb : LowBoard p o)
    (seed : Seeded p i) (legal : Legal p (core i r) c) : c=plan o (core i r) := by
  obtain ⟨u,z,op,mem⟩ := seed (!right r)
  have ed : Edge (core i r) (core i u) := ⟨rfl,by rw [op]; cases right r <;> decide⟩
  have notD : c≠cd := fun e => legal.2 .d (e ▸ lb.anchors.2.2) trivial
  have avoid : c≠plan o (core i u) := by
    intro e
    rw [lb.respects _ _ mem] at e
    exact legal.2 _ (e ▸ mem) ed
  simp only [plan,op] at avoid ⊢
  rcases smallNames c with rfl|rfl|bad
  · cases hr : right r <;> cases ho : o i <;> simp_all [value,cb,ca]
  · cases hr : right r <;> cases ho : o i <;> simp_all [value,cb,ca]
  · exact False.elim (notD bad)

private theorem lowReply {p : Board s 0} {vs o v c} (lb : LowBoard p o)
    (rs : Rows p vs) (legal : Legal p v c) : Reply p vs v c := by
  cases v with
  | a => exact False.elim (legal.1 ca lb.anchors.1)
  | b => exact False.elim (legal.1 cb lb.anchors.2.1)
  | d => exact False.elim (legal.1 cd lb.anchors.2.2)
  | trigger i n =>
    have eq : c=cd := by
      rcases smallNames c with rfl|rfl|h
      · exact False.elim (legal.2 .a lb.anchors.1 trivial)
      · exact False.elim (legal.2 .b lb.anchors.2.1 trivial)
      · exact h
    exact forcedReply lb rs legal eq (by intro i h; contradiction)
  | core i r =>
    rcases lb.started i with bl|seed
    · have notD : c≠cd := fun e => legal.2 .d (e ▸ lb.anchors.2.2) trivial
      obtain ⟨bit,paint⟩ := setOrientation (right r) c notD
      let o' : TypeId s → Bool := fun j => if j=i then bit else o j
      have ex : Extends (plan o') p := by
        intro v z m
        cases v with
        | core j u =>
          by_cases eq : j=i
          · subst j; exact False.elim (bl _ _ m)
          · simpa [plan,o',eq] using lb.respects _ _ m
        | a | b | d | trigger _ _ => exact lb.respects _ _ m
      have eq : plan o' (core i r)=c := by simpa [plan,o'] using paint
      obtain ⟨u,op⟩ := opposite r
      have ne : u≠r := by intro e; rw [e] at op; cases hr : right r <;> simp [hr] at op
      have diff : core i u≠core i r := by simpa using ne
      have ex' := extendAdd (v:=core i r) ex
      rw [eq] at ex'
      have response := legalPaint ex' (lowBlankAfter.mpr ⟨diff,bl u⟩)
      let z := plan o' (core i u)
      obtain ⟨next,size⟩ := rowReply (c:=c) (z:=z) rs diff (by rfl) legal.1 (bl u)
      refine ⟨core i u,z,response,o',_,repair lb (extendAdd ex') rfl ?_,next,size⟩
      intro j hj b
      have ij : i=j := Group.body.inj hj
      subst j
      by_cases same : right r=b
      · exact ⟨r,c,same,.tail _ (.head _)⟩
      · exact ⟨u,z,by rw [op]; cases b <;> cases hr : right r <;> simp_all,.head _⟩
    · refine forcedReply lb rs legal (seededChoice lb seed legal) ?_
      intro j hj
      have eq := Group.body.inj hj
      exact eq ▸ seed

private theorem lowWin {p : Board s 0} {o vs} (lb : LowBoard p o)
    (rs : Rows p vs) : Win vs.length false p := by
  cases h : vs.length with
  | zero =>
    have nil := List.eq_nil_of_length_eq_zero h
    refine ⟨?_,⟨plan o,planProper o,lb.respects⟩⟩
    intro v
    apply Classical.byContradiction
    intro no
    have bv : Blank p v := fun c m => no ⟨c,m⟩
    have mem := (rs.exactMem v).mpr bv
    simp [nil] at mem
  | succ n =>
    obtain ⟨w,mw⟩ := List.exists_mem_of_length_pos (show vs.length>0 by omega)
    refine ⟨⟨w,_,legalPaint lb.respects ((rs.exactMem _).mp mw)⟩,?_⟩
    intro v c legal
    obtain ⟨u,z,m,o',ys,lb',rs',size⟩ := lowReply lb rs legal
    obtain ⟨k,rfl⟩ : ∃ k, n=k+1 := ⟨n-1,by omega⟩
    refine ⟨u,z,m,?_⟩
    have len : ys.length=k := by omega
    exact len ▸ lowWin lb' rs'
termination_by vs.length
decreasing_by omega

private def six (i : TypeId s) : List (Vertex s) :=
  [core i .special,core i .l0,core i .l1,core i .l2,core i .r0,core i .r1]
private def trigs (i : TypeId s) := (List.finRange s).map (trigger i)
private def block (i : TypeId s) := six i ++ trigs i
private def cards (ids : List (TypeId s)) := ids.flatMap block
private def owner : Vertex s → Option (TypeId s)
  | .core i _ | .trigger i _ => some i
  | _ => none

private theorem memBlock {i : TypeId s} {v : Vertex s} :
    v ∈ block i ↔ owner v=some i := by
  cases v with
  | a | b | d => simp [block,six,trigs,owner]
  | core j r => cases r <;> simp [block,six,trigs,owner]
  | trigger j u => simp [block,six,trigs,owner,List.mem_finRange,eq_comm]

private theorem ndBlock (i : TypeId s) : (block i).Nodup := by
  have nd : (trigs i).Nodup :=
    (List.nodup_finRange s).map (trigger i) (fun _ _ h eq => h (Vertex.trigger.inj eq).2)
  simpa [block,six,trigs] using nd

private theorem memCards {ids : List (TypeId s)} {v : Vertex s} :
    v ∈ cards ids ↔ ∃ i ∈ ids, owner v=some i := by
  simp only [cards,List.mem_flatMap,memBlock]

private theorem ndCards {ids : List (TypeId s)} (nd : ids.Nodup) : (cards ids).Nodup := by
  induction ids with
  | nil => simp [cards]
  | cons i l ih =>
    rcases List.nodup_cons.mp nd with ⟨hi,hl⟩
    apply List.nodup_append.mpr
    refine ⟨ndBlock i,ih hl,?_⟩
    intro v mv w mw eq
    subst w
    obtain ⟨j,hj,own⟩ := memCards.mp mw
    have e := Option.some.inj ((memBlock.mp mv).symm.trans own)
    exact hi (e ▸ hj)

private theorem lenCards (ids : List (TypeId s)) :
    (cards ids).length=(6+s)*ids.length := by
  induction ids with
  | nil => simp [cards]
  | cons i l ih =>
    change (block i ++ cards l).length=_
    simp [block,six,trigs,ih,Nat.mul_add]
    omega

private theorem filterTrigs (i : TypeId s) (g : Group s) :
    row (trigs i) g = if g=.triggers then trigs i else [] := by
  by_cases e : g=.triggers
  · subst g
    simp only [ite_true]
    apply List.filter_eq_self.mpr
    intro v m
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp m
    simp [group]
  · simp only [e,ite_false]
    apply List.filter_eq_nil_iff.mpr
    intro v m
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp m
    simp [group,Ne.symm e]

private theorem rowAppend (l r : List (Vertex s)) (g : Group s) :
    row (l++r) g = row l g ++ row r g := by simp [row]

private theorem coreCount (ids : List (TypeId s)) (i : TypeId s) :
    (row (cards ids) (.body i)).length%2=0 := by
  induction ids with
  | nil => simp [cards,row]
  | cons j l ih =>
    change (row ((six j++trigs j)++cards l) _).length%2=0
    rw [rowAppend,rowAppend,filterTrigs]
    by_cases eq : j=i <;> simp [row,six,group,eq] at ih ⊢ <;> omega

private theorem trigsCount (ids : List (TypeId s)) :
    (row (cards ids) .triggers).length=s*ids.length := by
  induction ids with
  | nil => simp [cards,row]
  | cons j l ih =>
    change (row ((six j++trigs j)++cards l) _).length=_
    rw [rowAppend,rowAppend,filterTrigs]
    simp [row,six,group,trigs,Nat.mul_add] at ih ⊢
    omega

private theorem initLow (s : Nat) :
    LowBoard (long s 0) (fun _ => false) ∧ Rows (long s 0) (cards (List.finRange (s+1))) := by
  constructor
  · refine ⟨by simp [long],?_,?_⟩
    · intro v c m
      simp [long] at m
      rcases m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl
    · intro i
      exact .inl (by intro r c; simp [long])
  · refine ⟨ndCards (List.nodup_finRange _),?_,?_⟩
    · intro v
      cases v <;> simp [memCards,List.mem_finRange,owner,Blank,long]
    · intro g
      cases g with
      | body i => exact coreCount _ i
      | triggers =>
        rw [trigsCount,List.length_finRange,Nat.mul_mod]
        rcases (show s%2=0 ∨ s%2=1 by omega) with h|h <;> simp [h,Nat.add_mod]
      | anchor =>
        have nil : row (cards (List.finRange (s+1))) .anchor=[] := by
          apply List.filter_eq_nil_iff.mpr
          intro v m
          obtain ⟨i,_,own⟩ := memCards.mp m
          cases v <;> simp_all [owner,group]
        simp [nil]

theorem lowLong (s : Nat) : Win (order s-3) false (long s 0) := by
  obtain ⟨lb,rs⟩ := initLow s
  have win := lowWin lb rs
  have len : (cards (List.finRange (s+1))).length=order s-3 := by
    rw [lenCards,List.length_finRange,Nat.add_mul]
    unfold order
    omega
  exact len ▸ win

private theorem sameBoard {p p' : Board s t} (eq : p.Perm p') (win : Win k turn p) :
    Win k turn p' := by
  have m (v : Vertex s) (c : Name t) : Legal p v c ↔ Legal p' v c := by
    simp only [Legal,eq.mem_iff]
  induction k generalizing p p' turn with
  | zero =>
    obtain ⟨full,f,hf,ex⟩ := win
    refine ⟨fun v => ?_,f,hf,fun v c mem => ex v c (eq.mem_iff.mpr mem)⟩
    obtain ⟨c,h⟩ := full v
    exact ⟨c,eq.mem_iff.mp h⟩
  | succ k ih =>
    cases turn with
    | true =>
      obtain ⟨v,c,legal,win'⟩ := win
      exact ⟨v,c,(m _ _).mp legal,ih (eq.cons _) win' (by intro v c; simp only [Legal,(eq.cons _).mem_iff])⟩
    | false =>
      obtain ⟨⟨v,c,legal⟩,rest⟩ := win
      refine ⟨⟨v,c,(m _ _).mp legal⟩,fun w z hw => ?_⟩
      exact ih (eq.cons _) (rest w z ((m _ _).mpr hw)) (by intro v c; simp only [Legal,(eq.cons _).mem_iff])

theorem bothSmall (s : Nat) :
    Win (order s-2) true (short s 0) ∧ Win (order s-3) false (long s 0) := by
  refine ⟨?_,lowLong s⟩
  have le : 3≤order s := by unfold order; omega
  rw [show order s-2=(order s-3)+1 by omega]
  refine ⟨b,cb,by simp [Legal,short,Edge,cb,cd,ca],?_⟩
  exact sameBoard (List.Perm.swap ..) (lowLong s)

/-- Explicit enumeration of the graph used by both opening histories. -/
def vertices (s : Nat) : List (Vertex s) := a :: b :: d :: cards (List.finRange (s+1))

theorem vertexCount (s : Nat) : (vertices s).Nodup ∧ (∀ v, v ∈ vertices s) ∧
    (vertices s).length=order s ∧ order s=s*s+7*s+9 := by
  have nd := ndCards (List.nodup_finRange (s+1))
  refine ⟨by simp [vertices,memCards,nd,owner],?_,?_,?_⟩
  · intro v
    cases v <;> simp [vertices,memCards,List.mem_finRange,owner]
  · simp [vertices,lenCards,order,Nat.add_mul]
    omega
  · simp [order,Nat.mul_add]
    omega

/-- The same graph and same two prescribed legal histories work for every
palette in the higher interval. Both games allow every legal vertex and name. -/
theorem arbitraryGap (s : Nat) :
    Win (order s-2) true (short s 0) ∧ Win (order s-3) false (long s 0) ∧
    ∀ t, 0<t → t≤s →
      ¬Win (order s-2) true (short s t) ∧ ¬Win (order s-3) false (long s t) :=
  ⟨(bothSmall s).1,(bothSmall s).2,fun t pos ht => bothLarge s t pos ht⟩

theorem noLoops (v : Vertex s) : ¬Edge v v := by
  cases v <;> simp [Edge]

inductive History : Board s t → Prop where
  | empty : History []
  | move {p v c} : History p → Legal p v c → History ((v,c)::p)

private theorem consistent {p : Board s t} (played : History p) :
    (∀ v c z, (v,c) ∈ p → (v,z) ∈ p → c=z) ∧
    ∀ v w c, (v,c) ∈ p → (w,c) ∈ p → ¬Edge v w := by
  induction played with
  | empty => simp
  | @move p x y _ legal ih =>
    constructor
    · intro v c z m n
      rcases List.mem_cons.mp m with eq|old <;> rcases List.mem_cons.mp n with eq'|old'
      · exact congrArg Prod.snd (eq.trans eq'.symm)
      · cases eq; exact False.elim (legal.1 _ old')
      · cases eq'; exact False.elim (legal.1 _ old)
      · exact ih.1 _ _ _ old old'
    · intro v w c m n
      rcases List.mem_cons.mp m with eq|old <;> rcases List.mem_cons.mp n with eq'|old'
      · cases eq; cases eq'; exact noLoops _
      · cases eq; exact legal.2 _ old'
      · cases eq'; exact fun ed => legal.2 _ old (edgeSymm ed)
      · exact ih.2 _ _ _ old old'

private theorem fullPossible {p : Board s t} (played : History p) (full : Full p) :
    Possible p := by
  let f := fun v => Classical.choose (full v)
  have mem (v) : (v,f v) ∈ p := Classical.choose_spec (full v)
  have good := consistent played
  refine ⟨f,?_,fun v c m => good.1 _ _ _ (mem v) m⟩
  intro v w edge eq
  exact good.2 _ _ _ (mem v) (eq ▸ mem w) edge

/-- The literal alternating game. At rank zero Alice wins if every vertex
is colored. On a nonterminal turn both players may choose any legal move. -/
def OrdinaryWin : Nat → Bool → Board s t → Prop
  | 0, _, p => Full p
  | n+1, true, p => ∃ v c, Legal p v c ∧ OrdinaryWin n false ((v,c)::p)
  | n+1, false, p => (∃ v c, Legal p v c) ∧
      ∀ v c, Legal p v c → OrdinaryWin n true ((v,c)::p)

theorem ordinary_iff {p : Board s t} (played : History p) :
    OrdinaryWin k turn p ↔ Win k turn p := by
  induction k generalizing p turn with
  | zero => exact ⟨fun f => ⟨f,fullPossible played f⟩,And.left⟩
  | succ k ih =>
    cases turn with
    | true =>
      constructor <;> rintro ⟨v,c,m,next⟩ <;> refine ⟨v,c,m,?_⟩
      · exact (ih (played.move m)).mp next
      · exact (ih (played.move m)).mpr next
    | false =>
      constructor <;> rintro ⟨possible,next⟩ <;> refine ⟨possible,?_⟩ <;> intro v c m
      · exact (ih (played.move m)).mp (next v c m)
      · exact (ih (played.move m)).mpr (next v c m)

theorem histories (s t : Nat) : History (short s t) ∧ History (long s t) := by
  obtain ⟨h1,h2⟩ := shortOpening s t
  obtain ⟨_,h3,h4⟩ := longOpening s t
  exact ⟨(History.empty.move h1).move h2,((History.empty.move h1).move h3).move h4⟩

/-- Both legal histories on one graph, with bounded names and the ordinary
full-board winning condition, for every palette in the stated interval. -/
theorem ordinaryInterval (s : Nat) :
    OrdinaryWin (order s-2) true (short s 0) ∧ OrdinaryWin (order s-3) false (long s 0) ∧
    ∀ t, 0<t → t≤s → ¬OrdinaryWin (order s-2) true (short s t) ∧
      ¬OrdinaryWin (order s-3) false (long s t) := by
  obtain ⟨small,small',large⟩ := arbitraryGap s
  refine ⟨(ordinary_iff (histories s 0).1).mpr small,
    (ordinary_iff (histories s 0).2).mpr small',?_⟩
  intro t pos ht
  obtain ⟨upper,upper'⟩ := large t pos ht
  exact ⟨fun w => upper ((ordinary_iff (histories s t).1).mp w),
    fun w => upper' ((ordinary_iff (histories s t).2).mp w)⟩

end PaletteGap
