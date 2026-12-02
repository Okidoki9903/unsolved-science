import Std

/-! Finite covers in the finite-difference class of a reference order ideal.
The order is given by its strict relation. Small means contained in a finite list.
No decidability, countability, or local finiteness of the underlying poset is assumed. -/
namespace Worley51

abbrev Pred (α : Type u) := α → Prop
def Small (s : Pred α) := ∃ l : List α, ∀ x, s x → x ∈ l
def Sub (s t : Pred α) := ∀ x, s x → t x
def Minus (s t : Pred α) : Pred α := fun x => s x ∧ ¬t x
def Comp (s : Pred α) : Pred α := fun x => ¬s x
def Near (s t : Pred α) := Small (Minus s t) ∧ Small (Minus t s)
def Ideal (lt : α → α → Prop) (s : Pred α) := ∀ ⦃x y⦄, lt x y → s y → s x
def Addable (lt : α → α → Prop) (s : Pred α) (x : α) :=
  ¬s x ∧ ∀ y, lt y x → s y
def Trace (lt : α → α → Prop) (r : Pred α) (x : α) : Pred α :=
  fun y => lt y x ∧ ¬r y
def Fibres (lt : α → α → Prop) (r : Pred α) :=
  ∀ f : Pred _, Small f → Small (fun x => ¬r x ∧ Trace lt r x = f)
def Insert (x : α) (s : Pred α) : Pred α := fun y => y = x ∨ s y

private theorem small_sub {s t : Pred α} (h : Sub s t) (ht : Small t) : Small s := by
  obtain ⟨l, hl⟩ := ht
  exact ⟨l, fun x hx => hl x (h x hx)⟩

private theorem small_union {s t : Pred α} (hs : Small s) (ht : Small t) :
    Small (fun x => s x ∨ t x) := by
  obtain ⟨l, hl⟩ := hs
  obtain ⟨m, hm⟩ := ht
  exact ⟨l ++ m, fun x hx => List.mem_append.mpr (hx.imp (hl x) (hm x))⟩

private theorem small_image {s : Pred α} (hs : Small s) (g : α → β) :
    Small (fun y => ∃ x, s x ∧ g x = y) := by
  obtain ⟨l, h⟩ := hs
  refine ⟨l.map g, ?_⟩
  rintro y ⟨x, hx, rfl⟩
  exact List.mem_map.mpr ⟨x, h _ hx, rfl⟩

private theorem small_indexed {q : ι → Prop} {g : ι → Pred α} (hq : Small q)
    (hg : ∀ i, q i → Small (g i)) : Small (fun x => ∃ i, q i ∧ g i x) := by
  classical
  let listFor := fun i => if h : q i then (hg i h).choose else []
  obtain ⟨l, hl⟩ := hq
  refine ⟨l.flatMap listFor, ?_⟩
  rintro x ⟨i, hi, hx⟩
  exact List.mem_flatMap.mpr ⟨i, hl _ hi, by simpa [listFor, hi] using (hg i hi).choose_spec x hx⟩

private def subs : List α → List (Pred α)
  | [] => [fun _ => False]
  | a :: l => subs l ++ (subs l).map (Insert a)

private theorem mem_subs (l : List α) (s : Pred α) (h : ∀ x, s x → x ∈ l) :
    s ∈ subs l := by
  classical
  induction l generalizing s with
  | nil =>
    have e : s = fun _ => False := by funext x; apply propext; simpa using h x
    simp [subs, e]
  | cons a l ih =>
    by_cases ha : s a
    · let t : Pred _ := fun x => s x ∧ x ≠ a
      have ht : t ∈ subs l := ih t (by intro x hx; exact (List.mem_cons.mp (h x hx.1)).resolve_left hx.2)
      have e : Insert a t = s := by funext x; apply propext; simp only [Insert,t]; grind
      exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨t, ht, e⟩))
    · exact List.mem_append.mpr (.inl (ih s (by intro x hx; have := List.mem_cons.mp (h x hx); grind)))

private theorem small_subsets {s : Pred α} (hs : Small s) : Small (fun t => Sub t s) := by
  obtain ⟨l, hl⟩ := hs
  exact ⟨subs l, fun t ht => mem_subs l t (fun x hx => hl _ (ht _ hx))⟩

private theorem near_refl (s : Pred α) : Near s s := by
  have h : Small (Minus s s) := ⟨[], fun _ hx => False.elim (hx.2 hx.1)⟩
  exact ⟨h,h⟩

private theorem small_single (x : α) : Small (fun y => y = x) :=
  ⟨[x], fun y h => by simp [h]⟩

private theorem near_insert {s r : Pred α} (h : Near s r) (x : α) : Near (Insert x s) r := by
  constructor
  · apply small_sub _ (small_union (small_single x) h.1)
    intro y hy
    rcases hy.1 with e | hs
    · exact .inl e
    · exact .inr ⟨hs,hy.2⟩
  · exact small_sub (fun _ hy => ⟨hy.1, fun h' => hy.2 (.inr h')⟩) h.2

private theorem near_between {s t k r : Pred α} (hs : Near s r) (ht : Near t r)
    (hsk : Sub s k) (hkt : Sub k t) : Near k r :=
  ⟨small_sub (fun x h => ⟨hkt x h.1,h.2⟩) ht.1,
   small_sub (fun x h => ⟨h.1,fun h' => h.2 (hsk x h')⟩) hs.2⟩

/-- Hasse cover by inclusion, with intermediate ideals restricted to the same component. -/
def Cover (lt : α → α → Prop) (r s t : Pred α) :=
  Ideal lt t ∧ Near t r ∧ Sub s t ∧ (∃ x, t x ∧ ¬s x) ∧
  ∀ k, Ideal lt k → Near k r → Sub s k → Sub k t → Sub k s ∨ Sub t k

private theorem cover_eq_insert {lt : α → α → Prop} (trans : ∀ {a b c}, lt a b → lt b c → lt a c)
    (irr : ∀ a, ¬lt a a) {r s t : Pred α} (hs : Ideal lt s) (ns : Near s r)
    (h : Cover lt r s t) : ∃ x, Addable lt s x ∧ Insert x s = t := by
  classical
  obtain ⟨ht,nt,hst,⟨x,xt,xs⟩,minimal⟩ := h
  let k : Pred _ := fun y => s y ∨ lt y x
  have sk : Sub s k := fun _ hy => .inl hy
  have kt : Sub k t := fun y hy => hy.elim (hst y) (fun hyx => ht hyx xt)
  have ik : Ideal lt k := fun {_ _} hyz hz => hz.elim (fun h' => .inl (hs hyz h')) (fun h' => .inr (trans hyz h'))
  have hks := (minimal k ik (near_between ns nt sk kt) sk kt).resolve_right (fun tk =>
    (tk x xt).elim xs (irr x))
  have add : Addable lt s x := ⟨xs, fun y hy => hks y (.inr hy)⟩
  have ins : Ideal lt (Insert x s) := by
    intro y z hyz hz
    rcases hz with rfl | hsz
    · exact .inr (add.2 y hyz)
    · exact .inr (hs hyz hsz)
  have sit : Sub (Insert x s) t := fun y h => h.elim (fun e => e ▸ xt) (hst y)
  have tis := (minimal _ ins (near_insert ns x) (fun _ h => .inr h) sit).resolve_left
    (fun bad => xs (bad x (.inl rfl)))
  exact ⟨x,add,funext fun y => propext ⟨sit y,tis y⟩⟩

private theorem insert_cover {lt : α → α → Prop} {r s : Pred α} (hs : Ideal lt s)
    (ns : Near s r) {x} (hx : Addable lt s x) : Cover lt r s (Insert x s) := by
  classical
  refine ⟨?_, near_insert ns x, fun _ h => .inr h, ⟨x,.inl rfl,hx.1⟩, ?_⟩
  · intro y z hyz hz
    rcases hz with rfl | hsz
    · exact .inr (hx.2 y hyz)
    · exact .inr (hs hyz hsz)
  · intro k _ _ sk kt
    by_cases hk : k x
    · exact .inr (fun y h => h.elim (fun e => e ▸ hk) (sk y))
    · exact .inl (fun y h => (kt y h).resolve_left (fun e => hk (e ▸ h)))

private theorem finite_cover_iff_addable {lt : α → α → Prop}
    (trans : ∀ {a b c}, lt a b → lt b c → lt a c) (irr : ∀ a, ¬lt a a)
    {r s : Pred α} (hs : Ideal lt s) (ns : Near s r) :
    Small (Cover lt r s) ↔ Small (Addable lt s) := by
  classical
  constructor
  · intro h
    -- Avoid choosing an element of a possibly empty underlying type.
    by_cases ne : Nonempty α
    · letI := ne
      let point := fun (t : Pred α) => if e : ∃ x, t x ∧ ¬s x then e.choose else Classical.ofNonempty
      apply small_sub _ (small_image h point)
      intro x hx
      have e : ∃ y, Insert x s y ∧ ¬s y := ⟨x,.inl rfl,hx.1⟩
      have key : point (Insert x s) = x := by
        simpa [point, e] using e.choose_spec.1.resolve_right e.choose_spec.2
      exact ⟨_, insert_cover hs ns hx, key⟩
    · exact ⟨[], fun x _ => False.elim (ne ⟨x⟩)⟩
  · intro h
    exact small_sub (fun _ ht => cover_eq_insert (lt := lt) (fun h₁ h₂ => trans h₁ h₂) irr hs ns ht) (small_image h (fun x => Insert x s))

/-- Finite fibres of finite strict predecessor traces exactly detect upward branching. -/
private theorem upper_iff_fibres {lt : α → α → Prop}
    (trans : ∀ {a b c}, lt a b → lt b c → lt a c) (irr : ∀ a, ¬lt a a)
    {r : Pred α} (hr : Ideal lt r) :
    (∀ s, Ideal lt s → Near s r → Small (Cover lt r s)) ↔ Fibres lt r := by
  classical
  constructor
  · intro allFin f hf
    by_cases hit : ∃ x, ¬r x ∧ Trace lt r x = f
    · obtain ⟨x,_,ex⟩ := hit
      let s : Pred _ := fun y => r y ∨ f y
      have hs : Ideal lt s := by
        intro a b ab hb
        rcases hb with rb | fb
        · exact .inl (hr ab rb)
        · by_cases ra : r a
          · exact .inl ra
          · rw [← ex] at fb
            exact .inr (ex ▸ (show Trace lt r x a from ⟨trans ab fb.1,ra⟩))
      have ns : Near s r := by
        constructor
        · exact small_sub (fun _ h => h.1.resolve_left h.2) hf
        · exact ⟨[], fun _ h => False.elim (h.2 (.inl h.1))⟩
      have hfin := (finite_cover_iff_addable (lt := lt) (fun a b => trans a b) irr hs ns).mp (allFin s hs ns)
      apply small_sub _ hfin
      intro z hz
      obtain ⟨rz,ez⟩ := hz
      constructor
      · intro h
        rcases h with h | h
        · exact rz h
        · rw [← ez] at h
          exact irr z h.1
      · intro y hy
        by_cases ry : r y
        · exact .inl ry
        · exact .inr (ez ▸ (show Trace lt r z y from ⟨hy,ry⟩))
    · exact ⟨[], fun x hx => False.elim (hit ⟨x,hx⟩)⟩
  · intro fib s hs ns
    apply (finite_cover_iff_addable (lt := lt) (fun a b => trans a b) irr hs ns).mpr
    have unionFin := small_indexed (small_subsets ns.1)
      (g := fun f => fun x => ¬r x ∧ Trace lt r x = f)
      (fun f sub => fib f (small_sub sub ns.1))
    apply small_sub _ (small_union ns.2 unionFin)
    intro x hx
    by_cases rx : r x
    · exact .inl ⟨rx,hx.1⟩
    · exact .inr ⟨Trace lt r x, fun y hy => ⟨hx.2 y hy.1,hy.2⟩,rx,rfl⟩

def Rev (lt : α → α → Prop) (a b : α) := lt b a

private theorem rev_rev (lt : α → α → Prop) : Rev (Rev lt) = lt := rfl

private theorem comp_ideal {lt : α → α → Prop} {s : Pred α} (h : Ideal lt s) :
    Ideal (Rev lt) (Comp s) := fun {_ _} hab hb ha => hb (h hab ha)

private theorem comp_comp (s : Pred α) : Comp (Comp s) = s := by
  classical
  funext x; simp [Comp]

private theorem comp_near {s r : Pred α} (hn : Near s r) : Near (Comp s) (Comp r) := by
  classical
  exact ⟨small_sub (fun x h => ⟨Classical.byContradiction h.2,h.1⟩) hn.2,
         small_sub (fun x h => ⟨Classical.byContradiction h.2,h.1⟩) hn.1⟩

def LowerCover (lt : α → α → Prop) (r s t : Pred α) :=
  Ideal lt t ∧ Near t r ∧ Cover lt r t s

private theorem reverse_cover {lt : α → α → Prop} {r s t : Pred α}
    (hs : Ideal lt s) (ns : Near s r) (h : Cover lt r s t) :
    Cover (Rev lt) (Comp r) (Comp t) (Comp s) := by
  classical
  obtain ⟨_,_,st,⟨x,tx,sx⟩,mid⟩ := h
  refine ⟨comp_ideal hs, comp_near ns, fun y nty sy => nty (st y sy),
    ⟨x,sx,fun nx => nx tx⟩, ?_⟩
  intro k hk nk lo hi
  have ik : Ideal lt (Comp k) := comp_ideal hk
  have nearK : Near (Comp k) r := by simpa only [comp_comp] using comp_near nk
  have low : Sub s (Comp k) := fun y sy ky => hi y ky sy
  have high : Sub (Comp k) t := fun y nky => Classical.byContradiction (fun nty => nky (lo y nty))
  rcases mid _ ik nearK low high with left | right
  · exact .inr (fun y nsy => Classical.byContradiction (fun nky => nsy (left y nky)))
  · exact .inl (fun y ky ty => right y ty ky)

private theorem lower_iff_dual {lt : α → α → Prop} {r s : Pred α}
    (hs : Ideal lt s) (ns : Near s r) :
    Small (LowerCover lt r s) ↔ Small (Cover (Rev lt) (Comp r) (Comp s)) := by
  classical
  constructor
  · intro h
    apply small_sub _ (small_image h Comp)
    intro k hk
    have ik : Ideal lt (Comp k) := comp_ideal hk.1
    have nk : Near (Comp k) r := by simpa only [comp_comp] using comp_near hk.2.1
    have back : Cover lt r (Comp k) s := by
      simpa only [comp_comp,rev_rev] using reverse_cover (comp_ideal hs) (comp_near ns) hk
    exact ⟨Comp k,⟨ik,nk,back⟩,comp_comp k⟩
  · intro h
    apply small_sub _ (small_image h Comp)
    intro t ht
    exact ⟨Comp t,reverse_cover ht.1 ht.2.1 ht.2.2,comp_comp t⟩

/-- Characterization for arbitrary strict partial orders and any reference lower set.
The left side counts the actual upper and lower covers in the finite-difference
component. The right side only examines the two traces in the original order. -/
theorem finite_covers_iff_finite_trace_fibres {lt : α → α → Prop}
    (trans : ∀ {a b c}, lt a b → lt b c → lt a c) (irr : ∀ a, ¬lt a a)
    {r : Pred α} (hr : Ideal lt r) :
    (∀ s, Ideal lt s → Near s r → Small (Cover lt r s) ∧ Small (LowerCover lt r s)) ↔
      Fibres lt r ∧ Fibres (Rev lt) (Comp r) := by
  have up := upper_iff_fibres (lt := lt) (fun a b => trans a b) irr hr
  have down := upper_iff_fibres (lt := Rev lt) (fun a b => trans b a) irr (comp_ideal hr)
  constructor
  · intro h
    refine ⟨up.mp (fun s hs ns => (h s hs ns).1), down.mp ?_⟩
    intro k hk nk
    have ik : Ideal lt (Comp k) := comp_ideal hk
    have nearK : Near (Comp k) r := by simpa only [comp_comp] using comp_near nk
    simpa only [comp_comp] using (lower_iff_dual ik nearK).mp (h _ ik nearK).2
  · rintro ⟨hf,hg⟩ s hs ns
    exact ⟨up.mpr hf s hs ns, (lower_iff_dual hs ns).mpr
      (down.mpr hg _ (comp_ideal hs) (comp_near ns))⟩

/-- The set fits inside a list of length at most n, equivalently it has at most n elements. -/
def AtMost (n : Nat) (s : Pred α) := ∃ l : List α, l.length ≤ n ∧ ∀ x, s x → x ∈ l

def Layer (lt : α → α → Prop) (r : Pred α) (n : Nat) : Pred α :=
  fun x => ¬r x ∧ AtMost n (Trace lt r x)

private theorem fibres_iff_layers {lt : α → α → Prop} {r : Pred α}
    (trans : ∀ {a b c}, lt a b → lt b c → lt a c) (irr : ∀ a, ¬lt a a) :
    Fibres lt r ↔ ∀ n, Small (Layer lt r n) := by
  classical
  constructor
  · intro fib n
    induction n with
    | zero =>
      let empty : Pred α := fun _ => False
      have hempty : Small empty := ⟨[], fun _ h => False.elim h⟩
      apply small_sub _ (fib empty hempty)
      rintro x ⟨rx,l,hlen,hl⟩
      cases l with
      | nil =>
        exact ⟨rx, funext fun y => propext ⟨fun h => List.not_mem_nil (hl y h), False.elim⟩⟩
      | cons a l => simp at hlen
    | succ n ih =>
      have hfin := small_indexed (small_subsets ih)
        (g := fun f => fun x => ¬r x ∧ Trace lt r x = f)
        (fun f hsub => fib f (small_sub hsub ih))
      apply small_sub _ hfin
      rintro x ⟨rx,l,hlen,hl⟩
      refine ⟨Trace lt r x, ?_,rx,rfl⟩
      intro y hy
      have mem := hl y hy
      refine ⟨hy.2, l.erase y, ?_, ?_⟩
      · rw [List.length_erase_of_mem mem]
        omega
      · intro z hz
        have ne : z ≠ y := fun e => irr y (e ▸ hz.1)
        exact (List.mem_erase_of_ne ne).mpr (hl z ⟨trans hz.1 hy.1,hz.2⟩)
  · intro layers f hf
    obtain ⟨l,h⟩ := hf
    apply small_sub _ (layers l.length)
    rintro x ⟨rx,e⟩
    exact ⟨rx,l,Nat.le_refl _,fun y hy => h y (e ▸ hy)⟩

/-- For each n, only finitely many exterior points may have at most n exterior
strict predecessors, and only finitely many interior points may have at most n
interior strict successors. Together these are necessary and sufficient. -/
theorem finite_covers_iff_bounded_layers {lt : α → α → Prop}
    (trans : ∀ {a b c}, lt a b → lt b c → lt a c) (irr : ∀ a, ¬lt a a)
    {r : Pred α} (hr : Ideal lt r) :
    (∀ s, Ideal lt s → Near s r → Small (Cover lt r s) ∧ Small (LowerCover lt r s)) ↔
      (∀ n, Small (Layer lt r n)) ∧ (∀ n, Small (Layer (Rev lt) (Comp r) n)) := by
  rw [finite_covers_iff_finite_trace_fibres (lt := lt) (fun a b => trans a b) irr hr,
      fibres_iff_layers (lt := lt) (fun a b => trans a b) irr,
      fibres_iff_layers (lt := Rev lt) (fun a b => trans b a) irr]

end Worley51
