import Std

namespace Bouquet

/-- Every move colors one previously uncolored vertex. Alice's objective is
to reach rank zero, regardless of which player takes the final move. -/
structure Arena (X : Type) where
  left : X → Nat
  step : X → X → Prop
  drop : ∀ {x y}, step x y → left y + 1 = left x

def WinN (a : Arena X) : Nat → Bool → X → Prop
  | 0, _, x => a.left x=0
  | d+1, true, x => ∃ y, a.step x y ∧ WinN a d false y
  | d+1, false, x => (∃ y, a.step x y) ∧ ∀ y, a.step x y → WinN a d true y

def Win (a : Arena X) (turn : Bool) (x : X) := WinN a (a.left x) turn x

private theorem zeroWin {a : Arena X} {x} (h : a.left x=0) : Win a turn x := by
  unfold Win; rw [h]; exact h

private theorem aliceRule {a : Arena X} {x} (h : a.left x≠0) :
    Win a true x ↔ ∃ y, a.step x y ∧ Win a false y := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_succ_of_ne_zero h
  unfold Win
  rw [hd]
  constructor <;> rintro ⟨y,m,w⟩ <;> refine ⟨y,m,?_⟩
  all_goals have hy := a.drop m; have eq : a.left y=d := by omega
  · rwa [eq]
  · rwa [eq] at w

private theorem bobRule {a : Arena X} {x} (h : a.left x≠0) :
    Win a false x ↔ (∃ y, a.step x y) ∧ ∀ y, a.step x y → Win a true y := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_succ_of_ne_zero h
  unfold Win
  rw [hd]
  constructor <;> rintro ⟨m,w⟩ <;> refine ⟨m,?_⟩ <;> intro y move
  all_goals have hy := a.drop move; have eq : a.left y=d := by omega
  · rw [eq]; exact w y move
  · simpa only [eq] using w y move

/-- Disjoint residual boards. A legal move changes exactly one board. -/
def join (a : Arena X) (b : Arena Y) : Arena (X × Y) where
  left s := a.left s.1+b.left s.2
  step s t := (a.step s.1 t.1 ∧ t.2=s.2) ∨ (t.1=s.1 ∧ b.step s.2 t.2)
  drop := by
    intro s t h
    rcases h with ⟨m,e⟩|⟨e,m⟩
    · have := a.drop m; rw [e]; omega
    · have := b.drop m; rw [e]; omega

private theorem leftStep {a : Arena X} {b : Arena Y} {x x' y} (m : a.step x x') :
    (join a b).step (x,y) (x',y) := Or.inl ⟨m,rfl⟩
private theorem rightStep {a : Arena X} {b : Arena Y} {x y y'} (m : b.step y y') :
    (join a b).step (x,y) (x,y') := Or.inr ⟨rfl,m⟩

private theorem possible {a : Arena X} {b : Arena Y} {x y turn}
    (win : Win (join a b) turn (x,y)) :
    (a.left x≠0 → ∃ x', a.step x x') ∧ (b.left y≠0 → ∃ y', b.step y y') := by
  by_cases h : (join a b).left (x,y)=0
  · change a.left x+b.left y=0 at h
    exact ⟨by omega,by omega⟩
  have move : ∃ s, (join a b).step (x,y) s ∧ Win (join a b) (!turn) s := by
    cases turn with
    | true => exact (aliceRule h).mp win
    | false =>
      obtain ⟨⟨s,m⟩,hw⟩ := (bobRule h).mp win
      exact ⟨s,m,hw _ m⟩
  obtain ⟨⟨x',y'⟩,m,hw⟩ := move
  have part :=  possible hw
  rcases m with ⟨mx,eq⟩|⟨eq,my⟩
  · change y'=y at eq
    subst y'
    exact ⟨fun _ => ⟨x',mx⟩,part.2⟩
  · change x'=x at eq
    subst x'
    exact ⟨part.1,fun _ => ⟨y',my⟩⟩
termination_by a.left x + b.left y
decreasing_by have hh := (join a b).drop m; change a.left x'+b.left y'+1=a.left x+b.left y at hh; omega

/-- Bob can absorb each outside move by Alice with a second outside move. -/
theorem evenOutside {a : Arena X} {b : Arena Y} {x y turn}
    (parity : b.left y % 2=0) (win : Win (join a b) turn (x,y)) : Win a turn x := by
  by_cases z : a.left x=0
  · exact zeroWin z
  have openPair : (join a b).left (x,y)≠0 := by change a.left x+b.left y≠0; omega
  cases turn with
  | false =>
    apply (bobRule z).mpr
    refine ⟨(possible win).1 z,?_⟩
    intro x' m
    exact evenOutside parity (((bobRule openPair).mp win).2 _ (leftStep m))
  | true =>
    obtain ⟨⟨x',y'⟩,mv,hw⟩ := (aliceRule openPair).mp win
    rcases mv with ⟨m,eq⟩|⟨eq,m⟩
    · change y'=y at eq
      subst y'
      change a.step x x' at m
      have drop := a.drop m
      exact (aliceRule z).mpr ⟨x',m,evenOutside parity hw⟩
    · change x'=x at eq
      subst x'
      change b.step y y' at m
      have first := b.drop m
      have odd : b.left y'≠0 := by omega
      obtain ⟨y'',second⟩ := (possible hw).2 odd
      have next := b.drop second
      have pairOpen : (join a b).left (x,y')≠0 := by change a.left x+b.left y'≠0; omega
      have h' := ((bobRule pairOpen).mp hw).2 _ (rightStep second)
      exact evenOutside (by omega : b.left y'' % 2=0) h'
termination_by a.left x + b.left y
decreasing_by all_goals first | have h := a.drop m; omega | omega

/-- Alice can answer in the same board. Even rank guarantees a local reply. -/
theorem combineEven {a : Arena X} {b : Arena Y} {x y}
    (px : a.left x % 2=0) (py : b.left y % 2=0)
    (wa : Win a false x) (wb : Win b false y) : Win (join a b) false (x,y) := by
  by_cases z : (join a b).left (x,y)=0
  · exact zeroWin z
  apply (bobRule z).mpr
  constructor
  · by_cases hx : a.left x=0
    · have hy : b.left y≠0 := by change a.left x+b.left y≠0 at z; omega
      obtain ⟨y',m⟩ := ((bobRule hy).mp wb).1
      exact ⟨_,rightStep m⟩
    · obtain ⟨x',m⟩ := ((bobRule hx).mp wa).1
      exact ⟨_,leftStep m⟩
  · rintro ⟨x',y'⟩ (⟨m,eq⟩|⟨eq,m⟩)
    · change y'=y at eq
      subst y'
      change a.step x x' at m
      have h := a.drop m
      have hw := ((bobRule (by omega)).mp wa).2 x' m
      obtain ⟨x'',m',hw'⟩ := (aliceRule (by omega)).mp hw
      have h' := a.drop m'
      apply (aliceRule (by change a.left x'+b.left y≠0; omega)).mpr
      exact ⟨_,leftStep m',combineEven (by omega : a.left x'' % 2=0) py hw' wb⟩
    · change x'=x at eq
      subst x'
      change b.step y y' at m
      have h := b.drop m
      have hw := ((bobRule (by omega)).mp wb).2 y' m
      obtain ⟨y'',m',hw'⟩ := (aliceRule (by omega)).mp hw
      have h' := b.drop m'
      apply (aliceRule (by change a.left x+b.left y'≠0; omega)).mpr
      exact ⟨_,rightStep m',combineEven px (by omega : b.left y'' % 2=0) wa hw'⟩
termination_by a.left x + b.left y
decreasing_by all_goals omega

/-- An exact embedding of a game position and all its continuations. -/
structure Embeds (a : Arena X) (b : Arena Y) (f : X → Y) : Prop where
  left : ∀ x, b.left (f x)=a.left x
  forward : ∀ x x', a.step x x' → b.step (f x) (f x')
  back : ∀ x y, b.step (f x) y → ∃ x', a.step x x' ∧ y=f x'

private theorem embedWin {a : Arena X} {b : Arena Y} {f} (e : Embeds a b f) (x turn) :
    Win b turn (f x) ↔ Win a turn x := by
  have h (d) (t) (u) : WinN b d t (f u) ↔ WinN a d t u := by
    induction d generalizing t u with
    | zero => simp only [WinN,e.left]
    | succ d ih =>
      cases t with
      | true =>
        constructor
        · rintro ⟨y,m,w⟩
          obtain ⟨z,m',rfl⟩ := e.back u y m
          exact ⟨z,m',(ih ..).mp w⟩
        · rintro ⟨z,m,w⟩
          exact ⟨f z,e.forward _ _ m,(ih ..).mpr w⟩
      | false =>
        constructor
        · rintro ⟨⟨y,m⟩,w⟩
          obtain ⟨z,m',_⟩ := e.back u y m
          exact ⟨⟨z,m'⟩,fun z mz => (ih ..).mp (w _ (e.forward _ _ mz))⟩
        · rintro ⟨⟨z,m⟩,w⟩
          refine ⟨⟨f z,e.forward _ _ m⟩,?_⟩
          intro y my
          obtain ⟨z',m',rfl⟩ := e.back u y my
          exact (ih ..).mpr (w _ m')
  unfold Win
  rw [e.left]
  exact h ..

abbrev Triple (X : Type) := X × (X × X)
def three (a : Arena X) := join a (join a a)
inductive Index | first | second | third deriving DecidableEq
def part (s : Triple X) : Index → X
  | .first => s.1
  | .second => s.2.1
  | .third => s.2.2
def copies (x : X) : Triple X := (x,x,x)

private theorem stepPart {a : Arena X} {s t} (h : (three a).step s t) :
    ∃ i, a.step (part s i) (part t i) ∧ ∀ j, j≠i → part t j=part s j := by
  rcases h with ⟨m,h⟩|⟨h,⟨m,k⟩|⟨k,m⟩⟩
  · refine ⟨.first,m,?_⟩
    intro j ne
    cases j with
    | first => contradiction
    | second => exact congrArg Prod.fst h
    | third => exact congrArg Prod.snd h
  · exact ⟨.second,m,by intro j ne; cases j <;> first | contradiction | assumption⟩
  · exact ⟨.third,m,by intro j ne; cases j <;> first | contradiction | assumption⟩

private def exchange (i : Index) (s : Triple X) : Triple X :=
  match i with
  | .first => s
  | .second => (s.2.1,s.1,s.2.2)
  | .third => (s.2.2,s.2.1,s.1)

private theorem exchangeStep (a : Arena X) (i) (s t : Triple X) :
    (three a).step s t → (three a).step (exchange i s) (exchange i t) := by
  rcases s with ⟨x,y,z⟩
  rcases t with ⟨x',y',z'⟩
  cases i <;> simp [exchange,three,join,Prod.mk.injEq] <;> grind

private theorem exchangeTwice (i : Index) (s : Triple X) : exchange i (exchange i s)=s := by
  cases i <;> rfl

private theorem targetWin {a : Arena X} {s t} (i : Index) (h : Win (three a) t s)
    (even : ((three a).left s-a.left (part s i))%2=0) : Win a t (part s i) := by
  have emb : Embeds (three a) (three a) (exchange i) := by
    refine ⟨?_,exchangeStep a i,?_⟩
    · intro st
      cases i <;> simp [three,join,exchange] <;> omega
    · intro st v m
      refine ⟨exchange i v,?_,(exchangeTwice ..).symm⟩
      simpa only [exchangeTwice] using exchangeStep a i _ _ m
  have w := (embedWin emb s t).mpr h
  cases i <;> apply evenOutside (a := a) (b := join a a) (win := w) <;>
    simp only [three,join,part] at even ⊢ <;> omega

private theorem vacancy (a b : Index) : ∃ i, i≠a ∧ i≠b := by
  cases a <;> cases b <;> first | exact ⟨.first,by decide⟩ | exact ⟨.second,by decide⟩ | exact ⟨.third,by decide⟩

/-- A rooted simple graph consists of the root and n other vertices. -/
structure RootGraph (n : Nat) where
  adj : Fin n → Fin n → Prop
  symm : ∀ {i j}, adj i j → adj j i
  loopless : ∀ i, ¬ adj i i
  neighbor : Fin n → Prop

abbrev Board (n k : Nat) := Fin n → Option (Fin k)
def blank : Board n k := fun _ => none
def put (s : Board n k) (v : Fin n) (c : Fin k) : Board n k :=
  fun w => if w=v then some c else s w
private def holes (s : Board n k) := (List.finRange n).filter (fun v => (s v).isNone)
private theorem holesBlank (n k) : (holes (blank : Board n k)).length=n := by
  unfold holes
  rw [List.filter_eq_self.mpr (by intros; rfl),List.length_finRange]
private theorem holesPut {s : Board n k} {v c} (hv : s v=none) :
    (holes (put s v c)).length+1 = (holes s).length := by
  have nd : (holes s).Nodup := (List.nodup_finRange n).filter _
  have he : holes (put s v c) = (holes s).erase v := by
    rw [nd.erase_eq_filter]
    unfold holes
    rw [List.filter_filter]
    apply List.filter_congr
    intro w _
    by_cases eq : w=v <;> simp [put,eq]
  have mem : v∈holes s := List.mem_filter.mpr ⟨List.mem_finRange v,by simp [hv]⟩
  rw [he,List.length_erase_of_mem mem]
  have pos := List.length_pos_of_mem mem
  omega

def legal (g : RootGraph n) (root : Option (Fin k)) (s : Board n k) (v : Fin n) (c : Fin k) :=
  s v=none ∧ (g.neighbor v → root≠some c) ∧ ∀ w, g.adj v w → s w≠some c

/-- The rooted game after a prescribed opening has root = some c. -/
def body (g : RootGraph n) (root : Option (Fin k)) : Arena (Board n k) where
  left s := (holes s).length
  step s t := ∃ v c, legal g root s v c ∧ t=put s v c
  drop := by rintro s t ⟨v,c,l,rfl⟩; exact holesPut l.1

abbrev Position (n k : Nat) := Option (Fin k) × Triple (Board n k)
def start : Position n k := (none,copies blank)
def rootLegal (g : RootGraph n) (s : Triple (Board n k)) (c : Fin k) :=
  ∀ i v, g.neighbor v → part s i v ≠ some c
private def rootHole {k : Nat} : Option (Fin k) → Nat | none => 1 | some _ => 0

/-- Literal ordinary coloring on three copies sharing the root: either color
the root after checking every incident edge, or color one vertex in one copy. -/
def bouquet (g : RootGraph n) (k : Nat) : Arena (Position n k) where
  left s := rootHole s.1 + (three (body g s.1)).left s.2
  step s t := (∃ c, s.1=none ∧ rootLegal g s.2 c ∧ t=(some c,s.2)) ∨
    (t.1=s.1 ∧ (three (body g s.1)).step s.2 t.2)
  drop := by
    rintro s t (⟨c,he,_,rfl⟩|⟨he,m⟩)
    · simp [he,rootHole,three,join,body,Nat.add_comm]
    · have h := (three (body g s.1)).drop m
      rw [he]
      omega

private theorem rootPlayed (g : RootGraph n) (c : Fin k) :
    Embeds (three (body g (some c))) (bouquet g k) (fun s => (some c,s)) := by
  refine ⟨fun _ => Nat.zero_add _,fun _ _ m => Or.inr ⟨rfl,m⟩,?_⟩
  rintro s ⟨r,t⟩ (⟨_,he,_⟩|⟨he,m⟩)
  · contradiction
  · exact ⟨t,m,by cases he; rfl⟩

private theorem rootOpening (g : RootGraph n) (c : Fin k) :
    (bouquet g k).step start (some c,copies blank) := by
  exact Or.inl ⟨c,rfl,fun i v _ => by cases i <;> simp [start,part,copies,blank],rfl⟩

private theorem partCopies (x : X) (i) : part (copies x) i=x := by cases i <;> rfl

private theorem rootAfterOne (g : RootGraph n) {s : Triple (Board n k)}
    (two : 2≤k) (m : (three (body g none)).step (copies blank) s) :
    ∃ c, rootLegal g s c := by
  obtain ⟨i,hm,rest⟩ := stepPart m
  obtain ⟨v,c,_,he⟩ := hm
  let a : Fin k := ⟨0,by omega⟩
  let b : Fin k := ⟨1,by omega⟩
  have different : a≠b := by intro eq; have := congrArg Fin.val eq; simp [a,b] at this
  have fresh : ∃ d : Fin k, d≠c := by
    by_cases e : a=c
    · exact ⟨b,fun eq => different (e.trans eq.symm)⟩
    · exact ⟨a,e⟩
  obtain ⟨d,hd⟩ := fresh
  refine ⟨d,?_⟩
  intro j w _
  by_cases e : j=i
  · subst j
    rw [he,partCopies]
    by_cases eq : w=v <;> simp [put,blank,eq,Ne.symm hd]
  · rw [rest j e,partCopies]
    simp [blank]

private theorem bigImpossible {g : RootGraph n} {q : Nat} (two : 2≤q)
    (rootLoses : ∀ c : Fin q, ¬ Win (body g (some c)) false blank) :
    ¬ Win (bouquet g q) true start := by
  intro hw
  have first := (aliceRule (by simp [bouquet,start,rootHole,three,join,body])).mp hw
  obtain ⟨⟨r,s⟩,move,w⟩ := first
  rcases move with ⟨c,_,_,eq⟩|⟨hr,m⟩
  · rw [eq] at w
    have ws := (embedWin (rootPlayed g c) (copies blank) false).mp w
    apply rootLoses c
    exact targetWin .first ws (by simp [three,join,body,copies,part,holesBlank]; omega)
  · change r=none at hr
    subst r
    change (three (body g none)).step (copies blank) s at m
    obtain ⟨c,rc⟩ := rootAfterOne g two m
    have rm : (bouquet g q).step (none,s) (some c,s) := Or.inl ⟨c,rfl,rc,rfl⟩
    have hrem := (bouquet g q).drop rm
    have ws := ((bobRule (by omega)).mp w).2 _ rm
    have hs := (embedWin (rootPlayed g c) s true).mp ws
    have one := (three (body g none)).drop m
    change (three (body g (some c))).left s+1=
      (holes (blank : Board n q)).length+((holes (blank : Board n q)).length+(holes (blank : Board n q)).length) at one
    rw [holesBlank] at one
    have nonzero : (three (body g (some c))).left s≠0 := by omega
    obtain ⟨t,m',wt⟩ := (aliceRule nonzero).mp hs
    obtain ⟨i,_,same⟩ := stepPart m
    obtain ⟨j,_,same'⟩ := stepPart m'
    obtain ⟨z,zi,zj⟩ := vacancy i j
    have untouched : part t z = blank := (same' _ zj).trans ((same _ zi).trans (partCopies ..))
    have twoMoves := (three (body g (some c))).drop m'
    have extEven : ((three (body g (some c))).left t -
        (body g (some c)).left (part t z))%2=0 := by
      rw [untouched]
      change (_ - (holes (blank : Board n q)).length)%2=0
      rw [holesBlank]
      omega
    exact rootLoses c (untouched ▸ targetWin z wt extEven)

private theorem smallPossible {g : RootGraph n} {c : Fin k} (even : n%2=0)
    (wins : Win (body g (some c)) false blank) : Win (bouquet g k) true start := by
  have p : (body g (some c)).left blank % 2=0 := by change (holes blank).length%2=0; simpa [holesBlank]
  have pair := combineEven p p wins wins
  have pp : (join (body g (some c)) (body g (some c))).left (blank,blank)%2=0 := by
    simp [join,body,holesBlank]; omega
  have all := combineEven p pp wins pair
  have rm := rootOpening g c
  have hh := (bouquet g k).drop rm
  exact (aliceRule (by omega)).mpr ⟨_,rm,(embedWin (rootPlayed g c) (copies blank) false).mpr all⟩

private def swap (a b c : Fin k) : Fin k := if c=a then b else if c=b then a else c
private theorem swapSwap (a b c : Fin k) : swap a b (swap a b c)=c := by
  by_cases e : a=b
  · subst b; by_cases h : c=a <;> simp [swap,h]
  · by_cases ha : c=a <;> by_cases hb : c=b <;> simp_all [swap]

private def recolor (f : Fin k → Fin k) (s : Board n k) : Board n k := fun v => (s v).map f
private theorem recolorInvol (a b : Fin k) (s : Board n k) :
    recolor (swap a b) (recolor (swap a b) s)=s := by
  funext v
  cases h : s v <;> simp [recolor,h,swapSwap]

private theorem recolorMove (g : RootGraph n) (f : Fin k → Fin k)
    (inj : ∀ x y, f x=f y → x=y) (a : Fin k) (s t : Board n k)
    (h : (body g (some a)).step s t) :
    (body g (some (f a))).step (recolor f s) (recolor f t) := by
  obtain ⟨v,c,⟨empty,rootOk,neighbors⟩,rfl⟩ := h
  refine ⟨v,f c,⟨by simp [recolor,empty],?_,?_⟩,?_⟩
  · intro edge eq
    exact rootOk edge (congrArg some (inj _ _ (Option.some.inj eq)))
  · intro w edge eq
    cases hw : s w with
    | none => simp [recolor,hw] at eq
    | some d =>
      have hc : d=c := inj _ _ (by simpa [recolor,hw] using eq)
      exact neighbors w edge (hc ▸ hw)
  · funext w
    by_cases eq : w=v <;> simp [put,recolor,eq]

private theorem colorSymmetry (g : RootGraph n) (a b : Fin k) :
    Win (body g (some a)) false blank ↔ Win (body g (some b)) false blank := by
  let f := swap a b
  have inj : ∀ x y, f x=f y → x=y := by
    intro x y eq
    have e := congrArg f eq
    simpa only [f,swapSwap] using e
  have fa : f a=b := by simp [f,swap]
  have fb : f b=a := (congrArg f fa).symm.trans (swapSwap a b a)
  have emb : Embeds (body g (some a)) (body g (some b)) (recolor f) := by
    constructor
    · intro s
      change (holes (recolor f s)).length=(holes s).length
      apply congrArg List.length
      apply List.filter_congr
      intro v _
      cases hv : s v <;> simp [recolor,hv]
    · intro s t h
      simpa only [fa] using recolorMove g f inj a s t h
    · intro s t h
      have m := recolorMove g f inj b _ _ h
      refine ⟨recolor f t,?_,(recolorInvol a b t).symm⟩
      simpa only [fb,f,recolorInvol] using m
  have eq : recolor f (blank : Board n k)=blank := rfl
  simpa only [eq] using (embedWin emb blank false).symm

/-- The base graph has one root and an even number n of other vertices.
If a fixed opening there wins with k colors and loses with q > k, the
literal empty-board game on the three-copy bouquet reverses at k and q. -/
theorem designatedToEmpty (g : RootGraph n) (even : n%2=0) (hq : k<q) (c : Fin k)
    (small : Win (body g (some c)) false blank)
    (large : ¬ Win (body g (some (⟨c.val,Nat.lt_trans c.isLt hq⟩ : Fin q))) false blank) :
    Win (bouquet g k) true start ∧ ¬ Win (bouquet g q) true start := by
  refine ⟨smallPossible even small,bigImpossible (by have := c.isLt; omega) ?_⟩
  intro d hw
  apply large
  exact (colorSymmetry g d _).mp hw

end Bouquet
