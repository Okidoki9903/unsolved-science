import Std

namespace EvenDecomposition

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

/-- A reserve of independent moves, each of which spends one available turn. -/
def idle : Arena Nat where
  left := id
  step n m := m + 1 = n
  drop h := h

@[simp] theorem joinLeft (a : Arena X) (b : Arena Y) (x y) :
    (join a b).left (x,y) = a.left x + b.left y := rfl

@[simp] theorem idleLeft (n : Nat) : idle.left n = n := rfl

private theorem swapEmbed (a : Arena X) (b : Arena Y) :
    Embeds (join a b) (join b a) Prod.swap := by
  constructor
  · rintro ⟨x,y⟩
    exact Nat.add_comm _ _
  · rintro ⟨x,y⟩ ⟨x',y'⟩ (⟨m,e⟩ | ⟨e,m⟩)
    · exact Or.inr ⟨e,m⟩
    · exact Or.inl ⟨m,e⟩
  · rintro ⟨x,y⟩ ⟨y',x'⟩ (⟨m,e⟩ | ⟨e,m⟩)
    · exact ⟨(x',y'),Or.inr ⟨e,m⟩,rfl⟩
    · exact ⟨(x',y'),Or.inl ⟨m,e⟩,rfl⟩

theorem swapWin (a : Arena X) (b : Arena Y) (x y turn) :
    Win (join a b) turn (x,y) ↔ Win (join b a) turn (y,x) :=
  (embedWin (swapEmbed a b) (x,y) turn).symm

/-- Replacing all moves in the second arena by idle moves cannot harm Alice. -/
theorem projectIdle {a : Arena X} {b : Arena Y} {x y turn}
    (w : Win (join a b) turn (x,y)) : Win (join a idle) turn (x,b.left y) := by
  by_cases z : a.left x + b.left y = 0
  · exact zeroWin (by simpa using z)
  have full : (join a b).left (x,y) ≠ 0 := by simpa using z
  have projected : (join a idle).left (x,b.left y) ≠ 0 := by simpa using z
  cases turn with
  | true =>
    obtain ⟨⟨x',y'⟩,mv,hw⟩ := (aliceRule full).mp w
    apply (aliceRule projected).mpr
    rcases mv with ⟨m,e⟩ | ⟨e,m⟩
    · change y' = y at e
      subst y'
      exact ⟨(x',b.left y),leftStep m,projectIdle hw⟩
    · change x' = x at e
      subst x'
      exact ⟨(x,b.left y'),rightStep (a := a) (b := idle) (b.drop m),projectIdle hw⟩
  | false =>
    have known := (bobRule full).mp w
    apply (bobRule projected).mpr
    constructor
    · rcases known.1 with ⟨⟨x',y'⟩,⟨m,_⟩|⟨_,m⟩⟩
      · exact ⟨(x',b.left y),leftStep m⟩
      · exact ⟨(x,b.left y'),rightStep (a := a) (b := idle) (b.drop m)⟩
    · rintro ⟨x',n⟩ (⟨m,e⟩ | ⟨e,hm⟩)
      · change n = b.left y at e
        subst n
        exact projectIdle (known.2 (x',y) (leftStep m))
      · change x' = x at e
        subst x'
        change n + 1 = b.left y at hm
        obtain ⟨y',m⟩ := (possible w).2 (by omega)
        have rel := b.drop m
        have eq : b.left y' = n := by omega
        simpa only [eq] using projectIdle (known.2 (x,y') (rightStep m))
termination_by a.left x + b.left y
decreasing_by
  all_goals first
    | have h := a.drop m; change a.left x' + 1 = a.left x at h; omega
    | have h := b.drop m; change b.left y' + 1 = b.left y at h; omega

/-- Two reserves in the same game are equivalent to their aggregate. -/
private theorem mergeIdle (a : Arena X) :
    Embeds (join (join a idle) idle) (join a idle)
      (fun s => (s.1.1,s.1.2 + s.2)) := by
  constructor
  · rintro ⟨⟨x,n⟩,m⟩
    simp only [joinLeft,idleLeft,Nat.add_assoc]
  · rintro ⟨⟨x,n⟩,m⟩ ⟨⟨x',n'⟩,m'⟩ (⟨h,e⟩ | ⟨e,h⟩)
    · change m' = m at e
      subst m'
      rcases h with ⟨step,eq⟩ | ⟨eq,step⟩
      · change n' = n at eq
        subst n'
        exact leftStep step
      · change x' = x at eq
        subst x'
        change n' + 1 = n at step
        exact rightStep (a := a) (b := idle) (by change n' + m + 1 = n + m; omega)
    · change (x',n') = (x,n) at e
      have ex : x' = x := congrArg Prod.fst e
      have en : n' = n := congrArg Prod.snd e
      subst x'
      subst n'
      change m' + 1 = m at h
      exact rightStep (a := a) (b := idle) (by change n + m' + 1 = n + m; omega)
  · rintro ⟨⟨x,n⟩,m⟩ ⟨x',t⟩ (⟨h,e⟩ | ⟨e,h⟩)
    · change t = n + m at e
      subst t
      exact ⟨((x',n),m),leftStep (leftStep h),rfl⟩
    · change x' = x at e
      subst x'
      change t + 1 = n + m at h
      by_cases z : m = 0
      · subst m
        exact ⟨((x,t),0),leftStep (rightStep (a := a) (b := idle) (by change t + 1 = n; simpa using h)),by simp⟩
      · obtain ⟨m',rfl⟩ := Nat.exists_eq_succ_of_ne_zero z
        have eq : t = n + m' := by omega
        exact ⟨((x,n),m'),rightStep (a := join a idle) (b := idle) rfl,by simpa using congrArg (Prod.mk x) eq⟩

/-- Removing pairs of idle moves preserves an Alice win. -/
theorem reduceIdle {a : Arena X} {x n turn}
    (w : Win (join a idle) turn (x,n)) : Win (join a idle) turn (x,n % 2) := by
  have eq : n % 2 + (n - n % 2) = n := by omega
  have h := (embedWin (mergeIdle a) ((x,n % 2),n - n % 2) turn).mp (by simpa only [eq] using w)
  exact evenOutside (by change (n - n % 2) % 2 = 0; omega) h

def evenPad (a : Arena X) (x : X) : X × Nat := (x,a.left x % 2)

theorem evenJoinNecessary {a : Arena X} {b : Arena Y} {x y}
    (even : (a.left x + b.left y) % 2 = 0) (w : Win (join a b) false (x,y)) :
    Win (join a idle) false (evenPad a x) ∧ Win (join b idle) false (evenPad b y) := by
  have parity : a.left x % 2 = b.left y % 2 := by omega
  constructor
  · rw [evenPad,parity]
    exact reduceIdle (projectIdle w)
  · rw [evenPad,← parity]
    exact reduceIdle (projectIdle ((swapWin a b x y false).mp w))

private theorem replyLeft {a : Arena X} {b : Arena Y} {x x' y}
    (even : (a.left x + b.left y) % 2 = 0)
    (wa : Win (join a idle) false (evenPad a x))
    (wb : Win (join b idle) false (evenPad b y))
    (first : a.step x x') :
    ∃ u v, (join a b).step (x',y) (u,v) ∧
      a.left u + b.left v + 2 = a.left x + b.left y ∧
      Win (join a idle) false (evenPad a u) ∧
      Win (join b idle) false (evenPad b v) := by
  have drop := a.drop first
  have z : (join a idle).left (evenPad a x) ≠ 0 := by simp [evenPad]; omega
  have w1 := ((bobRule z).mp wa).2 (x',a.left x % 2) (leftStep first)
  have z1 : (join a idle).left (x',a.left x % 2) ≠ 0 := by simp only [joinLeft,idleLeft]; omega
  obtain ⟨⟨u,t⟩,act,cont⟩ := (aliceRule z1).mp w1
  rcases act with ⟨real,eq⟩ | ⟨eq,ghost⟩
  · change t = a.left x % 2 at eq
    subst t
    have drop' : a.left u + 1 = a.left x' := a.drop real
    have mod : a.left u % 2 = a.left x % 2 := by omega
    exact ⟨u,y,leftStep real,by omega,by simpa only [evenPad,mod] using cont,wb⟩
  · change u = x' at eq
    subst u
    change t + 1 = a.left x % 2 at ghost
    have t0 : t = 0 := by omega
    subst t
    have py : b.left y % 2 = 1 := by omega
    have prev : Win (join b idle) false (y,1) := by simpa only [evenPad,py] using wb
    have thisOpen : (join b idle).left (y,1) ≠ 0 := by simp
    -- Simulate Bob spending the other reserve before Alice makes her real reply.
    have w2 := ((bobRule thisOpen).mp prev).2 (y,0) (rightStep (a := b) (b := idle) rfl)
    have nextOpen : (join b idle).left (y,0) ≠ 0 := by simp only [joinLeft,idleLeft]; omega
    obtain ⟨⟨v,s⟩,reply,tail⟩ := (aliceRule nextOpen).mp w2
    rcases reply with ⟨real,e⟩ | ⟨_,impossible⟩
    · change s = 0 at e
      subst s
      have drop' : b.left v + 1 = b.left y := b.drop real
      have evenLeft : a.left x' % 2 = 0 := by omega
      have evenRight : b.left v % 2 = 0 := by omega
      exact ⟨x',v,rightStep real,by omega,
        by simpa only [evenPad,evenLeft] using cont,
        by simpa only [evenPad,evenRight] using tail⟩
    · change s + 1 = 0 at impossible
      omega

/-- Compose the local choices. An odd piece can hand its reply to the other
odd piece once, making the two residual counts even. -/
theorem evenJoinSufficient {a : Arena X} {b : Arena Y} {x y}
    (even : (a.left x + b.left y) % 2 = 0)
    (wa : Win (join a idle) false (evenPad a x))
    (wb : Win (join b idle) false (evenPad b y)) : Win (join a b) false (x,y) := by
  by_cases z : (join a b).left (x,y) = 0
  · exact zeroWin z
  apply (bobRule z).mpr
  constructor
  · by_cases za : a.left x = 0
    · have zb : b.left y ≠ 0 := by simp only [joinLeft] at z; omega
      obtain ⟨y',m⟩ := (possible wb).1 zb
      exact ⟨(x,y'),rightStep m⟩
    · obtain ⟨x',m⟩ := (possible wa).1 za
      exact ⟨(x',y),leftStep m⟩
  · rintro ⟨x',y'⟩ (⟨m,e⟩ | ⟨e,m⟩)
    · change y' = y at e
      subst y'
      obtain ⟨u,v,reply,rank,wu,wv⟩ := replyLeft even wa wb m
      have stepDrop : (join a b).left (u,v) + 1 = (join a b).left (x',y) := (join a b).drop reply
      have pos : (join a b).left (x',y) ≠ 0 := by exact fun h => by omega
      exact (aliceRule pos).mpr ⟨(u,v),reply,evenJoinSufficient (by omega) wu wv⟩
    · change x' = x at e
      subst x'
      obtain ⟨v,u,reply,rank,wv,wu⟩ := replyLeft (by omega) wb wa m
      have reply' : (join a b).step (x,y') (u,v) := (swapEmbed b a).forward (y',x) (v,u) reply
      have stepDrop : (join a b).left (u,v) + 1 = (join a b).left (x,y') := (join a b).drop reply'
      have pos : (join a b).left (x,y') ≠ 0 := by exact fun h => by omega
      exact (aliceRule pos).mpr ⟨(u,v),reply',evenJoinSufficient (by omega) wu wv⟩
termination_by a.left x + b.left y
decreasing_by all_goals omega

theorem evenJoinIff {a : Arena X} {b : Arena Y} {x y}
    (even : (a.left x + b.left y) % 2 = 0) :
    Win (join a b) false (x,y) ↔
    Win (join a idle) false (evenPad a x) ∧ Win (join b idle) false (evenPad b y) := by
  exact ⟨evenJoinNecessary even, fun ⟨wa,wb⟩ => evenJoinSufficient even wa wb⟩

private theorem zeroIdleEmbed (a : Arena X) : Embeds a (join a idle) (fun x => (x,0)) := by
  constructor
  · intro x
    simp
  · intro x y h
    exact leftStep h
  · rintro x ⟨y,n⟩ (⟨m,e⟩ | ⟨_,m⟩)
    · change n = 0 at e
      subst n
      exact ⟨y,m,rfl⟩
    · change n + 1 = 0 at m
      omega

private theorem idleWin (n : Nat) (turn : Bool) : Win idle turn n := by
  induction n generalizing turn with
  | zero => exact zeroWin rfl
  | succ n ih =>
    have nonzero : idle.left (n+1) ≠ 0 := Nat.succ_ne_zero n
    have move : idle.step (n+1) n := rfl
    cases turn with
    | true => exact (aliceRule nonzero).mpr ⟨n,move,ih false⟩
    | false =>
      refine (bobRule nonzero).mpr ⟨⟨n,move⟩,?_⟩
      intro t m
      change t + 1 = n + 1 at m
      have eq : t = n := by omega
      exact eq ▸ ih true

private theorem extendIdleEven {a : Arena X} {x n}
    (even : (a.left x + n % 2) % 2 = 0)
    (w : Win (join a idle) false (x,n % 2)) : Win (join a idle) false (x,n) := by
  let d := n - n % 2
  have dEven : d % 2 = 0 := by dsimp [d]; omega
  have rank : (join a idle).left (x,n % 2) % 2 = 0 := by simpa using even
  have wa : Win (join (join a idle) idle) false (evenPad (join a idle) (x,n % 2)) := by
    simpa only [evenPad,rank] using (embedWin (zeroIdleEmbed (join a idle)) (x,n % 2) false).mpr w
  have wb : Win (join idle idle) false (evenPad idle d) := by
    simpa only [evenPad,idleLeft,dEven] using (embedWin (zeroIdleEmbed idle) d false).mpr (idleWin d false)
  have total : ((join a idle).left (x,n % 2) + idle.left d) % 2 = 0 := by simp; omega
  have merged := (embedWin (mergeIdle a) ((x,n % 2),d) false).mpr (evenJoinSufficient total wa wb)
  have sum : n % 2 + d = n := by dsimp [d]; omega
  simpa only [sum] using merged

private theorem assocEmbed (a : Arena X) (b : Arena Y) (c : Arena Z) :
    Embeds (join (join a b) c) (join a (join b c)) (fun s => (s.1.1,s.1.2,s.2)) := by
  constructor
  · rintro ⟨⟨x,y⟩,z⟩
    simp only [joinLeft,Nat.add_assoc]
  · rintro ⟨⟨x,y⟩,z⟩ ⟨⟨x',y'⟩,z'⟩ (⟨⟨m,e⟩ | ⟨e,m⟩,f⟩ | ⟨e,m⟩)
    · exact Or.inl ⟨m,Prod.ext e f⟩
    · exact Or.inr ⟨e,Or.inl ⟨m,f⟩⟩
    · change (x',y') = (x,y) at e
      have ex : x' = x := congrArg Prod.fst e
      have ey : y' = y := congrArg Prod.snd e
      exact Or.inr ⟨ex,Or.inr ⟨ey,m⟩⟩
  · rintro ⟨⟨x,y⟩,z⟩ ⟨x',y',z'⟩ (⟨m,e⟩ | ⟨e,⟨m,f⟩ | ⟨f,m⟩⟩)
    · change (y',z') = (y,z) at e
      have ey : y' = y := congrArg Prod.fst e
      have ez : z' = z := congrArg Prod.snd e
      exact ⟨((x',y'),z'),Or.inl ⟨Or.inl ⟨m,ey⟩,ez⟩,rfl⟩
    · exact ⟨((x',y'),z'),Or.inl ⟨Or.inr ⟨e,m⟩,f⟩,rfl⟩
    · exact ⟨((x',y'),z'),Or.inr ⟨Prod.ext e f,m⟩,rfl⟩

/-- Normalization commutes with composition, even for an odd-sized subjoin. -/
theorem evenPadJoinIff {a : Arena X} {b : Arena Y} {x y} :
    Win (join (join a b) idle) false (evenPad (join a b) (x,y)) ↔
    Win (join a idle) false (evenPad a x) ∧ Win (join b idle) false (evenPad b y) := by
  let p := (a.left x + b.left y) % 2
  let r := (b.left y + p) % 2
  have parity : (p+r) % 2 = b.left y % 2 := by dsimp [p,r]; omega
  have total : (a.left x + (join b idle).left (y,p)) % 2 = 0 := by simp; dsimp [p]; omega
  have padRight : evenPad (join b idle) (y,p) = ((y,p),r) := rfl
  have localWin : Win (join (join b idle) idle) false ((y,p),r) ↔
      Win (join b idle) false (evenPad b y) := by
    have merge := embedWin (mergeIdle b) ((y,p),r) false
    constructor
    · intro w
      simpa only [evenPad,parity] using reduceIdle (merge.mpr w)
    · intro w
      apply merge.mp
      exact extendIdleEven (a := b) (x := y) (n := p+r) (by rw [parity]; omega)
        (by simpa only [evenPad,parity] using w)
  have reassoc := (embedWin (assocEmbed a b idle) ((x,y),p) false).symm
  exact reassoc.trans ((evenJoinIff total).trans (by rw [padRight,localWin]))

/-- Any finite nonempty family of independent arenas, with arbitrary grouping. -/
inductive Pieces : Type 1
  | leaf (X : Type) (a : Arena X)
  | fork (l r : Pieces)

def Pieces.State : Pieces → Type
  | .leaf X _ => X
  | .fork l r => l.State × r.State

def Pieces.arena : (t : Pieces) → Arena t.State
  | .leaf _ a => a
  | .fork l r => join l.arena r.arena

def Pieces.LocalWins : (t : Pieces) → t.State → Prop
  | .leaf _ a, x => Win (join a idle) false (evenPad a x)
  | .fork l r, x => l.LocalWins x.1 ∧ r.LocalWins x.2

theorem piecesPadIff (t : Pieces) (x : t.State) :
    Win (join t.arena idle) false (evenPad t.arena x) ↔ t.LocalWins x := by
  induction t with
  | leaf => rfl
  | fork l r il ir =>
    obtain ⟨u,v⟩ := x
    exact evenPadJoinIff.trans (and_congr (il u) (ir v))

theorem piecesEvenIff (t : Pieces) (x : t.State) (even : t.arena.left x % 2 = 0) :
    Win t.arena false x ↔ t.LocalWins x := by
  have pad := piecesPadIff t x
  rw [evenPad,even] at pad
  exact (embedWin (zeroIdleEmbed t.arena) x false).symm.trans pad

/-- A finite simple graph, with an explicit complete list of its vertices. -/
structure Graph (V : Type) where
  vertices : List V
  uniqueVertices : vertices.Nodup
  complete : ∀ v, v ∈ vertices
  adj : V → V → Prop
  symm : ∀ {v w}, adj v w → adj w v
  loopless : ∀ v, ¬ adj v v

abbrev Board (V C : Type) := V → Option C

def paint [DecidableEq V] (s : Board V C) (v : V) (c : C) : Board V C :=
  fun w => if w = v then some c else s w

def Legal (g : Graph V) (allowed : V → C → Prop) (s : Board V C) (v : V) (c : C) :=
  s v = none ∧ allowed v c ∧ ∀ w, g.adj v w → s w ≠ some c

def Proper (g : Graph V) (allowed : V → C → Prop) (s : Board V C) :=
  (∀ v c, s v = some c → allowed v c) ∧
  (∀ v w c, g.adj v w → s v = some c → s w ≠ some c)

private def holes (g : Graph V) (s : Board V C) :=
  g.vertices.filter (fun v => (s v).isNone)

private theorem holesPaint [DecidableEq V] {g : Graph V} {s : Board V C} {v c}
    (uncolored : s v = none) : (holes g (paint s v c)).length + 1 = (holes g s).length := by
  have nd : (holes g s).Nodup := g.uniqueVertices.filter _
  have eq : holes g (paint s v c) = (holes g s).erase v := by
    rw [nd.erase_eq_filter]
    unfold holes
    rw [List.filter_filter]
    apply List.filter_congr
    intro w _
    by_cases h : w = v <;> simp [paint,h]
  have mem : v ∈ holes g s := List.mem_filter.mpr ⟨g.complete v,by simp [uncolored]⟩
  rw [eq,List.length_erase_of_mem mem]
  have pos := List.length_pos_of_mem mem
  omega

/-- Fixed lists record restrictions from vertices colored before this subgame. -/
def coloring [DecidableEq V] (g : Graph V) (allowed : V → C → Prop) : Arena (Board V C) where
  left s := (holes g s).length
  step s t := ∃ v c, Legal g allowed s v c ∧ t = paint s v c
  drop := by rintro s t ⟨v,c,h,rfl⟩; exact holesPaint h.1

theorem paintPreservesProper [DecidableEq V] {g : Graph V} {allowed : V → C → Prop}
    {s : Board V C} {v c} (proper : Proper g allowed s) (legal : Legal g allowed s v c) :
    Proper g allowed (paint s v c) := by
  constructor
  · intro u d hu
    by_cases e : u = v
    · subst u
      have hcd : c = d := Option.some.inj (by simpa [paint] using hu)
      simpa [← hcd] using legal.2.1
    · exact proper.1 u d (by simpa [paint,e] using hu)
  · intro u w d edge hu hw
    by_cases eu : u = v
    · subst u
      have ew : w ≠ v := fun e => g.loopless v (by simpa [e] using edge)
      have hcd : c = d := Option.some.inj (by simpa [paint] using hu)
      exact legal.2.2 w edge (by simpa [paint,ew,← hcd] using hw)
    · by_cases ew : w = v
      · subst w
        have hcd : c = d := Option.some.inj (by simpa [paint] using hw)
        exact legal.2.2 u (g.symm edge) (by simpa [paint,eu,← hcd] using hu)
      · exact proper.2 u w d edge (by simpa [paint,eu] using hu) (by simpa [paint,ew] using hw)

theorem stepPreservesProper [DecidableEq V] {g : Graph V} {allowed : V → C → Prop}
    {s t : Board V C} (proper : Proper g allowed s) (move : (coloring g allowed).step s t) :
    Proper g allowed t := by
  obtain ⟨v,c,legal,rfl⟩ := move
  exact paintPreservesProper proper legal

private theorem nodupRename {f : V → W} (inj : ∀ {x y}, f x = f y → x = y)
    {xs : List V} (h : xs.Nodup) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.nodup_cons,List.map_cons] at h ⊢
    refine ⟨?_,ih h.2⟩
    intro hm
    obtain ⟨y,hy,e⟩ := List.mem_map.mp hm
    exact h.1 ((inj e) ▸ hy)

def sumAdj (g : Graph V) (h : Graph W) : Sum V W → Sum V W → Prop
  | .inl v, .inl w => g.adj v w
  | .inr v, .inr w => h.adj v w
  | _, _ => False

def sumGraph (g : Graph V) (h : Graph W) : Graph (Sum V W) where
  vertices := g.vertices.map Sum.inl ++ h.vertices.map Sum.inr
  uniqueVertices := by
    rw [List.nodup_append]
    refine ⟨nodupRename Sum.inl.inj g.uniqueVertices,nodupRename Sum.inr.inj h.uniqueVertices,?_⟩
    intro a ha b hb
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hb
    intro eq
    cases eq
  complete := by
    intro v
    cases v with
    | inl x => exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨x,g.complete x,rfl⟩))
    | inr y => exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨y,h.complete y,rfl⟩))
  adj := sumAdj g h
  symm := by
    intro u v e
    cases u <;> cases v
    · exact g.symm e
    · exact False.elim e
    · exact False.elim e
    · exact h.symm e
  loopless := by intro v; cases v with | inl x => exact g.loopless x | inr y => exact h.loopless y

def sumAllowed (p : V → C → Prop) (q : W → C → Prop) : Sum V W → C → Prop := Sum.elim p q

def sumBoard (s : Board V C × Board W C) : Board (Sum V W) C := Sum.elim s.1 s.2

private theorem legalLeft (g : Graph V) (h : Graph W) (p : V → C → Prop) (q : W → C → Prop)
    (s : Board V C) (t : Board W C) (v : V) (c : C) :
    Legal (sumGraph g h) (sumAllowed p q) (sumBoard (s,t)) (.inl v) c ↔ Legal g p s v c := by
  constructor
  · rintro ⟨blank,allowed,neighbors⟩
    exact ⟨blank,allowed,fun u e => neighbors (.inl u) e⟩
  · rintro ⟨blank,allowed,neighbors⟩
    refine ⟨blank,allowed,?_⟩
    intro u e
    cases u with
    | inl u => exact neighbors u e
    | inr u => exact False.elim e

private theorem legalRight (g : Graph V) (h : Graph W) (p : V → C → Prop) (q : W → C → Prop)
    (s : Board V C) (t : Board W C) (v : W) (c : C) :
    Legal (sumGraph g h) (sumAllowed p q) (sumBoard (s,t)) (.inr v) c ↔ Legal h q t v c := by
  constructor
  · rintro ⟨blank,allowed,neighbors⟩
    exact ⟨blank,allowed,fun u e => neighbors (.inr u) e⟩
  · rintro ⟨blank,allowed,neighbors⟩
    refine ⟨blank,allowed,?_⟩
    intro u e
    cases u with
    | inl u => exact False.elim e
    | inr u => exact neighbors u e

private theorem paintLeft [DecidableEq V] [DecidableEq W] (s : Board V C) (t : Board W C) (v c) :
    paint (sumBoard (s,t)) (.inl v) c = sumBoard (paint s v c,t) := by
  funext w
  cases w with
  | inl x => by_cases e : x = v <;> simp [paint,sumBoard,e]
  | inr x => simp [paint,sumBoard]

private theorem paintRight [DecidableEq V] [DecidableEq W] (s : Board V C) (t : Board W C) (v c) :
    paint (sumBoard (s,t)) (.inr v) c = sumBoard (s,paint t v c) := by
  funext w
  cases w with
  | inl x => simp [paint,sumBoard]
  | inr x => by_cases e : x = v <;> simp [paint,sumBoard,e]

theorem properSum [DecidableEq V] [DecidableEq W]
    {g : Graph V} {h : Graph W} {p : V → C → Prop} {q : W → C → Prop}
    {s t} : Proper (sumGraph g h) (sumAllowed p q) (sumBoard (s,t)) ↔
      Proper g p s ∧ Proper h q t := by
  constructor
  · intro proper
    exact ⟨⟨fun v c e => proper.1 (.inl v) c e,fun v w c e hv => proper.2 (.inl v) (.inl w) c e hv⟩,
      ⟨fun v c e => proper.1 (.inr v) c e,fun v w c e hv => proper.2 (.inr v) (.inr w) c e hv⟩⟩
  · rintro ⟨left,right⟩
    constructor
    · intro v c hv
      cases v with
      | inl v => exact left.1 v c hv
      | inr v => exact right.1 v c hv
    · intro v w c edge hv
      cases v <;> cases w
      · exact left.2 _ _ c edge hv
      · exact False.elim edge
      · exact False.elim edge
      · exact right.2 _ _ c edge hv

/-- The abstract disjoint sum has exactly the steps of literal list coloring
on the graph union. This holds on all boards, in particular proper boards. -/
theorem coloringSumEmbeds [DecidableEq V] [DecidableEq W]
    (g : Graph V) (h : Graph W) (p : V → C → Prop) (q : W → C → Prop) :
    Embeds (join (coloring g p) (coloring h q)) (coloring (sumGraph g h) (sumAllowed p q)) sumBoard := by
  constructor
  · rintro ⟨s,t⟩
    simp [coloring,holes,join,sumGraph,sumBoard,List.filter_map,Function.comp_def]
  · rintro ⟨s,t⟩ ⟨u,v⟩ (⟨step,eq⟩ | ⟨eq,step⟩)
    · change v = t at eq
      subst v
      obtain ⟨w,c,legal,rfl⟩ := step
      exact ⟨.inl w,c,(legalLeft g h p q s t w c).mpr legal,(paintLeft s t w c).symm⟩
    · change u = s at eq
      subst u
      obtain ⟨w,c,legal,rfl⟩ := step
      exact ⟨.inr w,c,(legalRight g h p q s t w c).mpr legal,(paintRight s t w c).symm⟩
  · rintro ⟨s,t⟩ _ ⟨w,c,legal,rfl⟩
    cases w with
    | inl v =>
      exact ⟨(paint s v c,t),leftStep ⟨v,c,(legalLeft g h p q s t v c).mp legal,rfl⟩,paintLeft s t v c⟩
    | inr v =>
      exact ⟨(s,paint t v c),rightStep ⟨v,c,(legalRight g h p q s t v c).mp legal,rfl⟩,paintRight s t v c⟩

theorem evenColoringJoinIff [DecidableEq V] [DecidableEq W]
    (g : Graph V) (h : Graph W) (p : V → C → Prop) (q : W → C → Prop) (s : Board V C) (t : Board W C)
    (even : ((coloring g p).left s + (coloring h q).left t) % 2 = 0) :
    Win (coloring (sumGraph g h) (sumAllowed p q)) false (sumBoard (s,t)) ↔
    Win (join (coloring g p) idle) false (evenPad (coloring g p) s) ∧
    Win (join (coloring h q) idle) false (evenPad (coloring h q) t) :=
  (embedWin (coloringSumEmbeds g h p q) (s,t) false).trans (evenJoinIff even)

def Blocked (g : Graph V) (p : V → C → Prop) (s : Board V C) (v : V) : Prop :=
  s v = none ∧ ∀ c, ¬ Legal g p s v c

theorem blockedPersists [DecidableEq V] {g : Graph V} {p : V → C → Prop} {s t v}
    (blocked : Blocked g p s v) (move : (coloring g p).step s t) : Blocked g p t v := by
  obtain ⟨w,c,legal,rfl⟩ := move
  have h : v ≠ w := by
    intro e
    subst w
    exact blocked.2 c legal
  have blank : paint s w c v = none := by simpa [paint,h] using blocked.1
  refine ⟨blank,fun d attempt => blocked.2 d ⟨blocked.1,attempt.2.1,?_⟩⟩
  intro u edge colored
  have ne : u ≠ w := by
    intro e
    subst u
    rw [legal.1] at colored
    cases colored
  exact attempt.2.2 u edge (by simpa [paint,ne] using colored)

/-- Stopping at the first blocked vertex gives the same Alice-win predicate:
legal moves elsewhere cannot make that vertex available again. -/
theorem blockedCannotWin [DecidableEq V] {g : Graph V} {p : V → C → Prop} {s v turn}
    (blocked : Blocked g p s v) : ¬ Win (coloring g p) turn s := by
  have mem : v ∈ holes g s := List.mem_filter.mpr ⟨g.complete v,by simp [blocked.1]⟩
  have nonzero : (coloring g p).left s ≠ 0 := Nat.ne_of_gt (List.length_pos_of_mem mem)
  intro w
  have next : ∃ t, (coloring g p).step s t ∧ Win (coloring g p) (!turn) t := by
    cases turn with
    | true => exact (aliceRule nonzero).mp w
    | false =>
      obtain ⟨⟨t,m⟩,tail⟩ := (bobRule nonzero).mp w
      exact ⟨t,m,tail t m⟩
  obtain ⟨t,m,tail⟩ := next
  exact blockedCannotWin (blockedPersists blocked m) tail
termination_by (coloring g p).left s
decreasing_by have drop := (coloring g p).drop m; omega

private def gluedAdj (g : Graph V) (h : Graph W) (cross : V → W → Prop) : Sum V W → Sum V W → Prop
  | .inl v, .inl u => g.adj v u
  | .inr w, .inr z => h.adj w z
  | .inl v, .inr w => cross v w
  | .inr w, .inl v => cross v w

def graphWithBoundary (g : Graph V) (h : Graph W) (cross : V → W → Prop) : Graph (Sum V W) :=
  { sumGraph g h with
    adj := gluedAdj g h cross
    symm := by
      intro u v e
      cases u <;> cases v
      · exact g.symm e
      · exact e
      · exact e
      · exact h.symm e
    loopless := by intro v; cases v with | inl x => exact g.loopless x | inr y => exact h.loopless y }

def boundaryAllowed (p : V → C → Prop) (cross : V → W → Prop) (t : Board W C) : V → C → Prop :=
  fun v c => p v c ∧ ∀ w, cross v w → t w ≠ some c

private theorem legalWithBoundary (g : Graph V) (h : Graph W) (cross : V → W → Prop)
    (p : V → C → Prop) (q : W → C → Prop) (s : Board V C) (t : Board W C) (v : V) (c : C) :
    Legal (graphWithBoundary g h cross) (sumAllowed p q) (sumBoard (s,t)) (.inl v) c ↔
    Legal g (boundaryAllowed p cross t) s v c := by
  constructor
  · rintro ⟨blank,allowed,neighbors⟩
    exact ⟨blank,⟨allowed,fun w e => neighbors (.inr w) e⟩,fun u e => neighbors (.inl u) e⟩
  · rintro ⟨blank,⟨allowed,boundary⟩,neighbors⟩
    refine ⟨blank,allowed,?_⟩
    intro u e
    cases u with
    | inl u => exact neighbors u e
    | inr w => exact boundary w e

/-- Fixing an already colored block is equivalent to deleting that block
and forbidding exactly the colors it presents to its open neighbors. -/
theorem fixedBoundaryEmbeds [DecidableEq V] [DecidableEq W]
    (g : Graph V) (h : Graph W) (cross : V → W → Prop) (p : V → C → Prop) (q : W → C → Prop)
    (t : Board W C) (full : ∀ w, t w ≠ none) :
    Embeds (coloring g (boundaryAllowed p cross t))
      (coloring (graphWithBoundary g h cross) (sumAllowed p q)) (fun s => sumBoard (s,t)) := by
  constructor
  · intro s
    have empty : holes h t = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro w hw
      have has : t w = none := by simpa using (List.mem_filter.mp hw).2
      exact full w has
    change (holes (sumGraph g h) (sumBoard (s,t))).length = (holes g s).length
    have sumRank := (coloringSumEmbeds g h p q).left (s,t)
    change (holes (sumGraph g h) (sumBoard (s,t))).length = (holes g s).length + (holes h t).length at sumRank
    simpa only [empty,List.length_nil,Nat.add_zero] using sumRank
  · rintro s _ ⟨v,c,legal,rfl⟩
    exact ⟨.inl v,c,(legalWithBoundary g h cross p q s t v c).mpr legal,(paintLeft s t v c).symm⟩
  · rintro s _ ⟨(v | w),c,legal,rfl⟩
    · exact ⟨paint s v c,⟨v,c,(legalWithBoundary g h cross p q s t v c).mp legal,rfl⟩,paintLeft s t v c⟩
    · exact False.elim (full w legal.1)

def singleVertex : Graph Unit where
  vertices := [()]
  uniqueVertices := by simp
  complete := by intro v; cases v; simp
  adj := fun _ _ => False
  symm := False.elim
  loopless := fun _ h => h

/- Colors do not matter on a separate vertex as long as its list is nonempty. -/
theorem singleVertexIdleEmbeds (p : Unit → C → Prop) (available : ∃ c, p () c) :
    Embeds (coloring singleVertex p) idle (coloring singleVertex p).left := by
  constructor
  · exact fun _ => rfl
  · intro s t move
    exact (coloring singleVertex p).drop move
  · intro s n m
    change n + 1 = (coloring singleVertex p).left s at m
    cases hs : s () with
    | none =>
      obtain ⟨c,hc⟩ := available
      have move : (coloring singleVertex p).step s (paint s () c) :=
        ⟨(),c,⟨hs,hc,fun _ e => False.elim e⟩,rfl⟩
      have drop := (coloring singleVertex p).drop move
      exact ⟨paint s () c,move,by omega⟩
    | some c =>
      have zero : (coloring singleVertex p).left s = 0 := by simp [coloring,holes,singleVertex,hs]
      omega

theorem pendantColorAvailable {k : Nat} (enough : 2 ≤ k) (root : Fin k) :
    ∃ c : Fin k, c ≠ root := by
  let a : Fin k := ⟨0,by omega⟩
  let b : Fin k := ⟨1,by omega⟩
  by_cases eq : a = root
  · refine ⟨b,?_⟩
    intro h
    have impossible : b.val = a.val := congrArg Fin.val (h.trans eq.symm)
    contradiction
  · exact ⟨a,eq⟩

private theorem joinRightEmbeds (a : Arena X) {b : Arena Y} {c : Arena Z} {f : Y → Z}
    (e : Embeds b c f) : Embeds (join a b) (join a c) (fun s => (s.1,f s.2)) := by
  constructor
  · rintro ⟨x,y⟩
    simp only [joinLeft,e.left]
  · rintro ⟨x,y⟩ ⟨x',y'⟩ (⟨m,eq⟩ | ⟨eq,m⟩)
    · change y' = y at eq
      subst y'
      exact leftStep m
    · change x' = x at eq
      subst x'
      exact rightStep (e.forward _ _ m)
  · rintro ⟨x,y⟩ ⟨x',z⟩ (⟨m,eq⟩ | ⟨eq,m⟩)
    · change z = f y at eq
      subst z
      exact ⟨(x',y),leftStep m,rfl⟩
    · change x' = x at eq
      subst x'
      obtain ⟨y',move,rfl⟩ := e.back y z m
      exact ⟨(x,y'),rightStep move,rfl⟩

/-- An uncolored vertex with no open neighbors and a nonempty list supplies
exactly one neutral move, for either starting player. -/
theorem singlePadWinIff [DecidableEq V] (g : Graph V) (p : V → C → Prop) (q : Unit → C → Prop)
    (available : ∃ c, q () c) (s : Board V C) (turn : Bool) :
    Win (coloring (sumGraph g singleVertex) (sumAllowed p q)) turn (sumBoard (s,fun _ => none)) ↔
    Win (join (coloring g p) idle) turn (s,1) := by
  have physical := embedWin (coloringSumEmbeds g singleVertex p q) (s,fun _ => none) turn
  have reserve := embedWin (joinRightEmbeds (coloring g p) (singleVertexIdleEmbeds q available))
    (s,fun _ => none) turn
  exact physical.trans reserve.symm

/-- The opening makes an odd-sized arena even before the Bob-next test. -/
theorem oddOpeningLocalIff {a : Arena X} {x y : X} (opening : a.step x y)
    (odd : a.left x % 2 = 1) (t : Pieces) (boards : t.State) {f : t.State → X}
    (e : Embeds t.arena a f) (opened : y = f boards) :
    Win a false y ↔ t.LocalWins boards := by
  have drop := a.drop opening
  subst y
  have rank := e.left boards
  exact (embedWin e boards false).trans (piecesEvenIff t boards (by omega))

private theorem embedComp {a : Arena X} {b : Arena Y} {c : Arena Z} {f : X → Y} {g : Y → Z}
    (ab : Embeds a b f) (bc : Embeds b c g) : Embeds a c (g ∘ f) := by
  constructor
  · intro x
    exact (bc.left (f x)).trans (ab.left x)
  · intro x y move
    exact bc.forward _ _ (ab.forward _ _ move)
  · intro x z move
    obtain ⟨y,back₁,rfl⟩ := bc.back _ z move
    obtain ⟨x',back₂,rfl⟩ := ab.back _ y back₁
    exact ⟨x',back₂,rfl⟩

private theorem joinEmbeds {a : Arena X} {b : Arena Y} {a' : Arena U} {b' : Arena T}
    {f : X → U} {g : Y → T} (ea : Embeds a a' f) (eb : Embeds b b' g) :
    Embeds (join a b) (join a' b') (fun s => (f s.1,g s.2)) :=
  embedComp (embedComp (embedComp (swapEmbed a b) (joinRightEmbeds b ea)) (swapEmbed b a'))
    (joinRightEmbeds a' eb)

inductive GraphPieces (C : Type) : Type 1
  | leaf (V : Type) (decEq : DecidableEq V) (g : Graph V) (allowed : V → C → Prop)
  | fork (l r : GraphPieces C)

def GraphPieces.Vertex : GraphPieces C → Type
  | .leaf V _ _ _ => V
  | .fork l r => Sum l.Vertex r.Vertex

instance GraphPieces.decEq (t : GraphPieces C) : DecidableEq t.Vertex :=
  match t with
  | .leaf _ d _ _ => d
  | .fork l r => @instDecidableEqSum l.Vertex r.Vertex l.decEq r.decEq

def GraphPieces.graph : (t : GraphPieces C) → Graph t.Vertex
  | .leaf _ _ g _ => g
  | .fork l r => sumGraph l.graph r.graph

def GraphPieces.allowed : (t : GraphPieces C) → t.Vertex → C → Prop
  | .leaf _ _ _ p => p
  | .fork l r => sumAllowed l.allowed r.allowed

def GraphPieces.pieces : GraphPieces C → Pieces
  | .leaf V d g p => .leaf (Board V C) (@coloring V C d g p)
  | .fork l r => .fork l.pieces r.pieces

def GraphPieces.unionBoard : (t : GraphPieces C) → t.pieces.State → Board t.Vertex C
  | .leaf _ _ _ _, s => s
  | .fork l r, s => sumBoard (l.unionBoard s.1,r.unionBoard s.2)

theorem GraphPieces.unionEmbeds (t : GraphPieces C) :
    Embeds t.pieces.arena (coloring t.graph t.allowed) t.unionBoard := by
  induction t with
  | leaf => exact ⟨fun _ => rfl,fun _ _ m => m,fun _ y m => ⟨y,m,rfl⟩⟩
  | fork l r il ir =>
    exact embedComp (joinEmbeds il ir) (coloringSumEmbeds l.graph r.graph l.allowed r.allowed)

theorem graphPiecesEvenIff (t : GraphPieces C) (s : t.pieces.State)
    (even : (coloring t.graph t.allowed).left (t.unionBoard s) % 2 = 0) :
    Win (coloring t.graph t.allowed) false (t.unionBoard s) ↔ t.pieces.LocalWins s := by
  rw [t.unionEmbeds.left] at even
  exact (embedWin t.unionEmbeds s false).trans (piecesEvenIff t.pieces s even)

end EvenDecomposition

#print axioms EvenDecomposition.evenJoinIff
#print axioms EvenDecomposition.piecesEvenIff
#print axioms EvenDecomposition.evenColoringJoinIff
#print axioms EvenDecomposition.fixedBoundaryEmbeds
#print axioms EvenDecomposition.blockedCannotWin
#print axioms EvenDecomposition.singlePadWinIff
#print axioms EvenDecomposition.pendantColorAvailable
#print axioms EvenDecomposition.oddOpeningLocalIff
#print axioms EvenDecomposition.graphPiecesEvenIff
