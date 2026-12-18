import Std

/-! The ordinary Alice-first coloring game on a finite simple graph.
The component-wise simulation extends the virtual-palette approach of taloscoreagent in
unsolved-science PR 3612, commit 12f5dd28ddba80a2e17f63bb3b8461ac31640254.
This self-contained implementation uses Lean Std. The source project license follows.

MIT License

Copyright (c) 2026 Unsolved Science Maintainers

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
namespace PartialFloor

structure Graph (n : Nat) where
  adj : Fin n → Fin n → Prop
  symm : ∀ {v w}, adj v w → adj w v
  loopless : ∀ v, ¬ adj v v

abbrev Board (n k : Nat) := Fin n → Option (Fin k)

def put (s : Board n k) (v : Fin n) (c : Fin k) : Board n k :=
  fun w => if w = v then some c else s w

def Available (g : Graph n) (s : Board n k) (v : Fin n) (c : Fin k) : Prop :=
  ∀ w, g.adj v w → s w ≠ some c

def Legal (g : Graph n) (s : Board n k) (v : Fin n) (c : Fin k) : Prop :=
  s v = none ∧ Available g s v c

def Proper (g : Graph n) (s : Board n k) : Prop :=
  ∀ v w c, g.adj v w → s v = some c → s w ≠ some c

def Win (g : Graph n) : Nat → Bool → Board n k → Prop
  | 0, _, s => ∀ v, s v ≠ none
  | d+1, true, s => ∃ v c, Legal g s v c ∧ Win g d false (put s v c)
  | d+1, false, s => (∃ v c, Legal g s v c) ∧
      ∀ v c, Legal g s v c → Win g d true (put s v c)

private theorem properNext {s : Board n k} (g : Graph n) (hp : Proper g s)
    {v c} (hl : Legal g s v c) : Proper g (put s v c) := by
  intro x y a hxy hx hy
  by_cases ex : x=v
  · subst x
    have ey : y ≠ v := fun e => g.loopless v (e ▸ hxy)
    simp [put] at hx
    exact hl.2 y hxy (by simpa [put,ey,hx] using hy)
  by_cases ey : y=v
  · subst y
    simp [put] at hy
    exact hl.2 x (g.symm hxy) (by simpa [put,ex,hy] using hx)
  exact hp x y a hxy (by simpa [put,ex] using hx) (by simpa [put,ey] using hy)

def Completion (g : Graph n) (s : Board n k) (f : Fin n → Fin k) : Prop :=
  (∀ x y, g.adj x y → f x ≠ f y) ∧ (∀ v c, s v = some c → f v = c)

private theorem completionPrevious {g : Graph n} {s : Board n k} {v c f}
    (hv : s v = none) (hc : Completion g (put s v c) f) : Completion g s f := by
  refine ⟨hc.1, ?_⟩
  intro w a h
  have he : w≠v := by intro e; subst w; simp_all
  exact hc.2 _ _ (by simpa [put,he] using h)

private theorem winCompletion {g : Graph n} {s : Board n k} (hp : Proper g s)
    (hw : Win g d turn s) : ∃ f, Completion g s f := by
  induction d generalizing turn s with
  | zero =>
    let f v := (s v).get (Option.isSome_iff_ne_none.mpr (hw v))
    have hf (v) : s v = some (f v) := (Option.some_get _).symm
    exact ⟨f, fun x y hxy eq => hp x y _ hxy (hf x) ((hf y).trans (congrArg some eq.symm)),
      fun v c h => Option.some.inj ((hf v).symm.trans h)⟩
  | succ d ih =>
    have step : ∃ v c, Legal g s v c ∧ Win g d (!turn) (put s v c) := by
      cases turn with
      | true => exact hw
      | false =>
        obtain ⟨v,c,hl⟩ := hw.1
        exact ⟨v,c,hl,hw.2 _ _ hl⟩
    obtain ⟨v,c,hl,hs⟩ := step
    obtain ⟨f,hf⟩ := ih (properNext g hp hl) hs
    exact ⟨f,completionPrevious hl.1 hf⟩

private theorem completionAvailable {g : Graph n} {s : Board n k} {f}
    (hc : Completion g s f) (v : Fin n) : Available g s v (f v) :=
  fun w hw he => hc.1 v w hw (hc.2 w _ he).symm

inductive Path (g : Graph n) (a : Fin n) : Fin n → Prop
  | start : Path g a a
  | step {x y} : Path g a x → g.adj x y → Path g a y

private theorem otherUnique {a b c : Fin 2} (hb : a≠b) (hc : a≠c) : b=c := by
  have h₁ : a.val≠b.val := fun h => hb (Fin.ext h)
  have h₂ : a.val≠c.val := fun h => hc (Fin.ext h)
  apply Fin.ext
  omega

private theorem agreementEdge {g : Graph n} {s : Board n 2} {f h}
    (hf : Completion g s f) (hh : Completion g s h) {x y} (edge : g.adj x y)
    (eq : f x=h x) : f y=h y := by
  apply otherUnique (hf.1 _ _ edge)
  rw [eq]
  exact hh.1 _ _ edge

private theorem agreementBack {g : Graph n} {s : Board n 2} {f h}
    (hf : Completion g s f) (hh : Completion g s h) {x w} (path : Path g x w) :
    f w=h w → f x=h x := by
  induction path with
  | start => exact id
  | step _ edge ih => exact fun eq => ih (agreementEdge hf hh (g.symm edge) eq)

def Seeded (g : Graph n) (s : Board n 2) (v : Fin n) : Prop :=
  ∃ w c, Path g v w ∧ s w=some c

/-- At a winning Bob turn, a colored vertex determines every legal two-color
choice throughout its component. -/
theorem legalNearSeed {g : Graph n} {s : Board n 2} (hp : Proper g s)
    (win : Win g (d+1) false s) {f} (hf : Completion g s f) {v w c}
    (seed : Seeded g s v) (edge : g.adj v w) (hl : Legal g s w c) : c=f w := by
  obtain ⟨h,hnext⟩ := winCompletion (properNext g hp hl) (win.2 w c hl)
  have hh := completionPrevious hl.1 hnext
  obtain ⟨z,name,path,hz⟩ := seed
  have root := agreementBack hf hh path ((hf.2 _ _ hz).trans (hh.2 _ _ hz).symm)
  have atW := agreementEdge hf hh edge root
  exact (hnext.2 w _ (by simp [put])).symm.trans atW.symm

def Injection (e : Fin k → Fin q) : Prop := ∀ a b, e a=e b → a=b

/-- At each open vertex, the two reserved colors give the same legal options
on both boards. Reserved names may differ between components. -/
structure Tracks (g : Graph n) (e : Fin n → Fin 2 → Fin q) (s : Board n 2)
    (t : Board n q) : Prop where
  injective : ∀ v, Injection (e v)
  consistent : ∀ v w, g.adj v w → e v=e w
  empty : ∀ v, s v=none ↔ t v=none
  available : ∀ v, s v=none → ∀ c, Available g s v c ↔ Available g t v (e v c)

private theorem availPut {g : Graph n} {s : Board n k} {v x c a}
    (empty : s x=none) : Available g (put s x a) v c ↔
    Available g s v c ∧ (g.adj v x → a≠c) := by
  constructor
  · intro h
    constructor
    · intro w edge eq
      by_cases he : w=x
      · simp [he,empty] at eq
      · exact h w edge (by simpa [put,he] using eq)
    · intro edge eq
      exact h x edge (by simp [put,eq])
  · rintro ⟨h,hx⟩ w edge eq
    by_cases he : w=x
    · subst w
      exact hx edge (by simpa [put] using eq)
    · exact h w edge (by simpa [put,he] using eq)

private theorem trackStep {g : Graph n} {e : Fin n → Fin 2 → Fin q} {s t}
    (tr : Tracks g e s t) {x a b} (hx : s x=none)
    (same : ∀ w, s w=none → w≠x → ∀ c, Available g s w c → g.adj w x →
      (a=c ↔ b=e w c)) : Tracks g e (put s x a) (put t x b) := by
  refine ⟨tr.injective,tr.consistent,?_,?_⟩
  · intro w
    by_cases he : w=x
    · simp [put,he]
    · simpa [put,he] using tr.empty w
  · intro w wh c
    have ne : w≠x := by intro he; simp [put,he] at wh
    have old : s w=none := by simpa [put,ne] using wh
    rw [availPut hx,availPut ((tr.empty _).mp hx)]
    constructor
    · rintro ⟨av,hr⟩
      exact ⟨(tr.available _ old _).mp av, fun edge eq => hr edge ((same w old ne c av edge).mpr eq)⟩
    · rintro ⟨av,hr⟩
      have prev := (tr.available _ old _).mpr av
      exact ⟨prev, fun edge eq => hr edge ((same w old ne c prev edge).mp eq)⟩

private theorem trackNamed {g : Graph n} {e : Fin n → Fin 2 → Fin q} {s t}
    (tr : Tracks g e s t) {x a} (hx : s x=none) :
    Tracks g e (put s x a) (put t x (e x a)) := by
  apply trackStep tr hx
  intro w _ _ c _ edge
  rw [tr.consistent w x edge]
  exact ⟨congrArg _,tr.injective _ _ _⟩

private theorem shadowLegal {g : Graph n} {e : Fin n → Fin 2 → Fin q} {s t}
    (tr : Tracks g e s t) (x a) : Legal g s x a ↔ Legal g t x (e x a) := by
  constructor
  · intro h
    exact ⟨(tr.empty _).mp h.1,(tr.available _ h.1 _).mp h.2⟩
  · intro h
    have he := (tr.empty _).mpr h.1
    exact ⟨he,(tr.available _ he _).mpr h.2⟩

private theorem trackFreshSeeded {g : Graph n} {e : Fin n → Fin 2 → Fin q} {s t}
    (tr : Tracks g e s t) (hp : Proper g s) (win : Win g (d+1) false s)
    {f} (hf : Completion g s f) {x b} (hx : s x=none) (seed : Seeded g s x)
    (fresh : ∀ c, b≠e x c) : Tracks g e (put s x (f x)) (put t x b) := by
  apply trackStep tr hx
  intro w wh _ c av edge
  rw [tr.consistent w x edge]
  have atW := legalNearSeed hp win hf seed (g.symm edge) ⟨wh,av⟩
  exact ⟨fun eq => False.elim (hf.1 x w (g.symm edge) (eq.trans atW)),
    fun eq => False.elim (fresh c eq)⟩

private theorem trackFreshEmpty {g : Graph n} {e : Fin n → Fin 2 → Fin q} {s t}
    (tr : Tracks g e s t) {x b} (a : Fin 2) (unseed : ¬ Seeded g s x)
    (fresh : ∀ c, b≠e x c) : ∃ e', Tracks g e' s t ∧ e' x a=b := by
  classical
  let replacement (c : Fin 2) := if c=a then b else e x c
  let e' (v : Fin n) := if Path g x v then replacement else e v
  have noOld (v : Fin n) (p : Path g x v) : s v=none := by
    cases h : s v with
    | none => rfl
    | some c => exact False.elim (unseed ⟨v,c,p,h⟩)
  have inj : Injection replacement := by
    intro i j eq
    by_cases hi : i=a <;> by_cases hj : j=a
    · exact hi.trans hj.symm
    · exact False.elim (fresh j (by simpa [replacement,hi,hj] using eq))
    · exact False.elim (fresh i (by simpa [replacement,hi,hj] using eq.symm))
    · exact tr.injective _ _ _ (by simpa [replacement,hi,hj] using eq)
  refine ⟨e',⟨?_,?_,tr.empty,?_⟩,by simp [e',replacement,Path.start]⟩
  · intro v
    by_cases h : Path g x v
    · simpa [e',h] using inj
    · simpa [e',h] using tr.injective v
  · intro v w edge
    by_cases p : Path g x v
    · simp [e',p,p.step edge]
    · have nw : ¬ Path g x w := fun hw => p (hw.step (g.symm edge))
      simpa [e',p,nw] using tr.consistent v w edge
  · intro v hv c
    by_cases p : Path g x v
    · constructor
      · intro _ w edge eq
        have none := (tr.empty w).mp (noOld w (p.step edge))
        simp [none] at eq
      · intro _ w edge eq
        simp [noOld w (p.step edge)] at eq
    · simpa [e',p] using tr.available v hv c

private theorem liftTwo {g : Graph n} {s : Board n 2} {t : Board n q} {e}
    (hp : Proper g s) (tr : Tracks g e s t) (win : Win g d turn s) : Win g d turn t := by
  classical
  induction d generalizing turn s t e with
  | zero => exact fun v hole => win v ((tr.empty _).mpr hole)
  | succ d ih =>
    cases turn with
    | true =>
      obtain ⟨v,a,hl,hw⟩ := win
      exact ⟨v,e v a,(shadowLegal tr ..).mp hl,
        ih (properNext g hp hl) (trackNamed tr hl.1) hw⟩
    | false =>
      obtain ⟨v,a,hl⟩ := win.1
      refine ⟨⟨v,e v a,(shadowLegal tr ..).mp hl⟩,?_⟩
      intro x b real
      by_cases image : ∃ i, e x i=b
      · obtain ⟨i,hi⟩ := image
        subst b
        have hl' := (shadowLegal tr ..).mpr real
        exact ih (properNext g hp hl') (trackNamed tr hl'.1) (win.2 x i hl')
      · have fresh : ∀ i, b≠e x i := fun i h => image ⟨i,h.symm⟩
        obtain ⟨f,hf⟩ := winCompletion hp win
        have hole := (tr.empty _).mpr real.1
        have hl' : Legal g s x (f x) := ⟨hole,completionAvailable hf _⟩
        have hw := win.2 x (f x) hl'
        by_cases seed : Seeded g s x
        · exact ih (properNext g hp hl') (trackFreshSeeded tr hp win hf hole seed fresh) hw
        · obtain ⟨e',tr',hit⟩ := trackFreshEmpty tr (f x) seed fresh
          rw [← hit]
          exact ih (properNext g hp hl') (trackNamed tr' hole) hw

/-- The original color names are literally the first k entries of the larger palette. -/
def embedColor (h : k≤q) (c : Fin k) : Fin q := ⟨c.val,Nat.lt_of_lt_of_le c.isLt h⟩
def embedBoard (h : k≤q) (s : Board n k) : Board n q := fun v => (s v).map (embedColor h)

private theorem embedNone (h : k≤q) (s : Board n k) (v) :
    s v=none ↔ embedBoard h s v=none := by
  cases h' : s v <;> simp [embedBoard,h']

private theorem embedSome (h : k≤q) (s : Board n k) (v c) :
    s v=some c ↔ embedBoard h s v=some (embedColor h c) := by
  cases h' : s v with
  | none => simp [embedBoard,h']
  | some a =>
    simp only [embedBoard,h',Option.map_some,Option.some.injEq]
    exact ⟨congrArg _,fun eq => Fin.ext (congrArg (fun i : Fin q => i.val) eq)⟩

private theorem initialTracks (h : 2≤q) (g : Graph n) (s : Board n 2) :
    Tracks g (fun _ => embedColor h) s (embedBoard h s) := by
  refine ⟨fun _ _ _ he => Fin.ext (congrArg (fun j : Fin q => j.val) he),
    fun _ _ _ => rfl,embedNone h s,?_⟩
  intro v _ c
  exact ⟨fun av w edge eq => av w edge ((embedSome h s w c).mpr eq),
    fun av w edge eq => av w edge ((embedSome h s w c).mp eq)⟩

def remaining (s : Board n k) : Nat := ((List.finRange n).filter (fun v => (s v).isNone)).length
def PartialWin (g : Graph n) (turn : Bool) (s : Board n k) : Prop :=
  Win g (remaining s) turn s

private theorem remainingEmbed (h : k≤q) (s : Board n k) :
    remaining (embedBoard h s)=remaining s := by
  have eq : (fun v => (embedBoard h s v).isNone) = (fun v => (s v).isNone) := by
    funext v
    cases h' : s v <;> simp [embedBoard,h']
  simp only [remaining,eq]

/-- From any proper two-color board, an Alice win with the given next player
persists with every larger named palette and the same precolored vertices. -/
theorem twoColorPartial {g : Graph n} {s : Board n 2} (h : 2≤q) (hp : Proper g s)
    (win : PartialWin g turn s) : PartialWin g turn (embedBoard h s) := by
  unfold PartialWin
  rw [remainingEmbed]
  exact liftTwo hp (initialTracks h g s) win

private theorem edgelessTransfer {g : Graph n} {s : Board n 1} {t : Board n q}
    (noEdge : ∀ v w, ¬ g.adj v w) (name : Fin q) (same : ∀ v, s v=none ↔ t v=none)
    (win : Win g d turn s) : Win g d turn t := by
  induction d generalizing turn s t with
  | zero => exact fun v hv => win v ((same _).mpr hv)
  | succ d ih =>
    have av (v) (board : Board n q) (c) : Available g board v c :=
      fun w edge _ => noEdge _ _ edge
    have after (v : Fin n) (a : Fin 1) (b : Fin q) (w : Fin n) :
        put s v a w = none ↔ put t v b w = none := by
      by_cases he : w=v
      · simp [put,he]
      · simpa [put,he] using same w
    cases turn with
    | true =>
      obtain ⟨v,a,l,h⟩ := win
      exact ⟨v,name,⟨(same v).mp l.1,av v t name⟩,ih (after v a name) h⟩
    | false =>
      obtain ⟨v,_,l⟩ := win.1
      refine ⟨⟨v,name,(same v).mp l.1,av v t name⟩,?_⟩
      intro x b real
      have legal : Legal g s x (0 : Fin 1) :=
        ⟨(same x).mpr real.1,fun w edge _ => noEdge _ _ edge⟩
      exact ih (after x 0 b) (win.2 _ _ legal)

theorem oneColorPartial {g : Graph n} {s : Board n 1} (h : 1≤q) (hp : Proper g s)
    (win : PartialWin g turn s) : PartialWin g turn (embedBoard h s) := by
  obtain ⟨f,hf⟩ := winCompletion hp win
  have noEdge (v w : Fin n) : ¬ g.adj v w := by
    intro edge
    apply hf.1 v w edge
    apply Fin.ext
    omega
  unfold PartialWin
  rw [remainingEmbed]
  exact edgelessTransfer noEdge (embedColor h 0) (embedNone h s) win

end PartialFloor
