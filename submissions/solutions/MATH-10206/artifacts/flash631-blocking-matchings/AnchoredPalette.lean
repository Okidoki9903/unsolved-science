import Std

/-! The ordinary Alice-first coloring game on a finite simple graph.
The virtual-palette argument follows the approach of taloscoreagent in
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
namespace AnchoredPalette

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

def AliceWins (g : Graph n) (k : Nat) : Prop := Win g n true (fun _ => none : Board n k)

def Holes (s : Board n k) (d : Nat) : Prop :=
  ∃ l : List (Fin n), l.Nodup ∧ (∀ v, v ∈ l ↔ s v = none) ∧ l.length = d

private theorem initialHoles (n k) : Holes (fun _ => none : Board n k) n :=
  ⟨List.finRange n, List.nodup_finRange n, fun v => ⟨fun _ => rfl, fun _ => List.mem_finRange v⟩,
    List.length_finRange⟩

private theorem holesNext {s : Board n k} {v c d} (h : Holes s (d+1)) (hv : s v = none) :
    Holes (put s v c) d := by
  obtain ⟨l,hn,mem,len⟩ := h
  refine ⟨l.erase v, hn.erase _, ?_, ?_⟩
  · intro w
    rw [hn.mem_erase_iff, mem]
    by_cases he : w=v <;> simp [put, he, hv]
  · rw [List.length_erase_of_mem ((mem v).mpr hv), len]
    omega

private theorem holesZero {s : Board n k} (h : Holes s 0) : ∀ v, s v ≠ none := by
  obtain ⟨l,_,mem,len⟩ := h
  have he := List.eq_nil_of_length_eq_zero len
  exact fun v hv => by simpa [he] using (mem v).mpr hv

private theorem holesSucc {s : Board n k} (h : Holes s (d+1)) : ∃ v, s v = none := by
  obtain ⟨l,_,mem,len⟩ := h
  cases l with
  | nil => simp at len
  | cons v t => exact ⟨v, (mem v).mp (by simp)⟩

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

def Saturated (s : Board n k) : Prop := ∀ c, ∃ v, s v = some c

/-- Match each still-available color to a distinct uncolored neighbor on which
that color is legal. The neighbors can then receive their matched colors in any order. -/
def Vulnerable (g : Graph n) (s : Board n k) (v : Fin n) : Prop :=
  ∃ m : {c : Fin k // Available g s v c} → Fin n,
    (∀ a, g.adj v (m a) ∧ Legal g s (m a) a.val) ∧ (∀ a b, m a = m b → a = b)

def OneVulnerable (g : Graph n) (s : Board n k) : Prop :=
  ∀ v w, s v = none → s w = none → Vulnerable g s v → Vulnerable g s w → v=w

def Injection (e : Fin k → Fin q) : Prop := ∀ a b, e a=e b → a=b
def rename (e : Fin k → Fin q) (s : Board n k) : Board n q := fun v => (s v).map e
def Extends (e : Fin k → Fin q) (s : Board n k) (t : Board n q) : Prop :=
  ∀ v c, s v = some c → t v = some (e c)

private theorem extInitial {e : Fin k → Fin q} (s : Board n k) : Extends e s (rename e s) :=
  fun v c h => by simp [rename,h]

private theorem extNext {e : Fin k → Fin q} {s : Board n k} {t : Board n q}
    (he : Extends e s t) {v c} (hv : t v = none) : Extends e s (put t v c) := by
  intro w a hs
  have ht := he w a hs
  have hne : w≠v := by intro eq; subst w; simp_all
  simpa [put,hne] using ht

/-- Losing every reserved color in a proper extension yields an explicit matching
of all options that were available on the original board. -/
theorem blockedGivesMatching {g : Graph n} {s : Board n k} {t : Board n q} {e : Fin k → Fin q}
    (inj : Injection e) (ex : Extends e s t) (hp : Proper g t) {v : Fin n}
    (blocked : ∀ c, ¬ Available g t v (e c)) : Vulnerable g s v := by
  classical
  have existsW (a : {c : Fin k // Available g s v c}) :
      ∃ w, g.adj v w ∧ t w = some (e a.val) := by
    apply Classical.byContradiction
    intro h
    exact blocked a.val (fun w hw eq => h ⟨w, hw, eq⟩)
  let m a := Classical.choose (existsW a)
  have wm a := Classical.choose_spec (existsW a)
  refine ⟨m, ?_, ?_⟩
  · intro a
    have hw : g.adj v (m a) ∧ t (m a) = some (e a.val) := wm a
    refine ⟨hw.1, ?_, ?_⟩
    · cases h : s (m a) with
      | none => rfl
      | some b =>
        have eq := inj _ _ (Option.some.inj ((ex _ _ h).symm.trans hw.2))
        exact False.elim (a.property _ hw.1 (eq ▸ h))
    · intro w hw' hs
      exact hp _ _ _ hw' hw.2 (ex _ _ hs)
  · intro a b he
    have ha : t (m a) = some (e a.val) := (wm a).2
    have hb : t (m b) = some (e b.val) := (wm b).2
    rw [he] at ha
    exact Subtype.ext (inj _ _ (Option.some.inj (ha.symm.trans hb)))

private theorem surviving {g : Graph n} {s : Board n k} {t : Board n q} {e : Fin k → Fin q}
    (inj : Injection e) (ex : Extends e s t) (hp : Proper g t) {v : Fin n}
    (h : ¬ Vulnerable g s v) : ∃ c, Available g t v (e c) := by
  apply Classical.byContradiction
  exact fun hh => h (blockedGivesMatching inj ex hp (fun c hc => hh ⟨c,hc⟩))

private theorem safeFinish {g : Graph n} {s : Board n k} {e : Fin k → Fin q}
    (inj : Injection e) {t : Board n q} (ex : Extends e s t) (hp : Proper g t)
    (holes : Holes t d) (safe : ∀ v, t v = none → ¬ Vulnerable g s v) :
    Win g d turn t := by
  induction d generalizing turn t with
  | zero => exact holesZero holes
  | succ d ih =>
    obtain ⟨v,hv⟩ := holesSucc holes
    obtain ⟨c,hc⟩ := surviving inj ex hp (safe v hv)
    have step {w a} (hl : Legal g t w a) {next : Bool} : Win g d next (put t w a) := by
      apply ih (extNext ex hl.1) (properNext g hp hl) (holesNext holes hl.1)
      intro x hx
      by_cases he : x=w
      · simp [put,he] at hx
      · exact safe _ (by simpa [put,he] using hx)
    have hl : Legal g t v (e c) := ⟨hv,hc⟩
    cases turn with
    | true => exact ⟨v,e c,hl,step hl⟩
    | false => exact ⟨⟨v,e c,hl⟩, fun _ _ h => step h⟩

private theorem renameNone (e : Fin k → Fin q) (s : Board n k) (w) :
    rename e s w = none ↔ s w = none := by cases hs : s w <;> simp [rename,hs]

private theorem renameSome {e : Fin k → Fin q} (inj : Injection e) (s : Board n k) (w c) :
    rename e s w = some (e c) ↔ s w = some c := by
  cases hs : s w with
  | none => simp [rename,hs]
  | some a =>
    simp only [rename,hs,Option.map_some,Option.some.injEq]
    exact ⟨inj _ _,congrArg e⟩

private theorem renameLegal {g : Graph n} {s : Board n k} {e : Fin k → Fin q}
    (inj : Injection e) (w c) : Legal g (rename e s) w (e c) ↔ Legal g s w c := by
  constructor
  · intro h
    exact ⟨(renameNone ..).mp h.1,fun y hy eq => h.2 y hy ((renameSome inj ..).mpr eq)⟩
  · intro h
    exact ⟨(renameNone ..).mpr h.1,fun y hy eq => h.2 y hy ((renameSome inj ..).mp eq)⟩

private theorem renameProper {g : Graph n} {s : Board n k} {e : Fin k → Fin q}
    (inj : Injection e) (hp : Proper g s) : Proper g (rename e s) := by
  intro v w d h ha hb
  cases hs : s v with
  | none => simp [rename,hs] at ha
  | some c =>
    simp [rename,hs] at ha
    subst d
    exact hp _ _ _ h hs ((renameSome inj ..).mp hb)

private theorem renameHoles (e : Fin k → Fin q) {s : Board n k} (h : Holes s d) :
    Holes (rename e s) d := by
  obtain ⟨l,hn,hm,hl⟩ := h
  exact ⟨l,hn,fun v => (hm v).trans (renameNone ..).symm,hl⟩

private theorem renamePut (e : Fin k → Fin q) (s : Board n k) (v c) :
    rename e (put s v c) = put (rename e s) v (e c) := by
  funext w
  by_cases he : w=v <;> simp [put,rename,he]

private theorem emptyBack {s : Board n k} {v w c} (h : put s w c v = none) :
    s v = none := by
  by_cases he : v=w <;> simp_all [put]

/-- A fresh name on Bob's turn gives Alice time to color the one exceptional
vertex. Every remaining vertex keeps a reserved option in every proper extension. -/
private theorem afterFresh {g : Graph n} {s : Board n k} {e : Fin k → Fin q}
    (inj : Injection e) (hp : Proper g s) (hh : Holes s (d+1))
    (hw : Win g (d+1) false s) (one : OneVulnerable g s)
    {w b} (hl : Legal g (rename e s) w b) (out : ∀ i, e i ≠ b) :
    Win g d true (put (rename e s) w b) := by
  classical
  let t := put (rename e s) w b
  have ht : Holes t d := holesNext (renameHoles e hh) hl.1
  have pt : Proper g t := properNext g (renameProper inj hp) hl
  have ex : Extends e s t := extNext (extInitial s) hl.1
  have back {v} (h : t v=none) : s v=none := (renameNone ..).mp (emptyBack h)
  cases d with
  | zero => exact holesZero ht
  | succ d =>
    by_cases danger : ∃ v, t v=none ∧ Vulnerable g s v
    · obtain ⟨v,hv,hvul⟩ := danger
      obtain ⟨f,hf⟩ := winCompletion hp hw
      have la : Legal g t v (e (f v)) := by
        refine ⟨hv, ?_⟩
        intro y hy eq
        by_cases he : y=w
        · exact out (f v) (by simpa [t,put,he] using eq.symm)
        · have eq' : rename e s y = some (e (f v)) := by simpa [t,put,he] using eq
          exact completionAvailable hf v y hy ((renameSome inj ..).mp eq')
      refine ⟨v,e (f v),la,safeFinish inj (extNext ex hv) (properNext g pt la)
        (holesNext ht hv) ?_⟩
      intro u hu hbad
      have eq := one _ _ (back (emptyBack hu)) (back hv) hbad hvul
      simp [put,eq] at hu
    · exact safeFinish inj ex pt ht (fun v hv hbad => danger ⟨v,hv,hbad⟩)

/-- A legal path from the empty board on which every position remains winning
for Alice in the original game. At an Alice turn the path records a winning move. -/
inductive WinningPath (g : Graph n) (k : Nat) : Nat → Bool → Board n k → Prop
  | start : AliceWins g k → WinningPath g k n true (fun _ => none)
  | step {d turn s v c} : WinningPath g k (d+1) turn s → Legal g s v c →
      Win g d (!turn) (put s v c) → WinningPath g k d (!turn) (put s v c)

/-- The condition only inspects saturated Bob turns along winning paths of the small game. -/
def SaturatedCondition (g : Graph n) (k : Nat) : Prop :=
  ∀ (s : Board n k) (d : Nat), WinningPath g k (d+1) false s →
    Proper g s → Holes s (d+1) → Saturated s →
    Win g (d+1) false s → OneVulnerable g s

private theorem replaceUnused {e : Fin k → Fin q} (inj : Injection e) {s : Board n k}
    {b} (fresh : ∀ i, e i ≠ b) (unsat : ¬ Saturated s) :
    ∃ (e' : Fin k → Fin q) (i : Fin k), Injection e' ∧ rename e' s = rename e s ∧ e' i = b := by
  classical
  have missing : ∃ i, ∀ v, s v ≠ some i := by
    apply Classical.byContradiction
    intro h
    apply unsat
    intro i
    apply Classical.byContradiction
    exact fun hv => h ⟨i,fun v he => hv ⟨v,he⟩⟩
  obtain ⟨i,hi⟩ := missing
  let e' (c : Fin k) := if c=i then b else e c
  refine ⟨e',i,?_,?_,by simp [e']⟩
  · intro x y h
    by_cases hx : x=i <;> by_cases hy : y=i
    · exact hx.trans hy.symm
    · exact False.elim (fresh y (by simpa [e',hx,hy] using h.symm))
    · exact False.elim (fresh x (by simpa [e',hx,hy] using h))
    · exact inj _ _ (by simpa [e',hx,hy] using h)
  · funext v
    cases hs : s v with
    | none => simp [rename,hs]
    | some c =>
      have hc : c≠i := fun he => hi v (he ▸ hs)
      simp [rename,hs,e',hc]

private theorem lift {g : Graph n} (cond : SaturatedCondition g k)
    {s : Board n k} {e : Fin k → Fin q} (inj : Injection e) (hp : Proper g s)
    (hh : Holes s d) (hw : Win g d turn s) (path : WinningPath g k d turn s) :
    Win g d turn (rename e s) := by
  classical
  induction d generalizing s turn e with
  | zero => exact fun v hv => hw v ((renameNone ..).mp hv)
  | succ d ih =>
    cases turn with
    | true =>
      obtain ⟨v,c,hl,step⟩ := hw
      refine ⟨v,e c,(renameLegal inj ..).mpr hl,?_⟩
      rw [← renamePut]
      exact ih inj (properNext g hp hl) (holesNext hh hl.1) step (.step path hl step)
    | false =>
      obtain ⟨v,c,hl⟩ := hw.1
      refine ⟨⟨v,e c,(renameLegal inj ..).mpr hl⟩,?_⟩
      intro w b move
      have fitted {i} {e' : Fin k → Fin q} (hj : Injection e')
          (same : rename e' s = rename e s) (hit : e' i=b) :
          Win g d true (put (rename e s) w b) := by
        rw [← same, ← hit] at move ⊢
        have hl' := (renameLegal hj ..).mp move
        rw [← renamePut]
        exact ih hj (properNext g hp hl') (holesNext hh hl'.1) (hw.2 w i hl')
          (.step path hl' (hw.2 w i hl'))
      by_cases allocated : ∃ i, e i=b
      · obtain ⟨i,hi⟩ := allocated
        exact fitted inj rfl hi
      · have fresh : ∀ i, e i ≠ b := fun i h => allocated ⟨i,h⟩
        by_cases sat : Saturated s
        · exact afterFresh inj hp hh hw (cond s d path hp hh sat hw) move fresh
        · obtain ⟨e',i,hj,same,hit⟩ := replaceUnused inj fresh sat
          exact fitted hj same hit

/-- A fixed named k-color strategy transfers to every larger literal palette
when all saturated winning Bob turns have at most one vulnerable hole. -/
theorem paletteTransfer {g : Graph n} (cond : SaturatedCondition g k)
    (hq : k≤q) (small : AliceWins g k) : AliceWins g q := by
  let e (a : Fin k) : Fin q := ⟨a.val,Nat.lt_of_lt_of_le a.isLt hq⟩
  have inj : Injection e := fun _ _ h => Fin.ext (congrArg (fun j : Fin q => j.val) h)
  exact lift cond inj (by intro x y c edge h; contradiction) (initialHoles n k) small (.start small)

theorem counterexampleWitness {g : Graph n} (hq : k≤q) (small : AliceWins g k)
    (big : ¬ AliceWins g q) : ∃ (s : Board n k) (d : Nat) (v w : Fin n),
    WinningPath g k (d+1) false s ∧ Proper g s ∧ Holes s (d+1) ∧ Saturated s ∧
    Win g (d+1) false s ∧ s v=none ∧ s w=none ∧ v≠w ∧ Vulnerable g s v ∧ Vulnerable g s w := by
  apply Classical.byContradiction
  intro h
  apply big (paletteTransfer ?_ hq small)
  intro s d path hp holes sat hw v w hv hw' h₁ h₂
  apply Classical.byContradiction
  exact fun ne => h ⟨s,d,v,w,path,hp,holes,sat,hw,hv,hw',ne,h₁,h₂⟩

abbrev Core (a : Fin n) := {v : Fin n // v ≠ a}

def CoreProper (g : Graph n) (a : Fin n) (f : Core a → Fin k) : Prop :=
  ∀ v w, g.adj v.val w.val → f v ≠ f w

/-- Any two proper colorings of the vertex-deleted induced subgraph with the
k named colors give the same partition of that subgraph's vertices. -/
def UniqueCore (g : Graph n) (k : Nat) (a : Fin n) : Prop :=
  ∀ f h : Core a → Fin k, CoreProper g a f → CoreProper g a h →
    ∀ x y, f x=f y ↔ h x=h y

private theorem fixedCore {g : Graph n} {s : Board n k} {a}
    (uniq : UniqueCore g k a) (sat : Saturated s) {f h}
    (hf : Completion g s f) (hh : Completion g s h) {v} (hv : v≠a) : f v=h v := by
  have same (x y : Fin n) (hx : x≠a) (hy : y≠a) : f x=f y ↔ h x=h y :=
    uniq (fun j => f j.val) (fun j => h j.val) (fun i j => hf.1 _ _) (fun i j => hh.1 _ _)
      ⟨x,hx⟩ ⟨y,hy⟩
  obtain ⟨x,hsx⟩ := sat (f v)
  obtain ⟨y,hsy⟩ := sat (h v)
  by_cases hx : x=a
  · by_cases hy : y=a
    · subst x; subst y
      exact Option.some.inj (hsx.symm.trans hsy)
    · have e := (same v y hv hy).mpr (hh.2 y _ hsy).symm
      exact e.trans (hf.2 y _ hsy)
  · have e := (same v x hv hx).mp (hf.2 x _ hsx).symm
    exact ((hh.2 x _ hsx).symm.trans e.symm)

/-- Every still-legal choice on a winning Bob turn occurs in a full completion.
Together with fixed core colors this excludes every vulnerability matching. -/
theorem coreHasNoMatching {g : Graph n} {s : Board n k} {a} (uniq : UniqueCore g k a)
    (sat : Saturated s) (hp : Proper g s) (hw : Win g (d+1) false s) (v : Fin n) :
    ¬ Vulnerable g s v := by
  obtain ⟨f,hf⟩ := winCompletion hp hw
  rintro ⟨m,hm,_⟩
  let i : {c : Fin k // Available g s v c} := ⟨f v,completionAvailable hf v⟩
  let w := m i
  have edge : g.adj v w := (hm i).1
  have legal : Legal g s w (f v) := (hm i).2
  obtain ⟨h,hprime⟩ := winCompletion (properNext g hp legal) (hw.2 w _ legal)
  have hh := completionPrevious legal.1 hprime
  have hit : h w = f v := hprime.2 w _ (by simp [put])
  by_cases hv : v=a
  · have hw' : w≠a := fun h => g.loopless a (by simpa only [hv,h] using edge)
    exact hf.1 v w edge (hit.symm.trans (fixedCore uniq sat hf hh hw').symm)
  · exact hh.1 v w edge ((fixedCore uniq sat hf hh hv).symm.trans hit.symm)

/-- Palette monotonicity holds whenever deleting a single vertex leaves a
unique partition among the core's proper k-colorings. -/
theorem monotoneOfUniqueCore {g : Graph n} {a : Fin n} (uniq : UniqueCore g k a)
    (hq : k≤q) (small : AliceWins g k) : AliceWins g q := by
  apply paletteTransfer _ hq small
  intro s d _ hp _ sat hw v _ _ _ hv _
  exact False.elim (coreHasNoMatching uniq sat hp hw v hv)

/-- A sequence of individually legal moves, without fixing the players' choices. -/
inductive Continuation (g : Graph n) (s : Board n k) : Board n k → Prop
  | start : Continuation g s s
  | step {t v c} : Continuation g s t → Legal g t v c → Continuation g s (put t v c)

private theorem continuationExt {g : Graph n} {s t : Board n k} (h : Continuation g s t) :
    Extends (fun c => c) s t := by
  induction h with
  | start => exact fun _ _ h => h
  | step _ hl ih => exact extNext ih hl.1

private theorem continuationProper {g : Graph n} {s t : Board n k}
    (hs : Proper g s) (h : Continuation g s t) : Proper g t := by
  induction h with
  | start => exact hs
  | step _ hl ih => exact properNext g ih hl

/-- The matching criterion is exact for the existence of some legal sequence
blocking v while leaving v itself uncolored. -/
theorem matchingIffBlocking {g : Graph n} {s : Board n k} (hp : Proper g s)
    {v : Fin n} (hv : s v=none) : Vulnerable g s v ↔
    ∃ t, Continuation g s t ∧ t v=none ∧ ∀ c, ¬ Available g t v c := by
  classical
  constructor
  · rintro ⟨m,helpers,inj⟩
    let A := {c : Fin k // Available g s v c}
    have realize (l : List A) : ∃ t, Continuation g s t ∧
        (∀ a, a∈l → t (m a)=some a.val) ∧
        (∀ w, (∀ a, a∈l → m a≠w) → t w=s w) := by
      induction l with
      | nil => exact ⟨s,.start,by simp,by simp⟩
      | cons a l ih =>
        obtain ⟨t,path,done,same⟩ := ih
        by_cases ha : a∈l
        · refine ⟨t,path,?_,?_⟩
          · intro b hb
            exact done b (by rcases List.mem_cons.mp hb with h|h; exact h ▸ ha; exact h)
          · intro w h
            exact same w (fun b hb => h b (List.mem_cons_of_mem _ hb))
        · have untouched : t (m a)=s (m a) := same _ (fun b hb h =>
            ha ((inj b a h) ▸ hb))
          have legal : Legal g t (m a) a.val := by
            refine ⟨untouched.trans (helpers a).2.1,?_⟩
            intro w edge hw
            by_cases hit : ∃ b, b∈l ∧ m b=w
            · obtain ⟨b,hb,hm⟩ := hit
              have col := done b hb
              rw [hm] at col
              have eq : b=a := Subtype.ext (Option.some.inj (col.symm.trans hw))
              exact ha (eq ▸ hb)
            · have he := same w (fun b hb hm => hit ⟨b,hb,hm⟩)
              exact (helpers a).2.2 w edge (he.symm.trans hw)
          refine ⟨put t (m a) a.val,.step path legal,?_,?_⟩
          · intro b hb
            rcases List.mem_cons.mp hb with e | h
            · subst b; simp [put]
            · have hn : m b≠m a := fun e => ha ((inj b a e) ▸ h)
              simpa [put,hn] using done b h
          · intro w h
            have hn := Ne.symm (h a (by simp))
            simpa [put,hn] using same w (fun b hb => h b (List.mem_cons_of_mem _ hb))
    let choose (c : Fin k) : Option A := if h : Available g s v c then some ⟨c,h⟩ else none
    let all := (List.finRange k).filterMap choose
    have every (a : A) : a ∈ all := by
      apply List.mem_filterMap.mpr
      exact ⟨a.val,List.mem_finRange _,by simp [choose,a.property]; exact Subtype.ext rfl⟩
    obtain ⟨t,path,done,same⟩ := realize all
    refine ⟨t,path,(same v (fun a _ h => g.loopless v (h ▸ (helpers a).1))).trans hv,?_⟩
    intro c available
    have old : Available g s v c := fun w edge eq => available w edge (continuationExt path _ _ eq)
    let a : A := ⟨c,old⟩
    exact available (m a) (helpers a).1 (done a (every a))
  · rintro ⟨t,h,_,blocked⟩
    exact blockedGivesMatching (e := fun c => c) (fun _ _ h => h) (continuationExt h)
      (continuationProper hp h) blocked

end AnchoredPalette
