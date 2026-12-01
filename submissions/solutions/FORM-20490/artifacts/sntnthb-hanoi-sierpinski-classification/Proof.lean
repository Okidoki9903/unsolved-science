/-!
# FORM-20490: Complete Classification of 1-Perfect Codes and Domination Bounds for Hanoi and Sierpiński Graphs

Self-contained pure Lean 4.36.0 core formalization (zero external imports, zero `sorry`,
standard axioms `[propext, Classical.choice, Quot.sound]` only) addressing problems on perfect codes and domination listed in
Andreas M. Hinz, *"Open Problems for Hanoi and Sierpiński Graphs"*,
*Electronic Notes in Discrete Mathematics* 63 (2017), 23–31 (`doi:10.1016/j.endm.2017.10.058`):

1. **Exact 1-Perfect Code Classification for Hanoi Graphs (`exists_perfectCode_hanoi_iff`):**
   For every `1 ≤ p` and `1 ≤ n`, the Hanoi graph `H_p^n` admits a 1-perfect code
   (efficient dominating set) if and only if `p ≤ 3 ∨ n ≤ 2`.
   - Positive cases: `p = 1`, `p = 2` (smallest disc on peg 0), `p = 3` (Cull–Nelson parity code
     proved via unique smallest-disc pair transition), `n = 1` (`K_p`), and `n = 2` (extreme states,
     proved unique for `p ≥ 3`).
   - Impossibility (`no_perfectCode_hanoi_of_ge_four_ge_three`): universal proof for ALL `p ≥ 4` and
     `n ≥ 3` (no computational search needed for `p ≥ 6` or `n ≥ 4`).
2. **Universal 1-Perfect Codes for Sierpiński Graphs (`exists_perfectCode_sierpinski`):**
   Every Sierpiński graph `S_p^n` (`p ≥ 1, n ≥ 1`) admits a 1-perfect code given by an explicit
   block-parsing automaton (`sierCode`), establishing `perfectCode_dichotomy_hanoi_vs_sierpinski` (`4 ≤ p, 3 ≤ n`).
3. **Exact Domination Number of `H_p^2` (`domination_H2_exact`):**
   `γ(H_p^2) = p` for all `p`: the `p` extreme states dominate and every dominating list has
   at least `p` entries.
4. **Sierpiński Domination Lower Bound (`sierpinski_dom_lower_bound`):**
   every dominating list `L` of `S_p^n` (`n ≥ 1`) satisfies `p^n ≤ |L| · (p + 1)`.
5. **Two-Block Dominating Sets & Strict Separation `γ(H_p^n) < γ(S_p^n)`:**
   explicit dominating list `twoBlockDom` of `H_p^n` (`p ≥ 4, n ≥ 3`) of length
   `p^(n-3) · twoBlockF p`, `twoBlockF p = 2⌊p/2⌋² + 2p + 2⌊p/2⌋ + 3(p - 2⌊p/2⌋)p`, giving a
   dominating list of `H_p^n` strictly shorter than every dominating list of `S_p^n` for ALL
   `p ≥ 12, n ≥ 3` (`domination_strict_separation_all_p_ge_twelve`) and for `p ∈ {8, 10}`
   (`domination_strict_separation_p8`, `domination_strict_separation_p10`).

Scope note: the exact value of `γ(H_p^n)` for general `p ≥ 4, n ≥ 3` is NOT determined here.
-/

namespace HanoiSierpinski

/-! ## Section 1.1: Core Graph Definitions and Combinatorial Helpers -/

/-- A vertex (state) of `H_p^n` or `S_p^n` maps each disc `i : Fin n` (`0` = smallest)
    to its peg `Fin p`. -/
abbrev State (p n : Nat) := Fin n → Fin p

/-- Constructive decidable equality on `State p n`. -/
def stateEqb {p n : Nat} (u v : State p n) : Bool :=
  (List.finRange n).all (fun i => u i == v i)

theorem stateEqb_eq_true_iff {p n : Nat} (u v : State p n) :
    stateEqb u v = true ↔ u = v := by
  simp only [stateEqb, List.all_eq_true, List.mem_finRange, beq_iff_eq]
  constructor
  · intro h; funext i; exact h i trivial
  · intro h i _; rw [h]

instance {p n : Nat} : DecidableEq (State p n) := fun u v =>
  if h : stateEqb u v = true then isTrue ((stateEqb_eq_true_iff u v).mp h)
  else isFalse (fun heq => h ((stateEqb_eq_true_iff u v).mpr heq))

/-- Adjacency in the Hanoi graph `H_p^n`: a legal single-disc move of disc `d`. -/
def HanoiAdj {p n : Nat} (u v : State p n) : Prop :=
  ∃ d : Fin n,
    u d ≠ v d ∧
    (∀ i : Fin n, i ≠ d → u i = v i) ∧
    (∀ j : Fin n, j.val < d.val → u j ≠ u d ∧ u j ≠ v d)

/-- Adjacency in the Sierpiński graph `S_p^n`. -/
def SierpinskiAdj {p n : Nat} (u v : State p n) : Prop :=
  ∃ h : Fin n,
    u h ≠ v h ∧
    (∀ i : Fin n, h.val < i.val → u i = v i) ∧
    (∀ j : Fin n, j.val < h.val → u j = v h ∧ v j = u h)

/-- Closed neighborhood relation in a graph `Adj`. -/
def ClosedNb {α : Type} (Adj : α → α → Prop) (u v : α) : Prop :=
  u = v ∨ Adj u v

/-- Predicate dominating set. -/
def IsDominatingSet {α : Type} (Adj : α → α → Prop) (D : α → Prop) : Prop :=
  ∀ v, ∃ c, D c ∧ ClosedNb Adj c v

/-- Finite list dominating set. -/
def IsDomList {α : Type} (Adj : α → α → Prop) (L : List α) : Prop :=
  ∀ v, ∃ c ∈ L, ClosedNb Adj c v

/-- 1-perfect code (efficient dominating set): closed neighborhoods of `C` partition the graph. -/
def IsPerfectCode {α : Type} (Adj : α → α → Prop) (C : α → Prop) : Prop :=
  ∀ v, (∃ c, C c ∧ ClosedNb Adj c v) ∧
       (∀ c₁ c₂, C c₁ → ClosedNb Adj c₁ v → C c₂ → ClosedNb Adj c₂ v → c₁ = c₂)

theorem hanoiAdj_symm {p n : Nat} {u v : State p n} (h : HanoiAdj u v) : HanoiAdj v u := by
  obtain ⟨d, hne, heq, htop⟩ := h
  refine ⟨d, hne.symm, fun i hi => (heq i hi).symm, fun j hj => ?_⟩
  have hij : j ≠ d := fun hjd => by rw [hjd] at hj; exact Nat.lt_irrefl _ hj
  rw [← heq j hij]
  exact ⟨(htop j hj).2, (htop j hj).1⟩

theorem hanoiAdj_irrefl {p n : Nat} (u : State p n) : ¬ HanoiAdj u u := by
  rintro ⟨d, hne, _⟩
  exact hne rfl

theorem sierpinskiAdj_symm {p n : Nat} {u v : State p n} (h : SierpinskiAdj u v) :
    SierpinskiAdj v u := by
  obtain ⟨k, hne, hout, hin⟩ := h
  refine ⟨k, hne.symm, fun i hi => (hout i hi).symm, fun j hj => ⟨(hin j hj).2, (hin j hj).1⟩⟩

theorem sierpinskiAdj_irrefl {p n : Nat} (u : State p n) : ¬ SierpinskiAdj u u := by
  rintro ⟨k, hne, _⟩
  exact hne rfl

theorem closedNb_refl {α : Type} (Adj : α → α → Prop) (u : α) : ClosedNb Adj u u :=
  Or.inl rfl

theorem closedNb_symm {α : Type} {Adj : α → α → Prop}
    (hsym : ∀ {x y}, Adj x y → Adj y x) {u v : α} (h : ClosedNb Adj u v) : ClosedNb Adj v u :=
  match h with
  | Or.inl heq => Or.inl heq.symm
  | Or.inr hadj => Or.inr (hsym hadj)

/-- Replace disc `d`'s peg in state `v` with `b`. -/
def setDisc {p n : Nat} (v : State p n) (d : Fin n) (b : Fin p) : State p n :=
  fun i => if i = d then b else v i

theorem setDisc_self {p n : Nat} (v : State p n) (d : Fin n) (b : Fin p) :
    setDisc v d b d = b := by
  simp [setDisc]

theorem setDisc_ne {p n : Nat} (v : State p n) {d i : Fin n} (hi : i ≠ d) (b : Fin p) :
    setDisc v d b i = v i := by
  simp [setDisc, hi]

theorem hanoiAdj_setDisc {p n : Nat} {v : State p n} {d : Fin n} {b : Fin p}
    (hne : v d ≠ b) (htop : ∀ j : Fin n, j.val < d.val → v j ≠ v d ∧ v j ≠ b) :
    HanoiAdj v (setDisc v d b) := by
  refine ⟨d, ?_, ?_, ?_⟩
  · simpa [setDisc] using hne
  · intro i hi; simp [setDisc, hi]
  · intro j hj; simpa [setDisc] using htop j hj

theorem closedNb_setDisc {p n : Nat} (v : State p n) {d : Fin n} {b : Fin p}
    (htop : ∀ j : Fin n, j.val < d.val → v j ≠ v d ∧ v j ≠ b) :
    ClosedNb (HanoiAdj (p := p) (n := n)) v (setDisc v d b) := by
  by_cases h : v d = b
  · left
    funext i
    by_cases hi : i = d
    · subst hi; simp [setDisc, h]
    · simp [setDisc, hi]
  · right; exact hanoiAdj_setDisc h htop

/-- Isolation Lemma: if all discs `≥ k` sit on peg `z` and some disc `< k` also sits on `z`,
    no legal Hanoi move can move any disc `≥ k`. -/
theorem hanoiAdj_tail_preserved {p n k : Nat} {u v : State p n} {z : Fin p}
    (htail : ∀ i : Fin n, k ≤ i.val → v i = z)
    (hblock : ∃ j : Fin n, j.val < k ∧ v j = z)
    (hclosed : ClosedNb (HanoiAdj (p := p) (n := n)) u v) :
    ∀ i : Fin n, k ≤ i.val → u i = z := by
  intro i hi
  cases hclosed with
  | inl heq => rw [heq]; exact htail i hi
  | inr hadj =>
      obtain ⟨d, _, heq, htop⟩ := hadj
      by_cases hid : i = d
      · subst hid
        obtain ⟨j, hjlt, hjz⟩ := hblock
        have hjd : j.val < i.val := Nat.lt_of_lt_of_le hjlt hi
        have hne := (htop j hjd).2
        have heq_j : u j = v j := heq j (fun he => by rw [he] at hjd; exact Nat.lt_irrefl _ hjd)
        rw [heq_j, hjz, htail i hi] at hne
        exact absurd rfl hne
      · rw [heq i hid]; exact htail i hi

/-- List of all `p ^ n` states in `Fin n → Fin p`, indexed with disc `0` = head. -/
def prependState {p n : Nat} (a : Fin p) (v : State p n) : State p (n + 1) :=
  fun i => Fin.cases a v i

theorem prependState_zero {p n : Nat} (a : Fin p) (v : State p n) :
    prependState a v ⟨0, Nat.zero_lt_succ n⟩ = a := rfl

theorem prependState_succ {p n : Nat} (a : Fin p) (v : State p n) (i : Fin n) :
    prependState a v i.succ = v i := rfl

theorem prependState_inj {p n : Nat} {a₁ a₂ : Fin p} {v₁ v₂ : State p n}
    (h : prependState a₁ v₁ = prependState a₂ v₂) : a₁ = a₂ ∧ v₁ = v₂ := by
  constructor
  · have := congrFun h ⟨0, Nat.zero_lt_succ n⟩
    simpa [prependState] using this
  · funext i
    have := congrFun h i.succ
    simpa [prependState] using this

def allStates (p : Nat) : (n : Nat) → List (State p n)
  | 0 => [Fin.elim0]
  | n + 1 => (List.finRange p).flatMap (fun a => (allStates p n).map (prependState a))

theorem allStates_complete {p : Nat} : ∀ (n : Nat) (v : State p n), v ∈ allStates p n
  | 0, v => by
      simp only [allStates, List.mem_singleton]
      funext i; exact Fin.elim0 i
  | n + 1, v => by
      simp only [allStates, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
      refine ⟨v ⟨0, Nat.zero_lt_succ n⟩, fun i => v i.succ, allStates_complete n _, ?_⟩
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ j => rfl

theorem nodup_map_inj {α β : Type} (f : α → β) (hf : ∀ x y, f x = f y → x = y)
    {l : List α} (hl : l.Nodup) : (l.map f).Nodup := by
  induction hl with
  | nil => exact List.nodup_nil
  | @cons x xs hnx hxs ih =>
      simp only [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih⟩
      intro hmem
      obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hmem
      have heq := hf y x hyx
      subst heq
      exact hnx y hy rfl

theorem nodup_flatMap_disj {α β : Type} {l : List α} (hl : l.Nodup) (f : α → List β)
    (hf : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a₁ a₂ b, a₁ ∈ l → a₂ ∈ l → b ∈ f a₁ → b ∈ f a₂ → a₁ = a₂) :
    (l.flatMap f).Nodup := by
  induction hl with
  | nil => exact List.nodup_nil
  | @cons a as hna has ih =>
      simp only [List.flatMap_cons]
      refine List.nodup_append.mpr ⟨hf a (List.mem_cons_self ..), ?_, ?_⟩
      · exact ih (fun x hx => hf x (List.mem_cons_of_mem _ hx))
          (fun a₁ a₂ b h1 h2 hb1 hb2 =>
            hdisj a₁ a₂ b (List.mem_cons_of_mem _ h1) (List.mem_cons_of_mem _ h2) hb1 hb2)
      · intro b hb1 c hc2 heq
        subst heq
        obtain ⟨a₂, ha₂, hba₂⟩ := List.mem_flatMap.mp hc2
        have haeq := hdisj a a₂ b (List.mem_cons_self ..) (List.mem_cons_of_mem _ ha₂) hb1 hba₂
        exact hna a₂ ha₂ haeq

theorem allStates_nodup {p : Nat} : ∀ (n : Nat), (allStates p n).Nodup
  | 0 => by simp [allStates]
  | n + 1 => by
      simp only [allStates]
      refine nodup_flatMap_disj (List.nodup_finRange p) _ ?_ ?_
      · intro a _
        exact nodup_map_inj (prependState a) (fun _ _ h => (prependState_inj h).2) (allStates_nodup n)
      · intro a₁ a₂ b _ _ hb₁ hb₂
        obtain ⟨v₁, _, hv₁⟩ := List.mem_map.mp hb₁
        obtain ⟨v₂, _, hv₂⟩ := List.mem_map.mp hb₂
        exact (prependState_inj (hv₁.trans hv₂.symm)).1

theorem length_flatMap_const {α β : Type} (l : List α) (f : α → List β) (k : Nat)
    (hk : ∀ a ∈ l, (f a).length = k) : (l.flatMap f).length = l.length * k := by
  induction l with
  | nil => simp
  | cons a as ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      rw [hk a (List.mem_cons_self ..), ih (fun x hx => hk x (List.mem_cons_of_mem _ hx))]
      omega

theorem allStates_length {p : Nat} : ∀ (n : Nat), (allStates p n).length = p ^ n
  | 0 => by simp [allStates]
  | n + 1 => by
      simp only [allStates]
      rw [length_flatMap_const _ _ (p ^ n)]
      · rw [List.length_finRange, Nat.pow_succ, Nat.mul_comm]
      · intro a _
        rw [List.length_map, allStates_length n]

/-! ## General Counting and Pigeonhole Covering Lemmas -/

theorem mem_erase_of_ne {β : Type} [DecidableEq β] {x y : β} {l : List β}
    (hx : x ∈ l) (hne : x ≠ y) : x ∈ l.erase y := by
  induction l with
  | nil => cases hx
  | cons z zs ih =>
      simp only [List.erase_cons]
      by_cases hzy : z == y
      · simp only [hzy, ↓reduceIte]
        have hzeq : z = y := beq_iff_eq.mp hzy
        cases List.mem_cons.mp hx with
        | inl hxz => exact absurd (hxz.trans hzeq) hne
        | inr hxzs => exact hxzs
      · simp only [hzy, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
        cases List.mem_cons.mp hx with
        | inl hxz => exact Or.inl hxz
        | inr hxzs => exact Or.inr (ih hxzs)

theorem erase_length_of_mem {β : Type} [DecidableEq β] {x : β} {l : List β} (hx : x ∈ l) :
    (l.erase x).length + 1 = l.length := by
  induction l with
  | nil => cases hx
  | cons z zs ih =>
      simp only [List.erase_cons]
      by_cases hzx : z == x
      · simp [hzx]
      · simp only [hzx, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        have hzx' : z ≠ x := fun h => hzx (beq_iff_eq.mpr h)
        cases List.mem_cons.mp hx with
        | inl hxz => exact absurd hxz.symm hzx'
        | inr hxzs => have := ih hxzs; omega

theorem nodup_erase_of_nodup {β : Type} [DecidableEq β] {x : β} {l : List β}
    (hnd : l.Nodup) : (l.erase x).Nodup := by
  induction l with
  | nil => simp
  | cons z zs ih =>
      simp only [List.erase_cons]
      have hcons := List.nodup_cons.mp hnd
      by_cases hzx : z == x
      · simp [hzx, hcons.2]
      · simp only [hzx, Bool.false_eq_true, ↓reduceIte, List.nodup_cons]
        refine ⟨fun hm => hcons.1 (List.mem_of_mem_erase hm), ih hcons.2⟩

theorem nodup_length_le_of_subset {β : Type} [DecidableEq β] :
    ∀ (u v : List β), u.Nodup → (∀ x ∈ u, x ∈ v) → u.length ≤ v.length
  | [], _, _, _ => Nat.zero_le _
  | a :: as, v, hnd, hsub => by
      have hcons := List.nodup_cons.mp hnd
      have hav : a ∈ v := hsub a (List.mem_cons_self ..)
      have has_sub : ∀ x ∈ as, x ∈ v.erase a := fun x hx =>
        mem_erase_of_ne (hsub x (List.mem_cons_of_mem _ hx)) (fun heq => hcons.1 (heq ▸ hx))
      have ih := nodup_length_le_of_subset as (v.erase a) hcons.2 has_sub
      have her := erase_length_of_mem hav
      simp only [List.length_cons]
      omega

theorem nodup_length_lt_of_strict_subset {β : Type} [DecidableEq β]
    {u v : List β} (hnd : u.Nodup) (hsub : ∀ x ∈ u, x ∈ v) {y : β} (hyv : y ∈ v) (hyu : y ∉ u) :
    u.length + 1 ≤ v.length := by
  have hnd' : (y :: u).Nodup := List.nodup_cons.mpr ⟨hyu, hnd⟩
  have hsub' : ∀ x ∈ (y :: u), x ∈ v := fun x hx =>
    match List.mem_cons.mp hx with
    | Or.inl hxy => hxy ▸ hyv
    | Or.inr hxu => hsub x hxu
  exact nodup_length_le_of_subset (y :: u) v hnd' hsub'

/-- Pigeonhole on `Fin p`: any list shorter than `p` misses at least one element of `Fin p`. -/
theorem exists_not_mem_of_length_lt {p : Nat} (l : List (Fin p)) (hl : l.length < p) :
    ∃ x : Fin p, x ∉ l := by
  apply Classical.byContradiction
  intro hno
  have hall : ∀ x ∈ List.finRange p, x ∈ l := fun x _ =>
    Classical.byContradiction (fun hnx => hno ⟨x, hnx⟩)
  have hle := nodup_length_le_of_subset (List.finRange p) l (List.nodup_finRange p) hall
  rw [List.length_finRange] at hle
  omega

theorem mem_erase_append_both {β : Type} [DecidableEq β]
    (l₁ l₂ : List β) {x : β} (h1 : x ∈ l₁) (h2 : x ∈ l₂) :
    x ∈ (l₁ ++ l₂).erase x := by
  induction l₁ with
  | nil => cases h1
  | cons z zs ih =>
      simp only [List.cons_append, List.erase_cons]
      by_cases hzx : z == x
      · simp only [hzx, ↓reduceIte, List.mem_append]; exact Or.inr h2
      · simp only [hzx, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
        have hzne : z ≠ x := fun h => hzx (beq_iff_eq.mpr h)
        cases List.mem_cons.mp h1 with
        | inl hxz => exact absurd hxz.symm hzne
        | inr hxzs => exact Or.inr (ih hxzs)

theorem mem_erase_append_right_erase {β : Type} [DecidableEq β]
    (l₁ l₂ : List β) {x : β} (h2 : x ∈ l₂.erase x) :
    x ∈ (l₁ ++ l₂).erase x := by
  induction l₁ with
  | nil => exact h2
  | cons z zs ih =>
      simp only [List.cons_append, List.erase_cons]
      by_cases hzx : z == x
      · simp only [hzx, ↓reduceIte, List.mem_append]; exact Or.inr (List.mem_of_mem_erase h2)
      · simp only [hzx, Bool.false_eq_true, ↓reduceIte, List.mem_cons]; exact Or.inr ih

theorem sum_map_le_mul {α : Type} (l : List α) (f : α → Nat) (B : Nat)
    (hB : ∀ c ∈ l, f c ≤ B) : (l.map f).sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have ha := hB a (List.mem_cons_self ..)
      have hrest := ih (fun c hc => hB c (List.mem_cons_of_mem _ hc))
      omega

theorem card_le_of_cover {α β : Type} [DecidableEq β]
    (U : List β) (hU : U.Nodup) (L : List α) (nb : α → List β)
    (hcov : ∀ v ∈ U, ∃ c ∈ L, v ∈ nb c) (B : Nat) (hB : ∀ c ∈ L, (nb c).length ≤ B) :
    U.length ≤ L.length * B := by
  have hsub : ∀ v ∈ U, v ∈ L.flatMap nb := fun v hv => by
    obtain ⟨c, hcL, hvc⟩ := hcov v hv
    exact List.mem_flatMap.mpr ⟨c, hcL, hvc⟩
  have h1 := nodup_length_le_of_subset U (L.flatMap nb) hU hsub
  have h2 : (L.flatMap nb).length = (L.map (fun c => (nb c).length)).sum := by
    rw [List.length_flatMap]
  have h3 := sum_map_le_mul L (fun c => (nb c).length) B hB
  omega

/-- Strict sphere-packing bound: if some `v₀ ∈ U` is covered by two distinct elements of `L`,
    `U.length + 1 ≤ L.length * B`. -/
theorem card_lt_of_double_cover {α β : Type} [DecidableEq α] [DecidableEq β]
    (U : List β) (hU : U.Nodup) (L : List α) (hL : L.Nodup) (nb : α → List β)
    (hcov : ∀ v ∈ U, ∃ c ∈ L, v ∈ nb c)
    (v₀ : β) (_hv₀ : v₀ ∈ U) (c₁ c₂ : α) (hc₁ : c₁ ∈ L) (hc₂ : c₂ ∈ L) (hne : c₁ ≠ c₂)
    (hv1 : v₀ ∈ nb c₁) (hv2 : v₀ ∈ nb c₂) (B : Nat) (hB : ∀ c ∈ L, (nb c).length ≤ B) :
    U.length + 1 ≤ L.length * B := by
  have htwice : ∀ x ∈ U, x ∈ (L.flatMap nb).erase v₀ := by
    intro x hx
    by_cases hxv : x = v₀
    · subst hxv
      clear hx hU hcov _hv₀ B hB
      induction L with
      | nil => cases hc₁
      | cons a as ih =>
          simp only [List.flatMap_cons]
          have hcons := List.nodup_cons.mp hL
          by_cases ha1 : a = c₁
          · subst ha1
            have hc2_as : c₂ ∈ as := (List.mem_cons.mp hc₂).resolve_left hne.symm
            exact mem_erase_append_both (nb a) (as.flatMap nb) hv1
              (List.mem_flatMap.mpr ⟨c₂, hc2_as, hv2⟩)
          · by_cases ha2 : a = c₂
            · subst ha2
              have hc1_as : c₁ ∈ as := (List.mem_cons.mp hc₁).resolve_left hne
              exact mem_erase_append_both (nb a) (as.flatMap nb) hv2
                (List.mem_flatMap.mpr ⟨c₁, hc1_as, hv1⟩)
            · have hc1_as : c₁ ∈ as := (List.mem_cons.mp hc₁).resolve_left (fun e => ha1 e.symm)
              have hc2_as : c₂ ∈ as := (List.mem_cons.mp hc₂).resolve_left (fun e => ha2 e.symm)
              exact mem_erase_append_right_erase (nb a) (as.flatMap nb) (ih hcons.2 hc1_as hc2_as)
    · obtain ⟨c, hcL, hxc⟩ := hcov x hx
      exact mem_erase_of_ne (List.mem_flatMap.mpr ⟨c, hcL, hxc⟩) hxv
  have hv_flat : v₀ ∈ L.flatMap nb := List.mem_flatMap.mpr ⟨c₁, hc₁, hv1⟩
  have h1 := nodup_length_le_of_subset U ((L.flatMap nb).erase v₀) hU htwice
  have her := erase_length_of_mem hv_flat
  have h2 : (L.flatMap nb).length = (L.map (fun c => (nb c).length)).sum := by
    rw [List.length_flatMap]
  have h3 := sum_map_le_mul L (fun c => (nb c).length) B hB
  omega


/-! ## Section 1.2: Positive 1-Perfect Codes in `H_p^n` for `p ≤ 3 ∨ n ≤ 2` -/

/-- `H_1^n`: single vertex, trivial 1-perfect code. -/
theorem hanoi_perfectCode_p1 (n : Nat) :
    ∃ C : State 1 n → Prop, IsPerfectCode (HanoiAdj (p := 1) (n := n)) C := by
  refine ⟨fun _ => True, fun v => ⟨⟨v, trivial, closedNb_refl _ _⟩, fun c₁ c₂ _ _ _ _ => ?_⟩⟩
  funext i; exact Fin.eq_of_val_eq (by omega)

/-- `H_2^n` (`n ≥ 1`): states with smallest disc `0` on peg `0` form a 1-perfect code. -/
theorem hanoi_perfectCode_p2 {n : Nat} (hn : 1 ≤ n) :
    ∃ C : State 2 n → Prop, IsPerfectCode (HanoiAdj (p := 2) (n := n)) C := by
  let d0 : Fin n := ⟨0, hn⟩
  let z0 : Fin 2 := ⟨0, by omega⟩
  let z1 : Fin 2 := ⟨1, by omega⟩
  let C : State 2 n → Prop := fun v => v d0 = z0
  refine ⟨C, fun v => ⟨?_, ?_⟩⟩
  · by_cases hv : v d0 = z0
    · exact ⟨v, hv, closedNb_refl _ _⟩
    · refine ⟨setDisc v d0 z0, setDisc_self v d0 z0, Or.inr (hanoiAdj_symm ?_)⟩
      exact hanoiAdj_setDisc hv (fun j hj => absurd hj (Nat.not_lt_zero _))
  · intro c₁ c₂ hc1 h1 hc2 h2
    -- In `H_2^n`, only disc 0 can ever move because `Fin 2` has only 2 values
    have only_d0 : ∀ {x y : State 2 n}, ClosedNb HanoiAdj x y → ∀ i : Fin n, i ≠ d0 → x i = y i := by
      intro x y hxy i hi
      cases hxy with
      | inl heq => rw [heq]
      | inr hadj =>
          obtain ⟨d, hdne, heq, htop⟩ := hadj
          by_cases hd0 : d = d0
          · subst hd0; exact heq i hi
          · have h0lt : d0.val < d.val := Nat.pos_of_ne_zero (fun hz => hd0 (Fin.ext hz))
            have hnt := htop d0 h0lt
            have hx0 : (x d0).val < 2 := (x d0).isLt
            have hxd : (x d).val < 2 := (x d).isLt
            have hyd : (y d).val < 2 := (y d).isLt
            exfalso
            have h1' : (x d0).val ≠ (x d).val := fun e => hnt.1 (Fin.eq_of_val_eq e)
            have h2' : (x d0).val ≠ (y d).val := fun e => hnt.2 (Fin.eq_of_val_eq e)
            have h3' : (x d).val ≠ (y d).val := fun e => hdne (Fin.eq_of_val_eq e)
            omega
    funext i
    by_cases hi : i = d0
    · subst hi; exact hc1.trans hc2.symm
    · exact (only_d0 h1 i hi).trans (only_d0 h2 i hi).symm

/-- Prefix parity of occurrences of peg `k : Fin 3` among discs `0 .. m - 1`. -/
def parityPrefix {n : Nat} (k : Fin 3) (v : State 3 n) : (m : Nat) → m ≤ n → Bool
  | 0, _ => false
  | m + 1, hm =>
      let prev := parityPrefix k v m (Nat.le_of_lt hm)
      if v ⟨m, hm⟩ = k then !prev else prev

def parity3 {n : Nat} (k : Fin 3) (v : State 3 n) : Bool :=
  parityPrefix k v n (Nat.le_refl n)

theorem parityPrefix_congr {n : Nat} (k : Fin 3) (u v : State 3 n) (m : Nat) (hm : m ≤ n)
    (h : ∀ j : Fin n, j.val < m → u j = v j) :
    parityPrefix k u m hm = parityPrefix k v m hm := by
  induction m with
  | zero => rfl
  | succ m ih =>
      simp only [parityPrefix]
      rw [ih (Nat.le_of_lt hm) (fun j hj => h j (Nat.lt_succ_of_lt hj))]
      rw [h ⟨m, hm⟩ (Nat.lt_succ_self m)]

theorem parityPrefix_setDisc_same {n : Nat} (k : Fin 3) (v : State 3 n) (d : Fin n) (b : Fin 3)
    (hk1 : k ≠ v d) (hk2 : k ≠ b) :
    ∀ m (hm : m ≤ n), parityPrefix k (setDisc v d b) m hm = parityPrefix k v m hm := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
      intro hm
      simp only [parityPrefix]
      rw [ih (Nat.le_of_lt hm)]
      by_cases hmd : ⟨m, hm⟩ = d
      · have hne1 : setDisc v d b ⟨m, hm⟩ ≠ k := by
          rw [hmd, setDisc_self]; exact hk2.symm
        have hne2 : v ⟨m, hm⟩ ≠ k := by
          rw [hmd]; exact hk1.symm
        simp [hne1, hne2]
      · rw [setDisc_ne v hmd b]

theorem parityPrefix_setDisc_diff {n : Nat} (k : Fin 3) (v : State 3 n) (d : Fin n) (b : Fin 3)
    (hvb : v d ≠ b) (hk : k = v d ∨ k = b) :
    ∀ m (hm : m ≤ n),
      parityPrefix k (setDisc v d b) m hm =
        if d.val < m then !(parityPrefix k v m hm) else parityPrefix k v m hm := by
  intro m
  induction m with
  | zero => intro _; simp [parityPrefix]
  | succ m ih =>
      intro hm
      simp only [parityPrefix]
      have ih' := ih (Nat.le_of_lt hm)
      by_cases hmd : ⟨m, hm⟩ = d
      · have hd_eq : d.val = m := by rw [← hmd]
        have hnlt : ¬ d.val < m := by omega
        have hlt : d.val < m + 1 := by omega
        simp only [hnlt, ↓reduceIte] at ih'
        simp only [hlt, ↓reduceIte, ih']
        rw [hmd, setDisc_self]
        cases hk with
        | inl hkd =>
            have hkb : b ≠ k := by rw [hkd]; exact hvb.symm
            simp [hkd.symm, hkb]
        | inr hkb =>
            have hkd : v d ≠ k := by rw [hkb]; exact hvb
            simp [hkb.symm, hkd]
      · have hne_val : d.val ≠ m := fun e => hmd (Fin.eq_of_val_eq e.symm)
        have hlt_iff : d.val < m + 1 ↔ d.val < m := by omega
        rw [setDisc_ne v hmd b, ih']
        by_cases hlt : d.val < m
        · have hlt' : d.val < m + 1 := hlt_iff.mpr hlt
          simp only [hlt, hlt', ↓reduceIte]
          by_cases hvk : v ⟨m, hm⟩ = k <;> simp [hvk]
        · have hlt' : ¬ d.val < m + 1 := fun h => hlt (hlt_iff.mp h)
          simp [hlt, hlt']

theorem exists_of_parityPrefix_true {n : Nat} (k : Fin 3) (v : State 3 n) :
    ∀ m (hm : m ≤ n), parityPrefix k v m hm = true → ∃ i : Fin n, i.val < m ∧ v i = k := by
  intro m
  induction m with
  | zero => intro _ h; cases h
  | succ m ih =>
      intro hm htrue
      simp only [parityPrefix] at htrue
      by_cases hcur : v ⟨m, hm⟩ = k
      · exact ⟨⟨m, hm⟩, Nat.lt_succ_self m, hcur⟩
      · simp only [hcur, ↓reduceIte] at htrue
        obtain ⟨i, hi, hiv⟩ := ih (Nat.le_of_lt hm) htrue
        exact ⟨i, Nat.lt_succ_of_lt hi, hiv⟩

/-- Minimum disc on pegs `a` or `b`. -/
theorem min_disc_on_pair {n : Nat} (a b : Fin 3) (v : State 3 n)
    (hex : ∃ i : Fin n, v i = a ∨ v i = b) :
    ∃ d : Fin n, (v d = a ∨ v d = b) ∧ ∀ j : Fin n, j.val < d.val → v j ≠ a ∧ v j ≠ b := by
  have aux : ∀ k : Nat, (∃ i : Fin n, i.val < k ∧ (v i = a ∨ v i = b)) →
      ∃ d : Fin n, (v d = a ∨ v d = b) ∧ ∀ j : Fin n, j.val < d.val → v j ≠ a ∧ v j ≠ b := by
    intro k
    induction k with
    | zero => intro ⟨i, hi, _⟩; exact absurd hi (Nat.not_lt_zero _)
    | succ k ih =>
        intro hk
        by_cases hprev : ∃ i : Fin n, i.val < k ∧ (v i = a ∨ v i = b)
        · exact ih hprev
        · obtain ⟨i, hik, hiv⟩ := hk
          have hieq : i.val = k := by
            by_cases h : i.val < k
            · exact absurd ⟨i, h, hiv⟩ hprev
            · omega
          refine ⟨i, hiv, fun j hj => ?_⟩
          have hjk : j.val < k := by omega
          constructor <;> intro heq
          · exact hprev ⟨j, hjk, Or.inl heq⟩
          · exact hprev ⟨j, hjk, Or.inr heq⟩
  obtain ⟨i, hi⟩ := hex
  exact aux n ⟨i, i.isLt, hi⟩

/-- Cull–Nelson 1-perfect code for `H_3^n`: even parity on pegs `1` and `2`. -/
def hanoiCode3 {n : Nat} (v : State 3 n) : Prop :=
  parity3 ⟨1, by omega⟩ v = false ∧ parity3 ⟨2, by omega⟩ v = false

theorem hanoi_perfectCode_p3 (n : Nat) :
    ∃ C : State 3 n → Prop, IsPerfectCode (HanoiAdj (p := 3) (n := n)) C := by
  let p0 : Fin 3 := ⟨0, by omega⟩
  let p1 : Fin 3 := ⟨1, by omega⟩
  let p2 : Fin 3 := ⟨2, by omega⟩
  have fin3_pair : ∀ x₁ y₁ x₂ y₂ : Fin 3, x₁ ≠ y₁ → x₂ ≠ y₂ →
      ((x₁ = p1 ∨ y₁ = p1) ↔ (x₂ = p1 ∨ y₂ = p1)) →
      ((x₁ = p2 ∨ y₁ = p2) ↔ (x₂ = p2 ∨ y₂ = p2)) →
      (x₁ = x₂ ∧ y₁ = y₂) ∨ (x₁ = y₂ ∧ y₁ = x₂) := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ hne1 hne2 hb1 hb2
    have h1 : (a = 1 ∨ b = 1) ↔ (c = 1 ∨ d = 1) := by
      simpa [Fin.ext_iff, p1] using hb1
    have h2 : (a = 2 ∨ b = 2) ↔ (c = 2 ∨ d = 2) := by
      simpa [Fin.ext_iff, p2] using hb2
    have hne1' : a ≠ b := fun e => hne1 (Fin.eq_of_val_eq e)
    have hne2' : c ≠ d := fun e => hne2 (Fin.eq_of_val_eq e)
    simp only [Fin.ext_iff]
    omega
  refine ⟨hanoiCode3, fun v => ⟨?_, ?_⟩⟩
  · -- Existence of codeword in closed neighborhood of `v`
    cases h1 : parity3 p1 v <;> cases h2 : parity3 p2 v
    · exact ⟨v, ⟨h1, h2⟩, closedNb_refl _ _⟩
    · -- (false, true): move smallest disc on `{p0, p2}`
      obtain ⟨i, _, hi2⟩ := exists_of_parityPrefix_true p2 v n (Nat.le_refl n) h2
      obtain ⟨d, hd, hmin⟩ := min_disc_on_pair p0 p2 v ⟨i, Or.inr hi2⟩
      let target := if v d = p0 then p2 else p0
      have hne : v d ≠ target := by
        cases hd with
        | inl h => simp [target, h]; decide
        | inr h => simp [target, h]; decide
      have hadj : HanoiAdj v (setDisc v d target) := hanoiAdj_setDisc hne (fun j hj => by
        have hm := hmin j hj
        cases hd with
        | inl h => simp [target, h]; exact ⟨hm.1, hm.2⟩
        | inr h => simp [target, h]; exact ⟨hm.2, hm.1⟩)
      have hc1 : parity3 p1 (setDisc v d target) = false := by
        unfold parity3
        have hk1 : p1 ≠ v d := by
          cases hd with
          | inl h => rw [h]; decide
          | inr h => rw [h]; decide
        have hk2 : p1 ≠ target := by
          cases hd with
          | inl h => simp [target, h]; decide
          | inr h => simp [target, h]; decide
        rw [parityPrefix_setDisc_same p1 v d target hk1 hk2 n (Nat.le_refl n)]
        exact h1
      have hc2 : parity3 p2 (setDisc v d target) = false := by
        unfold parity3
        have hk : p2 = v d ∨ p2 = target := by
          cases hd with
          | inl h => right; simp [target, h]
          | inr h => left; exact h.symm
        rw [parityPrefix_setDisc_diff p2 v d target hne hk n (Nat.le_refl n)]
        simp [d.isLt, parity3] at *
        exact h2
      exact ⟨setDisc v d target, ⟨hc1, hc2⟩, Or.inr (hanoiAdj_symm hadj)⟩
    · -- (true, false): move smallest disc on `{p0, p1}`
      obtain ⟨i, _, hi1⟩ := exists_of_parityPrefix_true p1 v n (Nat.le_refl n) h1
      obtain ⟨d, hd, hmin⟩ := min_disc_on_pair p0 p1 v ⟨i, Or.inr hi1⟩
      let target := if v d = p0 then p1 else p0
      have hne : v d ≠ target := by
        cases hd with
        | inl h => simp [target, h]; decide
        | inr h => simp [target, h]; decide
      have hadj : HanoiAdj v (setDisc v d target) := hanoiAdj_setDisc hne (fun j hj => by
        have hm := hmin j hj
        cases hd with
        | inl h => simp [target, h]; exact ⟨hm.1, hm.2⟩
        | inr h => simp [target, h]; exact ⟨hm.2, hm.1⟩)
      have hc1 : parity3 p1 (setDisc v d target) = false := by
        unfold parity3
        have hk : p1 = v d ∨ p1 = target := by
          cases hd with
          | inl h => right; simp [target, h]
          | inr h => left; exact h.symm
        rw [parityPrefix_setDisc_diff p1 v d target hne hk n (Nat.le_refl n)]
        simp [d.isLt, parity3] at *
        exact h1
      have hc2 : parity3 p2 (setDisc v d target) = false := by
        unfold parity3
        have hk1 : p2 ≠ v d := by
          cases hd with
          | inl h => rw [h]; decide
          | inr h => rw [h]; decide
        have hk2 : p2 ≠ target := by
          cases hd with
          | inl h => simp [target, h]; decide
          | inr h => simp [target, h]; decide
        rw [parityPrefix_setDisc_same p2 v d target hk1 hk2 n (Nat.le_refl n)]
        exact h2
      exact ⟨setDisc v d target, ⟨hc1, hc2⟩, Or.inr (hanoiAdj_symm hadj)⟩
    · -- (true, true): move smallest disc on `{p1, p2}`
      obtain ⟨i, _, hi1⟩ := exists_of_parityPrefix_true p1 v n (Nat.le_refl n) h1
      obtain ⟨d, hd, hmin⟩ := min_disc_on_pair p1 p2 v ⟨i, Or.inl hi1⟩
      let target := if v d = p1 then p2 else p1
      have hne : v d ≠ target := by
        cases hd with
        | inl h => simp only [target, h, ↓reduceIte]; decide
        | inr h =>
            have hne12 : p2 ≠ p1 := by decide
            simp only [target, h, hne12, ↓reduceIte]; decide
      have hadj : HanoiAdj v (setDisc v d target) := hanoiAdj_setDisc hne (fun j hj => by
        have hm := hmin j hj
        cases hd with
        | inl h => simp only [target, h, ↓reduceIte]; exact ⟨hm.1, hm.2⟩
        | inr h =>
            have hne12 : p2 ≠ p1 := by decide
            simp only [target, h, hne12, ↓reduceIte]; exact ⟨hm.2, hm.1⟩)
      have hc1 : parity3 p1 (setDisc v d target) = false := by
        unfold parity3
        have hk : p1 = v d ∨ p1 = target := by
          cases hd with
          | inl h => left; exact h.symm
          | inr h =>
              have hne12 : p2 ≠ p1 := by decide
              right; simp only [target, h, hne12, ↓reduceIte]
        rw [parityPrefix_setDisc_diff p1 v d target hne hk n (Nat.le_refl n)]
        simp [d.isLt, parity3] at *
        exact h1
      have hc2 : parity3 p2 (setDisc v d target) = false := by
        unfold parity3
        have hk : p2 = v d ∨ p2 = target := by
          cases hd with
          | inl h => right; simp only [target, h, ↓reduceIte]
          | inr h => left; exact h.symm
        rw [parityPrefix_setDisc_diff p2 v d target hne hk n (Nat.le_refl n)]
        simp [d.isLt, parity3] at *
        exact h2
      exact ⟨setDisc v d target, ⟨hc1, hc2⟩, Or.inr (hanoiAdj_symm hadj)⟩
  · -- Uniqueness of codeword in closed neighborhood of `v`
    have adj_parity : ∀ {x c : State 3 n}, hanoiCode3 c →
        ∀ {d}, x d ≠ c d → (∀ i, i ≠ d → x i = c i) →
        (parity3 p1 x = (if (x d = p1 ∨ c d = p1) then true else false) ∧
         parity3 p2 x = (if (x d = p2 ∨ c d = p2) then true else false)) := by
      intro x c ⟨hc1, hc2⟩ d hne heq
      have hset : c = setDisc x d (c d) := by
        funext i
        by_cases hi : i = d
        · subst hi; simp [setDisc]
        · rw [setDisc_ne x hi (c d)]; exact (heq i hi).symm
      rw [hset] at hc1 hc2
      constructor
      · by_cases hmem : x d = p1 ∨ c d = p1
        · have hk : p1 = x d ∨ p1 = c d := Or.elim hmem (fun e => Or.inl e.symm) (fun e => Or.inr e.symm)
          have := parityPrefix_setDisc_diff p1 x d (c d) hne hk n (Nat.le_refl n)
          simp only [d.isLt, ↓reduceIte] at this
          unfold parity3 at hc1 ⊢
          rw [this] at hc1
          simp [hmem]; cases hp1v : parityPrefix p1 x n (Nat.le_refl n) <;> simp [hp1v] at hc1 ⊢
        · have h1a : p1 ≠ x d := fun e => hmem (Or.inl e.symm)
          have h1b : p1 ≠ c d := fun e => hmem (Or.inr e.symm)
          have := parityPrefix_setDisc_same p1 x d (c d) h1a h1b n (Nat.le_refl n)
          unfold parity3 at hc1 ⊢
          rw [this] at hc1; simp [hmem, hc1]
      · by_cases hmem : x d = p2 ∨ c d = p2
        · have hk : p2 = x d ∨ p2 = c d := Or.elim hmem (fun e => Or.inl e.symm) (fun e => Or.inr e.symm)
          have := parityPrefix_setDisc_diff p2 x d (c d) hne hk n (Nat.le_refl n)
          simp only [d.isLt, ↓reduceIte] at this
          unfold parity3 at hc2 ⊢
          rw [this] at hc2
          simp [hmem]; cases hp2v : parityPrefix p2 x n (Nat.le_refl n) <;> simp [hp2v] at hc2 ⊢
        · have h2a : p2 ≠ x d := fun e => hmem (Or.inl e.symm)
          have h2b : p2 ≠ c d := fun e => hmem (Or.inr e.symm)
          have := parityPrefix_setDisc_same p2 x d (c d) h2a h2b n (Nat.le_refl n)
          unfold parity3 at hc2 ⊢
          rw [this] at hc2; simp [hmem, hc2]
    have not_adj_code3 : ∀ {x y : State 3 n}, hanoiCode3 x → hanoiCode3 y → ¬ HanoiAdj x y := by
      intro x y hx hy hadj
      obtain ⟨d, hdne, hdeq, _⟩ := hadj
      have hp := adj_parity hy hdne hdeq
      have h1f := hx.1
      have h2f := hx.2
      rw [h1f, h2f] at hp
      have hx_ne1 : x d ≠ p1 := by intro h; simp [h] at hp
      have hx_ne2 : x d ≠ p2 := by intro h; simp [h] at hp
      have hy_ne1 : y d ≠ p1 := by intro h; simp [h] at hp
      have hy_ne2 : y d ≠ p2 := by intro h; simp [h] at hp
      have hxv : (x d).val < 3 := (x d).isLt
      have hyv : (y d).val < 3 := (y d).isLt
      have hx1 : (x d).val ≠ 1 := fun e => hx_ne1 (Fin.ext e)
      have hx2 : (x d).val ≠ 2 := fun e => hx_ne2 (Fin.ext e)
      have hy1 : (y d).val ≠ 1 := fun e => hy_ne1 (Fin.ext e)
      have hy2 : (y d).val ≠ 2 := fun e => hy_ne2 (Fin.ext e)
      exact hdne (Fin.ext (by omega))
    intro c₁ c₂ hc₁ hnb1 hc₂ hnb2
    cases hnb1 with
    | inl e1 =>
        cases hnb2 with
        | inl e2 => exact e1.trans e2.symm
        | inr hadj2 =>
            rw [← e1] at hadj2
            exact absurd (hanoiAdj_symm hadj2) (not_adj_code3 hc₁ hc₂)
    | inr hadj1 =>
        cases hnb2 with
        | inl e2 =>
            rw [← e2] at hadj1
            exact absurd (hanoiAdj_symm hadj1) (not_adj_code3 hc₂ hc₁)
        | inr hadj2 =>
            obtain ⟨d₁, hd1ne, hd1eq, hd1top⟩ := hanoiAdj_symm hadj1
            obtain ⟨d₂, hd2ne, hd2eq, hd2top⟩ := hanoiAdj_symm hadj2
            have hp1 := adj_parity hc₁ hd1ne hd1eq
            have hp2 := adj_parity hc₂ hd2ne hd2eq
            have b1 : (v d₁ = p1 ∨ c₁ d₁ = p1) ↔ (v d₂ = p1 ∨ c₂ d₂ = p1) := by
              have e := hp1.1.symm.trans hp2.1
              by_cases p : v d₁ = p1 ∨ c₁ d₁ = p1 <;> by_cases q : v d₂ = p1 ∨ c₂ d₂ = p1 <;> simp [p, q] at e ⊢
            have b2 : (v d₁ = p2 ∨ c₁ d₁ = p2) ↔ (v d₂ = p2 ∨ c₂ d₂ = p2) := by
              have e := hp1.2.symm.trans hp2.2
              by_cases p : v d₁ = p2 ∨ c₁ d₁ = p2 <;> by_cases q : v d₂ = p2 ∨ c₂ d₂ = p2 <;> simp [p, q] at e ⊢
            have same_pair := fin3_pair (v d₁) (c₁ d₁) (v d₂) (c₂ d₂) hd1ne hd2ne b1 b2
            have hd_eq : d₁ = d₂ := by
              by_cases hlt1 : d₁.val < d₂.val
              · have ht := hd2top d₁ hlt1
                cases same_pair with
                | inl h => exact absurd h.1 ht.1
                | inr h => exact absurd h.1 ht.2
              · by_cases hlt2 : d₂.val < d₁.val
                · have ht := hd1top d₂ hlt2
                  cases same_pair with
                  | inl h => exact absurd h.1.symm ht.1
                  | inr h => exact absurd h.2.symm ht.2
                · exact Fin.eq_of_val_eq (by omega)
            subst hd_eq
            have hc_val : c₁ d₁ = c₂ d₁ := by
              cases same_pair with
              | inl h => exact h.2
              | inr h => exact h.2.trans h.1
            funext i
            by_cases hi : i = d₁
            · subst hi; exact hc_val
            · exact (hd1eq i hi).symm.trans (hd2eq i hi)

/-- `H_p^1` (`1 ≤ p`) is complete graph `K_p`, so any singleton state is a 1-perfect code. -/
theorem hanoi_perfectCode_n1 {p : Nat} (hp : 1 ≤ p) :
    ∃ C : State p 1 → Prop, IsPerfectCode (HanoiAdj (p := p) (n := 1)) C := by
  let z0 : Fin p := ⟨0, hp⟩
  let C : State p 1 → Prop := fun v => v ⟨0, by omega⟩ = z0
  refine ⟨C, fun v => ⟨?_, ?_⟩⟩
  · by_cases hv : v ⟨0, by omega⟩ = z0
    · exact ⟨v, hv, closedNb_refl _ _⟩
    · refine ⟨fun _ => z0, rfl, Or.inr ⟨⟨0, by omega⟩, fun h => hv h.symm, ?_, ?_⟩⟩
      · intro i hi; exfalso; exact hi (Fin.ext (by have := i.isLt; omega))
      · intro j hj; exact absurd hj (Nat.not_lt_zero _)
  · intro c₁ c₂ hc1 _ hc2 _
    funext i
    have hi : i = (⟨0, Nat.zero_lt_one⟩ : Fin 1) :=
      Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt))
    rw [hi]
    exact hc1.trans hc2.symm

/-- `H_p^2` (`1 ≤ p`): the `p` extreme states `fun _ => a` form a 1-perfect code. -/
theorem hanoi_perfectCode_n2 {p : Nat} (_hp : 1 ≤ p) :
    ∃ C : State p 2 → Prop, IsPerfectCode (HanoiAdj (p := p) (n := 2)) C := by
  let d0 : Fin 2 := ⟨0, by omega⟩
  let d1 : Fin 2 := ⟨1, by omega⟩
  let C : State p 2 → Prop := fun v => v d0 = v d1
  refine ⟨C, fun v => ⟨?_, ?_⟩⟩
  · by_cases hv : v d0 = v d1
    · exact ⟨v, hv, closedNb_refl _ _⟩
    · refine ⟨setDisc v d0 (v d1), ?_, Or.inr (hanoiAdj_symm ?_)⟩
      · change setDisc v d0 (v d1) d0 = setDisc v d0 (v d1) d1
        rw [setDisc_self, setDisc_ne v (by simp [d0, d1, Fin.ext_iff] : d1 ≠ d0)]
      · exact hanoiAdj_setDisc hv (fun j hj => absurd hj (Nat.not_lt_zero _))
  · have ext_nb : ∀ {c v : State p 2}, c d0 = c d1 → ClosedNb HanoiAdj c v → c d1 = v d1 := by
      intro c v hc hnb
      cases hnb with
      | inl heq => rw [heq]
      | inr hadj =>
          obtain ⟨d, hdne, heq, htop⟩ := hadj
          by_cases hd : d = d1
          · subst hd
            have hnt := (htop d0 (by simp [d0, d1])).1
            exact absurd hc hnt
          · exact heq d1 (Ne.symm hd)
    intro c₁ c₂ hc1 hnb1 hc2 hnb2
    have h1 := ext_nb hc1 hnb1
    have h2 := ext_nb hc2 hnb2
    funext i
    have : i = d0 ∨ i = d1 := by rcases i with ⟨iv, hi⟩; simp [d0, d1, Fin.ext_iff]; omega
    cases this with
    | inl hi => subst hi; exact hc1.trans (h1.trans h2.symm |>.trans hc2.symm)
    | inr hi => subst hi; exact h1.trans h2.symm

/-- Uniqueness for `H_p^2` (`p ≥ 3`): every 1-perfect code consists of the extreme states. -/
theorem hanoi_perfectCode_n2_unique {p : Nat} (hp : 3 ≤ p)
    {C : State p 2 → Prop} (hC : IsPerfectCode (HanoiAdj (p := p) (n := 2)) C) :
    ∀ v : State p 2, C v → v ⟨0, by omega⟩ = v ⟨1, by omega⟩ := by
  let d0 : Fin 2 := ⟨0, by omega⟩
  let d1 : Fin 2 := ⟨1, by omega⟩
  intro v hvC
  apply Classical.byContradiction
  intro hne
  obtain ⟨c, hcn⟩ := exists_not_mem_of_length_lt [v d0, v d1] (by simp; omega)
  have hc0 : c ≠ v d0 := fun h => hcn (by simp [h])
  have hc1 : c ≠ v d1 := fun h => hcn (by simp [h])
  let w_cc : State p 2 := fun _ => c
  obtain ⟨u, huC, huc⟩ := (hC w_cc).1
  have hu1 : u d1 = c := by
    cases huc with
    | inl e => rw [e]
    | inr hadj =>
        obtain ⟨d, _, heq, htop⟩ := hadj
        by_cases hd : d = d1
        · subst hd
          have h0eq : u d0 = w_cc d0 := heq d0 (by simp [d0, d1, Fin.ext_iff])
          have hnt := (htop d0 (by simp [d0, d1])).2
          exact absurd (h0eq.trans rfl) hnt
        · rw [heq d1 (Ne.symm hd)]
  let bridge : State p 2 := setDisc v d1 c
  have hbridge_v : ClosedNb (HanoiAdj (p := p) (n := 2)) v bridge := Or.inr <|
    hanoiAdj_setDisc hc1.symm (fun j hj => by
      have hjv : j.val < 1 := by dsimp [d1] at hj; exact hj
      have hj0 : j = d0 := Fin.ext (by dsimp [d0]; omega)
      rw [hj0]; exact ⟨hne, hc0.symm⟩)
  have hbridge_u : ClosedNb (HanoiAdj (p := p) (n := 2)) u bridge := by
    by_cases hu0 : u d0 = v d0
    · left
      funext i
      have : i = d0 ∨ i = d1 := by rcases i with ⟨iv, hi⟩; simp [d0, d1, Fin.ext_iff]; omega
      cases this with
      | inl hi => subst hi; rw [hu0]; simp [bridge, setDisc_ne _ (by simp [d0, d1, Fin.ext_iff] : d0 ≠ d1)]
      | inr hi => subst hi; rw [hu1]; simp [bridge, setDisc_self]
    · right
      refine ⟨d0, ?_, ?_, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
      · simpa [bridge, setDisc, d0, d1] using hu0
      · intro i hi
        have hid1 : i = d1 := by rcases i with ⟨iv, hii⟩; simp [d0, d1, Fin.ext_iff] at hi ⊢; omega
        subst hid1; simp [bridge, setDisc, hu1]
  have huv := (hC bridge).2 v u hvC hbridge_v huC hbridge_u
  rw [← huv] at hu1
  exact hc1 hu1.symm

/-! ## Section 1.3: Universal Impossibility of 1-Perfect Codes in `H_p^n` (`p ≥ 4, n ≥ 3`) -/

def constState {p n : Nat} (z : Fin p) : State p n := fun _ => z

def st3 {p n : Nat} (a b c z : Fin p) : State p n :=
  fun i => if i.val = 0 then a else if i.val = 1 then b else if i.val = 2 then c else z

def st4 {p n : Nat} (a b c d z : Fin p) : State p n :=
  fun i => if i.val = 0 then a else if i.val = 1 then b else if i.val = 2 then c else if i.val = 3 then d else z

theorem st3_at_0 {p n : Nat} {i : Fin n} (hi : i.val = 0) (a b c z : Fin p) :
    st3 a b c z i = a := by simp [st3, hi]
theorem st3_at_1 {p n : Nat} {i : Fin n} (hi : i.val = 1) (a b c z : Fin p) :
    st3 a b c z i = b := by simp [st3, hi]
theorem st3_at_2 {p n : Nat} {i : Fin n} (hi : i.val = 2) (a b c z : Fin p) :
    st3 a b c z i = c := by simp [st3, hi]
theorem st3_tail {p n : Nat} (a b c z : Fin p) {i : Fin n} (hi : 3 ≤ i.val) :
    st3 a b c z i = z := by
  have h0 : i.val ≠ 0 := by omega
  have h1 : i.val ≠ 1 := by omega
  have h2 : i.val ≠ 2 := by omega
  simp [st3, h0, h1, h2]

theorem st3_ext {p n : Nat} (hn : 3 ≤ n) {u : State p n} {a b c z : Fin p}
    (h0 : u ⟨0, Nat.lt_of_lt_of_le (by decide) hn⟩ = a)
    (h1 : u ⟨1, Nat.lt_of_lt_of_le (by decide) hn⟩ = b)
    (h2 : u ⟨2, Nat.lt_of_lt_of_le (by decide) hn⟩ = c)
    (ht : ∀ i : Fin n, 3 ≤ i.val → u i = z) : u = st3 a b c z := by
  funext i
  by_cases i0 : i.val = 0
  · have hi : i = ⟨0, Nat.lt_of_lt_of_le (by decide) hn⟩ := Fin.ext i0
    rw [hi, h0, st3_at_0 rfl]
  · by_cases i1 : i.val = 1
    · have hi : i = ⟨1, Nat.lt_of_lt_of_le (by decide) hn⟩ := Fin.ext i1
      rw [hi, h1, st3_at_1 rfl]
    · by_cases i2 : i.val = 2
      · have hi : i = ⟨2, Nat.lt_of_lt_of_le (by decide) hn⟩ := Fin.ext i2
        rw [hi, h2, st3_at_2 rfl]
      · rw [ht i (by omega), st3_tail a b c z (by omega)]

theorem st4_at_0 {p n : Nat} {i : Fin n} (hi : i.val = 0) (a b c d z : Fin p) :
    st4 a b c d z i = a := by simp [st4, hi]
theorem st4_at_1 {p n : Nat} {i : Fin n} (hi : i.val = 1) (a b c d z : Fin p) :
    st4 a b c d z i = b := by simp [st4, hi]
theorem st4_at_2 {p n : Nat} {i : Fin n} (hi : i.val = 2) (a b c d z : Fin p) :
    st4 a b c d z i = c := by simp [st4, hi]
theorem st4_at_3 {p n : Nat} {i : Fin n} (hi : i.val = 3) (a b c d z : Fin p) :
    st4 a b c d z i = d := by simp [st4, hi]
theorem st4_tail {p n : Nat} (a b c d z : Fin p) {i : Fin n} (hi : 4 ≤ i.val) :
    st4 a b c d z i = z := by
  have h0 : i.val ≠ 0 := by omega
  have h1 : i.val ≠ 1 := by omega
  have h2 : i.val ≠ 2 := by omega
  have h3 : i.val ≠ 3 := by omega
  simp [st4, h0, h1, h2, h3]

theorem st4_ext {p n : Nat} (hn : 4 ≤ n) {u : State p n} {a b c d z : Fin p}
    (h0 : u ⟨0, Nat.lt_of_lt_of_le (by decide) hn⟩ = a)
    (h1 : u ⟨1, Nat.lt_of_lt_of_le (by decide) hn⟩ = b)
    (h2 : u ⟨2, Nat.lt_of_lt_of_le (by decide) hn⟩ = c)
    (h3 : u ⟨3, Nat.lt_of_lt_of_le (by decide) hn⟩ = d)
    (ht : ∀ i : Fin n, 4 ≤ i.val → u i = z) : u = st4 a b c d z := by
  funext i
  by_cases i0 : i.val = 0
  · have hi : i = ⟨0, Nat.lt_of_lt_of_le (by decide) hn⟩ := Fin.ext i0
    rw [hi, h0, st4_at_0 rfl]
  · by_cases i1 : i.val = 1
    · have hi : i = ⟨1, Nat.lt_of_lt_of_le (by decide) hn⟩ := Fin.ext i1
      rw [hi, h1, st4_at_1 rfl]
    · by_cases i2 : i.val = 2
      · have hi : i = ⟨2, Nat.lt_of_lt_of_le (by decide) hn⟩ := Fin.ext i2
        rw [hi, h2, st4_at_2 rfl]
      · by_cases i3 : i.val = 3
        · have hi : i = ⟨3, Nat.lt_of_lt_of_le (by decide) hn⟩ := Fin.ext i3
          rw [hi, h3, st4_at_3 rfl]
        · rw [ht i (by omega), st4_tail a b c d z (by omega)]

theorem st3_closedNb_d0 {p n : Nat} (hn : 3 ≤ n) (a b c z x : Fin p) :
    ClosedNb (HanoiAdj (p := p) (n := n)) (st3 a b c z) (st3 x b c z) := by
  let d0 : Fin n := ⟨0, Nat.lt_of_lt_of_le (by decide) hn⟩
  have heq : st3 x b c z = setDisc (st3 a b c z) d0 x := by
    symm; apply st3_ext hn
    · exact setDisc_self (st3 a b c z) d0 x
    · rw [setDisc_ne _ (by simp [d0, Fin.ext_iff]), st3_at_1 rfl]
    · rw [setDisc_ne _ (by simp [d0, Fin.ext_iff]), st3_at_2 rfl]
    · intro i hi; rw [setDisc_ne _ (by simp [d0, Fin.ext_iff]; omega), st3_tail a b c z hi]
  rw [heq]
  exact closedNb_setDisc (st3 a b c z) (fun j hj => absurd hj (Nat.not_lt_zero _))

theorem st3_closedNb_d1 {p n : Nat} (hn : 3 ≤ n) {a b c z y : Fin p} (hab : a ≠ b) (hay : a ≠ y) :
    ClosedNb (HanoiAdj (p := p) (n := n)) (st3 a b c z) (st3 a y c z) := by
  let d1 : Fin n := ⟨1, Nat.lt_of_lt_of_le (by decide) hn⟩
  have heq : st3 a y c z = setDisc (st3 a b c z) d1 y := by
    symm; apply st3_ext hn
    · rw [setDisc_ne _ (by simp [d1, Fin.ext_iff]), st3_at_0 rfl]
    · exact setDisc_self (st3 a b c z) d1 y
    · rw [setDisc_ne _ (by simp [d1, Fin.ext_iff]), st3_at_2 rfl]
    · intro i hi; rw [setDisc_ne _ (by simp [d1, Fin.ext_iff]; omega), st3_tail a b c z hi]
  rw [heq]
  exact closedNb_setDisc (st3 a b c z) (fun j hj => by
    have hj0 : j.val = 0 := by dsimp [d1] at hj; omega
    rw [st3_at_0 hj0, st3_at_1 rfl]; exact ⟨hab, hay⟩)

theorem st3_closedNb_d2 {p n : Nat} (hn : 3 ≤ n) {a b c z w : Fin p}
    (hac : a ≠ c) (hbc : b ≠ c) (haw : a ≠ w) (hbw : b ≠ w) :
    ClosedNb (HanoiAdj (p := p) (n := n)) (st3 a b c z) (st3 a b w z) := by
  let d2 : Fin n := ⟨2, Nat.lt_of_lt_of_le (by decide) hn⟩
  have heq : st3 a b w z = setDisc (st3 a b c z) d2 w := by
    symm; apply st3_ext hn
    · rw [setDisc_ne _ (by simp [d2, Fin.ext_iff]), st3_at_0 rfl]
    · rw [setDisc_ne _ (by simp [d2, Fin.ext_iff]), st3_at_1 rfl]
    · exact setDisc_self (st3 a b c z) d2 w
    · intro i hi; rw [setDisc_ne _ (by simp [d2, Fin.ext_iff]; omega), st3_tail a b c z hi]
  rw [heq]
  exact closedNb_setDisc (st3 a b c z) (fun j hj => by
    have hjlt : j.val < 2 := by dsimp [d2] at hj; exact hj
    by_cases j0 : j.val = 0
    · rw [st3_at_0 j0, st3_at_2 rfl]; exact ⟨hac, haw⟩
    · have j1 : j.val = 1 := by omega
      rw [st3_at_1 j1, st3_at_2 rfl]; exact ⟨hbc, hbw⟩)

theorem st4_closedNb_d0 {p n : Nat} (hn : 4 ≤ n) (a b c d z x : Fin p) :
    ClosedNb (HanoiAdj (p := p) (n := n)) (st4 a b c d z) (st4 x b c d z) := by
  let d0 : Fin n := ⟨0, Nat.lt_of_lt_of_le (by decide) hn⟩
  have heq : st4 x b c d z = setDisc (st4 a b c d z) d0 x := by
    symm; apply st4_ext hn
    · exact setDisc_self (st4 a b c d z) d0 x
    · rw [setDisc_ne _ (by simp [d0, Fin.ext_iff]), st4_at_1 rfl]
    · rw [setDisc_ne _ (by simp [d0, Fin.ext_iff]), st4_at_2 rfl]
    · rw [setDisc_ne _ (by simp [d0, Fin.ext_iff]), st4_at_3 rfl]
    · intro i hi; rw [setDisc_ne _ (by simp [d0, Fin.ext_iff]; omega), st4_tail a b c d z hi]
  rw [heq]
  exact closedNb_setDisc (st4 a b c d z) (fun j hj => absurd hj (Nat.not_lt_zero _))

theorem st4_closedNb_d1 {p n : Nat} (hn : 4 ≤ n) {a b c d z y : Fin p} (hab : a ≠ b) (hay : a ≠ y) :
    ClosedNb (HanoiAdj (p := p) (n := n)) (st4 a b c d z) (st4 a y c d z) := by
  let d1 : Fin n := ⟨1, Nat.lt_of_lt_of_le (by decide) hn⟩
  have heq : st4 a y c d z = setDisc (st4 a b c d z) d1 y := by
    symm; apply st4_ext hn
    · rw [setDisc_ne _ (by simp [d1, Fin.ext_iff]), st4_at_0 rfl]
    · exact setDisc_self (st4 a b c d z) d1 y
    · rw [setDisc_ne _ (by simp [d1, Fin.ext_iff]), st4_at_2 rfl]
    · rw [setDisc_ne _ (by simp [d1, Fin.ext_iff]), st4_at_3 rfl]
    · intro i hi; rw [setDisc_ne _ (by simp [d1, Fin.ext_iff]; omega), st4_tail a b c d z hi]
  rw [heq]
  exact closedNb_setDisc (st4 a b c d z) (fun j hj => by
    have hj0 : j.val = 0 := by dsimp [d1] at hj; omega
    rw [st4_at_0 hj0, st4_at_1 rfl]; exact ⟨hab, hay⟩)

theorem st4_closedNb_d2 {p n : Nat} (hn : 4 ≤ n) {a b c d z w : Fin p}
    (hac : a ≠ c) (hbc : b ≠ c) (haw : a ≠ w) (hbw : b ≠ w) :
    ClosedNb (HanoiAdj (p := p) (n := n)) (st4 a b c d z) (st4 a b w d z) := by
  let d2 : Fin n := ⟨2, Nat.lt_of_lt_of_le (by decide) hn⟩
  have heq : st4 a b w d z = setDisc (st4 a b c d z) d2 w := by
    symm; apply st4_ext hn
    · rw [setDisc_ne _ (by simp [d2, Fin.ext_iff]), st4_at_0 rfl]
    · rw [setDisc_ne _ (by simp [d2, Fin.ext_iff]), st4_at_1 rfl]
    · exact setDisc_self (st4 a b c d z) d2 w
    · rw [setDisc_ne _ (by simp [d2, Fin.ext_iff]), st4_at_3 rfl]
    · intro i hi; rw [setDisc_ne _ (by simp [d2, Fin.ext_iff]; omega), st4_tail a b c d z hi]
  rw [heq]
  exact closedNb_setDisc (st4 a b c d z) (fun j hj => by
    have hjlt : j.val < 2 := by dsimp [d2] at hj; exact hj
    by_cases j0 : j.val = 0
    · rw [st4_at_0 j0, st4_at_2 rfl]; exact ⟨hac, haw⟩
    · have j1 : j.val = 1 := by omega
      rw [st4_at_1 j1, st4_at_2 rfl]; exact ⟨hbc, hbw⟩)

theorem st4_closedNb_d3 {p n : Nat} (hn : 4 ≤ n) {a b c d z w : Fin p}
    (had : a ≠ d) (hbd : b ≠ d) (hcd : c ≠ d) (haw : a ≠ w) (hbw : b ≠ w) (hcw : c ≠ w) :
    ClosedNb (HanoiAdj (p := p) (n := n)) (st4 a b c d z) (st4 a b c w z) := by
  let d3 : Fin n := ⟨3, Nat.lt_of_lt_of_le (by decide) hn⟩
  have heq : st4 a b c w z = setDisc (st4 a b c d z) d3 w := by
    symm; apply st4_ext hn
    · rw [setDisc_ne _ (by simp [d3, Fin.ext_iff]), st4_at_0 rfl]
    · rw [setDisc_ne _ (by simp [d3, Fin.ext_iff]), st4_at_1 rfl]
    · rw [setDisc_ne _ (by simp [d3, Fin.ext_iff]), st4_at_2 rfl]
    · exact setDisc_self (st4 a b c d z) d3 w
    · intro i hi; rw [setDisc_ne _ (by simp [d3, Fin.ext_iff]; omega), st4_tail a b c d z hi]
  rw [heq]
  exact closedNb_setDisc (st4 a b c d z) (fun j hj => by
    have hjlt : j.val < 3 := by dsimp [d3] at hj; exact hj
    by_cases j0 : j.val = 0
    · rw [st4_at_0 j0, st4_at_3 rfl]; exact ⟨had, haw⟩
    · by_cases j1 : j.val = 1
      · rw [st4_at_1 j1, st4_at_3 rfl]; exact ⟨hbd, hbw⟩
      · have j2 : j.val = 2 := by omega
        rw [st4_at_2 j2, st4_at_3 rfl]; exact ⟨hcd, hcw⟩)

theorem closedNb_st3_decomp {p n : Nat} (hn : 3 ≤ n) {u : State p n} {a b c z : Fin p}
    (hblock : a = z ∨ b = z ∨ c = z)
    (hclosed : ClosedNb (HanoiAdj (p := p) (n := n)) u (st3 a b c z)) :
    (u = st3 a b c z) ∨
    (∃ x, x ≠ a ∧ u = st3 x b c z) ∨
    (∃ y, y ≠ b ∧ a ≠ b ∧ a ≠ y ∧ u = st3 a y c z) ∨
    (∃ w, w ≠ c ∧ a ≠ c ∧ b ≠ c ∧ a ≠ w ∧ b ≠ w ∧ u = st3 a b w z) := by
  let f0 : Fin n := ⟨0, Nat.lt_of_lt_of_le (by decide) hn⟩
  let f1 : Fin n := ⟨1, Nat.lt_of_lt_of_le (by decide) hn⟩
  let f2 : Fin n := ⟨2, Nat.lt_of_lt_of_le (by decide) hn⟩
  have htail : ∀ i : Fin n, 3 ≤ i.val → u i = z := by
    refine hanoiAdj_tail_preserved (k := 3) (fun i hi => st3_tail a b c z hi) ?_ hclosed
    rcases hblock with rfl | rfl | rfl
    · exact ⟨f0, by dsimp [f0]; decide, st3_at_0 rfl _ b c _⟩
    · exact ⟨f1, by dsimp [f1]; decide, st3_at_1 rfl a _ c _⟩
    · exact ⟨f2, by dsimp [f2]; decide, st3_at_2 rfl a b _ _⟩
  cases hclosed with
  | inl heq => exact Or.inl heq
  | inr hadj =>
      obtain ⟨d, hne, heq, htop⟩ := hadj
      have hdlt : d.val < 3 := by
        apply Classical.byContradiction; intro hge
        exact hne ((htail d (by omega)).trans (st3_tail a b c z (by omega)).symm)
      by_cases d0 : d.val = 0
      · have hd : d = f0 := Fin.ext d0
        have hne0 : u d ≠ a := by
          have h := hne; rw [hd, st3_at_0 rfl] at h; rw [hd]; exact h
        have hne_10 : f1 ≠ d := Fin.ne_of_val_ne (by dsimp [f1]; omega)
        have hne_20 : f2 ≠ d := Fin.ne_of_val_ne (by dsimp [f2]; omega)
        right; left; refine ⟨u d, hne0, ?_⟩
        apply st3_ext hn
        · exact congrArg u hd.symm
        · rw [heq f1 hne_10, st3_at_1 rfl]
        · rw [heq f2 hne_20, st3_at_2 rfl]
        · exact htail
      · by_cases d1 : d.val = 1
        · have hd : d = f1 := Fin.ext d1
          have h0lt : f0.val < d.val := by dsimp [f0]; omega
          have ht0 := htop f0 h0lt
          have hne_01 : f0 ≠ d := Fin.ne_of_val_ne (by dsimp [f0]; omega)
          have hne_21 : f2 ≠ d := Fin.ne_of_val_ne (by dsimp [f2]; omega)
          have hud0 : u f0 = a := by rw [heq f0 hne_01, st3_at_0 rfl]
          have hwd1 : st3 a b c z d = b := by rw [hd, st3_at_1 rfl]
          rw [hud0, hwd1] at ht0
          have hne1 : u d ≠ b := by
            have h := hne; rw [hd, st3_at_1 rfl] at h; rw [hd]; exact h
          right; right; left; refine ⟨u d, hne1, ht0.2, ht0.1, ?_⟩
          apply st3_ext hn
          · exact hud0
          · exact congrArg u hd.symm
          · rw [heq f2 hne_21, st3_at_2 rfl]
          · exact htail
        · have d2 : d.val = 2 := by omega
          have hd : d = f2 := Fin.ext d2
          have h0lt : f0.val < d.val := by dsimp [f0]; omega
          have h1lt : f1.val < d.val := by dsimp [f1]; omega
          have ht0 := htop f0 h0lt
          have ht1 := htop f1 h1lt
          have hne_02 : f0 ≠ d := Fin.ne_of_val_ne (by dsimp [f0]; omega)
          have hne_12 : f1 ≠ d := Fin.ne_of_val_ne (by dsimp [f1]; omega)
          have hud0 : u f0 = a := by rw [heq f0 hne_02, st3_at_0 rfl]
          have hud1 : u f1 = b := by rw [heq f1 hne_12, st3_at_1 rfl]
          have hwd2 : st3 a b c z d = c := by rw [hd, st3_at_2 rfl]
          rw [hud0, hwd2] at ht0; rw [hud1, hwd2] at ht1
          have hne2 : u d ≠ c := by
            have h := hne; rw [hd, st3_at_2 rfl] at h; rw [hd]; exact h
          right; right; right
          refine ⟨u d, hne2, ht0.2, ht1.2, ht0.1, ht1.1, ?_⟩
          apply st3_ext hn
          · exact hud0
          · exact hud1
          · exact congrArg u hd.symm
          · exact htail

theorem constState_eq_st3 {p n : Nat} (hn : 3 ≤ n) (z : Fin p) :
    (constState z : State p n) = st3 z z z z := by
  apply st3_ext hn
  · rfl
  · rfl
  · rfl
  · intro _ _; rfl

theorem constState_closedNb_decomp {p n : Nat} (hn : 3 ≤ n) {u : State p n} {z : Fin p}
    (hclosed : ClosedNb (HanoiAdj (p := p) (n := n)) u (constState z)) :
    ∃ x : Fin p, u = st3 x z z z := by
  rw [constState_eq_st3 hn] at hclosed
  rcases closedNb_st3_decomp hn (Or.inl rfl) hclosed with heq | ⟨x, _, heq⟩ | ⟨y, _, h, _, _⟩ | ⟨w, _, h, _⟩
  · exact ⟨z, heq⟩
  · exact ⟨x, heq⟩
  · exact absurd rfl h
  · exact absurd rfl h

/-- Lemma 1: No state `(a, b, c | z, ..., z)` with pairwise distinct `z, a, b, c` can be a codeword. -/
theorem no_distinct_triple_const_tail {p n : Nat} (hn : 3 ≤ n)
    {C : State p n → Prop} (hC : IsPerfectCode (HanoiAdj (p := p) (n := n)) C)
    {z a b c : Fin p} (hza : z ≠ a) (hzb : z ≠ b) (_hzc : z ≠ c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ¬ C (st3 a b c z) := by
  intro hmem
  let w : State p n := st3 z c c z
  obtain ⟨u, huC, huc⟩ := (hC w).1
  have kill : ∀ (bridge : State p n),
      ClosedNb (HanoiAdj (p := p) (n := n)) u bridge →
      ClosedNb (HanoiAdj (p := p) (n := n)) (st3 a b c z) bridge → False := by
    intro bridge hb_u hb_abc
    have heq := (hC bridge).2 u (st3 a b c z) huC hb_u hmem hb_abc
    rw [heq] at huc
    rcases closedNb_st3_decomp hn (Or.inl rfl) huc with h0 | ⟨x, _, h0⟩ | ⟨y, _, _, hzy, h0⟩ | ⟨t, _, _, hcc, _⟩
    · have := congrFun h0 ⟨0, Nat.lt_of_lt_of_le (by decide) hn⟩
      rw [st3_at_0 rfl, st3_at_0 rfl] at this; exact hza this.symm
    · have := congrFun h0 ⟨1, Nat.lt_of_lt_of_le (by decide) hn⟩
      rw [st3_at_1 rfl, st3_at_1 rfl] at this; exact hbc this
    · have := congrFun h0 ⟨0, Nat.lt_of_lt_of_le (by decide) hn⟩
      rw [st3_at_0 rfl, st3_at_0 rfl] at this; exact hza this.symm
    · exact hcc rfl
  rcases closedNb_st3_decomp hn (Or.inl rfl) huc with rfl | ⟨x, _, rfl⟩ | ⟨y, _, _, hzy, rfl⟩ | ⟨t, _, _, hcc, _⟩
  · exact kill (st3 a c c z) (st3_closedNb_d0 hn z c c z a) (st3_closedNb_d1 hn hab hac)
  · exact kill (st3 a c c z) (st3_closedNb_d0 hn x c c z a) (st3_closedNb_d1 hn hab hac)
  · exact kill (st3 z b c z) (st3_closedNb_d1 hn hzy hzb) (st3_closedNb_d0 hn a b c z z)
  · exact hcc rfl

/-- Lemma 2: For `4 ≤ p, 3 ≤ n`, every extreme state `constState z` belongs to `C`. -/
theorem extreme_mem_of_perfectCode {p n : Nat} (hp : 4 ≤ p) (hn : 3 ≤ n)
    {C : State p n → Prop} (hC : IsPerfectCode (HanoiAdj (p := p) (n := n)) C)
    (z : Fin p) : C (constState z) := by
  obtain ⟨u, huC, huc⟩ := (hC (constState z)).1
  obtain ⟨a, ha_eq⟩ := constState_closedNb_decomp hn huc
  subst ha_eq
  by_cases haz : a = z
  · subst haz
    have hc : (st3 a a a a : State p n) = constState a := (constState_eq_st3 hn a).symm
    rw [hc] at huC; exact huC
  · exfalso
    obtain ⟨b, hbn⟩ := exists_not_mem_of_length_lt [z, a] (by simp; omega)
    have hzb : z ≠ b := fun e => hbn (by simp [e])
    have hab : a ≠ b := fun e => hbn (by simp [e])
    obtain ⟨c, hcn⟩ := exists_not_mem_of_length_lt [z, a, b] (by simp; omega)
    have hzc : z ≠ c := fun e => hcn (by simp [e])
    have hac : a ≠ c := fun e => hcn (by simp [e])
    have hbc : b ≠ c := fun e => hcn (by simp [e])
    let wb : State p n := st3 z b z z
    obtain ⟨v, hvC, hvb⟩ := (hC wb).1
    have hv_eq : v = st3 z a z z := by
      have kill_u : ∀ (br : State p n),
          ClosedNb (HanoiAdj (p := p) (n := n)) v br →
          ClosedNb (HanoiAdj (p := p) (n := n)) (st3 a z z z) br → v = st3 a z z z :=
        fun br h1 h2 => (hC br).2 v (st3 a z z z) hvC h1 huC h2
      rcases closedNb_st3_decomp hn (Or.inl rfl) hvb with rfl | ⟨x, _, rfl⟩ | ⟨y, _, _, _, rfl⟩ | ⟨t, _, hzz, _⟩
      · have heq := kill_u (st3 a b z z)
          (st3_closedNb_d0 hn z b z z a)
          (st3_closedNb_d1 hn haz hab)
        have := congrFun heq ⟨0, Nat.lt_of_lt_of_le (by decide) hn⟩
        rw [st3_at_0 rfl, st3_at_0 rfl] at this; exact absurd this (Ne.symm haz)
      · have heq := kill_u (st3 a b z z)
          (st3_closedNb_d0 hn x b z z a)
          (st3_closedNb_d1 hn haz hab)
        have := congrFun heq ⟨1, Nat.lt_of_lt_of_le (by decide) hn⟩
        rw [st3_at_1 rfl, st3_at_1 rfl] at this; exact absurd this hzb.symm
      · by_cases hya : y = a
        · subst hya; rfl
        · have heq := kill_u (st3 a y z z)
            (st3_closedNb_d0 hn z y z z a)
            (st3_closedNb_d1 hn haz (Ne.symm hya))
          have := congrFun heq ⟨0, Nat.lt_of_lt_of_le (by decide) hn⟩
          rw [st3_at_0 rfl, st3_at_0 rfl] at this; exact absurd this (Ne.symm haz)
      · exact absurd rfl hzz
    rw [hv_eq] at hvC
    let wc : State p n := st3 b c z z
    obtain ⟨s, hsC, hsc⟩ := (hC wc).1
    have kill_a : ∀ (br : State p n),
        ClosedNb (HanoiAdj (p := p) (n := n)) s br →
        ClosedNb (HanoiAdj (p := p) (n := n)) (st3 a z z z) br → False := by
      intro br h1 h2
      have heq := (hC br).2 s (st3 a z z z) hsC h1 huC h2
      rw [heq] at hsc
      rcases closedNb_st3_decomp hn (Or.inr (Or.inr rfl)) hsc with h0 | ⟨x, _, h0⟩ | ⟨y, _, _, _, h0⟩ | ⟨t, _, _, _, _, _, h0⟩
      · have := congrFun h0 ⟨1, Nat.lt_of_lt_of_le (by decide) hn⟩; rw [st3_at_1 rfl, st3_at_1 rfl] at this; exact hzc this
      · have := congrFun h0 ⟨1, Nat.lt_of_lt_of_le (by decide) hn⟩; rw [st3_at_1 rfl, st3_at_1 rfl] at this; exact hzc this
      · have := congrFun h0 ⟨0, Nat.lt_of_lt_of_le (by decide) hn⟩; rw [st3_at_0 rfl, st3_at_0 rfl] at this; exact hab this
      · have := congrFun h0 ⟨0, Nat.lt_of_lt_of_le (by decide) hn⟩; rw [st3_at_0 rfl, st3_at_0 rfl] at this; exact hab this
    have kill_za : ∀ (br : State p n),
        ClosedNb (HanoiAdj (p := p) (n := n)) s br →
        ClosedNb (HanoiAdj (p := p) (n := n)) (st3 z a z z) br → False := by
      intro br h1 h2
      have heq := (hC br).2 s (st3 z a z z) hsC h1 hvC h2
      rw [heq] at hsc
      rcases closedNb_st3_decomp hn (Or.inr (Or.inr rfl)) hsc with h0 | ⟨x, _, h0⟩ | ⟨y, _, _, _, h0⟩ | ⟨t, _, _, _, _, _, h0⟩
      · have := congrFun h0 ⟨0, Nat.lt_of_lt_of_le (by decide) hn⟩; rw [st3_at_0 rfl, st3_at_0 rfl] at this; exact hzb this
      · have := congrFun h0 ⟨1, Nat.lt_of_lt_of_le (by decide) hn⟩; rw [st3_at_1 rfl, st3_at_1 rfl] at this; exact hac this
      · have := congrFun h0 ⟨0, Nat.lt_of_lt_of_le (by decide) hn⟩; rw [st3_at_0 rfl, st3_at_0 rfl] at this; exact hzb this
      · have := congrFun h0 ⟨0, Nat.lt_of_lt_of_le (by decide) hn⟩; rw [st3_at_0 rfl, st3_at_0 rfl] at this; exact hzb this
    rcases closedNb_st3_decomp hn (Or.inr (Or.inr rfl)) hsc with rfl | ⟨x, _, rfl⟩ | ⟨y, _, _, _, rfl⟩ | ⟨d, hdz, _, _, hbd', hcd', rfl⟩
    · exact kill_za (st3 z c z z) (st3_closedNb_d0 hn b c z z z) (st3_closedNb_d1 hn (Ne.symm haz) hzc)
    · exact kill_za (st3 z c z z) (st3_closedNb_d0 hn x c z z z) (st3_closedNb_d1 hn (Ne.symm haz) hzc)
    · by_cases hya : y = a
      · subst hya
        exact kill_za (st3 z y z z) (st3_closedNb_d0 hn b y z z z) (closedNb_refl _ _)
      · exact kill_a (st3 a y z z) (st3_closedNb_d0 hn b y z z a) (st3_closedNb_d1 hn haz (Ne.symm hya))
    · exact no_distinct_triple_const_tail hn hC hzb hzc hdz.symm hbc hbd' hcd' hsC

/-- Lemma 3: For `4 ≤ p, 3 ≤ n`, every `st3 b b z z` and `st3 z b b z` (`z ≠ b`) belongs to `C`. -/
theorem forced_bbz_and_zbb {p n : Nat} (hp : 4 ≤ p) (hn : 3 ≤ n)
    {C : State p n → Prop} (hC : IsPerfectCode (HanoiAdj (p := p) (n := n)) C) :
    (∀ {z b : Fin p}, z ≠ b → C (st3 b b z z)) ∧
    (∀ {z b : Fin p}, z ≠ b → C (st3 z b b z)) := by
  have hbb : ∀ {z b : Fin p}, z ≠ b → C (st3 b b z z) := by
    intro z b hzb
    obtain ⟨a, han⟩ := exists_not_mem_of_length_lt [z, b] (by simp; omega)
    have hza : z ≠ a := fun e => han (by simp [e])
    have hba : b ≠ a := fun e => han (by simp [e])
    have hab : a ≠ b := hba.symm
    obtain ⟨u, huC, huc⟩ := (hC (st3 a b z z)).1
    have h_not_x : ∀ x : Fin p, x ≠ z → x ≠ b → ¬ C (st3 x b z z) := by
      intro x hxz hxb hmem
      have hc0 := extreme_mem_of_perfectCode hp hn hC z
      have hbr1 : ClosedNb (HanoiAdj (p := p) (n := n)) (st3 x b z z) (st3 x z z z) :=
        st3_closedNb_d1 hn hxb hxz
      have hbr2 : ClosedNb (HanoiAdj (p := p) (n := n)) (constState z) (st3 x z z z) := by
        rw [constState_eq_st3 hn]; exact st3_closedNb_d0 hn z z z z x
      have heq := (hC (st3 x z z z)).2 _ _ hmem hbr1 hc0 hbr2
      have := congrFun heq ⟨1, Nat.lt_of_lt_of_le (by decide) hn⟩
      rw [st3_at_1 rfl, constState] at this; exact hzb this.symm
    have h_not_y : ∀ y : Fin p, y ≠ z → a ≠ y → ¬ C (st3 a y z z) := by
      intro y hyz hay hmem
      have hc0 := extreme_mem_of_perfectCode hp hn hC z
      have hbr1 : ClosedNb (HanoiAdj (p := p) (n := n)) (st3 a y z z) (st3 a z z z) :=
        st3_closedNb_d1 hn hay (Ne.symm hza)
      have hbr2 : ClosedNb (HanoiAdj (p := p) (n := n)) (constState z) (st3 a z z z) := by
        rw [constState_eq_st3 hn]; exact st3_closedNb_d0 hn z z z z a
      have heq := (hC (st3 a z z z)).2 _ _ hmem hbr1 hc0 hbr2
      have := congrFun heq ⟨0, Nat.lt_of_lt_of_le (by decide) hn⟩
      rw [st3_at_0 rfl, constState] at this; exact hza this.symm
    have h_not_zbz : ¬ C (st3 z b z z) := by
      intro hzbz
      obtain ⟨c, hcn⟩ := exists_not_mem_of_length_lt [z, a, b] (by simp; omega)
      have hzc : z ≠ c := fun e => hcn (by simp [e])
      have hac : a ≠ c := fun e => hcn (by simp [e])
      have hbc : b ≠ c := fun e => hcn (by simp [e])
      obtain ⟨s, hsC, hsc⟩ := (hC (st3 a c z z)).1
      rcases closedNb_st3_decomp hn (Or.inr (Or.inr rfl)) hsc with rfl | ⟨x, _, rfl⟩ | ⟨y, _, _, hay, rfl⟩ | ⟨t, htz, _, _, hat', hct', rfl⟩
      · have hc0 := extreme_mem_of_perfectCode hp hn hC z
        have heq := (hC (st3 a z z z)).2 _ _ hsC (st3_closedNb_d1 hn hac (Ne.symm hza)) hc0
          (by rw [constState_eq_st3 hn]; exact st3_closedNb_d0 hn z z z z a)
        have := congrFun heq ⟨0, Nat.lt_of_lt_of_le (by decide) hn⟩
        rw [st3_at_0 rfl, constState] at this; exact hza this.symm
      · by_cases hxz : x = z
        · rw [hxz] at hsC
          have heq := (hC (st3 z c z z)).2 _ _ hsC (closedNb_refl _ _) hzbz
            (st3_closedNb_d1 hn hzb hzc)
          have := congrFun heq ⟨1, Nat.lt_of_lt_of_le (by decide) hn⟩
          rw [st3_at_1 rfl, st3_at_1 rfl] at this; exact hbc this.symm
        · by_cases hxc : x = c
          · rw [hxc] at hsC
            have heq := (hC (st3 z c z z)).2 _ _ hsC (st3_closedNb_d0 hn c c z z z) hzbz
              (st3_closedNb_d1 hn hzb hzc)
            have := congrFun heq ⟨0, Nat.lt_of_lt_of_le (by decide) hn⟩
            rw [st3_at_0 rfl, st3_at_0 rfl] at this; exact hzc this.symm
          · have hc0 := extreme_mem_of_perfectCode hp hn hC z
            have heq := (hC (st3 x z z z)).2 _ _ hsC
              (st3_closedNb_d1 hn hxc hxz) hc0
              (by rw [constState_eq_st3 hn]; exact st3_closedNb_d0 hn z z z z x)
            have := congrFun heq ⟨0, Nat.lt_of_lt_of_le (by decide) hn⟩
            rw [st3_at_0 rfl, constState] at this; exact hxz this
      · by_cases hyz : y = z
        · rw [hyz] at hsC
          have hc0 := extreme_mem_of_perfectCode hp hn hC z
          have heq := (hC (st3 a z z z)).2 _ _ hsC (closedNb_refl _ _) hc0
            (by rw [constState_eq_st3 hn]; exact st3_closedNb_d0 hn z z z z a)
          have := congrFun heq ⟨0, Nat.lt_of_lt_of_le (by decide) hn⟩
          rw [st3_at_0 rfl, constState] at this; exact hza this.symm
        · have hc0 := extreme_mem_of_perfectCode hp hn hC z
          have heq := (hC (st3 a z z z)).2 _ _ hsC
            (st3_closedNb_d1 hn hay (Ne.symm hza)) hc0
            (by rw [constState_eq_st3 hn]; exact st3_closedNb_d0 hn z z z z a)
          have := congrFun heq ⟨0, Nat.lt_of_lt_of_le (by decide) hn⟩
          rw [st3_at_0 rfl, constState] at this; exact hza this.symm
      · exact no_distinct_triple_const_tail hn hC hza hzc htz.symm hac hat' hct' hsC
    rcases closedNb_st3_decomp hn (Or.inr (Or.inr rfl)) huc with rfl | ⟨x, _, rfl⟩ | ⟨y, _, _, hay, rfl⟩ | ⟨t, htz, _, _, hat', hbt', rfl⟩
    · exact absurd huC (h_not_x a hza.symm hab)
    · by_cases hxz : x = z
      · rw [hxz] at huC; exact absurd huC h_not_zbz
      · by_cases hxb : x = b
        · rw [hxb] at huC; exact huC
        · exact absurd huC (h_not_x x hxz hxb)
    · by_cases hyz : y = z
      · rw [hyz] at huC
        have hc0 := extreme_mem_of_perfectCode hp hn hC z
        have heq := (hC (st3 a z z z)).2 _ _ huC (closedNb_refl _ _) hc0
          (by rw [constState_eq_st3 hn]; exact st3_closedNb_d0 hn z z z z a)
        have := congrFun heq ⟨0, Nat.lt_of_lt_of_le (by decide) hn⟩
        rw [st3_at_0 rfl, constState] at this; exact absurd this.symm hza
      · exact absurd huC (h_not_y y hyz hay)
    · exact absurd huC (no_distinct_triple_const_tail hn hC hza hzb htz.symm hab hat' hbt')
  refine ⟨hbb, ?_⟩
  intro z b hzb
  obtain ⟨a, han⟩ := exists_not_mem_of_length_lt [z, b] (by simp; omega)
  have hza : z ≠ a := fun e => han (by simp [e])
  have hba : b ≠ a := fun e => han (by simp [e])
  have hab : a ≠ b := hba.symm
  obtain ⟨u, huC, huc⟩ := (hC (st3 z a b z)).1
  rcases closedNb_st3_decomp hn (Or.inl rfl) huc with rfl | ⟨x, _, rfl⟩ | ⟨y, _, _, hzy, rfl⟩ | ⟨t, _, hzb', _, hzt, hat, rfl⟩
  · have haa := hbb hza
    have heq := (hC (st3 a a b z)).2 _ _ huC (st3_closedNb_d0 hn z a b z a) haa
      (st3_closedNb_d2 hn hza.symm hza.symm hab hab)
    have := congrFun heq ⟨0, Nat.lt_of_lt_of_le (by decide) hn⟩
    rw [st3_at_0 rfl, st3_at_0 rfl] at this; exact absurd this hza
  · have haa := hbb hza
    have heq := (hC (st3 a a b z)).2 _ _ huC (st3_closedNb_d0 hn x a b z a) haa
      (st3_closedNb_d2 hn hza.symm hza.symm hab hab)
    have := congrFun heq ⟨2, Nat.lt_of_lt_of_le (by decide) hn⟩
    rw [st3_at_2 rfl, st3_at_2 rfl] at this; exact absurd this hzb.symm
  · by_cases hyb : y = b
    · rcases hyb with rfl; exact huC
    · have hyy := hbb hzy
      have heq := (hC (st3 y y b z)).2 _ _ huC (st3_closedNb_d0 hn z y b z y) hyy
        (st3_closedNb_d2 hn hzy.symm hzy.symm hyb hyb)
      have := congrFun heq ⟨0, Nat.lt_of_lt_of_le (by decide) hn⟩
      rw [st3_at_0 rfl, st3_at_0 rfl] at this; exact absurd this hzy
  · have haa := hbb hza
    have heq := (hC (st3 a a t z)).2 _ _ huC (st3_closedNb_d0 hn z a t z a) haa
      (st3_closedNb_d2 hn hza.symm hza.symm hat hat)
    have := congrFun heq ⟨0, Nat.lt_of_lt_of_le (by decide) hn⟩
    rw [st3_at_0 rfl, st3_at_0 rfl] at this; exact absurd this hza

/-- Lemma 4: For `4 ≤ p, 3 ≤ n`, covering `st3 a b c z` (pairwise distinct `z, a, b, c`)
    blocks `n = 3` outright and forces `∃ d ∉ {z, a, b, c}, C (st4 a b c d z)` when `4 ≤ n`. -/
theorem forced_four_tuple {p n : Nat} (hp : 4 ≤ p) (hn : 3 ≤ n)
    {C : State p n → Prop} (hC : IsPerfectCode (HanoiAdj (p := p) (n := n)) C)
    {z a b c : Fin p} (hza : z ≠ a) (hzb : z ≠ b) (hzc : z ≠ c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ (_ : 4 ≤ n) (d : Fin p), d ≠ z ∧ d ≠ a ∧ d ≠ b ∧ d ≠ c ∧ C (st4 a b c d z) := by
  have ⟨hbb, hzbb⟩ := forced_bbz_and_zbb hp hn hC
  let w : State p n := st3 a b c z
  let f0 : Fin n := ⟨0, Nat.lt_of_lt_of_le (by decide) hn⟩
  let f1 : Fin n := ⟨1, Nat.lt_of_lt_of_le (by decide) hn⟩
  let f2 : Fin n := ⟨2, Nat.lt_of_lt_of_le (by decide) hn⟩
  obtain ⟨u, huC, huc⟩ := (hC w).1
  have hu_tail : ∀ i : Fin n, 4 ≤ i.val → u i = z := by
    cases huc with
    | inl e => intro i hi; rw [e]; exact st3_tail a b c z (by omega)
    | inr hadj =>
        obtain ⟨d, _, heq, htop⟩ := hadj
        by_cases h4 : d.val < 4
        · intro i hi
          have hwi : w i = z := st3_tail a b c z (by omega)
          exact (heq i (by omega)).trans hwi
        · exfalso
          have hn4 : 4 ≤ n := by have := d.isLt; omega
          let f3 : Fin n := ⟨3, hn4⟩
          have h3lt : f3.val < d.val := by dsimp [f3]; omega
          have ht3 := htop f3 h3lt
          have hu3 : u f3 = w f3 := heq f3 (Fin.ne_of_val_ne (by dsimp [f3]; omega))
          have hw3 : w f3 = z := st3_tail a b c z (by dsimp [f3]; decide)
          have hwd : w d = z := st3_tail a b c z (by omega)
          rw [hu3, hw3, hwd] at ht3
          exact ht3.2 rfl
  have no_tail3_agree : (∀ i : Fin n, 3 ≤ i.val → u i = z) → False := by
    intro hut3
    have hu_cases : (u = st3 a b c z) ∨ (∃ x, u = st3 x b c z) ∨
        (∃ y, y ≠ a ∧ y ≠ b ∧ u = st3 a y c z) ∨ (∃ t, t ≠ a ∧ t ≠ b ∧ u = st3 a b t z) := by
      cases huc with
      | inl e => exact Or.inl e
      | inr hadj =>
          obtain ⟨d, hne, heq, htop⟩ := hadj
          have hd3 : d.val < 3 := by
            apply Classical.byContradiction; intro hge
            exact hne ((hut3 d (by omega)).trans (st3_tail a b c z (by omega)).symm)
          by_cases d0 : d.val = 0
          · have hde : d = f0 := Fin.ext d0
            have hne_10 : f1 ≠ d := Fin.ne_of_val_ne (by dsimp [f1]; omega)
            have hne_20 : f2 ≠ d := Fin.ne_of_val_ne (by dsimp [f2]; omega)
            have hw1 : w f1 = b := st3_at_1 rfl a b c z
            have hw2 : w f2 = c := st3_at_2 rfl a b c z
            right; left; refine ⟨u d, st3_ext hn (congrArg u hde.symm) ?_ ?_ hut3⟩
            · exact (heq f1 hne_10).trans hw1
            · exact (heq f2 hne_20).trans hw2
          · by_cases d1 : d.val = 1
            · have hde : d = f1 := Fin.ext d1
              have h0lt : f0.val < d.val := by dsimp [f0]; omega
              have ht := htop f0 h0lt
              have hne_01 : f0 ≠ d := Fin.ne_of_val_ne (by dsimp [f0]; omega)
              have hne_21 : f2 ≠ d := Fin.ne_of_val_ne (by dsimp [f2]; omega)
              have hw0 : w f0 = a := st3_at_0 rfl a b c z
              have hw2 : w f2 = c := st3_at_2 rfl a b c z
              have hu0 : u f0 = a := by exact (heq f0 hne_01).trans hw0
              have hwd : w d = b := by rw [hde]; exact st3_at_1 rfl a b c z
              rw [hu0, hwd] at ht
              right; right; left; refine ⟨u d, ht.1.symm, (fun e => hne (e.trans hwd.symm)), st3_ext hn hu0 (congrArg u hde.symm) ?_ hut3⟩
              · exact (heq f2 hne_21).trans hw2
            · have d2 : d.val = 2 := by omega
              have hde : d = f2 := Fin.ext d2
              have h0lt : f0.val < d.val := by dsimp [f0]; omega
              have h1lt : f1.val < d.val := by dsimp [f1]; omega
              have ht0 := htop f0 h0lt
              have ht1 := htop f1 h1lt
              have hne_02 : f0 ≠ d := Fin.ne_of_val_ne (by dsimp [f0]; omega)
              have hne_12 : f1 ≠ d := Fin.ne_of_val_ne (by dsimp [f1]; omega)
              have hw0 : w f0 = a := st3_at_0 rfl a b c z
              have hw1 : w f1 = b := st3_at_1 rfl a b c z
              have hu0 : u f0 = a := by exact (heq f0 hne_02).trans hw0
              have hu1 : u f1 = b := by exact (heq f1 hne_12).trans hw1
              have hwd : w d = c := by rw [hde]; exact st3_at_2 rfl a b c z
              rw [hu0, hwd] at ht0; rw [hu1, hwd] at ht1
              right; right; right; refine ⟨u d, ht0.1.symm, ht1.1.symm, st3_ext hn hu0 hu1 (congrArg u hde.symm) hut3⟩
    have kill_x : ∀ x, u = st3 x b c z → False := by
      intro x rfl
      have hmem_bb := hbb hzb
      have heq := (hC (st3 b b c z)).2 _ _ huC (st3_closedNb_d0 hn x b c z b) hmem_bb
        (st3_closedNb_d2 hn hzb.symm hzb.symm hbc hbc)
      have := congrFun heq f2
      rw [st3_at_2 rfl, st3_at_2 rfl] at this; exact hzc.symm this
    have kill_y : ∀ y, y ≠ a → y ≠ b → u = st3 a y c z → False := by
      intro y hya hyb rfl
      by_cases hyz : y = z
      · subst hyz
        have hmem_zcc := hzbb hzc
        have heq := (hC (st3 a c c y)).2 _ _ huC
          (st3_closedNb_d1 hn hya.symm hac) hmem_zcc
          (st3_closedNb_d0 hn y c c y a)
        have := congrFun heq f0
        rw [st3_at_0 rfl, st3_at_0 rfl] at this; exact hza.symm this
      · by_cases hyc : y = c
        · subst hyc
          have hmem_zcc := hzbb hzc
          have heq := (hC (st3 z y y z)).2 _ _ huC
            (st3_closedNb_d0 hn a y y z z) hmem_zcc (closedNb_refl _ _)
          have := congrFun heq f0
          rw [st3_at_0 rfl, st3_at_0 rfl] at this; exact hza.symm this
        · have hmem_yyz := hbb (Ne.symm hyz)
          have heq := (hC (st3 y y c z)).2 _ _ huC
            (st3_closedNb_d0 hn a y c z y) hmem_yyz
            (st3_closedNb_d2 hn hyz hyz hyc hyc)
          have := congrFun heq f2
          rw [st3_at_2 rfl, st3_at_2 rfl] at this; exact hzc this.symm
    have kill_t : ∀ t, t ≠ a → t ≠ b → u = st3 a b t z → False := by
      intro t hta htb rfl
      by_cases htz : t = z
      · subst htz
        have hmem_bb := hbb hzb
        have heq := (hC (st3 b b t t)).2 _ _ huC
          (st3_closedNb_d0 hn a b t t b) hmem_bb (closedNb_refl _ _)
        have := congrFun heq f0
        rw [st3_at_0 rfl, st3_at_0 rfl] at this; exact hab this
      · exact no_distinct_triple_const_tail hn hC hza hzb (Ne.symm htz) hab hta.symm htb.symm huC
    rcases hu_cases with rfl | ⟨x, rfl⟩ | ⟨y, hya, hyb, rfl⟩ | ⟨t, hta, htb, rfl⟩
    · exact kill_x a rfl
    · exact kill_x x rfl
    · exact kill_y y hya hyb rfl
    · exact kill_t t hta htb rfl
  cases huc with
  | inl e =>
      exact absurd (fun i hi => by rw [e]; exact st3_tail a b c z hi) no_tail3_agree
  | inr hadj =>
      obtain ⟨d_mv, hdne, heq, htop⟩ := hanoiAdj_symm hadj
      have hd3 : d_mv.val = 3 := by
        by_cases hlt : d_mv.val < 3
        · exfalso
          apply no_tail3_agree
          intro i hi
          rw [← heq i (by omega)]
          exact st3_tail a b c z hi
        · by_cases hgt : 3 < d_mv.val
          · exfalso
            have hn4 : 4 ≤ n := by have := d_mv.isLt; omega
            let f3 : Fin n := ⟨3, hn4⟩
            have h3lt : f3.val < d_mv.val := by dsimp [f3]; omega
            have ht3 := htop f3 h3lt
            have hw3 : w f3 = z := st3_tail a b c z (by dsimp [f3]; decide)
            have hwd : w d_mv = z := st3_tail a b c z (by omega)
            rw [hw3, hwd] at ht3
            exact ht3.1 rfl
          · omega
      have hn4 : 4 ≤ n := by have := d_mv.isLt; omega
      let f3 : Fin n := ⟨3, hn4⟩
      have hdm : d_mv = f3 := Fin.ext hd3
      let d_val := u f3
      have hdz : d_val ≠ z := by
        intro hz
        have heq_w : w f3 = z := st3_tail a b c z (by dsimp [f3]; decide)
        change u f3 = z at hz
        rw [← hdm] at hz heq_w
        exact hdne (heq_w.trans hz.symm)
      have h0lt3 : f0.val < d_mv.val := by dsimp [f0]; omega
      have h1lt3 : f1.val < d_mv.val := by dsimp [f1]; omega
      have h2lt3 : f2.val < d_mv.val := by dsimp [f2]; omega
      have hda : d_val ≠ a := by
        have ht0 := htop f0 h0lt3
        have hw0 : w f0 = a := st3_at_0 rfl a b c z
        rw [hw0, hdm] at ht0; exact ht0.2.symm
      have hdb : d_val ≠ b := by
        have ht1 := htop f1 h1lt3
        have hw1 : w f1 = b := st3_at_1 rfl a b c z
        rw [hw1, hdm] at ht1; exact ht1.2.symm
      have hdc : d_val ≠ c := by
        have ht2 := htop f2 h2lt3
        have hw2 : w f2 = c := st3_at_2 rfl a b c z
        rw [hw2, hdm] at ht2; exact ht2.2.symm
      have hne_03 : f0 ≠ d_mv := Fin.ne_of_val_ne (by dsimp [f0]; omega)
      have hne_13 : f1 ≠ d_mv := Fin.ne_of_val_ne (by dsimp [f1]; omega)
      have hne_23 : f2 ≠ d_mv := Fin.ne_of_val_ne (by dsimp [f2]; omega)
      have hu_st4 : u = st4 a b c d_val z := by
        apply st4_ext hn4
        · rw [← heq f0 hne_03]; exact st3_at_0 rfl a b c z
        · rw [← heq f1 hne_13]; exact st3_at_1 rfl a b c z
        · rw [← heq f2 hne_23]; exact st3_at_2 rfl a b c z
        · rfl
        · exact hu_tail
      exact ⟨hn4, d_val, hdz, hda, hdb, hdc, hu_st4 ▸ huC⟩

/-- Clean helper for `p = 5, 4 ≤ n` impossibility (small local context, fast elaboration). -/
theorem no_perfectCode_hanoi_p5 {n : Nat} (hn : 3 ≤ n)
    {C : State 5 n → Prop} (hC : IsPerfectCode (HanoiAdj (p := 5) (n := n)) C) : False := by
  let z0 : Fin 5 := ⟨0, by decide⟩
  let a1 : Fin 5 := ⟨1, by decide⟩
  let b2 : Fin 5 := ⟨2, by decide⟩
  let c3 : Fin 5 := ⟨3, by decide⟩
  let c4 : Fin 5 := ⟨4, by decide⟩
  have h01 : z0 ≠ a1 := by decide
  have h02 : z0 ≠ b2 := by decide
  have h03 : z0 ≠ c3 := by decide
  have h04 : z0 ≠ c4 := by decide
  have h12 : a1 ≠ b2 := by decide
  have h13 : a1 ≠ c3 := by decide
  have h14 : a1 ≠ c4 := by decide
  have h23 : b2 ≠ c3 := by decide
  have h24 : b2 ≠ c4 := by decide
  have h34 : c3 ≠ c4 := by decide
  obtain ⟨hn4, d1, hd1z, hd13, hd14, hd1a, hCd1⟩ :=
    forced_four_tuple (by decide) hn hC h03 h04 h01 h34 h13.symm h14.symm
  have hd1_eq : d1 = b2 := by
    have : d1.val < 5 := d1.isLt
    have v0 : d1.val ≠ 0 := fun e => hd1z (Fin.ext e)
    have v1 : d1.val ≠ 1 := fun e => hd1a (Fin.ext e)
    have v3 : d1.val ≠ 3 := fun e => hd13 (Fin.ext e)
    have v4 : d1.val ≠ 4 := fun e => hd14 (Fin.ext e)
    exact Fin.ext (by omega)
  rw [hd1_eq] at hCd1
  obtain ⟨_, d2, hd2z, hd22, hd24, hd2a, hCd2⟩ :=
    forced_four_tuple (by decide) hn hC h02 h04 h01 h24 h12.symm h14.symm
  have hd2_eq : d2 = c3 := by
    have : d2.val < 5 := d2.isLt
    have v0 : d2.val ≠ 0 := fun e => hd2z (Fin.ext e)
    have v1 : d2.val ≠ 1 := fun e => hd2a (Fin.ext e)
    have v2 : d2.val ≠ 2 := fun e => hd22 (Fin.ext e)
    have v4 : d2.val ≠ 4 := fun e => hd24 (Fin.ext e)
    exact Fin.ext (by omega)
  rw [hd2_eq] at hCd2
  obtain ⟨_, d3, hd3z, hd32, hd33, hd3a, hCd3⟩ :=
    forced_four_tuple (by decide) hn hC h02 h03 h01 h23 h12.symm h13.symm
  have hd3_eq : d3 = c4 := by
    have : d3.val < 5 := d3.isLt
    have v0 : d3.val ≠ 0 := fun e => hd3z (Fin.ext e)
    have v1 : d3.val ≠ 1 := fun e => hd3a (Fin.ext e)
    have v2 : d3.val ≠ 2 := fun e => hd32 (Fin.ext e)
    have v3 : d3.val ≠ 3 := fun e => hd33 (Fin.ext e)
    exact Fin.ext (by omega)
  rw [hd3_eq] at hCd3
  obtain ⟨_, d4, hd4z, hd43', hd42', hd4a', hCd4⟩ :=
    forced_four_tuple (by decide) hn hC h04 h03 h01 h34.symm h14.symm h13.symm
  have hd4_eq : d4 = b2 := by
    have : d4.val < 5 := d4.isLt
    have v0 : d4.val ≠ 0 := fun e => hd4z (Fin.ext e)
    have v1 : d4.val ≠ 1 := fun e => hd4a' (Fin.ext e)
    have v3 : d4.val ≠ 3 := fun e => hd42' (Fin.ext e)
    have v4 : d4.val ≠ 4 := fun e => hd43' (Fin.ext e)
    exact Fin.ext (by omega)
  rw [hd4_eq] at hCd4
  let f0 : Fin n := ⟨0, Nat.lt_of_lt_of_le (by decide) hn4⟩
  let f1 : Fin n := ⟨1, Nat.lt_of_lt_of_le (by decide) hn4⟩
  let f2 : Fin n := ⟨2, Nat.lt_of_lt_of_le (by decide) hn4⟩
  let f3 : Fin n := ⟨3, hn4⟩
  let w : State 5 n := st4 z0 a1 a1 b2 z0
  obtain ⟨u, huC, huc⟩ := (hC w).1
  have h_utail : ∀ i : Fin n, 4 ≤ i.val → u i = z0 := by
    refine hanoiAdj_tail_preserved (k := 4) (fun i hi => st4_tail z0 a1 a1 b2 z0 hi) ?_ huc
    exact ⟨f0, by dsimp [f0]; decide, st4_at_0 rfl z0 a1 a1 b2 z0⟩
  have kill_d0 : ∀ x : Fin 5, u = st4 x a1 a1 b2 z0 → False := by
    intro x rfl
    by_cases hxb : x = b2
    · subst hxb
      have heq := (hC (st4 b2 c4 a1 b2 z0)).2 _ _ huC
        (st4_closedNb_d1 hn4 h12.symm h24) hCd1
        (st4_closedNb_d0 hn4 c3 c4 a1 b2 z0 b2)
      have := congrFun heq f0
      rw [st4_at_0 rfl, st4_at_0 rfl] at this; exact h23 this
    · have heq := (hC (st4 c3 a1 a1 b2 z0)).2 _ _ huC
        (st4_closedNb_d0 hn4 x a1 a1 b2 z0 c3) hCd1
        (st4_closedNb_d1 hn4 h34 h13.symm)
      have := congrFun heq f1
      rw [st4_at_1 rfl, st4_at_1 rfl] at this; exact h14 this
  cases huc with
  | inl e => exact kill_d0 z0 e
  | inr hadj =>
      obtain ⟨dmv, hdne, heq, htop⟩ := hadj
      have hdmv4 : dmv.val < 4 := by
        apply Classical.byContradiction; intro hge
        have h1 := h_utail dmv (by omega)
        have h2 : w dmv = z0 := st4_tail z0 a1 a1 b2 z0 (by omega)
        exact hdne (h1.trans h2.symm)
      by_cases d0 : dmv.val = 0
      · have hdm : dmv = f0 := Fin.ext d0
        have hne1 : f1 ≠ dmv := Fin.ne_of_val_ne (by dsimp [f1]; omega)
        have hne2 : f2 ≠ dmv := Fin.ne_of_val_ne (by dsimp [f2]; omega)
        have hne3 : f3 ≠ dmv := Fin.ne_of_val_ne (by dsimp [f3]; omega)
        apply kill_d0 (u dmv)
        apply st4_ext hn4 (congrArg u hdm.symm)
        · exact (heq f1 hne1).trans (st4_at_1 rfl z0 a1 a1 b2 z0)
        · exact (heq f2 hne2).trans (st4_at_2 rfl z0 a1 a1 b2 z0)
        · exact (heq f3 hne3).trans (st4_at_3 rfl z0 a1 a1 b2 z0)
        · exact h_utail
      · by_cases d1_eq : dmv.val = 1
        · have hdm : dmv = f1 := Fin.ext d1_eq
          have h0lt : f0.val < dmv.val := by dsimp [f0]; omega
          have ht0 := htop f0 h0lt
          have hne0 : f0 ≠ dmv := Fin.ne_of_val_ne (by dsimp [f0]; omega)
          have hne2 : f2 ≠ dmv := Fin.ne_of_val_ne (by dsimp [f2]; omega)
          have hne3 : f3 ≠ dmv := Fin.ne_of_val_ne (by dsimp [f3]; omega)
          have hu0 : u f0 = z0 := by exact (heq f0 hne0).trans (st4_at_0 rfl z0 a1 a1 b2 z0)
          have hw1 : w dmv = a1 := by rw [hdm]; exact st4_at_1 rfl z0 a1 a1 b2 z0
          rw [hu0, hw1] at ht0
          let y := u dmv
          have hy0 : y ≠ z0 := ht0.1.symm
          have hy1 : y ≠ a1 := by
            have h := hdne; rw [hw1] at h; exact h
          have hu_eq : u = st4 z0 y a1 b2 z0 := by
            apply st4_ext hn4 hu0 (congrArg u hdm.symm)
            · exact (heq f2 hne2).trans (st4_at_2 rfl z0 a1 a1 b2 z0)
            · exact (heq f3 hne3).trans (st4_at_3 rfl z0 a1 a1 b2 z0)
            · exact h_utail
          rw [hu_eq] at huC
          by_cases hy2 : y = b2
          · rw [hy2] at huC
            have heq' := (hC (st4 c3 b2 a1 b2 z0)).2 _ _ huC
              (st4_closedNb_d0 hn4 z0 b2 a1 b2 z0 c3) hCd1
              (st4_closedNb_d1 hn4 h34 h23.symm)
            have := congrFun heq' f0
            rw [st4_at_0 rfl, st4_at_0 rfl] at this; exact h03 this
          · by_cases hy3 : y = c3
            · rw [hy3] at huC
              have heq' := (hC (st4 z0 c3 a1 b2 z0)).2 _ _ huC (closedNb_refl _ _) hCd4
                (st4_closedNb_d0 hn4 c4 c3 a1 b2 z0 z0)
              have := congrFun heq' f0
              rw [st4_at_0 rfl, st4_at_0 rfl] at this; exact h04 this
            · have hy4 : y = c4 := by
                have := y.isLt
                have v0 : y.val ≠ 0 := fun e => hy0 (Fin.ext e)
                have v1 : y.val ≠ 1 := fun e => hy1 (Fin.ext e)
                have v2 : y.val ≠ 2 := fun e => hy2 (Fin.ext e)
                have v3 : y.val ≠ 3 := fun e => hy3 (Fin.ext e)
                exact Fin.ext (by omega)
              rw [hy4] at huC
              have heq' := (hC (st4 z0 c4 a1 b2 z0)).2 _ _ huC (closedNb_refl _ _) hCd1
                (st4_closedNb_d0 hn4 c3 c4 a1 b2 z0 z0)
              have := congrFun heq' f0
              rw [st4_at_0 rfl, st4_at_0 rfl] at this; exact h03 this
        · by_cases d2_eq : dmv.val = 2
          · have hdm : dmv = f2 := Fin.ext d2_eq
            have h1lt : f1.val < dmv.val := by dsimp [f1]; omega
            have ht1 := htop f1 h1lt
            have hu1 : u f1 = a1 := (heq f1 (Fin.ne_of_val_ne (by dsimp [f1]; omega))).trans (st4_at_1 rfl z0 a1 a1 b2 z0)
            have hw2 : w dmv = a1 := by rw [hdm]; exact st4_at_2 rfl z0 a1 a1 b2 z0
            rw [hu1, hw2] at ht1
            exact ht1.2 rfl
          · have d3_eq : dmv.val = 3 := by omega
            have hdm : dmv = f3 := Fin.ext d3_eq
            have h0lt : f0.val < dmv.val := by dsimp [f0]; omega
            have h1lt : f1.val < dmv.val := by dsimp [f1]; omega
            have ht0 := htop f0 h0lt
            have ht1 := htop f1 h1lt
            have hne0 : f0 ≠ dmv := Fin.ne_of_val_ne (by dsimp [f0]; omega)
            have hne1 : f1 ≠ dmv := Fin.ne_of_val_ne (by dsimp [f1]; omega)
            have hne2 : f2 ≠ dmv := Fin.ne_of_val_ne (by dsimp [f2]; omega)
            have hu0 : u f0 = z0 := by exact (heq f0 hne0).trans (st4_at_0 rfl z0 a1 a1 b2 z0)
            have hu1 : u f1 = a1 := by exact (heq f1 hne1).trans (st4_at_1 rfl z0 a1 a1 b2 z0)
            have hw3 : w dmv = b2 := by rw [hdm]; exact st4_at_3 rfl z0 a1 a1 b2 z0
            rw [hu0, hw3] at ht0
            rw [hu1, hw3] at ht1
            let dv := u dmv
            have hdz' : dv ≠ z0 := ht0.1.symm
            have hda' : dv ≠ a1 := ht1.1.symm
            have hdb' : dv ≠ b2 := by
              have h := hdne; rw [hw3] at h; exact h
            have hu_eq : u = st4 z0 a1 a1 dv z0 := by
              apply st4_ext hn4 hu0 hu1
              · exact (heq f2 hne2).trans (st4_at_2 rfl z0 a1 a1 b2 z0)
              · exact congrArg u hdm.symm
              · exact h_utail
            rw [hu_eq] at huC
            by_cases hdc3 : dv = c3
            · rw [hdc3] at huC
              have heq' := (hC (st4 b2 a1 a1 c3 z0)).2 _ _ huC
                (st4_closedNb_d0 hn4 z0 a1 a1 c3 z0 b2) hCd2
                (st4_closedNb_d1 hn4 h24 h12.symm)
              have := congrFun heq' f0
              rw [st4_at_0 rfl, st4_at_0 rfl] at this; exact h02 this
            · have hdc4 : dv = c4 := by
                have := dv.isLt
                have v0 : dv.val ≠ 0 := fun e => hdz' (Fin.ext e)
                have v1 : dv.val ≠ 1 := fun e => hda' (Fin.ext e)
                have v2 : dv.val ≠ 2 := fun e => hdb' (Fin.ext e)
                have v3 : dv.val ≠ 3 := fun e => hdc3 (Fin.ext e)
                exact Fin.ext (by omega)
              rw [hdc4] at huC
              have heq' := (hC (st4 b2 a1 a1 c4 z0)).2 _ _ huC
                (st4_closedNb_d0 hn4 z0 a1 a1 c4 z0 b2) hCd3
                (st4_closedNb_d1 hn4 h23 h12.symm)
              have := congrFun heq' f0
              rw [st4_at_0 rfl, st4_at_0 rfl] at this; exact h02 this

/-- Main Impossibility Theorem: No Hanoi graph `H_p^n` with `4 ≤ p` and `3 ≤ n` admits a 1-perfect code. -/
theorem no_perfectCode_hanoi_of_ge_four_ge_three {p n : Nat} (hp : 4 ≤ p) (hn : 3 ≤ n) :
    ¬ ∃ C : State p n → Prop, IsPerfectCode (HanoiAdj (p := p) (n := n)) C := by
  rintro ⟨C, hC⟩
  let z0 : Fin p := ⟨0, by omega⟩
  let a1 : Fin p := ⟨1, by omega⟩
  let b2 : Fin p := ⟨2, by omega⟩
  let c3 : Fin p := ⟨3, by omega⟩
  have h01 : z0 ≠ a1 := by simp [z0, a1, Fin.ext_iff]
  have h02 : z0 ≠ b2 := by simp [z0, b2, Fin.ext_iff]
  have h03 : z0 ≠ c3 := by simp [z0, c3, Fin.ext_iff]
  have h12 : a1 ≠ b2 := by simp [a1, b2, Fin.ext_iff]
  have h13 : a1 ≠ c3 := by simp [a1, c3, Fin.ext_iff]
  have h23 : b2 ≠ c3 := by simp [b2, c3, Fin.ext_iff]
  obtain ⟨hn4, d, hdz, hda, hdb, hdc, hC_d⟩ :=
    forced_four_tuple hp hn hC h01 h02 h03 h12 h13 h23
  by_cases hp4 : p = 4
  · subst hp4
    have hlt := d.isLt
    have d0 : d.val ≠ 0 := fun e => hdz (Fin.ext (by dsimp [z0]; exact e))
    have d1 : d.val ≠ 1 := fun e => hda (Fin.ext (by dsimp [a1]; exact e))
    have d2 : d.val ≠ 2 := fun e => hdb (Fin.ext (by dsimp [b2]; exact e))
    have d3 : d.val ≠ 3 := fun e => hdc (Fin.ext (by dsimp [c3]; exact e))
    omega
  · by_cases hp6 : 6 ≤ p
    · obtain ⟨e, hen⟩ := exists_not_mem_of_length_lt [z0, a1, b2, c3, d] (by simp; omega)
      have he0 : z0 ≠ e := fun h => hen (by simp [h])
      have he1 : a1 ≠ e := fun h => hen (by simp [h])
      have he2 : b2 ≠ e := fun h => hen (by simp [h])
      have he3 : c3 ≠ e := fun h => hen (by simp [h])
      have hed : d ≠ e := fun h => hen (by simp [h])
      obtain ⟨_, f, _, hfa, hfb, hfe, hC_f⟩ :=
        forced_four_tuple hp hn hC h01 h02 he0 h12 he1 he2
      let br : State p n := st4 a1 b2 e d z0
      have hbr1 : ClosedNb (HanoiAdj (p := p) (n := n)) (st4 a1 b2 c3 d z0) br :=
        st4_closedNb_d2 hn4 h13 h23 he1 he2
      have hbr2 : ClosedNb (HanoiAdj (p := p) (n := n)) (st4 a1 b2 e f z0) br :=
        st4_closedNb_d3 hn4 hfa.symm hfb.symm hfe.symm hda.symm hdb.symm hed.symm
      have heq := (hC br).2 _ _ hC_d hbr1 hC_f hbr2
      have h2eq := congrFun heq ⟨2, Nat.lt_of_lt_of_le (by decide) hn4⟩
      rw [st4_at_2 rfl, st4_at_2 rfl] at h2eq
      exact he3 h2eq
    · have hp5 : p = 5 := by omega
      subst hp5
      exact no_perfectCode_hanoi_p5 hn hC

/-- Complete characterization of 1-perfect code existence in Hanoi graphs `H_p^n` (`p ≥ 1, n ≥ 1`). -/
theorem exists_perfectCode_hanoi_iff (p n : Nat) (hp : 1 ≤ p) (hn : 1 ≤ n) :
    (∃ C : State p n → Prop, IsPerfectCode (HanoiAdj (p := p) (n := n)) C) ↔ p ≤ 3 ∨ n ≤ 2 := by
  constructor
  · intro hex
    by_cases h : p ≤ 3 ∨ n ≤ 2
    · exact h
    · exfalso
      have hp4 : 4 ≤ p := by omega
      have hn3 : 3 ≤ n := by omega
      exact no_perfectCode_hanoi_of_ge_four_ge_three hp4 hn3 hex
  · intro h
    cases h with
    | inl hp3 =>
        by_cases h1 : p = 1
        · subst h1; exact hanoi_perfectCode_p1 n
        · by_cases h2 : p = 2
          · subst h2; exact hanoi_perfectCode_p2 hn
          · have h3 : p = 3 := by omega
            subst h3; exact hanoi_perfectCode_p3 n
    | inr hn2 =>
        by_cases h1 : n = 1
        · subst h1; exact hanoi_perfectCode_n1 hp
        · have h2 : n = 2 := by omega
          subst h2; exact hanoi_perfectCode_n2 hp

/-! ## Section 1.4: Universal 1-Perfect Codes in Sierpiński Graphs `S_p^n`

The code is described by a block-parsing automaton reading the discs from the largest
(`n - 1`) down to the smallest (`0`). State `none` = no open block, `some c` = an open block
started by peg `c`; reading `c` again closes the block. A state is a codeword iff the word
(prefixed by a virtual peg `z` when `n` is odd) splits completely into blocks `c (≠c)* c`. -/

def sstep {p : Nat} (s : Option (Fin p)) (x : Fin p) : Option (Fin p) :=
  match s with
  | none => some x
  | some c => if x = c then none else some c

theorem sstep_sstep {p : Nat} (s : Option (Fin p)) (x : Fin p) : sstep (sstep s x) x = s := by
  cases s with
  | none => simp [sstep]
  | some c =>
    by_cases h : x = c
    · subst h; simp [sstep]
    · simp [sstep, h]

theorem sstep_eq_none {p : Nat} {s : Option (Fin p)} {x : Fin p} (h : sstep s x = none) :
    s = some x := by
  cases s with
  | none => simp [sstep] at h
  | some c =>
    by_cases hc : x = c
    · rw [hc]
    · simp [sstep, hc] at h

def iterStep {p : Nat} (s : Option (Fin p)) (x : Fin p) : Nat → Option (Fin p)
  | 0 => s
  | t + 1 => sstep (iterStep s x t) x

theorem iterStep_eq {p : Nat} (s : Option (Fin p)) (x : Fin p) (t : Nat) :
    iterStep s x t = if t % 2 = 0 then s else sstep s x := by
  induction t with
  | zero =>
    show s = if 0 % 2 = 0 then s else sstep s x
    rw [ite_eq_left (show 0 % 2 = 0 by decide)]
  | succ t ih =>
    show sstep (iterStep s x t) x = _
    rw [ih]
    by_cases ht : t % 2 = 0
    · have h1 : ¬ (t + 1) % 2 = 0 := by omega
      rw [ite_eq_left ht, ite_eq_right h1]
    · have h1 : (t + 1) % 2 = 0 := by omega
      rw [ite_eq_right ht, ite_eq_left h1, sstep_sstep]

/-- Key automaton identity behind the Sierpiński bridge edges `W i j^h ~ W j i^h`. -/
theorem sier_key {p : Nat} (s : Option (Fin p)) {i j : Fin p} (hij : i ≠ j) {h : Nat}
    (hh : 1 ≤ h) :
    iterStep (sstep s j) i h = none ↔ iterStep (sstep s i) j (h - 1) = none := by
  rw [iterStep_eq, iterStep_eq]
  by_cases he : h % 2 = 0
  · have ho : ¬ (h - 1) % 2 = 0 := by omega
    rw [ite_eq_left he, ite_eq_right ho]
    cases s with
    | none => simp [sstep, Ne.symm hij]
    | some c =>
      by_cases hic : i = c
      · subst hic; simp [sstep, Ne.symm hij]
      · by_cases hjc : j = c
        · subst hjc; simp [sstep, hic]
        · simp [sstep, hic, hjc]
  · have ho : (h - 1) % 2 = 0 := by omega
    rw [ite_eq_right he, ite_eq_left ho]
    cases s with
    | none => simp [sstep, hij]
    | some c =>
      by_cases hic : i = c
      · subst hic; simp [sstep, Ne.symm hij]
      · by_cases hjc : j = c
        · subst hjc; simp [sstep, hic]
        · simp [sstep, hic, hjc]

/-- State of the automaton after reading the `m` largest discs of `u`. -/
def sscan {p n : Nat} (s0 : Option (Fin p)) (u : State p n) : Nat → Option (Fin p)
  | 0 => s0
  | m + 1 => if hm : m < n then sstep (sscan s0 u m) (u ⟨n - 1 - m, by omega⟩) else sscan s0 u m

theorem sscan_succ {p n : Nat} (s0 : Option (Fin p)) (u : State p n) {m : Nat} (hm : m < n) :
    sscan s0 u (m + 1) = sstep (sscan s0 u m) (u ⟨n - 1 - m, by omega⟩) := by
  show (if hm' : m < n then sstep (sscan s0 u m) (u ⟨n - 1 - m, by omega⟩) else sscan s0 u m) =
    sstep (sscan s0 u m) (u ⟨n - 1 - m, by omega⟩)
  rw [dite_eq_left hm]

theorem sscan_succ_ge {p n : Nat} (s0 : Option (Fin p)) (u : State p n) {m : Nat}
    (hm : ¬ m < n) : sscan s0 u (m + 1) = sscan s0 u m := by
  show (if hm' : m < n then sstep (sscan s0 u m) (u ⟨n - 1 - m, by omega⟩) else sscan s0 u m) =
    sscan s0 u m
  rw [dite_eq_right hm]

theorem sscan_congr {p n : Nat} (s0 : Option (Fin p)) {u v : State p n} :
    ∀ m : Nat, (∀ i : Fin n, n - m ≤ i.val → u i = v i) → sscan s0 u m = sscan s0 v m
  | 0, _ => rfl
  | m + 1, h => by
    by_cases hm : m < n
    · rw [sscan_succ s0 u hm, sscan_succ s0 v hm,
        sscan_congr s0 m (fun i hi => h i (by omega)),
        h ⟨n - 1 - m, by omega⟩ (by show n - (m + 1) ≤ n - 1 - m; omega)]
    · rw [sscan_succ_ge s0 u hm, sscan_succ_ge s0 v hm]
      exact sscan_congr s0 m (fun i hi => h i (by omega))

theorem sscan_block {p n : Nat} (s0 : Option (Fin p)) (u : State p n) (j : Fin p) (m : Nat) :
    ∀ t : Nat, m + t ≤ n → (∀ k : Fin n, n - (m + t) ≤ k.val → k.val < n - m → u k = j) →
      sscan s0 u (m + t) = iterStep (sscan s0 u m) j t
  | 0, _, _ => rfl
  | t + 1, hle, hj => by
    have hlt : m + t < n := by omega
    show sscan s0 u (m + (t + 1)) = sstep (iterStep (sscan s0 u m) j t) j
    rw [show m + (t + 1) = (m + t) + 1 by omega, sscan_succ s0 u hlt,
      sscan_block s0 u j m t (by omega) (fun k hk1 hk2 => hj k (by omega) hk2),
      hj ⟨n - 1 - (m + t), by omega⟩ (by show n - (m + (t + 1)) ≤ n - 1 - (m + t); omega)
        (by show n - 1 - (m + t) < n - m; omega)]

def sierStart {p : Nat} (z : Fin p) (n : Nat) : Option (Fin p) :=
  if n % 2 = 0 then none else some z

/-- The explicit Sierpiński 1-perfect code. -/
def sierCode {p n : Nat} (z : Fin p) (u : State p n) : Prop :=
  sscan (sierStart z n) u n = none

theorem sier_const_lettered {p n : Nat} (z : Fin p) (hn : 1 ≤ n) (v : State p n) (j : Fin p)
    (hv : ∀ k : Fin n, v k = j) : sscan (sierStart z n) v (n - 1) ≠ none := by
  have hb := sscan_block (sierStart z n) v j 0 (n - 1) (by omega) (fun k _ _ => hv k)
  rw [Nat.zero_add] at hb
  rw [hb, iterStep_eq]
  show (if (n - 1) % 2 = 0 then sierStart z n else sstep (sierStart z n) j) ≠ none
  unfold sierStart
  by_cases he : n % 2 = 0
  · have ho : ¬ (n - 1) % 2 = 0 := by omega
    rw [ite_eq_right ho, ite_eq_left he]; simp [sstep]
  · have ho : (n - 1) % 2 = 0 := by omega
    rw [ite_eq_left ho, ite_eq_right he]; simp

theorem sier_extra_iff {p n : Nat} (s0 : Option (Fin p)) {c v : State p n} (hn : 1 ≤ n)
    (h : Fin n) (hh : 1 ≤ h.val) (hne : c h ≠ v h)
    (habove : ∀ i : Fin n, h.val < i.val → c i = v i)
    (hbelow : ∀ k : Fin n, k.val < h.val → c k = v h ∧ v k = c h) :
    sscan s0 c n = none ↔ sscan s0 v (n - 1) = none := by
  have hlt := h.isLt
  obtain ⟨m0, hm0def⟩ : ∃ m0, m0 = n - 1 - h.val := ⟨_, rfl⟩
  have hs : sscan s0 c m0 = sscan s0 v m0 :=
    sscan_congr s0 m0 (fun i hi => habove i (by omega))
  have hm0 : m0 < n := by omega
  have hidx : (⟨n - 1 - m0, by omega⟩ : Fin n) = h :=
    Fin.ext (by show n - 1 - m0 = h.val; omega)
  have hc1 : sscan s0 c (m0 + 1) = sstep (sscan s0 v m0) (c h) := by
    rw [sscan_succ s0 c hm0, hs, hidx]
  have hv1 : sscan s0 v (m0 + 1) = sstep (sscan s0 v m0) (v h) := by
    rw [sscan_succ s0 v hm0, hidx]
  have hcb := sscan_block s0 c (v h) (m0 + 1) h.val (by omega)
    (fun k _ hk2 => (hbelow k (by omega)).1)
  have hvb := sscan_block s0 v (c h) (m0 + 1) (h.val - 1) (by omega)
    (fun k _ hk2 => (hbelow k (by omega)).2)
  rw [hc1] at hcb
  rw [hv1] at hvb
  have e1 : m0 + 1 + h.val = n := by omega
  have e2 : m0 + 1 + (h.val - 1) = n - 1 := by omega
  rw [e1] at hcb
  rw [e2] at hvb
  rw [hcb, hvb]
  exact sier_key (sscan s0 v m0) (Ne.symm hne) hh

theorem exists_min_nat (P : Nat → Prop) :
    ∀ N k, k < N → P k → ∃ m, P m ∧ ∀ j, j < m → ¬ P j := by
  intro N
  induction N with
  | zero => intro k hk; exact absurd hk (Nat.not_lt_zero _)
  | succ N ih =>
    intro k hk hPk
    by_cases h : ∃ j, j < k ∧ P j
    · obtain ⟨j, hj, hPj⟩ := h
      exact ih j (by omega) hPj
    · exact ⟨k, hPk, fun j hj hPj => h ⟨j, hj, hPj⟩⟩

theorem sier_extra_exists {p n : Nat} (v : State p n) (h : Fin n) (j : Fin p)
    (hbelow : ∀ k : Fin n, k.val < h.val → v k = j) :
    ∃ e : State p n, e h = j ∧ (∀ i : Fin n, h.val < i.val → e i = v i) ∧
      (∀ k : Fin n, k.val < h.val → e k = v h ∧ v k = e h) := by
  refine ⟨fun k => if h.val < k.val then v k else if k.val = h.val then j else v h, ?_, ?_, ?_⟩
  · show (if h.val < h.val then v h else if h.val = h.val then j else v h) = j
    rw [ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl]
  · intro i hi
    show (if h.val < i.val then v i else if i.val = h.val then j else v h) = v i
    rw [ite_eq_left hi]
  · intro k hk
    have h1 : ¬ h.val < k.val := by omega
    have h2 : ¬ k.val = h.val := by omega
    refine ⟨?_, ?_⟩
    · show (if h.val < k.val then v k else if k.val = h.val then j else v h) = v h
      rw [ite_eq_right h1, ite_eq_right h2]
    · show v k = (if h.val < h.val then v h else if h.val = h.val then j else v h)
      rw [ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl]; exact hbelow k hk

theorem sier_nb_cases {p n : Nat} {c v : State p n}
    (hcv : ClosedNb (SierpinskiAdj (p := p) (n := n)) c v) :
    (∀ i : Fin n, 1 ≤ i.val → c i = v i) ∨
    (∃ h : Fin n, 1 ≤ h.val ∧ c h ≠ v h ∧ (∀ i : Fin n, h.val < i.val → c i = v i) ∧
      (∀ k : Fin n, k.val < h.val → c k = v h ∧ v k = c h)) := by
  rcases hcv with heq | ⟨h, hne, habove, hbelow⟩
  · left; intro i _; rw [heq]
  · by_cases h0 : h.val = 0
    · left; intro i hi; exact habove i (by omega)
    · right; exact ⟨h, by omega, hne, habove, hbelow⟩

theorem sier_extra_unique {p n : Nat} {c₁ c₂ v : State p n} (hn : 1 ≤ n)
    {h₁ h₂ : Fin n} (hh₁ : 1 ≤ h₁.val) (hh₂ : 1 ≤ h₂.val)
    (hne₁ : c₁ h₁ ≠ v h₁) (ha₁ : ∀ i : Fin n, h₁.val < i.val → c₁ i = v i)
    (hb₁ : ∀ k : Fin n, k.val < h₁.val → c₁ k = v h₁ ∧ v k = c₁ h₁)
    (hne₂ : c₂ h₂ ≠ v h₂) (ha₂ : ∀ i : Fin n, h₂.val < i.val → c₂ i = v i)
    (hb₂ : ∀ k : Fin n, k.val < h₂.val → c₂ k = v h₂ ∧ v k = c₂ h₂) : c₁ = c₂ := by
  have f0lt : 0 < n := by omega
  have e₁ : v ⟨0, f0lt⟩ = c₁ h₁ := (hb₁ ⟨0, f0lt⟩ (by show 0 < h₁.val; omega)).2
  have e₂ : v ⟨0, f0lt⟩ = c₂ h₂ := (hb₂ ⟨0, f0lt⟩ (by show 0 < h₂.val; omega)).2
  have hval : h₁.val = h₂.val := by
    apply Classical.byContradiction; intro hne
    by_cases hl : h₁.val < h₂.val
    · have h3 := (hb₂ h₁ hl).2
      exact hne₁ (by rw [h3, ← e₂, e₁])
    · have hl' : h₂.val < h₁.val := by omega
      have h3 := (hb₁ h₂ hl').2
      exact hne₂ (by rw [h3, ← e₁, e₂])
  have hh : h₁ = h₂ := Fin.ext hval
  rw [← hh] at ha₂ hb₂ e₂
  funext i
  by_cases hi : h₁.val < i.val
  · rw [ha₁ i hi, ha₂ i hi]
  · by_cases hi' : i.val = h₁.val
    · have hih : i = h₁ := Fin.ext hi'
      rw [hih, ← e₁, ← e₂]
    · have hk : i.val < h₁.val := by omega
      rw [(hb₁ i hk).1, (hb₂ i hk).1]

/-- Main Sierpiński theorem: `sierCode z` is a 1-perfect code of `S_p^n` for every `n ≥ 1`. -/
theorem sierCode_perfect {p n : Nat} (z : Fin p) (hn : 1 ≤ n) :
    IsPerfectCode (SierpinskiAdj (p := p) (n := n)) (sierCode z) := by
  intro v
  obtain ⟨f0, hf0⟩ : ∃ f : Fin n, f.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
  have hsucc : ∀ u : State p n, sscan (sierStart z n) u n =
      sstep (sscan (sierStart z n) u (n - 1)) (u f0) := by
    intro u
    have h1 : n - 1 < n := by omega
    have hs := sscan_succ (sierStart z n) u h1
    rw [show n - 1 + 1 = n by omega] at hs
    rw [hs]
    have hidx : (⟨n - 1 - (n - 1), by omega⟩ : Fin n) = f0 :=
      Fin.ext (by show n - 1 - (n - 1) = f0.val; omega)
    rw [hidx]
  constructor
  · cases hs1 : sscan (sierStart z n) v (n - 1) with
    | some x =>
      refine ⟨setDisc v f0 x, ?_, ?_⟩
      · show sscan (sierStart z n) (setDisc v f0 x) n = none
        rw [hsucc, setDisc_self,
          sscan_congr (sierStart z n) (n - 1) (u := setDisc v f0 x) (v := v)
            (fun i hi => setDisc_ne v (Fin.ne_of_val_ne (by omega)) x), hs1]
        simp [sstep]
      · by_cases hx : x = v f0
        · left; funext i
          by_cases hi : i = f0
          · rw [hi, setDisc_self, hx]
          · exact setDisc_ne v hi x
        · right
          refine ⟨f0, ?_, ?_, ?_⟩
          · rw [setDisc_self]; exact hx
          · intro i hi; exact setDisc_ne v (Fin.ne_of_val_ne (by omega)) x
          · intro j hj; exact absurd hj (by omega)
    | none =>
      have hnc : ¬ ∀ k : Fin n, v k = v f0 := fun hall =>
        sier_const_lettered z hn v (v f0) hall hs1
      obtain ⟨k0, hk0⟩ : ∃ k : Fin n, v k ≠ v f0 :=
        Classical.byContradiction fun hno => hnc fun k =>
          Classical.byContradiction fun hk => hno ⟨k, hk⟩
      obtain ⟨hN, ⟨hlt, hneq⟩, hmin⟩ := exists_min_nat
        (fun k => ∃ hk : k < n, v ⟨k, hk⟩ ≠ v f0) (k0.val + 1) k0.val (by omega) ⟨k0.isLt, hk0⟩
      have hN1 : 1 ≤ hN := by
        apply Classical.byContradiction; intro h0
        have hF : (⟨hN, hlt⟩ : Fin n) = f0 := Fin.ext (by show hN = f0.val; omega)
        exact hneq (by rw [hF])
      have hbelow : ∀ k : Fin n, k.val < hN → v k = v f0 := fun k hk =>
        Classical.byContradiction fun hne => hmin k.val hk ⟨k.isLt, hne⟩
      obtain ⟨e, he_h, he_above, he_below⟩ :=
        sier_extra_exists v ⟨hN, hlt⟩ (v f0) hbelow
      have hne' : e ⟨hN, hlt⟩ ≠ v ⟨hN, hlt⟩ := by rw [he_h]; exact Ne.symm hneq
      refine ⟨e, ?_, Or.inr ⟨⟨hN, hlt⟩, hne', he_above, he_below⟩⟩
      exact (sier_extra_iff (sierStart z n) hn ⟨hN, hlt⟩ hN1 hne' he_above he_below).2 hs1
  · intro c₁ c₂ hc₁ hn₁ hc₂ hn₂
    have hagree0 : ∀ c : State p n, (∀ i : Fin n, 1 ≤ i.val → c i = v i) → sierCode z c →
        sscan (sierStart z n) v (n - 1) = some (c f0) := by
      intro c hag hc
      have h := hc
      unfold sierCode at h
      rw [hsucc, sscan_congr (sierStart z n) (n - 1) (u := c) (v := v)
        (fun i hi => hag i (by omega))] at h
      exact sstep_eq_none h
    rcases sier_nb_cases hn₁ with hq₁ | ⟨h₁, hh₁, hne₁, ha₁, hb₁⟩ <;>
    rcases sier_nb_cases hn₂ with hq₂ | ⟨h₂, hh₂, hne₂, ha₂, hb₂⟩
    · have e1 := hagree0 c₁ hq₁ hc₁
      have e2 := hagree0 c₂ hq₂ hc₂
      have h0 : c₁ f0 = c₂ f0 := Option.some.inj (e1.symm.trans e2)
      funext i
      by_cases hi : i = f0
      · rw [hi]; exact h0
      · have hi1 : 1 ≤ i.val := by
          apply Classical.byContradiction; intro hlt1
          exact hi (Fin.ext (by omega))
        rw [hq₁ i hi1, hq₂ i hi1]
    · have e1 := hagree0 c₁ hq₁ hc₁
      have e2 := (sier_extra_iff (sierStart z n) hn h₂ hh₂ hne₂ ha₂ hb₂).1 hc₂
      cases e1.symm.trans e2
    · have e2 := hagree0 c₂ hq₂ hc₂
      have e1 := (sier_extra_iff (sierStart z n) hn h₁ hh₁ hne₁ ha₁ hb₁).1 hc₁
      cases e2.symm.trans e1
    · exact sier_extra_unique hn hh₁ hh₂ hne₁ ha₁ hb₁ hne₂ ha₂ hb₂

/-- Every Sierpiński graph `S_p^n` (`p ≥ 1, n ≥ 1`) admits a 1-perfect code. -/
theorem exists_perfectCode_sierpinski (p n : Nat) (hp : 1 ≤ p) (hn : 1 ≤ n) :
    ∃ C : State p n → Prop, IsPerfectCode (SierpinskiAdj (p := p) (n := n)) C :=
  ⟨sierCode ⟨0, hp⟩, sierCode_perfect ⟨0, hp⟩ hn⟩

/-- Dichotomy: for `p ≥ 4, n ≥ 3`, `H_p^n` has no 1-perfect code while `S_p^n` has one. -/
theorem perfectCode_dichotomy_hanoi_vs_sierpinski {p n : Nat} (hp : 4 ≤ p) (hn : 3 ≤ n) :
    (¬ ∃ C : State p n → Prop, IsPerfectCode (HanoiAdj (p := p) (n := n)) C) ∧
    (∃ C : State p n → Prop, IsPerfectCode (SierpinskiAdj (p := p) (n := n)) C) :=
  ⟨no_perfectCode_hanoi_of_ge_four_ge_three hp hn,
   exists_perfectCode_sierpinski p n (by omega) (by omega)⟩

/-- `w` is the (unique) non-clique neighbour of `c` in `S_p^n`. -/
def sierIsExtra {p n : Nat} (c w : State p n) : Prop :=
  ∃ h : Fin n, 1 ≤ h.val ∧ w h ≠ c h ∧ (∀ i : Fin n, h.val < i.val → w i = c i) ∧
    (∀ k : Fin n, k.val < h.val → w k = c h ∧ c k = w h)

noncomputable def sierExtra {p n : Nat} (c : State p n) : State p n :=
  haveI := Classical.propDecidable (∃ w, sierIsExtra c w)
  if h : ∃ w, sierIsExtra c w then Classical.choose h else c

theorem sierExtra_eq {p n : Nat} (hn : 1 ≤ n) {c w : State p n} (hw : sierIsExtra c w) :
    w = sierExtra c := by
  have hex : ∃ w, sierIsExtra c w := ⟨w, hw⟩
  unfold sierExtra
  rw [dite_eq_left hex]
  obtain ⟨h₁, hh₁, hne₁, ha₁, hb₁⟩ := hw
  obtain ⟨h₂, hh₂, hne₂, ha₂, hb₂⟩ := Classical.choose_spec hex
  exact sier_extra_unique hn hh₁ hh₂ hne₁ ha₁ hb₁ hne₂ ha₂ hb₂

/-- Closed neighbourhood list of `c` in `S_p^n` (length `p + 1`). -/
noncomputable def sierNb {p n : Nat} (f0 : Fin n) (c : State p n) : List (State p n) :=
  (List.finRange p).map (fun y => setDisc c f0 y) ++ [sierExtra c]

/-- Sphere-packing lower bound for domination in `S_p^n`: `p^n ≤ |L| · (p + 1)`. -/
theorem sierpinski_dom_lower_bound {p n : Nat} (hn : 1 ≤ n) (L : List (State p n))
    (hL : IsDomList (SierpinskiAdj (p := p) (n := n)) L) : p ^ n ≤ L.length * (p + 1) := by
  obtain ⟨f0, hf0⟩ : ∃ f : Fin n, f.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
  have h := card_le_of_cover (allStates p n) (allStates_nodup n) L (sierNb f0)
    (fun v _ => by
      obtain ⟨c, hcL, hcv⟩ := hL v
      refine ⟨c, hcL, ?_⟩
      show v ∈ (List.finRange p).map (fun y => setDisc c f0 y) ++ [sierExtra c]
      rcases sier_nb_cases hcv with hq | ⟨h, hh, hne, ha, hb⟩
      · apply List.mem_append_left
        apply List.mem_map.mpr
        refine ⟨v f0, List.mem_finRange _, ?_⟩
        show setDisc c f0 (v f0) = v
        funext i
        by_cases hi : i = f0
        · rw [hi, setDisc_self]
        · rw [setDisc_ne c hi]
          exact hq i (by
            apply Classical.byContradiction; intro h0
            exact hi (Fin.ext (by omega)))
      · apply List.mem_append_right
        rw [← sierExtra_eq hn (c := c) (w := v)
          ⟨h, hh, Ne.symm hne, fun i hi => (ha i hi).symm,
            fun k hk => ⟨(hb k hk).2, (hb k hk).1⟩⟩]
        exact List.mem_singleton_self v)
    (p + 1) (fun c _ => by simp [sierNb])
  rw [allStates_length] at h
  exact h

/-! ## Section 1.5: Exact Domination Number of `H_p^2` -/

theorem hanoi2_extreme_dom {p : Nat} {c : State p 2} {a : Fin p}
    (h : ClosedNb (HanoiAdj (p := p) (n := 2)) c (constState a)) : c ⟨1, by decide⟩ = a := by
  rcases h with heq | ⟨d, _, heq, htop⟩
  · subst heq; rfl
  · by_cases hd : d.val = 1
    · have h0 : (⟨0, by decide⟩ : Fin 2).val < d.val := by show 0 < d.val; omega
      have ht := htop ⟨0, by decide⟩ h0
      have hc0 : c ⟨0, by decide⟩ = a :=
        heq ⟨0, by decide⟩ (Fin.ne_of_val_ne (by show 0 ≠ d.val; omega))
      exact absurd hc0 ht.2
    · exact heq ⟨1, by decide⟩ (Fin.ne_of_val_ne (by show 1 ≠ d.val; omega))

/-- `γ(H_p^2) = p`: the `p` extreme states dominate, and every dominating list has `≥ p` entries. -/
theorem domination_H2_exact {p : Nat} :
    (∃ L : List (State p 2), L.length = p ∧ IsDomList (HanoiAdj (p := p) (n := 2)) L) ∧
    (∀ L : List (State p 2), IsDomList (HanoiAdj (p := p) (n := 2)) L → p ≤ L.length) := by
  constructor
  · refine ⟨(List.finRange p).map (fun a => constState a), by simp, ?_⟩
    intro v
    refine ⟨constState (v ⟨1, by decide⟩), List.mem_map.mpr ⟨_, List.mem_finRange _, rfl⟩, ?_⟩
    have hv : v = setDisc (constState (v ⟨1, by decide⟩)) ⟨0, by decide⟩ (v ⟨0, by decide⟩) := by
      funext i
      by_cases hi : i.val = 0
      · have hi0 : i = ⟨0, by decide⟩ := Fin.ext hi
        rw [hi0, setDisc_self]
      · have hi1 : i = ⟨1, by decide⟩ := Fin.ext (by have := i.isLt; show i.val = 1; omega)
        rw [setDisc_ne _ (Fin.ne_of_val_ne (by show i.val ≠ 0; exact hi))]
        show v i = v ⟨1, by decide⟩
        rw [hi1]
    rw [hv]
    exact closedNb_setDisc _ (fun j hj => absurd hj (Nat.not_lt_zero _))
  · intro L hL
    have h := card_le_of_cover ((List.finRange p).map (fun a => (constState a : State p 2)))
      (nodup_map_inj _ (fun x y hxy => by
        have hx := congrFun hxy ⟨0, by decide⟩; exact hx) (List.nodup_finRange p))
      L (fun c => [constState (c ⟨1, by decide⟩)])
      (fun v hv => by
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp hv
        obtain ⟨c, hcL, hcv⟩ := hL (constState a)
        refine ⟨c, hcL, ?_⟩
        rw [hanoi2_extreme_dom hcv]
        exact List.mem_singleton_self _)
      1 (fun c _ => by simp)
    simpa using h

/-! ## Section 1.6: Two-Block Dominating Sets and `γ(H_p^n) < γ(S_p^n)`

Pegs are split into the blocks `X = [0, k)` and `Y = [k, 2k)` (`k = p / 2`) plus at most one
extra peg `2k`. The explicit list `twoBlockTriples p` of `twoBlockF p` triples dominates `H_p^3`
(`hanoi_H3_two_block_dom`, all `p ≥ 4`), and lifts to `H_p^n` (`twoBlockDom_isDom`). -/

def addm (k i j : Nat) : Nat := if i + j < k then i + j else i + j - k
def subm (k t i : Nat) : Nat := if i ≤ t then t - i else t + k - i

theorem addm_comm (k i j : Nat) : addm k i j = addm k j i := by
  unfold addm; rw [Nat.add_comm i j]

theorem subm_spec {k t i : Nat} (ht : t < k) (hi : i < k) :
    subm k t i < k ∧ addm k i (subm k t i) = t := by
  unfold subm
  by_cases h : i ≤ t
  · rw [ite_eq_left h]
    unfold addm
    rw [ite_eq_left (show i + (t - i) < k by omega)]
    omega
  · rw [ite_eq_right h]
    unfold addm
    rw [ite_eq_right (show ¬ i + (t + k - i) < k by omega)]
    omega

def sv (x : Nat) : Nat := if x = 0 then 1 else 0

theorem sv_ne (x : Nat) : sv x ≠ x := by
  unfold sv
  by_cases h : x = 0
  · rw [ite_eq_left h]; omega
  · rw [ite_eq_right h]; omega

theorem sv_le (x : Nat) : sv x ≤ 1 := by
  unfold sv
  by_cases h : x = 0
  · rw [ite_eq_left h]; exact Nat.le_refl 1
  · rw [ite_eq_right h]; omega

def tbT1X (p : Nat) : List (Nat × Nat × Nat) :=
  (List.range (p / 2)).flatMap (fun i => (List.range (p / 2)).map
    (fun j => (p / 2 + addm (p / 2) i j, i, j)))
def tbT1Y (p : Nat) : List (Nat × Nat × Nat) :=
  (List.range (p / 2)).flatMap (fun i => (List.range (p / 2)).map
    (fun j => (addm (p / 2) i j, p / 2 + i, p / 2 + j)))
def tbT2 (p : Nat) : List (Nat × Nat × Nat) := (List.range p).map (fun x => (x, x, sv x))
def tbT3 (p : Nat) : List (Nat × Nat × Nat) := (List.range p).map (fun x => (x, sv x, x))
def tbT4X (p : Nat) : List (Nat × Nat × Nat) :=
  (List.range (p / 2)).map (fun i => (p / 2 + addm (p / 2) i i, i, sv i))
def tbT4Y (p : Nat) : List (Nat × Nat × Nat) :=
  (List.range (p / 2)).map (fun i => (addm (p / 2) i i, p / 2 + i, p / 2 + sv i))
def tbE1 (p : Nat) : List (Nat × Nat × Nat) :=
  (List.range (p - 2 * (p / 2))).flatMap (fun r => (List.range p).map
    (fun c => (0, 2 * (p / 2) + r, c)))
def tbE2 (p : Nat) : List (Nat × Nat × Nat) :=
  (List.range (p - 2 * (p / 2))).flatMap (fun r => (List.range p).map
    (fun c => (0, c, 2 * (p / 2) + r)))
def tbE3 (p : Nat) : List (Nat × Nat × Nat) :=
  (List.range (p - 2 * (p / 2))).flatMap (fun r => (List.range p).map
    (fun b => (2 * (p / 2) + r, b, sv b)))

/-- The two-block index triples `(disc 0, disc 1, disc 2)` of the dominating set of `H_p^3`. -/
def twoBlockTriples (p : Nat) : List (Nat × Nat × Nat) :=
  tbT1X p ++ tbT1Y p ++ tbT2 p ++ tbT3 p ++ tbT4X p ++ tbT4Y p ++ tbE1 p ++ tbE2 p ++ tbE3 p

/-- Size of the two-block dominating set of `H_p^3`. -/
def twoBlockF (p : Nat) : Nat :=
  2 * ((p / 2) * (p / 2)) + 2 * p + 2 * (p / 2) + 3 * ((p - 2 * (p / 2)) * p)

theorem tb_len_sq (k : Nat) (f : Nat → Nat → Nat × Nat × Nat) :
    ((List.range k).flatMap (fun i => (List.range k).map (f i))).length = k * k := by
  rw [length_flatMap_const _ _ k]
  · rw [List.length_range]
  · intro a _; rw [List.length_map, List.length_range]

theorem tb_len_rect (m k : Nat) (f : Nat → Nat → Nat × Nat × Nat) :
    ((List.range m).flatMap (fun i => (List.range k).map (f i))).length = m * k := by
  rw [length_flatMap_const _ _ k]
  · rw [List.length_range]
  · intro a _; rw [List.length_map, List.length_range]

theorem twoBlockTriples_length (p : Nat) : (twoBlockTriples p).length = twoBlockF p := by
  unfold twoBlockTriples tbT1X tbT1Y tbT2 tbT3 tbT4X tbT4Y tbE1 tbE2 tbE3 twoBlockF
  simp only [List.length_append, List.length_map, List.length_range, tb_len_sq, tb_len_rect]
  omega

theorem mem_tbT1X {p i j : Nat} (hi : i < p / 2) (hj : j < p / 2) :
    (p / 2 + addm (p / 2) i j, i, j) ∈ tbT1X p :=
  List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩⟩
theorem mem_tbT1Y {p i j : Nat} (hi : i < p / 2) (hj : j < p / 2) :
    (addm (p / 2) i j, p / 2 + i, p / 2 + j) ∈ tbT1Y p :=
  List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩⟩
theorem mem_tbT2 {p x : Nat} (hx : x < p) : (x, x, sv x) ∈ tbT2 p :=
  List.mem_map.mpr ⟨x, List.mem_range.mpr hx, rfl⟩
theorem mem_tbT3 {p x : Nat} (hx : x < p) : (x, sv x, x) ∈ tbT3 p :=
  List.mem_map.mpr ⟨x, List.mem_range.mpr hx, rfl⟩
theorem mem_tbT4X {p i : Nat} (hi : i < p / 2) : (p / 2 + addm (p / 2) i i, i, sv i) ∈ tbT4X p :=
  List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
theorem mem_tbT4Y {p i : Nat} (hi : i < p / 2) :
    (addm (p / 2) i i, p / 2 + i, p / 2 + sv i) ∈ tbT4Y p :=
  List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
theorem mem_tbE1 {p r c : Nat} (hr : r < p - 2 * (p / 2)) (hc : c < p) :
    (0, 2 * (p / 2) + r, c) ∈ tbE1 p :=
  List.mem_flatMap.mpr ⟨r, List.mem_range.mpr hr, List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩⟩
theorem mem_tbE2 {p r c : Nat} (hr : r < p - 2 * (p / 2)) (hc : c < p) :
    (0, c, 2 * (p / 2) + r) ∈ tbE2 p :=
  List.mem_flatMap.mpr ⟨r, List.mem_range.mpr hr, List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩⟩
theorem mem_tbE3 {p r b : Nat} (hr : r < p - 2 * (p / 2)) (hb : b < p) :
    (2 * (p / 2) + r, b, sv b) ∈ tbE3 p :=
  List.mem_flatMap.mpr ⟨r, List.mem_range.mpr hr, List.mem_map.mpr ⟨b, List.mem_range.mpr hb, rfl⟩⟩

theorem tb_mem_T1X {p : Nat} {t : Nat × Nat × Nat} (h : t ∈ tbT1X p) : t ∈ twoBlockTriples p := by
  unfold twoBlockTriples; simp [h]
theorem tb_mem_T1Y {p : Nat} {t : Nat × Nat × Nat} (h : t ∈ tbT1Y p) : t ∈ twoBlockTriples p := by
  unfold twoBlockTriples; simp [h]
theorem tb_mem_T2 {p : Nat} {t : Nat × Nat × Nat} (h : t ∈ tbT2 p) : t ∈ twoBlockTriples p := by
  unfold twoBlockTriples; simp [h]
theorem tb_mem_T3 {p : Nat} {t : Nat × Nat × Nat} (h : t ∈ tbT3 p) : t ∈ twoBlockTriples p := by
  unfold twoBlockTriples; simp [h]
theorem tb_mem_T4X {p : Nat} {t : Nat × Nat × Nat} (h : t ∈ tbT4X p) : t ∈ twoBlockTriples p := by
  unfold twoBlockTriples; simp [h]
theorem tb_mem_T4Y {p : Nat} {t : Nat × Nat × Nat} (h : t ∈ tbT4Y p) : t ∈ twoBlockTriples p := by
  unfold twoBlockTriples; simp [h]
theorem tb_mem_E1 {p : Nat} {t : Nat × Nat × Nat} (h : t ∈ tbE1 p) : t ∈ twoBlockTriples p := by
  unfold twoBlockTriples; simp [h]
theorem tb_mem_E2 {p : Nat} {t : Nat × Nat × Nat} (h : t ∈ tbE2 p) : t ∈ twoBlockTriples p := by
  unfold twoBlockTriples; simp [h]
theorem tb_mem_E3 {p : Nat} {t : Nat × Nat × Nat} (h : t ∈ tbE3 p) : t ∈ twoBlockTriples p := by
  unfold twoBlockTriples; simp [h]

def fp {p : Nat} (hp : 0 < p) (x : Nat) : Fin p := ⟨x % p, Nat.mod_lt _ hp⟩

theorem fp_val {p : Nat} (hp : 0 < p) {x : Nat} (hx : x < p) : (fp hp x).val = x :=
  Nat.mod_eq_of_lt hx

theorem fp_fin {p : Nat} (hp : 0 < p) (y : Fin p) : fp hp y.val = y :=
  Fin.ext (Nat.mod_eq_of_lt y.isLt)

/-- Realise an index triple `(disc 0, disc 1, disc 2)` as a state of `H_p^3`. -/
def mk3 {p : Nat} (hp : 0 < p) (t : Nat × Nat × Nat) : State p 3 :=
  st3 (fp hp t.1) (fp hp t.2.1) (fp hp t.2.2) (fp hp t.1)

theorem mk3_eq {p : Nat} (hp : 0 < p) (a b c : Nat) :
    mk3 hp (a, b, c) = st3 (fp hp a) (fp hp b) (fp hp c) (fp hp a) := rfl

theorem state3_eq {p : Nat} (v : State p 3) (z : Fin p) :
    v = st3 (v ⟨0, by decide⟩) (v ⟨1, by decide⟩) (v ⟨2, by decide⟩) z :=
  st3_ext (by decide) rfl rfl rfl (fun i hi => absurd i.isLt (by omega))

theorem mk3_cover_d0 {p : Nat} (hp : 0 < p) (a : Nat) (v : State p 3) :
    ClosedNb (HanoiAdj (p := p) (n := 3))
      (mk3 hp (a, (v ⟨1, by decide⟩).val, (v ⟨2, by decide⟩).val)) v := by
  have key := st3_closedNb_d0 (p := p) (n := 3) (by decide) (fp hp a) (v ⟨1, by decide⟩)
    (v ⟨2, by decide⟩) (fp hp a) (v ⟨0, by decide⟩)
  rw [← state3_eq v (fp hp a)] at key
  rw [mk3_eq, fp_fin, fp_fin]
  exact key

theorem mk3_cover_d1 {p : Nat} (hp : 0 < p) (b : Nat) (hb : b < p) (v : State p 3)
    (h0b : (v ⟨0, by decide⟩).val ≠ b)
    (h01 : (v ⟨0, by decide⟩).val ≠ (v ⟨1, by decide⟩).val) :
    ClosedNb (HanoiAdj (p := p) (n := 3))
      (mk3 hp ((v ⟨0, by decide⟩).val, b, (v ⟨2, by decide⟩).val)) v := by
  have hab : v ⟨0, by decide⟩ ≠ fp hp b := fun h => h0b (by rw [h, fp_val hp hb])
  have hay : v ⟨0, by decide⟩ ≠ v ⟨1, by decide⟩ := fun h => h01 (by rw [h])
  have key := st3_closedNb_d1 (p := p) (n := 3) (by decide) (c := v ⟨2, by decide⟩)
    (z := v ⟨0, by decide⟩) hab hay
  rw [← state3_eq v (v ⟨0, by decide⟩)] at key
  rw [mk3_eq, fp_fin, fp_fin]
  exact key

theorem mk3_cover_d2 {p : Nat} (hp : 0 < p) (c : Nat) (hc : c < p) (v : State p 3)
    (h0c : (v ⟨0, by decide⟩).val ≠ c) (h1c : (v ⟨1, by decide⟩).val ≠ c)
    (h02 : (v ⟨0, by decide⟩).val ≠ (v ⟨2, by decide⟩).val)
    (h12 : (v ⟨1, by decide⟩).val ≠ (v ⟨2, by decide⟩).val) :
    ClosedNb (HanoiAdj (p := p) (n := 3))
      (mk3 hp ((v ⟨0, by decide⟩).val, (v ⟨1, by decide⟩).val, c)) v := by
  have hac : v ⟨0, by decide⟩ ≠ fp hp c := fun h => h0c (by rw [h, fp_val hp hc])
  have hbc : v ⟨1, by decide⟩ ≠ fp hp c := fun h => h1c (by rw [h, fp_val hp hc])
  have haw : v ⟨0, by decide⟩ ≠ v ⟨2, by decide⟩ := fun h => h02 (by rw [h])
  have hbw : v ⟨1, by decide⟩ ≠ v ⟨2, by decide⟩ := fun h => h12 (by rw [h])
  have key := st3_closedNb_d2 (p := p) (n := 3) (by decide) (z := v ⟨0, by decide⟩)
    hac hbc haw hbw
  rw [← state3_eq v (v ⟨0, by decide⟩)] at key
  rw [mk3_eq, fp_fin, fp_fin]
  exact key

/-- The two-block list dominates `H_p^3` for every `p ≥ 4`. -/
theorem hanoi_H3_two_block_dom {p : Nat} (hp : 0 < p) (hp4 : 4 ≤ p) :
    IsDomList (HanoiAdj (p := p) (n := 3)) ((twoBlockTriples p).map (mk3 hp)) := by
  intro v
  suffices h : ∃ t ∈ twoBlockTriples p, ClosedNb (HanoiAdj (p := p) (n := 3)) (mk3 hp t) v by
    obtain ⟨t, ht, hc⟩ := h
    exact ⟨mk3 hp t, List.mem_map.mpr ⟨t, ht, rfl⟩, hc⟩
  obtain ⟨x0, hx0⟩ : ∃ x, (v ⟨0, by decide⟩).val = x := ⟨_, rfl⟩
  obtain ⟨x1, hx1⟩ : ∃ x, (v ⟨1, by decide⟩).val = x := ⟨_, rfl⟩
  obtain ⟨x2, hx2⟩ : ∃ x, (v ⟨2, by decide⟩).val = x := ⟨_, rfl⟩
  have h0p : x0 < p := by rw [← hx0]; exact (v ⟨0, by decide⟩).isLt
  have h1p : x1 < p := by rw [← hx1]; exact (v ⟨1, by decide⟩).isLt
  have h2p : x2 < p := by rw [← hx2]; exact (v ⟨2, by decide⟩).isLt
  have D0 : ∀ a : Nat, ClosedNb (HanoiAdj (p := p) (n := 3)) (mk3 hp (a, x1, x2)) v := by
    intro a; have h := mk3_cover_d0 hp a v; rw [hx1, hx2] at h; exact h
  have D1 : ∀ b : Nat, b < p → x0 ≠ b → x0 ≠ x1 →
      ClosedNb (HanoiAdj (p := p) (n := 3)) (mk3 hp (x0, b, x2)) v := by
    intro b hb h0b h01
    have h := mk3_cover_d1 hp b hb v (by rw [hx0]; exact h0b) (by rw [hx0, hx1]; exact h01)
    rw [hx0, hx2] at h; exact h
  have D2 : ∀ c : Nat, c < p → x0 ≠ c → x1 ≠ c → x0 ≠ x2 → x1 ≠ x2 →
      ClosedNb (HanoiAdj (p := p) (n := 3)) (mk3 hp (x0, x1, c)) v := by
    intro c hc h0c h1c h02 h12
    have h := mk3_cover_d2 hp c hc v (by rw [hx0]; exact h0c) (by rw [hx1]; exact h1c)
      (by rw [hx0, hx2]; exact h02) (by rw [hx1, hx2]; exact h12)
    rw [hx0, hx1] at h; exact h
  have hk2 : 2 ≤ p / 2 := by omega
  by_cases cA : 2 * (p / 2) ≤ x1
  · have hm := mem_tbE1 (p := p) (r := x1 - 2 * (p / 2)) (c := x2) (by omega) h2p
    rw [show 2 * (p / 2) + (x1 - 2 * (p / 2)) = x1 by omega] at hm
    exact ⟨_, tb_mem_E1 hm, D0 0⟩
  by_cases cB : 2 * (p / 2) ≤ x2
  · have hm := mem_tbE2 (p := p) (r := x2 - 2 * (p / 2)) (c := x1) (by omega) h1p
    rw [show 2 * (p / 2) + (x2 - 2 * (p / 2)) = x2 by omega] at hm
    exact ⟨_, tb_mem_E2 hm, D0 0⟩
  by_cases cX : x1 < p / 2 ∧ x2 < p / 2
  · exact ⟨_, tb_mem_T1X (mem_tbT1X cX.1 cX.2), D0 _⟩
  by_cases cY : p / 2 ≤ x1 ∧ p / 2 ≤ x2
  · have hm := mem_tbT1Y (p := p) (i := x1 - p / 2) (j := x2 - p / 2) (by omega) (by omega)
    rw [show p / 2 + (x1 - p / 2) = x1 by omega, show p / 2 + (x2 - p / 2) = x2 by omega] at hm
    exact ⟨_, tb_mem_T1Y hm, D0 _⟩
  have h12 : x1 ≠ x2 := by omega
  by_cases c01 : x0 = x1
  · have s1 := sv_ne x0; have s2 := sv_le x0
    refine ⟨(x0, x1, sv x0), ?_, D2 (sv x0) (by omega) (by omega) (by omega) (by omega) h12⟩
    rw [← c01]; exact tb_mem_T2 (mem_tbT2 h0p)
  by_cases c02 : x0 = x2
  · have s1 := sv_ne x0; have s2 := sv_le x0
    refine ⟨(x0, sv x0, x2), ?_, D1 (sv x0) (by omega) (by omega) c01⟩
    rw [← c02]; exact tb_mem_T3 (mem_tbT3 h0p)
  by_cases cE : 2 * (p / 2) ≤ x0
  · have s1 := sv_ne x1; have s2 := sv_le x1
    have hm := mem_tbE3 (p := p) (r := x0 - 2 * (p / 2)) (b := x1) (by omega) h1p
    rw [show 2 * (p / 2) + (x0 - 2 * (p / 2)) = x0 by omega] at hm
    exact ⟨_, tb_mem_E3 hm, D2 (sv x1) (by omega) (by omega) (by omega) c02 h12⟩
  by_cases cx1 : x1 < p / 2
  · have hx2Y : p / 2 ≤ x2 := by omega
    by_cases cx0 : x0 < p / 2
    · obtain ⟨hblt, hbeq⟩ := subm_spec (k := p / 2) (t := x0) (i := x2 - p / 2) cx0 (by omega)
      have hm := mem_tbT1Y (p := p) (i := subm (p / 2) x0 (x2 - p / 2)) (j := x2 - p / 2)
        hblt (by omega)
      rw [addm_comm, hbeq, show p / 2 + (x2 - p / 2) = x2 by omega] at hm
      exact ⟨_, tb_mem_T1Y hm, D1 _ (by omega) (by omega) c01⟩
    · have ht : x0 - p / 2 < p / 2 := by omega
      obtain ⟨hclt, hceq⟩ := subm_spec (k := p / 2) (t := x0 - p / 2) (i := x1) ht cx1
      by_cases hcx : subm (p / 2) (x0 - p / 2) x1 = x1
      · have hm := mem_tbT4X (p := p) (i := x1) cx1
        rw [hcx] at hceq
        rw [hceq, show p / 2 + (x0 - p / 2) = x0 by omega] at hm
        have s1 := sv_ne x1; have s2 := sv_le x1
        exact ⟨_, tb_mem_T4X hm, D2 (sv x1) (by omega) (by omega) (by omega) c02 h12⟩
      · have hm := mem_tbT1X (p := p) (i := x1) (j := subm (p / 2) (x0 - p / 2) x1) cx1 hclt
        rw [hceq, show p / 2 + (x0 - p / 2) = x0 by omega] at hm
        exact ⟨_, tb_mem_T1X hm, D2 _ (by omega) (by omega) (Ne.symm hcx) c02 h12⟩
  · have hx1Y : p / 2 ≤ x1 := by omega
    have hx2X : x2 < p / 2 := by omega
    by_cases cx0 : p / 2 ≤ x0
    · have ht : x0 - p / 2 < p / 2 := by omega
      obtain ⟨hblt, hbeq⟩ := subm_spec (k := p / 2) (t := x0 - p / 2) (i := x2) ht hx2X
      have hm := mem_tbT1X (p := p) (i := subm (p / 2) (x0 - p / 2) x2) (j := x2) hblt hx2X
      rw [addm_comm, hbeq, show p / 2 + (x0 - p / 2) = x0 by omega] at hm
      exact ⟨_, tb_mem_T1X hm, D1 _ (by omega) (by omega) c01⟩
    · have hx0X : x0 < p / 2 := by omega
      obtain ⟨hclt, hceq⟩ :=
        subm_spec (k := p / 2) (t := x0) (i := x1 - p / 2) hx0X (by omega)
      by_cases hcx : subm (p / 2) x0 (x1 - p / 2) = x1 - p / 2
      · have hm := mem_tbT4Y (p := p) (i := x1 - p / 2) (by omega)
        rw [hcx] at hceq
        rw [hceq, show p / 2 + (x1 - p / 2) = x1 by omega] at hm
        have s1 := sv_ne (x1 - p / 2); have s2 := sv_le (x1 - p / 2)
        exact ⟨_, tb_mem_T4Y hm, D2 _ (by omega) (by omega) (by omega) c02 h12⟩
      · have hm := mem_tbT1Y (p := p) (i := x1 - p / 2) (j := subm (p / 2) x0 (x1 - p / 2))
          (by omega) hclt
        rw [hceq, show p / 2 + (x1 - p / 2) = x1 by omega] at hm
        exact ⟨_, tb_mem_T1Y hm, D2 _ (by omega) (by omega) (by omega) c02 h12⟩

/-- Glue a state of the three smallest discs with a state of the `n - 3` largest discs. -/
def combine3 {p n : Nat} (c3 : State p 3) (w : State p (n - 3)) : State p n :=
  fun i => if h : i.val < 3 then c3 ⟨i.val, h⟩ else w ⟨i.val - 3, by have := i.isLt; omega⟩

theorem combine3_closedNb {p n : Nat} (hn : 3 ≤ n) {c3 v3 : State p 3} {w : State p (n - 3)}
    {v : State p n}
    (hv3 : ∀ (j : Fin 3) (hj : j.val < n), v3 j = v ⟨j.val, hj⟩)
    (hw : ∀ (j : Fin (n - 3)) (hj : j.val + 3 < n), w j = v ⟨j.val + 3, hj⟩)
    (h : ClosedNb (HanoiAdj (p := p) (n := 3)) c3 v3) :
    ClosedNb (HanoiAdj (p := p) (n := n)) (combine3 c3 w) v := by
  have hlow : ∀ (i : Fin n) (hi : i.val < 3), combine3 c3 w i = c3 ⟨i.val, hi⟩ :=
    fun i hi => dite_eq_left hi
  have hhigh : ∀ (i : Fin n), ¬ i.val < 3 → combine3 c3 w i = v i := by
    intro i hi
    have e : combine3 c3 w i = w ⟨i.val - 3, by have := i.isLt; omega⟩ := dite_eq_right hi
    rw [e, hw _ (by have := i.isLt; show i.val - 3 + 3 < n; omega)]
    exact congrArg v (Fin.ext (by show i.val - 3 + 3 = i.val; omega))
  have hvlow : ∀ (i : Fin n) (hi : i.val < 3), v i = v3 ⟨i.val, hi⟩ :=
    fun i hi => (hv3 ⟨i.val, hi⟩ i.isLt).symm
  rcases h with heq | ⟨d, hne, hsame, htop⟩
  · left; funext i
    by_cases hi : i.val < 3
    · rw [hlow i hi, hvlow i hi, heq]
    · exact hhigh i hi
  · right
    obtain ⟨D, hD⟩ : ∃ D : Fin n, D.val = d.val :=
      ⟨⟨d.val, by have := d.isLt; omega⟩, rfl⟩
    have hD3 : D.val < 3 := by rw [hD]; exact d.isLt
    have hDd : (⟨D.val, hD3⟩ : Fin 3) = d := Fin.ext hD
    refine ⟨D, ?_, ?_, ?_⟩
    · rw [hlow D hD3, hvlow D hD3, hDd]; exact hne
    · intro i hi
      by_cases h3 : i.val < 3
      · rw [hlow i h3, hvlow i h3]
        exact hsame ⟨i.val, h3⟩ (fun e => hi (Fin.ext (by
          have := congrArg Fin.val e; rw [hD]; exact this)))
      · exact hhigh i h3
    · intro j hj
      have hj3 : j.val < 3 := by have := d.isLt; omega
      rw [hlow j hj3, hlow D hD3, hvlow D hD3, hDd]
      exact htop ⟨j.val, hj3⟩ (by show j.val < d.val; omega)

/-- Two-block dominating list of `H_p^n` (`n ≥ 3`): the `H_p^3` list on the three smallest
    discs, combined with every configuration of the `n - 3` largest discs. -/
def twoBlockDom {p : Nat} (hp : 0 < p) (n : Nat) : List (State p n) :=
  (allStates p (n - 3)).flatMap
    (fun w => ((twoBlockTriples p).map (mk3 hp)).map (fun c => combine3 c w))

theorem twoBlockDom_isDom {p n : Nat} (hp : 0 < p) (hp4 : 4 ≤ p) (hn : 3 ≤ n) :
    IsDomList (HanoiAdj (p := p) (n := n)) (twoBlockDom hp n) := by
  intro v
  let v3 : State p 3 := fun j => v ⟨j.val, by have := j.isLt; omega⟩
  let w : State p (n - 3) := fun j => v ⟨j.val + 3, by have := j.isLt; omega⟩
  obtain ⟨c3, hc3, hcl⟩ := hanoi_H3_two_block_dom hp hp4 v3
  refine ⟨combine3 c3 w, List.mem_flatMap.mpr
    ⟨w, allStates_complete (n - 3) w, List.mem_map.mpr ⟨c3, hc3, rfl⟩⟩, ?_⟩
  exact combine3_closedNb hn (fun _ _ => rfl) (fun _ _ => rfl) hcl

theorem twoBlockDom_length {p : Nat} (hp : 0 < p) (n : Nat) :
    (twoBlockDom hp n).length = p ^ (n - 3) * twoBlockF p := by
  unfold twoBlockDom
  rw [length_flatMap_const _ _ (twoBlockF p)]
  · rw [allStates_length]
  · intro w _; rw [List.length_map, List.length_map, twoBlockTriples_length]

/-- Size inequality `(p + 1) · |L₃(p)| < p³` for all `p ≥ 12`. -/
theorem twoBlock_ineq (p : Nat) (hp : 12 ≤ p) : (p + 1) * twoBlockF p < p ^ 3 := by
  unfold twoBlockF
  obtain ⟨k, hk | hk⟩ : ∃ k, p = 2 * k ∨ p = 2 * k + 1 := ⟨p / 2, by omega⟩
  · subst hk
    have hd : 2 * k / 2 = k := by omega
    have hk6 : 6 ≤ k := by omega
    rw [hd, Nat.sub_self, Nat.zero_mul, Nat.mul_zero, Nat.add_zero,
      Nat.pow_succ, Nat.pow_succ, Nat.pow_one]
    have h2 : 6 * k ≤ k * k := Nat.mul_le_mul_right k hk6
    have h3 : 6 * (k * k) ≤ k * (k * k) := Nat.mul_le_mul_right (k * k) hk6
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_assoc,
      Nat.mul_left_comm k 2]
    omega
  · subst hk
    have hd : (2 * k + 1) / 2 = k := by omega
    have hk6 : 6 ≤ k := by omega
    rw [hd, show 2 * k + 1 - 2 * k = 1 by omega, Nat.one_mul,
      Nat.pow_succ, Nat.pow_succ, Nat.pow_one]
    have h2 : 6 * k ≤ k * k := Nat.mul_le_mul_right k hk6
    have h3 : 6 * (k * k) ≤ k * (k * k) := Nat.mul_le_mul_right (k * k) hk6
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.mul_assoc,
      Nat.mul_left_comm k 2, Nat.mul_left_comm k 3]
    omega

/-- Generic separation: if `(p + 1) · |L₃(p)| < p³` then for every `n ≥ 3` there is a dominating
    list of `H_p^n` strictly shorter than every dominating list of `S_p^n`. -/
theorem domination_strict_separation_of_size {p n : Nat} (hp4 : 4 ≤ p) (hn : 3 ≤ n)
    (hsize : (p + 1) * twoBlockF p < p ^ 3) :
    ∃ LH : List (State p n), IsDomList (HanoiAdj (p := p) (n := n)) LH ∧
      ∀ LS : List (State p n), IsDomList (SierpinskiAdj (p := p) (n := n)) LS →
        LH.length < LS.length := by
  have hp : 0 < p := by omega
  refine ⟨twoBlockDom hp n, twoBlockDom_isDom hp hp4 hn, fun LS hLS => ?_⟩
  have hlb := sierpinski_dom_lower_bound (by omega) LS hLS
  rw [twoBlockDom_length]
  have hX : 0 < p ^ (n - 3) := Nat.pow_pos hp
  have h1 := Nat.mul_lt_mul_of_pos_right hsize hX
  rw [← Nat.pow_add, show 3 + (n - 3) = n by omega] at h1
  apply Nat.lt_of_mul_lt_mul_left (a := p + 1)
  calc (p + 1) * (p ^ (n - 3) * twoBlockF p) = (p + 1) * twoBlockF p * p ^ (n - 3) := by
        rw [Nat.mul_comm (p ^ (n - 3)) (twoBlockF p), Nat.mul_assoc]
    _ < p ^ n := h1
    _ ≤ LS.length * (p + 1) := hlb
    _ = (p + 1) * LS.length := Nat.mul_comm _ _

/-- `γ(H_p^n) < γ(S_p^n)` for ALL `p ≥ 12` and `n ≥ 3`. -/
theorem domination_strict_separation_all_p_ge_twelve {p n : Nat} (hp : 12 ≤ p) (hn : 3 ≤ n) :
    ∃ LH : List (State p n), IsDomList (HanoiAdj (p := p) (n := n)) LH ∧
      ∀ LS : List (State p n), IsDomList (SierpinskiAdj (p := p) (n := n)) LS →
        LH.length < LS.length :=
  domination_strict_separation_of_size (by omega) hn (twoBlock_ineq p hp)

/-- `γ(H_8^n) < γ(S_8^n)` for all `n ≥ 3` (`9 · 56 = 504 < 512`). -/
theorem domination_strict_separation_p8 {n : Nat} (hn : 3 ≤ n) :
    ∃ LH : List (State 8 n), IsDomList (HanoiAdj (p := 8) (n := n)) LH ∧
      ∀ LS : List (State 8 n), IsDomList (SierpinskiAdj (p := 8) (n := n)) LS →
        LH.length < LS.length :=
  domination_strict_separation_of_size (by decide) hn (by decide)

/-- `γ(H_10^n) < γ(S_10^n)` for all `n ≥ 3` (`11 · 80 = 880 < 1000`). -/
theorem domination_strict_separation_p10 {n : Nat} (hn : 3 ≤ n) :
    ∃ LH : List (State 10 n), IsDomList (HanoiAdj (p := 10) (n := n)) LH ∧
      ∀ LS : List (State 10 n), IsDomList (SierpinskiAdj (p := 10) (n := n)) LS →
        LH.length < LS.length :=
  domination_strict_separation_of_size (by decide) hn (by decide)

end HanoiSierpinski
