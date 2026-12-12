/-
  FORM-20735: Complete Resolution of Conjecture 3.3.13.2 (Levé & Richomme, WORDS 2013)
  from Jean Néraud, "Ten Conferences WORDS: Open Problems and Conjectures" (arXiv:1705.04055).

  Main Theorem (Conjecture 3.3.13.2):
    Let f : α → List α be a non-erasing morphism prolongable on a letter a : α
    (i.e. f(a) = a :: s with s ≠ []). Suppose f(a) is not a power of a, and the
    generated infinite fixed point f^ω(a) is quasiperiodic.
    Then f is weakly quasiperiodic on infinite words: there exists a non-quasiperiodic
    infinite word w such that f(w) is quasiperiodic.
    Moreover, w can be chosen ultimately periodic of the form u v^ω with u, v ≠ [].

  Standalone Lean 4 (v4.36.0, Init-only, zero external imports, zero custom axioms).
-/

namespace Form20735

/-! ## Section 1: Infinite words, factors, quasiperiodicity, and periodicity -/

/-- An infinite word over an alphabet `α`. -/
abbrev InfWord (α : Type) := Nat → α

/-- A finite word `u` occurs as a factor of `w` starting at position `i`. -/
def IsFactorAt {α : Type} (u : List α) (w : InfWord α) (i : Nat) : Prop :=
  ∀ j (hj : j < u.length), w (i + j) = u[j]

/-- A finite word `u` is a prefix of an infinite word `w`. -/
def IsPrefixInf {α : Type} (u : List α) (w : InfWord α) : Prop :=
  IsFactorAt u w 0

/-- An infinite word `w` is `q`-quasiperiodic if `q` is non-empty and every
    position of `w` falls within some occurrence of `q` in `w`. -/
def IsQuasiperiodicWith {α : Type} (q : List α) (w : InfWord α) : Prop :=
  q ≠ [] ∧ ∀ n : Nat, ∃ i : Nat, i ≤ n ∧ n < i + q.length ∧ IsFactorAt q w i

/-- An infinite word `w` is quasiperiodic if it is `q`-quasiperiodic for some `q`. -/
def IsQuasiperiodic {α : Type} (w : InfWord α) : Prop :=
  ∃ q : List α, IsQuasiperiodicWith q w

/-- An infinite word `w` is purely periodic with period `p ≥ 1`. -/
def IsPeriodicWith {α : Type} (p : Nat) (w : InfWord α) : Prop :=
  p ≥ 1 ∧ ∀ n : Nat, w (n + p) = w n

/-- An infinite word `w` is purely periodic. -/
def IsPeriodic {α : Type} (w : InfWord α) : Prop :=
  ∃ p : Nat, IsPeriodicWith p w

/-- A finite word `u` is a power of the single letter `a`. -/
def IsPowerOf {α : Type} (a : α) (u : List α) : Prop :=
  ∀ c ∈ u, c = a

theorem isPowerOf_iff_replicate {α : Type} (a : α) (u : List α) :
    IsPowerOf a u ↔ ∃ n : Nat, u = List.replicate n a := by
  constructor
  · intro h
    induction u with
    | nil => exact ⟨0, rfl⟩
    | cons x xs ih =>
      have hx : x = a := h x (List.mem_cons_self ..)
      have hxs : IsPowerOf a xs := fun c hc => h c (List.mem_cons_of_mem x hc)
      obtain ⟨n, hn⟩ := ih hxs
      exact ⟨n + 1, by rw [hx, hn]; rfl⟩
  · rintro ⟨n, rfl⟩ c hc
    exact List.eq_of_mem_replicate hc

/-- Periodic shift by any multiple of the period. -/
theorem isPeriodicWith_mul {α : Type} {p : Nat} {w : InfWord α}
    (hp : IsPeriodicWith p w) (t n : Nat) : w (n + t * p) = w n := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h1 : n + (t + 1) * p = (n + t * p) + p := by
      rw [Nat.succ_mul, Nat.add_assoc]
    rw [h1, hp.2, ih]

/-- Reduction modulo a period. -/
theorem isPeriodicWith_mod {α : Type} {p : Nat} {w : InfWord α}
    (hp : IsPeriodicWith p w) (n : Nat) : w (n % p) = w n := by
  have hdiv : n % p + (n / p) * p = n := by
    have := Nat.div_add_mod n p
    rw [Nat.mul_comm, Nat.add_comm] at this
    exact this
  have hmul := isPeriodicWith_mul hp (n / p) (n % p)
  rw [hdiv] at hmul
  exact hmul.symm

/-- Every quasiperiod of an infinite word is a prefix of it. -/
theorem quasiperiod_isPrefix {α : Type} {q : List α} {w : InfWord α}
    (hq : IsQuasiperiodicWith q w) : IsPrefixInf q w := by
  obtain ⟨i, hi0, _, hfac⟩ := hq.2 0
  have hi : i = 0 := Nat.eq_zero_of_le_zero hi0
  subst hi
  exact hfac

/-! ## Section 2: Ultimately periodic words `u v^ω` -/

/-- The ultimately periodic infinite word `u v^ω` for `v ≠ []`. -/
def ultPer {α : Type} (u v : List α) (hv : v ≠ []) : InfWord α := fun n =>
  if h : n < u.length then u[n]
  else v[(n - u.length) % v.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hv))

theorem ultPer_lt {α : Type} (u v : List α) (hv : v ≠ []) {n : Nat} (hn : n < u.length) :
    ultPer u v hv n = u[n] := by
  simp [ultPer, hn]

theorem ultPer_ge {α : Type} (u v : List α) (hv : v ≠ []) {n : Nat} (hn : u.length ≤ n) :
    ultPer u v hv n = v[(n - u.length) % v.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hv)) := by
  have hnot : ¬ (n < u.length) := Nat.not_lt.mpr hn
  simp [ultPer, hnot]

theorem ultPer_prefix {α : Type} (u v : List α) (hv : v ≠ []) :
    IsPrefixInf u (ultPer u v hv) := by
  intro j hj
  simp [ultPer, hj]

theorem ultPer_block {α : Type} (u v : List α) (hv : v ≠ []) (m : Nat) :
    IsFactorAt v (ultPer u v hv) (u.length + m * v.length) := by
  intro j hj
  have hge : u.length ≤ u.length + m * v.length + j := by omega
  rw [ultPer_ge u v hv hge]
  have hsub : u.length + m * v.length + j - u.length = j + m * v.length := by omega
  have hmod : (u.length + m * v.length + j - u.length) % v.length = j := by
    rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  simp [hmod]

/-! ## Section 3: Non-erasing morphisms on finite and infinite words -/

/-- A morphism `f : α → List α` is non-erasing if every letter has a non-empty image. -/
def NonErasing {α : Type} (f : α → List α) : Prop :=
  ∀ x : α, f x ≠ []

/-- Extension of `f` to finite words. -/
def morphWord {α : Type} (f : α → List α) (u : List α) : List α :=
  u.flatMap f

theorem morphWord_nil {α : Type} (f : α → List α) : morphWord f [] = [] := rfl

theorem morphWord_cons {α : Type} (f : α → List α) (x : α) (xs : List α) :
    morphWord f (x :: xs) = f x ++ morphWord f xs := rfl

theorem morphWord_append {α : Type} (f : α → List α) (u v : List α) :
    morphWord f (u ++ v) = morphWord f u ++ morphWord f v :=
  List.flatMap_append

theorem morphWord_ne_nil {α : Type} {f : α → List α} (hf : NonErasing f)
    {u : List α} (hu : u ≠ []) : morphWord f u ≠ [] := by
  cases u with
  | nil => exact absurd rfl hu
  | cons x xs =>
    rw [morphWord_cons]
    intro h
    have hx := (List.append_eq_nil_iff.mp h).1
    exact hf x hx

theorem morphWord_length_ge {α : Type} {f : α → List α} (hf : NonErasing f) (u : List α) :
    u.length ≤ (morphWord f u).length := by
  induction u with
  | nil => simp [morphWord]
  | cons x xs ih =>
    rw [morphWord_cons, List.length_append, List.length_cons]
    have hx : 1 ≤ (f x).length := List.length_pos_iff.mpr (hf x)
    omega

/-- `k`-fold iteration of a morphism `f` on letters. -/
def morphIter {α : Type} (f : α → List α) : Nat → α → List α
  | 0, x => [x]
  | k + 1, x => morphWord f (morphIter f k x)

theorem morphIter_nonErasing {α : Type} {f : α → List α} (hf : NonErasing f) :
    ∀ k, NonErasing (morphIter f k)
  | 0, _ => List.cons_ne_nil _ _
  | k + 1, x => morphWord_ne_nil hf (morphIter_nonErasing hf k x)

theorem morphWord_comp {α : Type} (f g : α → List α) (u : List α) :
    morphWord f (morphWord g u) = morphWord (fun x => morphWord f (g x)) u := by
  induction u with
  | nil => rfl
  | cons x xs ih =>
    rw [morphWord_cons, morphWord_append, morphWord_cons, ih]

theorem morphWord_morphIter_succ {α : Type} (f : α → List α) (k : Nat) (u : List α) :
    morphWord (morphIter f (k + 1)) u = morphWord f (morphWord (morphIter f k) u) := by
  rw [morphWord_comp]
  rfl

/-- Cumulative length of the first `m` blocks of `f(w)`. -/
def prefLen {α : Type} (f : α → List α) (w : InfWord α) : Nat → Nat
  | 0 => 0
  | m + 1 => prefLen f w m + (f (w m)).length

theorem prefLen_step {α : Type} {f : α → List α} (hf : NonErasing f) (w : InfWord α) (m : Nat) :
    prefLen f w m < prefLen f w (m + 1) := by
  simp only [prefLen]
  have hpos : 0 < (f (w m)).length := List.length_pos_iff.mpr (hf (w m))
  omega

theorem prefLen_mono {α : Type} {f : α → List α} (hf : NonErasing f) (w : InfWord α)
    {m₁ m₂ : Nat} (h : m₁ ≤ m₂) : prefLen f w m₁ ≤ prefLen f w m₂ := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt (prefLen_step hf w _))

theorem prefLen_strictMono {α : Type} {f : α → List α} (hf : NonErasing f) (w : InfWord α)
    {m₁ m₂ : Nat} (h : m₁ < m₂) : prefLen f w m₁ < prefLen f w m₂ := by
  exact Nat.lt_of_lt_of_le (prefLen_step hf w m₁) (prefLen_mono hf w h)

theorem prefLen_ge_id {α : Type} {f : α → List α} (hf : NonErasing f) (w : InfWord α) (m : Nat) :
    m ≤ prefLen f w m := by
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    have hstep := prefLen_step hf w m
    omega

/-- Auxiliary search for the unique block index `m` containing position `n`. -/
def findBlockAux {α : Type} (f : α → List α) (w : InfWord α) (n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    if n < prefLen f w (k + 1) then findBlockAux f w n k
    else k + 1

theorem findBlockAux_le {α : Type} (f : α → List α) (w : InfWord α) (n k : Nat) :
    prefLen f w (findBlockAux f w n k) ≤ n := by
  induction k with
  | zero => simp [findBlockAux, prefLen]
  | succ k ih =>
    simp only [findBlockAux]
    split
    · exact ih
    · rename_i h; exact Nat.not_lt.mp h

theorem findBlockAux_lt {α : Type} (f : α → List α) (w : InfWord α) (n k : Nat)
    (hk : n < prefLen f w (k + 1)) :
    n < prefLen f w (findBlockAux f w n k + 1) := by
  induction k with
  | zero =>
    simp only [findBlockAux]
    exact hk
  | succ k ih =>
    simp only [findBlockAux]
    split
    · rename_i h; exact ih h
    · exact hk

/-- Unique block index `m` such that `prefLen f w m ≤ n < prefLen f w (m + 1)`. -/
def findBlock {α : Type} (f : α → List α) (w : InfWord α) (n : Nat) : Nat :=
  findBlockAux f w n n

theorem findBlock_bounds {α : Type} {f : α → List α} (hf : NonErasing f) (w : InfWord α) (n : Nat) :
    prefLen f w (findBlock f w n) ≤ n ∧ n < prefLen f w (findBlock f w n + 1) := by
  constructor
  · exact findBlockAux_le f w n n
  · apply findBlockAux_lt f w n n
    have hge := prefLen_ge_id hf w (n + 1)
    omega

theorem findBlock_unique {α : Type} {f : α → List α} (hf : NonErasing f) (w : InfWord α)
    {n m : Nat} (h1 : prefLen f w m ≤ n) (h2 : n < prefLen f w (m + 1)) :
    findBlock f w n = m := by
  obtain ⟨hb1, hb2⟩ := findBlock_bounds hf w n
  by_cases hlt : findBlock f w n < m
  · have := prefLen_mono hf w (show findBlock f w n + 1 ≤ m by omega)
    omega
  · by_cases hgt : m < findBlock f w n
    · have := prefLen_mono hf w (show m + 1 ≤ findBlock f w n by omega)
      omega
    · omega

/-- Application of a non-erasing morphism `f` to an infinite word `w`. -/
def morphInf {α : Type} (f : α → List α) (hf : NonErasing f) (w : InfWord α) : InfWord α :=
  fun n =>
    (f (w (findBlock f w n)))[n - prefLen f w (findBlock f w n)]'(by
      have hb1 := (findBlock_bounds hf w n).1
      have hb2 := (findBlock_bounds hf w n).2
      simp only [prefLen] at hb2
      omega)

theorem morphInf_spec {α : Type} {f : α → List α} (hf : NonErasing f) (w : InfWord α)
    {m n : Nat} (h1 : prefLen f w m ≤ n) (h2 : n < prefLen f w (m + 1)) :
    morphInf f hf w n =
      (f (w m))[n - prefLen f w m]'(by simp only [prefLen] at h2; omega) := by
  have heq : findBlock f w n = m := findBlock_unique hf w h1 h2
  simp only [morphInf]
  grind

/-- Slice of an infinite word `w` from `p` of length `L`. -/
def sliceInf {α : Type} (w : InfWord α) (p L : Nat) : List α :=
  List.ofFn (fun i : Fin L => w (p + i.val))

theorem sliceInf_length {α : Type} (w : InfWord α) (p L : Nat) :
    (sliceInf w p L).length = L := by
  simp [sliceInf]

theorem sliceInf_getElem {α : Type} (w : InfWord α) (p L : Nat) (j : Nat) (hj : j < (sliceInf w p L).length) :
    (sliceInf w p L)[j] = w (p + j) := by
  simp [sliceInf]

theorem sliceInf_succ {α : Type} (w : InfWord α) (p L : Nat) :
    sliceInf w p (L + 1) = sliceInf w p L ++ [w (p + L)] := by
  apply List.ext_getElem
  · simp [sliceInf]
  · intro j h1 h2
    rw [sliceInf_getElem]
    by_cases hj : j < L
    · rw [List.getElem_append_left (by simp [sliceInf, hj]), sliceInf_getElem]
    · have hjeq : j = L := by simp [sliceInf] at h1; omega
      subst hjeq
      rw [List.getElem_append_right (by simp [sliceInf])]
      simp [sliceInf]

theorem sliceInf_eq_of_isFactorAt {α : Type} {u : List α} {w : InfWord α} {p : Nat}
    (h : IsFactorAt u w p) : sliceInf w p u.length = u := by
  apply List.ext_getElem
  · exact sliceInf_length w p u.length
  · intro j h1 h2
    rw [sliceInf_getElem]
    exact h j h2

theorem prefLen_add_eq {α : Type} (f : α → List α) (w : InfWord α) (p L : Nat) :
    prefLen f w (p + L) = prefLen f w p + (morphWord f (sliceInf w p L)).length := by
  induction L with
  | zero => simp [sliceInf, morphWord]
  | succ L ih =>
    rw [← Nat.add_assoc, prefLen, ih, sliceInf_succ, morphWord_append, List.length_append]
    simp [morphWord, Nat.add_assoc]

/-- `morphWord f (sliceInf w p L)` occurs in `morphInf f hf w` at `prefLen f w p`. -/
theorem morphInf_factor_slice {α : Type} {f : α → List α} (hf : NonErasing f)
    (w : InfWord α) (p L : Nat) :
    IsFactorAt (morphWord f (sliceInf w p L)) (morphInf f hf w) (prefLen f w p) := by
  induction L with
  | zero =>
    intro j hj
    simp [sliceInf, morphWord] at hj
  | succ L ih =>
    intro j hj
    have hsplit : morphWord f (sliceInf w p (L + 1)) =
        morphWord f (sliceInf w p L) ++ f (w (p + L)) := by
      rw [sliceInf_succ, morphWord_append]
      simp [morphWord]
    have hj' : j < (morphWord f (sliceInf w p L) ++ f (w (p + L))).length := by
      rwa [← hsplit]
    by_cases hlt : j < (morphWord f (sliceInf w p L)).length
    · have h1 := ih j hlt
      rw [h1]
      have : (morphWord f (sliceInf w p (L + 1)))[j] =
          (morphWord f (sliceInf w p L) ++ f (w (p + L)))[j]'hj' := by grind
      rw [this, List.getElem_append_left hlt]
    · have hge : (morphWord f (sliceInf w p L)).length ≤ j := Nat.not_lt.mp hlt
      have hlen : prefLen f w (p + L) = prefLen f w p + (morphWord f (sliceInf w p L)).length :=
        prefLen_add_eq f w p L
      have hb1 : prefLen f w (p + L) ≤ prefLen f w p + j := by omega
      have hb2 : prefLen f w p + j < prefLen f w (p + L + 1) := by
        simp only [prefLen]
        rw [List.length_append] at hj'
        omega
      rw [morphInf_spec hf w hb1 hb2]
      have : (morphWord f (sliceInf w p (L + 1)))[j] =
          (morphWord f (sliceInf w p L) ++ f (w (p + L)))[j]'hj' := by grind
      rw [this, List.getElem_append_right hge]
      congr 1
      omega

theorem morphInf_factor {α : Type} {f : α → List α} (hf : NonErasing f)
    {u : List α} {w : InfWord α} {p : Nat} (h : IsFactorAt u w p) :
    IsFactorAt (morphWord f u) (morphInf f hf w) (prefLen f w p) := by
  have heq := sliceInf_eq_of_isFactorAt h
  rw [← heq]
  exact morphInf_factor_slice hf w p u.length

/-- Composition of morphisms on infinite words. -/
theorem morphInf_comp {α : Type} {f g : α → List α} (hf : NonErasing f) (hg : NonErasing g)
    (w : InfWord α) :
    morphInf f hf (morphInf g hg w) =
      morphInf (fun x => morphWord f (g x)) (fun x => morphWord_ne_nil hf (hg x)) w := by
  funext n
  let fg : α → List α := fun x => morphWord f (g x)
  have hfg : NonErasing fg := fun x => morphWord_ne_nil hf (hg x)
  have hpref : ∀ m, prefLen f (morphInf g hg w) (prefLen g w m) = prefLen fg w m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      have hfac : IsFactorAt (g (w m)) (morphInf g hg w) (prefLen g w m) := by
        have := morphInf_factor_slice hg w m 1
        have hs : sliceInf w m 1 = [w m] := by
          apply List.ext_getElem <;> simp [sliceInf]
        rw [hs] at this
        simpa [morphWord] using this
      have hslice := sliceInf_eq_of_isFactorAt hfac
      have hadd := prefLen_add_eq f (morphInf g hg w) (prefLen g w m) (g (w m)).length
      rw [hslice] at hadd
      simp only [prefLen]
      rw [hadd, ih]
  let m := findBlock fg w n
  obtain ⟨hb1, hb2⟩ := findBlock_bounds hfg w n
  have hfac_fg : IsFactorAt (fg (w m)) (morphInf f hf (morphInf g hg w)) (prefLen fg w m) := by
    rw [← hpref m]
    have hfac_g : IsFactorAt (g (w m)) (morphInf g hg w) (prefLen g w m) := by
      have := morphInf_factor_slice hg w m 1
      have hs : sliceInf w m 1 = [w m] := by
        apply List.ext_getElem <;> simp [sliceInf]
      rw [hs] at this
      simpa [morphWord] using this
    exact morphInf_factor hf hfac_g
  have hj : n - prefLen fg w m < (fg (w m)).length := by
    change prefLen fg w m ≤ n at hb1
    change n < prefLen fg w (m + 1) at hb2
    simp only [prefLen] at hb2
    omega
  have hleft := hfac_fg (n - prefLen fg w m) hj
  have hadd : prefLen fg w m + (n - prefLen fg w m) = n := Nat.add_sub_of_le hb1
  rw [hadd] at hleft
  rw [hleft, morphInf_spec hfg w hb1 hb2]

/-- `k`-fold iteration of an endofunction. -/
def iterFn {β : Type} (g : β → β) : Nat → β → β
  | 0, x => x
  | k + 1, x => g (iterFn g k x)

/-- Iterating `morphInf` matches `morphIter`. -/
theorem morphInf_iter {α : Type} {f : α → List α} (hf : NonErasing f) (k : Nat) (w : InfWord α) :
    iterFn (morphInf f hf) k w = morphInf (morphIter f k) (morphIter_nonErasing hf k) w := by
  induction k with
  | zero =>
    funext n
    have hp : ∀ m, prefLen (morphIter f 0) w m = m := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        show prefLen (morphIter f 0) w m + (morphIter f 0 (w m)).length = m + 1
        rw [ih]
        rfl
    have h1 : prefLen (morphIter f 0) w n ≤ n := by rw [hp]; exact Nat.le_refl _
    have h2 : n < prefLen (morphIter f 0) w (n + 1) := by rw [hp]; omega
    rw [iterFn, morphInf_spec (morphIter_nonErasing hf 0) w h1 h2]
    simp [morphIter]
  | succ k ih =>
    rw [iterFn, ih, morphInf_comp]
    rfl

/-- `morphInf` maps `u v^ω` to `f(u) f(v)^ω`. -/
theorem morphInf_ultPer {α : Type} {f : α → List α} (hf : NonErasing f)
    (u v : List α) (hv : v ≠ []) :
    morphInf f hf (ultPer u v hv) =
      ultPer (morphWord f u) (morphWord f v) (morphWord_ne_nil hf hv) := by
  funext n
  let w := ultPer u v hv
  let fu := morphWord f u
  let fv := morphWord f v
  have hfv : fv ≠ [] := morphWord_ne_nil hf hv
  have hfv_pos : 0 < fv.length := List.length_pos_iff.mpr hfv
  have hpref_u : prefLen f w u.length = fu.length := by
    have h1 := prefLen_add_eq f w 0 u.length
    have h2 := sliceInf_eq_of_isFactorAt (ultPer_prefix u v hv)
    rw [h2] at h1
    simpa [prefLen, fu] using h1
  have hpref_uv : ∀ m, prefLen f w (u.length + m * v.length) = fu.length + m * fv.length := by
    intro m
    induction m with
    | zero => simpa using hpref_u
    | succ m ih =>
      have h1 := prefLen_add_eq f w (u.length + m * v.length) v.length
      have h2 := sliceInf_eq_of_isFactorAt (ultPer_block u v hv m)
      rw [h2, ih] at h1
      have hidx : u.length + (m + 1) * v.length = u.length + m * v.length + v.length := by
        rw [Nat.succ_mul, Nat.add_assoc]
      have hidx2 : fu.length + (m + 1) * fv.length = fu.length + m * fv.length + fv.length := by
        rw [Nat.succ_mul, Nat.add_assoc]
      rw [hidx, h1, hidx2]
  by_cases hn : n < fu.length
  · have hfac := morphInf_factor hf (ultPer_prefix u v hv)
    have h1 := hfac n hn
    simp only [prefLen, Nat.zero_add] at h1
    rw [h1, ultPer_lt fu fv hfv hn]
  · have hge : fu.length ≤ n := Nat.not_lt.mp hn
    let m := (n - fu.length) / fv.length
    let r := (n - fu.length) % fv.length
    have hr : r < fv.length := Nat.mod_lt _ hfv_pos
    have hfac := morphInf_factor hf (ultPer_block u v hv m)
    rw [hpref_uv m] at hfac
    have h1 := hfac r hr
    have hsum : fu.length + m * fv.length + r = n := by
      have hdiv := Nat.div_add_mod (n - fu.length) fv.length
      change fv.length * m + r = n - fu.length at hdiv
      rw [Nat.mul_comm] at hdiv
      omega
    rw [hsum] at h1
    rw [h1, ultPer_ge fu fv hfv hge]

/-! ## Section 4: Prolongable morphisms and the fixed point `f^ω(a)` -/

/-- A morphism `f` is prolongable on `a` if `f(a) = a :: s` for some non-empty `s`. -/
def Prolongable {α : Type} (f : α → List α) (a : α) : Prop :=
  ∃ s : List α, s ≠ [] ∧ f a = a :: s

theorem morphIter_prefix_succ {α : Type} {f : α → List α} {a : α}
    (hp : Prolongable f a) (k : Nat) :
    ∃ t : List α, morphIter f (k + 1) a = morphIter f k a ++ t := by
  induction k with
  | zero =>
    obtain ⟨s, _, hs⟩ := hp
    exact ⟨s, by simp [morphIter, morphWord, hs]⟩
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨morphWord f t, ?_⟩
    show morphWord f (morphIter f (k + 1) a) = morphWord f (morphIter f k a) ++ morphWord f t
    rw [ht, morphWord_append]

theorem morphIter_prefix_le {α : Type} {f : α → List α} {a : α}
    (hp : Prolongable f a) {k₁ k₂ : Nat} (h : k₁ ≤ k₂) :
    ∃ t : List α, morphIter f k₂ a = morphIter f k₁ a ++ t := by
  induction h with
  | refl => exact ⟨[], (List.append_nil _).symm⟩
  | step _ ih =>
    obtain ⟨t₁, ht₁⟩ := ih
    obtain ⟨t₂, ht₂⟩ := morphIter_prefix_succ hp _
    exact ⟨t₁ ++ t₂, by rw [ht₂, ht₁, List.append_assoc]⟩

theorem morphIter_length_succ_gt {α : Type} {f : α → List α} (hf : NonErasing f)
    {a : α} (hp : Prolongable f a) (k : Nat) :
    (morphIter f k a).length < (morphIter f (k + 1) a).length := by
  induction k with
  | zero =>
    obtain ⟨s, hsne, hs⟩ := hp
    have hpos : 0 < s.length := List.length_pos_iff.mpr hsne
    simp [morphIter, morphWord, hs]
    omega
  | succ k ih =>
    obtain ⟨t, ht⟩ := morphIter_prefix_succ hp k
    have htne : t ≠ [] := by
      intro hnil
      rw [hnil, List.append_nil] at ht
      rw [ht] at ih
      exact Nat.lt_irrefl _ ih
    have hstep : morphIter f (k + 2) a = morphIter f (k + 1) a ++ morphWord f t := by
      show morphWord f (morphIter f (k + 1) a) = morphWord f (morphIter f k a) ++ morphWord f t
      rw [ht, morphWord_append]
    rw [hstep, List.length_append]
    have hpos : 0 < (morphWord f t).length := List.length_pos_iff.mpr (morphWord_ne_nil hf htne)
    omega

theorem morphIter_length_ge {α : Type} {f : α → List α} (hf : NonErasing f)
    {a : α} (hp : Prolongable f a) (k : Nat) :
    k + 1 ≤ (morphIter f k a).length := by
  induction k with
  | zero => simp [morphIter]
  | succ k ih =>
    have hgt := morphIter_length_succ_gt hf hp k
    omega

/-- The infinite fixed point `f^ω(a)` of a non-erasing prolongable morphism. -/
def fixedPoint {α : Type} (f : α → List α) (hf : NonErasing f) (a : α)
    (hp : Prolongable f a) : InfWord α :=
  fun n => (morphIter f n a)[n]'(by have := morphIter_length_ge hf hp n; omega)

theorem fixedPoint_prefix {α : Type} {f : α → List α} (hf : NonErasing f)
    {a : α} (hp : Prolongable f a) (k : Nat) :
    IsPrefixInf (morphIter f k a) (fixedPoint f hf a hp) := by
  intro j hj
  simp only [Nat.zero_add, fixedPoint]
  by_cases hle : j ≤ k
  · obtain ⟨t, ht⟩ := morphIter_prefix_le hp hle
    have h1 : (morphIter f k a)[j] = (morphIter f j a ++ t)[j]'(by rwa [← ht]) := by grind
    rw [h1, List.getElem_append_left (by have := morphIter_length_ge hf hp j; omega)]
  · have hge : k ≤ j := Nat.le_of_lt (Nat.not_le.mp hle)
    obtain ⟨t, ht⟩ := morphIter_prefix_le hp hge
    have h1 : (morphIter f j a)[j]'(by have := morphIter_length_ge hf hp j; omega) =
        (morphIter f k a ++ t)[j]'(by rw [← ht]; have := morphIter_length_ge hf hp j; omega) := by
      grind
    rw [h1, List.getElem_append_left hj]

theorem fixedPoint_zero {α : Type} {f : α → List α} (hf : NonErasing f)
    {a : α} (hp : Prolongable f a) :
    fixedPoint f hf a hp 0 = a := by
  have h := fixedPoint_prefix hf hp 0 0 (by simp [morphIter])
  simpa [morphIter] using h

theorem fixedPoint_is_fixed {α : Type} {f : α → List α} (hf : NonErasing f)
    {a : α} (hp : Prolongable f a) :
    morphInf f hf (fixedPoint f hf a hp) = fixedPoint f hf a hp := by
  funext n
  have hfac := morphInf_factor hf (fixedPoint_prefix hf hp (n + 1))
  have hlen : n < (morphWord f (morphIter f (n + 1) a)).length := by
    have := morphIter_length_ge hf hp (n + 2)
    show n < (morphIter f (n + 2) a).length
    omega
  have h1 := hfac n hlen
  simp only [prefLen, Nat.zero_add] at h1
  have h2 := fixedPoint_prefix hf hp (n + 2) n hlen
  simp only [Nat.zero_add] at h2
  rw [h1]
  exact h2.symm

theorem fixedPoint_iter_fixed {α : Type} {f : α → List α} (hf : NonErasing f)
    {a : α} (hp : Prolongable f a) (k : Nat) :
    morphInf (morphIter f k) (morphIter_nonErasing hf k) (fixedPoint f hf a hp) =
      fixedPoint f hf a hp := by
  rw [← morphInf_iter]
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterFn, ih, fixedPoint_is_fixed]

/-! ## Section 5: Weakly quasiperiodic morphisms and the reduction lemma -/

/-- A non-erasing morphism `f` is weakly quasiperiodic on infinite words if it maps
    at least one non-quasiperiodic infinite word to a quasiperiodic infinite word. -/
def IsWeaklyQuasiperiodicInf {α : Type} (f : α → List α) (hf : NonErasing f) : Prop :=
  ∃ w : InfWord α, ¬ IsQuasiperiodic w ∧ IsQuasiperiodic (morphInf f hf w)

/-- Strengthened property: the non-quasiperiodic witness is ultimately periodic `u v^ω`. -/
def IsWeaklyQuasiperiodicInfUltPer {α : Type} (f : α → List α) (hf : NonErasing f) : Prop :=
  ∃ (u v : List α) (hv : v ≠ []),
    u ≠ [] ∧ ¬ IsQuasiperiodic (ultPer u v hv) ∧
      IsQuasiperiodic (morphInf f hf (ultPer u v hv))

theorem weakly_qp_of_ultPer {α : Type} {f : α → List α} {hf : NonErasing f}
    (h : IsWeaklyQuasiperiodicInfUltPer f hf) : IsWeaklyQuasiperiodicInf f hf := by
  obtain ⟨u, v, hv, _, hnqp, hqp⟩ := h
  exact ⟨ultPer u v hv, hnqp, hqp⟩

/-- Levé–Richomme Reduction Lemma (Lemma 6.2): if `f^k(z)` is quasiperiodic for some
    non-quasiperiodic `z`, then some `f^i(z)` (`i < k`) witnesses that `f` is weakly
    quasiperiodic on infinite words. -/
theorem iter_reduction {α : Type} {f : α → List α} (hf : NonErasing f)
    {z : InfWord α} (hnqp : ¬ IsQuasiperiodic z) {k : Nat}
    (hqp : IsQuasiperiodic (iterFn (morphInf f hf) k z)) :
    ∃ i : Nat, i < k ∧ ¬ IsQuasiperiodic (iterFn (morphInf f hf) i z) ∧
      IsQuasiperiodic (morphInf f hf (iterFn (morphInf f hf) i z)) := by
  induction k with
  | zero => exact absurd hqp hnqp
  | succ k ih =>
    by_cases hk : IsQuasiperiodic (iterFn (morphInf f hf) k z)
    · obtain ⟨i, hi, h1, h2⟩ := ih hk
      exact ⟨i, Nat.lt_succ_of_lt hi, h1, h2⟩
    · exact ⟨k, Nat.lt_succ_self k, hk, hqp⟩

theorem ultPer_witness_of_iter {α : Type} {f : α → List α} (hf : NonErasing f)
    {u v : List α} (hu : u ≠ []) (hv : v ≠ [])
    (hnqp : ¬ IsQuasiperiodic (ultPer u v hv))
    {k : Nat}
    (hqp : IsQuasiperiodic (morphInf (morphIter f k) (morphIter_nonErasing hf k) (ultPer u v hv))) :
    IsWeaklyQuasiperiodicInfUltPer f hf := by
  rw [← morphInf_iter hf] at hqp
  obtain ⟨i, _, h1, h2⟩ := iter_reduction hf hnqp hqp
  rw [morphInf_iter hf, morphInf_ultPer] at h1 h2
  exact ⟨morphWord (morphIter f i) u, morphWord (morphIter f i) v,
    morphWord_ne_nil (morphIter_nonErasing hf i) hv,
    morphWord_ne_nil (morphIter_nonErasing hf i) hu, h1, h2⟩

/-! ## Section 6: Non-quasiperiodicity lemmas for ultimately periodic witnesses -/

/-- Lemma A (for the periodic case): if `u` contains a letter different from `a`,
    then `u a^ω` is NOT quasiperiodic. -/
theorem not_qp_ultPer_letter {α : Type} (u : List α) (a : α)
    (hdiff : ∃ pos : Nat, ∃ hpos : pos < u.length, u[pos] ≠ a) :
    ¬ IsQuasiperiodic (ultPer u [a] (List.cons_ne_nil a [])) := by
  rintro ⟨q, hqne, hcov⟩
  -- Every letter of `q` must be `a`, because `q` occurs inside the tail `a^ω`.
  have hq_all_a : ∀ j (hj : j < q.length), q[j] = a := by
    obtain ⟨i, hi_le, hi_lt, hfac⟩ := hcov (u.length + q.length)
    have hi_ge : u.length ≤ i := by omega
    intro j hj
    have h1 := hfac j hj
    have hge : u.length ≤ i + j := by omega
    rw [ultPer_ge u [a] _ hge] at h1
    simpa using h1.symm
  -- Yet `u[pos] ≠ a` must be covered by `q`, contradiction.
  obtain ⟨pos, hpos, hne⟩ := hdiff
  obtain ⟨i, hi_le, hi_lt, hfac⟩ := hcov pos
  have hsub : pos - i < q.length := by omega
  have h1 := hfac (pos - i) hsub
  rw [Nat.add_sub_of_le hi_le, ultPer_lt u [a] _ hpos, hq_all_a (pos - i) hsub] at h1
  exact hne h1

/-- Lemma B (for the aperiodic case): if `r₁ = a :: u₁` and `r₂ = a :: u₂` are distinct
    return words to `a` (so `a ∉ u₁`, `a ∉ u₂`, `r₁ ≠ r₂`), then `r₁ r₂^ω` is NOT quasiperiodic. -/
theorem not_qp_ultPer_returns {α : Type} (a : α) (u₁ u₂ : List α)
    (h₁ : ∀ j (hj : j < u₁.length), u₁[j] ≠ a)
    (h₂ : ∀ j (hj : j < u₂.length), u₂[j] ≠ a)
    (hne : a :: u₁ ≠ a :: u₂) :
    ¬ IsQuasiperiodic (ultPer (a :: u₁) (a :: u₂) (List.cons_ne_nil a u₂)) := by
  let r₁ := a :: u₁
  let r₂ := a :: u₂
  have hr₂_ne : r₂ ≠ [] := List.cons_ne_nil a u₂
  have hr₁_pos : 0 < r₁.length := by simp [r₁]
  have hr₂_pos : 0 < r₂.length := by simp [r₂]
  let z := ultPer r₁ r₂ hr₂_ne
  have hr₁_zero : r₁[0]'hr₁_pos = a := rfl
  have hr₂_zero : r₂[0]'hr₂_pos = a := rfl
  have hr₁_ne_a : ∀ j (hj : j < r₁.length), 0 < j → r₁[j] ≠ a := by
    intro j hj hpos
    cases j with
    | zero => omega
    | succ k =>
      have hk : k < u₁.length := by simp [r₁] at hj; omega
      exact h₁ k hk
  have hr₂_ne_a : ∀ j (hj : j < r₂.length), 0 < j → r₂[j] ≠ a := by
    intro j hj hpos
    cases j with
    | zero => omega
    | succ k =>
      have hk : k < u₂.length := by simp [r₂] at hj; omega
      exact h₂ k hk
  rintro ⟨q, hqne, hcov⟩
  have hq_pos : 0 < q.length := List.length_pos_iff.mpr hqne
  -- Step 1: `q` is a prefix of `z`, so `q[0] = a`.
  have hq_pref : IsPrefixInf q z := quasiperiod_isPrefix ⟨hqne, hcov⟩
  have hq0 : q[0]'hq_pos = a := by
    have h0 := hq_pref 0 hq_pos
    simp only [Nat.zero_add] at h0
    rw [← h0]
    change ultPer r₁ r₂ hr₂_ne 0 = a
    rw [ultPer_lt r₁ r₂ hr₂_ne hr₁_pos]
    exact hr₁_zero
  -- Step 2: `q` occurs inside `r₂^ω`, so `q[j] = r₂[j % r₂.length]` for all `j < q.length`.
  have hq_per : ∀ j (hj : j < q.length), q[j] = r₂[j % r₂.length]'(Nat.mod_lt _ hr₂_pos) := by
    obtain ⟨i, hi_le, hi_lt, hfac⟩ := hcov (r₁.length + q.length)
    have hi_ge : r₁.length ≤ i := by omega
    have hzi : ultPer r₁ r₂ hr₂_ne i = a := by
      have h0 := hfac 0 hq_pos
      simpa [hq0] using h0
    have hmod0 : (i - r₁.length) % r₂.length = 0 := by
      rw [ultPer_ge r₁ r₂ hr₂_ne hi_ge] at hzi
      exact Classical.byContradiction fun hnz =>
        hr₂_ne_a _ (Nat.mod_lt _ hr₂_pos) (Nat.pos_of_ne_zero hnz) hzi
    intro j hj
    have h1 := hfac j hj
    have hge : r₁.length ≤ i + j := by omega
    rw [ultPer_ge r₁ r₂ hr₂_ne hge] at h1
    have hsub : i + j - r₁.length = (i - r₁.length) + j := by omega
    have hmod : (i + j - r₁.length) % r₂.length = j % r₂.length := by
      rw [hsub, Nat.add_mod, hmod0, Nat.zero_add, Nat.mod_mod]
    rw [← h1]
    simp [hmod]
  -- Step 3: `r₁.length ≤ q.length` (from covering position `r₁.length - 1`).
  have hle₁ : r₁.length ≤ q.length := by
    obtain ⟨i, hi_le, hi_lt, hfac⟩ := hcov (r₁.length - 1)
    have hi_lt_r₁ : i < r₁.length := by omega
    have hzi : ultPer r₁ r₂ hr₂_ne i = a := by
      have h0 := hfac 0 hq_pos
      simpa [hq0] using h0
    rw [ultPer_lt r₁ r₂ hr₂_ne hi_lt_r₁] at hzi
    have hi0 : i = 0 := Classical.byContradiction fun hnz =>
      hr₁_ne_a i hi_lt_r₁ (Nat.pos_of_ne_zero hnz) hzi
    omega
  -- Step 4: `r₂.length ≤ q.length` (from covering position `r₁.length + r₂.length - 1`).
  have hle₂ : r₂.length ≤ q.length := Classical.byContradiction fun hlt => by
    have hq_lt_r₂ : q.length < r₂.length := Nat.lt_of_not_ge hlt
    obtain ⟨i, hi_le, hi_lt, hfac⟩ := hcov (r₁.length + r₂.length - 1)
    have hzi : ultPer r₁ r₂ hr₂_ne i = a := by
      have h0 := hfac 0 hq_pos
      simpa [hq0] using h0
    by_cases hi_small : i < r₁.length
    · rw [ultPer_lt r₁ r₂ hr₂_ne hi_small] at hzi
      have hi0 : i = 0 := Classical.byContradiction fun hnz =>
        hr₁_ne_a i hi_small (Nat.pos_of_ne_zero hnz) hzi
      omega
    · have hi_ge : r₁.length ≤ i := Nat.not_lt.mp hi_small
      rw [ultPer_ge r₁ r₂ hr₂_ne hi_ge] at hzi
      have hmod0 : (i - r₁.length) % r₂.length = 0 := Classical.byContradiction fun hnz =>
        hr₂_ne_a _ (Nat.mod_lt _ hr₂_pos) (Nat.pos_of_ne_zero hnz) hzi
      have hsub_lt : i - r₁.length < r₂.length := by omega
      rw [Nat.mod_eq_of_lt hsub_lt] at hmod0
      have hieq : i = r₁.length := by omega
      omega
  -- Step 5: Compare `r₁.length` and `r₂.length`.
  by_cases hlen : r₁.length = r₂.length
  · apply hne
    apply List.ext_getElem hlen
    intro j hj₁ hj₂
    have hjq : j < q.length := by omega
    have h1 : ultPer r₁ r₂ hr₂_ne j = q[j]'hjq := by
      have := hq_pref j hjq; simpa using this
    rw [ultPer_lt r₁ r₂ hr₂_ne hj₁] at h1
    have h2 := hq_per j hjq
    simp only [Nat.mod_eq_of_lt hj₂] at h2
    exact h1.trans h2
  · by_cases hlt : r₁.length < r₂.length
    · have hjq : r₁.length < q.length := by omega
      have h1 : ultPer r₁ r₂ hr₂_ne r₁.length = q[r₁.length]'hjq := by
        have := hq_pref r₁.length hjq; simpa using this
      rw [ultPer_ge r₁ r₂ hr₂_ne (Nat.le_refl _)] at h1
      have h2 := hq_per r₁.length hjq
      simp only [Nat.mod_eq_of_lt hlt] at h2
      have heq : r₂[r₁.length]'hlt = a := by
        rw [← h2, ← h1]
        simp [hr₂_zero]
      exact hr₂_ne_a r₁.length hlt hr₁_pos heq
    · have hgt : r₂.length < r₁.length := by omega
      have hjq : r₂.length < q.length := by omega
      have h1 : ultPer r₁ r₂ hr₂_ne r₂.length = q[r₂.length]'hjq := by
        have := hq_pref r₂.length hjq; simpa using this
      rw [ultPer_lt r₁ r₂ hr₂_ne hgt] at h1
      have h2 := hq_per r₂.length hjq
      simp only [Nat.mod_self] at h2
      have heq : r₁[r₂.length]'hgt = a := by
        rw [h1, h2]
        exact hr₂_zero
      exact hr₁_ne_a r₂.length hgt hr₂_pos heq

/-! ## Section 7: Case 2 — Purely periodic fixed point `f^ω(a)` -/

/-- Well-founded existence of a minimal element satisfying a predicate on `Nat`. -/
theorem exists_min_nat {P : Nat → Prop} (h : ∃ n, P n) :
    ∃ m, P m ∧ ∀ k < m, ¬ P k := by
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hlt : ∃ k < n, P k
    · obtain ⟨k, hkn, hk⟩ := hlt
      exact ih k hkn hk
    · exact ⟨n, hn, fun k hkn hk => hlt ⟨k, hkn, hk⟩⟩

/-- Every positive period of `w` is a multiple of the minimal positive period `m`. -/
theorem minimal_period_dvd {α : Type} {w : InfWord α} {m P : Nat}
    (hm : IsPeriodicWith m w)
    (hmin : ∀ k < m, ¬ IsPeriodicWith k w)
    (hP : IsPeriodicWith P w) :
    ∃ r : Nat, P = r * m := by
  let r := P / m
  let rem := P % m
  have hrem_lt : rem < m := Nat.mod_lt P (by have := hm.1; omega)
  have hdiv : rem + r * m = P := by
    have := Nat.div_add_mod P m
    change m * r + rem = P at this
    rw [Nat.mul_comm, Nat.add_comm] at this
    exact this
  have hrem_zero : rem = 0 := Classical.byContradiction fun hnz => by
    have hrem_per : IsPeriodicWith rem w := by
      refine ⟨Nat.pos_of_ne_zero hnz, fun n => ?_⟩
      have h1 : w (n + rem + r * m) = w (n + rem) := isPeriodicWith_mul hm r (n + rem)
      have h2 : n + rem + r * m = n + P := by omega
      rw [h2, hP.2] at h1
      exact h1.symm
    exact hmin rem hrem_lt hrem_per
  exact ⟨r, by omega⟩

/-- Resolution of Conjecture 3.3.13.2 when `f^ω(a)` is purely periodic. -/
theorem case_periodic {α : Type} (f : α → List α) (a : α)
    (hf : NonErasing f) (hp : Prolongable f a)
    (hnotpow : ¬ IsPowerOf a (f a))
    (hper : IsPeriodic (fixedPoint f hf a hp)) :
    IsWeaklyQuasiperiodicInfUltPer f hf := by
  let w := fixedPoint f hf a hp
  obtain ⟨m, hm, hmin⟩ := exists_min_nat hper
  have hm_pos : 0 < m := by have := hm.1; omega
  let u := sliceInf w 0 m
  have hu_len : u.length = m := sliceInf_length w 0 m
  have hu_ne : u ≠ [] := List.length_pos_iff.mp (by omega)
  -- `w` equals `u^ω = ultPer [] u hu_ne`.
  have hw_eq : w = ultPer [] u hu_ne := by
    funext n
    rw [ultPer_ge [] u hu_ne (Nat.zero_le n)]
    simp only [u, sliceInf_getElem, Nat.zero_add, sliceInf_length]
    exact (isPeriodicWith_mod hm n).symm
  -- Since `f(a)` is not a power of `a`, some element of `u` differs from `a`.
  have hu_diff : ∃ pos : Nat, ∃ hpos : pos < u.length, u[pos] ≠ a := by
    have hfa_diff : ∃ j : Nat, ∃ hj : j < (f a).length, (f a)[j] ≠ a :=
      Classical.byContradiction fun hall => hnotpow fun c hc => by
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
        exact Classical.byContradiction fun hne => hall ⟨j, hj, hne⟩
    obtain ⟨j, hj, hjne⟩ := hfa_diff
    have hpref1 : IsPrefixInf (f a) w := by
      have := fixedPoint_prefix hf hp 1
      simpa [morphIter, morphWord] using this
    have hwj : w j = (f a)[j] := by simpa using hpref1 j hj
    have hmod_lt : j % m < u.length := by rw [hu_len]; exact Nat.mod_lt j hm_pos
    refine ⟨j % m, hmod_lt, ?_⟩
    rw [show u[j % m]'hmod_lt = w (j % m) by simp [u, sliceInf_getElem]]
    have hmod_eq : w (j % m) = w j := isPeriodicWith_mod hm j
    rw [hmod_eq, hwj]
    exact hjne
  -- Choose `k = m`, so `g = f^m` satisfies `|g(a)| ≥ m + 1 > m`.
  let g := morphIter f m
  have hg : NonErasing g := morphIter_nonErasing hf m
  let q := g a
  have hq_len : m < q.length := by
    have : m + 1 ≤ q.length := morphIter_length_ge hf hp m
    omega
  have hq_ne : q ≠ [] := List.length_pos_iff.mp (by omega)
  have hq_pref : IsPrefixInf q w := fixedPoint_prefix hf hp m
  -- Since `g(w) = w`, `g(u)^ω = w`, so `P = |g(u)|` is a positive period of `w`.
  let gu := morphWord g u
  have hgu_ne : gu ≠ [] := morphWord_ne_nil hg hu_ne
  have hgu_pos : 0 < gu.length := List.length_pos_iff.mpr hgu_ne
  have hgw : w = ultPer [] gu hgu_ne := by
    have h1 := fixedPoint_iter_fixed hf hp m
    change morphInf g hg w = w at h1
    have h2 : morphInf g hg (ultPer [] u hu_ne) = ultPer [] gu hgu_ne := by
      rw [morphInf_ultPer]; rfl
    rw [← hw_eq, h1] at h2
    exact h2
  have hP_per : IsPeriodicWith gu.length w := by
    refine ⟨hgu_pos, fun n => ?_⟩
    rw [hgw, ultPer_ge [] gu hgu_ne (Nat.zero_le _), ultPer_ge [] gu hgu_ne (Nat.zero_le _)]
    simp only [List.length_nil, Nat.sub_zero, Nat.add_mod_right]
  obtain ⟨r, hr⟩ := minimal_period_dvd hm hmin hP_per
  have hr_pos : 0 < r := Classical.byContradiction fun hr0 => by
    have : r = 0 := by omega
    rw [this, Nat.zero_mul] at hr
    omega
  -- `g(u)` is a prefix of `w`.
  have hgu_pref : IsPrefixInf gu w := by
    intro j hj
    rw [hgw, ultPer_ge [] gu hgu_ne (Nat.zero_le _)]
    simp [Nat.mod_eq_of_lt hj]
  -- Show `g(u a^ω) = g(u) q^ω` is `q`-quasiperiodic!
  have hqp_img : IsQuasiperiodic (morphInf g hg (ultPer u [a] (List.cons_ne_nil a []))) := by
    rw [morphInf_ultPer]
    have hq_eq : morphWord g [a] = q := by simp [morphWord, q]
    refine ⟨q, hq_ne, fun n => ?_⟩
    by_cases hn : n < gu.length
    · let t := n / m
      let i := t * m
      have hi_le : i ≤ n := by
        have := Nat.div_add_mod n m
        change m * t + n % m = n at this
        rw [Nat.mul_comm] at this
        omega
      have hi_lt : n < i + q.length := by
        have h1 := Nat.div_add_mod n m
        change m * t + n % m = n at h1
        have h2 := Nat.mod_lt n hm_pos
        rw [Nat.mul_comm] at h1
        omega
      have ht_lt : t < r := by
        have h1 := Nat.div_add_mod n m
        change m * t + n % m = n at h1
        rw [Nat.mul_comm] at h1
        have hmul : t * m < r * m := by omega
        exact Nat.lt_of_mul_lt_mul_right hmul
      refine ⟨i, hi_le, hi_lt, fun j hj => ?_⟩
      by_cases hij : i + j < gu.length
      · rw [ultPer_lt gu (morphWord g [a]) _ hij]
        have h1 := hgu_pref (i + j) hij
        simp only [Nat.zero_add] at h1
        rw [← h1]
        have hper_shift : w (j + t * m) = w j := isPeriodicWith_mul hm t j
        rw [show i + j = j + t * m by omega, hper_shift]
        simpa using hq_pref j hj
      · have hij_ge : gu.length ≤ i + j := Nat.not_lt.mp hij
        rw [ultPer_ge gu (morphWord g [a]) _ hij_ge]
        have hdiff_lt : i + j - gu.length < q.length := by
          have : i < gu.length := by omega
          omega
        have hmod_eq : (i + j - gu.length) % (morphWord g [a]).length = i + j - gu.length := by
          rw [hq_eq, Nat.mod_eq_of_lt hdiff_lt]
        have hval : (morphWord g [a])[(i + j - gu.length) % (morphWord g [a]).length]'(Nat.mod_lt _ (List.length_pos_iff.mpr (morphWord_ne_nil hg (List.cons_ne_nil a [])))) =
            q[i + j - gu.length]'hdiff_lt := by
          grind
        rw [hval]
        have h1 := hq_pref (i + j - gu.length) hdiff_lt
        simp only [Nat.zero_add] at h1
        rw [← h1]
        have hshift : (i + j - gu.length) + (r - t) * m = j := by
          have : (r - t) * m = r * m - t * m := Nat.sub_mul r t m
          omega
        have h2 : w ((i + j - gu.length) + (r - t) * m) = w (i + j - gu.length) :=
          isPeriodicWith_mul hm (r - t) (i + j - gu.length)
        rw [hshift] at h2
        rw [← h2]
        simpa using hq_pref j hj
    · have hge : gu.length ≤ n := Nat.not_lt.mp hn
      let s := (n - gu.length) / q.length
      let i := gu.length + s * q.length
      have hq_pos : 0 < q.length := by omega
      have hi_le : i ≤ n := by
        have h1 := Nat.div_add_mod (n - gu.length) q.length
        change q.length * s + (n - gu.length) % q.length = n - gu.length at h1
        rw [Nat.mul_comm] at h1
        omega
      have hi_lt : n < i + q.length := by
        have h1 := Nat.div_add_mod (n - gu.length) q.length
        change q.length * s + (n - gu.length) % q.length = n - gu.length at h1
        have h2 := Nat.mod_lt (n - gu.length) hq_pos
        rw [Nat.mul_comm] at h1
        omega
      refine ⟨i, hi_le, hi_lt, fun j hj => ?_⟩
      have hfac := ultPer_block gu (morphWord g [a]) (morphWord_ne_nil hg (List.cons_ne_nil a [])) s
      have h1 := hfac j (by rwa [hq_eq])
      have hidx : gu.length + s * (morphWord g [a]).length + j = i + j := by rw [hq_eq]
      rw [hidx] at h1
      rw [h1]
      grind
  exact ultPer_witness_of_iter hf hu_ne (List.cons_ne_nil a [])
    (not_qp_ultPer_letter u a hu_diff) hqp_img

/-! ## Section 8: Case 1 — Aperiodic fixed point `f^ω(a)` -/

/-- Next occurrence of `a` strictly after `N` in a `q`-quasiperiodic word starting with `a`. -/
theorem exists_next_a {α : Type} {q : List α} {w : InfWord α} {a : α}
    (hq : IsQuasiperiodicWith q w) (hw0 : w 0 = a) (N : Nat) :
    ∃ p : Nat, N < p ∧ w p = a := by
  have hq_pos : 0 < q.length := List.length_pos_iff.mpr hq.1
  have hq0 : q[0]'hq_pos = a := by
    have h0 := quasiperiod_isPrefix hq 0 hq_pos
    simpa [hw0] using h0.symm
  obtain ⟨i, hi_le, hi_lt, hfac⟩ := hq.2 (N + q.length)
  have h0 := hfac 0 hq_pos
  simp only [Nat.add_zero, hq0] at h0
  exact ⟨i, by omega, h0⟩

/-- Recursive sequence of all positions of `a` in `w`, using classical choice on `exists_min_nat`. -/
noncomputable def nextAPos {α : Type} {q : List α} {w : InfWord α} {a : α}
    (hq : IsQuasiperiodicWith q w) (hw0 : w 0 = a) (N : Nat) : Nat :=
  Classical.choose (exists_min_nat (P := fun p => N < p ∧ w p = a) (exists_next_a hq hw0 N))

theorem nextAPos_spec {α : Type} {q : List α} {w : InfWord α} {a : α}
    (hq : IsQuasiperiodicWith q w) (hw0 : w 0 = a) (N : Nat) :
    (N < nextAPos hq hw0 N ∧ w (nextAPos hq hw0 N) = a) ∧
    ∀ k < nextAPos hq hw0 N, ¬ (N < k ∧ w k = a) :=
  Classical.choose_spec (exists_min_nat (P := fun p => N < p ∧ w p = a) (exists_next_a hq hw0 N))

noncomputable def aPos {α : Type} {q : List α} {w : InfWord α} {a : α}
    (hq : IsQuasiperiodicWith q w) (hw0 : w 0 = a) : Nat → Nat
  | 0 => 0
  | t + 1 => nextAPos hq hw0 (aPos hq hw0 t)

theorem aPos_eq_a {α : Type} {q : List α} {w : InfWord α} {a : α}
    (hq : IsQuasiperiodicWith q w) (hw0 : w 0 = a) (t : Nat) :
    w (aPos hq hw0 t) = a := by
  cases t with
  | zero => exact hw0
  | succ t => exact (nextAPos_spec hq hw0 (aPos hq hw0 t)).1.2

theorem aPos_lt_succ {α : Type} {q : List α} {w : InfWord α} {a : α}
    (hq : IsQuasiperiodicWith q w) (hw0 : w 0 = a) (t : Nat) :
    aPos hq hw0 t < aPos hq hw0 (t + 1) :=
  (nextAPos_spec hq hw0 (aPos hq hw0 t)).1.1

theorem aPos_no_between {α : Type} {q : List α} {w : InfWord α} {a : α}
    (hq : IsQuasiperiodicWith q w) (hw0 : w 0 = a) (t k : Nat)
    (h1 : aPos hq hw0 t < k) (h2 : k < aPos hq hw0 (t + 1)) :
    w k ≠ a := fun hwk =>
  (nextAPos_spec hq hw0 (aPos hq hw0 t)).2 k h2 ⟨h1, hwk⟩

/-- The `t`-th return word to `a` in `w`. -/
noncomputable def retWord {α : Type} {q : List α} {w : InfWord α} {a : α}
    (hq : IsQuasiperiodicWith q w) (hw0 : w 0 = a) (t : Nat) : List α :=
  sliceInf w (aPos hq hw0 t) (aPos hq hw0 (t + 1) - aPos hq hw0 t)

/-- If all return words to `a` are equal, then `w` is purely periodic. -/
theorem periodic_of_all_retWord_eq {α : Type} {q : List α} {w : InfWord α} {a : α}
    (hq : IsQuasiperiodicWith q w) (hw0 : w 0 = a)
    (hall : ∀ t, retWord hq hw0 t = retWord hq hw0 0) :
    IsPeriodic w := by
  let L := (retWord hq hw0 0).length
  have hL_pos : 0 < L := by
    have hlt := aPos_lt_succ hq hw0 0
    simp only [L, retWord, sliceInf_length]
    omega
  have haPos_eq : ∀ t, aPos hq hw0 t = t * L := by
    intro t
    induction t with
    | zero => simp [aPos]
    | succ t ih =>
      have hlen : (retWord hq hw0 t).length = L := by rw [hall t]
      simp only [retWord, sliceInf_length] at hlen
      have hlt := aPos_lt_succ hq hw0 t
      rw [Nat.succ_mul]
      omega
  refine ⟨L, hL_pos, fun n => ?_⟩
  let t := n / L
  let rem := n % L
  have hrem_lt : rem < L := Nat.mod_lt n hL_pos
  have hn_eq : t * L + rem = n := by
    have h1 := Nat.div_add_mod n L
    change L * t + rem = n at h1
    rw [Nat.mul_comm] at h1
    exact h1
  have hret_t := hall t
  have hret_t1 := hall (t + 1)
  have hlen_t : rem < (retWord hq hw0 t).length := by rw [hret_t]; exact hrem_lt
  have hlen_t1 : rem < (retWord hq hw0 (t + 1)).length := by rw [hret_t1]; exact hrem_lt
  have h1 : (retWord hq hw0 t)[rem]'hlen_t = w (aPos hq hw0 t + rem) := sliceInf_getElem ..
  have h2 : (retWord hq hw0 (t + 1))[rem]'hlen_t1 = w (aPos hq hw0 (t + 1) + rem) := sliceInf_getElem ..
  have h3 : (retWord hq hw0 (t + 1))[rem]'hlen_t1 = (retWord hq hw0 t)[rem]'hlen_t := by
    grind
  rw [h1, h2, haPos_eq t, haPos_eq (t + 1)] at h3
  have hidx1 : t * L + rem = n := hn_eq
  have hidx2 : (t + 1) * L + rem = n + L := by rw [Nat.succ_mul]; omega
  rw [hidx1, hidx2] at h3
  exact h3

/-- Block Covering Lemma: if `r` starts with `a`, `r ++ [a]` occurs in `w`, `g(w) = w`,
    and `q` is a prefix of `g(a)`, then every offset `d < |g(r)|` is covered by an
    occurrence of `q` lying entirely inside `g(r) ++ g(a)`. -/
theorem block_cover {α : Type} {g : α → List α} (hg : NonErasing g)
    {q r : List α} {w : InfWord α} {a : α} {P : Nat}
    (hq : IsQuasiperiodicWith q w)
    (hfix : morphInf g hg w = w)
    (hqa : ∃ s, g a = q ++ s)
    (hr_head : ∃ u, r = a :: u)
    (hfac_ra : IsFactorAt (r ++ [a]) w P)
    {d : Nat} (hd : d < (morphWord g r).length) :
    ∃ i : Nat, i ≤ d ∧ d < i + q.length ∧
      ∃ hbd : i + q.length ≤ (morphWord g r ++ g a).length,
      ∀ j (hj : j < q.length), (morphWord g r ++ g a)[i + j]'(by omega) = q[j] := by
  obtain ⟨s, hs⟩ := hqa
  obtain ⟨u, rfl⟩ := hr_head
  have hq_le_ga : q.length ≤ (g a).length := by rw [hs, List.length_append]; omega
  by_cases hd_lt : d < q.length
  · refine ⟨0, Nat.zero_le d, by omega, by rw [List.length_append, morphWord_cons, List.length_append]; omega, ?_⟩
    intro j hj
    simp only [Nat.zero_add]
    have hsplit : morphWord g (a :: u) ++ g a = q ++ (s ++ morphWord g u ++ g a) := by
      rw [morphWord_cons, hs]
      simp [List.append_assoc]
    have h1 : (morphWord g (a :: u) ++ g a)[j]'(by rw [hsplit, List.length_append]; omega) =
        (q ++ (s ++ morphWord g u ++ g a))[j]'(by rw [List.length_append]; omega) := by
      grind
    rw [h1, List.getElem_append_left hj]
  · have hd_ge : q.length ≤ d := Nat.not_lt.mp hd_lt
    let Q := prefLen g w P
    have hfac_img : IsFactorAt (morphWord g (a :: u) ++ g a) w Q := by
      have h1 := morphInf_factor hg hfac_ra
      rw [hfix, morphWord_append] at h1
      simpa [morphWord, Q] using h1
    obtain ⟨j, hj_le, hj_lt, hj_fac⟩ := hq.2 (Q + d)
    have hj_gt : Q < j := by omega
    let i := j - Q
    have hi_le : i ≤ d := by omega
    have hi_lt : d < i + q.length := by omega
    have hi_bound : i + q.length ≤ (morphWord g (a :: u) ++ g a).length := by
      rw [List.length_append]
      omega
    refine ⟨i, hi_le, hi_lt, hi_bound, fun t ht => ?_⟩
    have h1 := hfac_img (i + t) (by omega)
    have h2 := hj_fac t ht
    have hidx : Q + (i + t) = j + t := by omega
    rw [hidx] at h1
    rw [← h1, h2]

/-- Resolution of Conjecture 3.3.13.2 when `f^ω(a)` is aperiodic. -/
theorem case_aperiodic {α : Type} (f : α → List α) (a : α)
    (hf : NonErasing f) (hp : Prolongable f a)
    (hqp : IsQuasiperiodic (fixedPoint f hf a hp))
    (hnper : ¬ IsPeriodic (fixedPoint f hf a hp)) :
    IsWeaklyQuasiperiodicInfUltPer f hf := by
  let w := fixedPoint f hf a hp
  obtain ⟨q, hq⟩ := hqp
  have hw0 : w 0 = a := fixedPoint_zero hf hp
  -- Since `w` is not periodic, some return word `r₂ = retWord t` differs from `r₁ = retWord 0`.
  have hex_diff : ∃ t : Nat, retWord hq hw0 t ≠ retWord hq hw0 0 :=
    Classical.byContradiction fun hall => hnper <|
      periodic_of_all_retWord_eq hq hw0 fun t =>
        Classical.byContradiction fun hne => hall ⟨t, hne⟩
  obtain ⟨t, ht_ne⟩ := hex_diff
  let r₁ := retWord hq hw0 0
  let r₂ := retWord hq hw0 t
  -- Helper: every `retWord s` has the form `a :: u` with `a ∉ u`, and `retWord s ++ [a]` occurs in `w`.
  have hret_props : ∀ s : Nat,
      (∃ u : List α, retWord hq hw0 s = a :: u ∧ ∀ j (hj : j < u.length), u[j] ≠ a) ∧
      IsFactorAt (retWord hq hw0 s ++ [a]) w (aPos hq hw0 s) := by
    intro s
    have hlt := aPos_lt_succ hq hw0 s
    have hlen_pos : 0 < (retWord hq hw0 s).length := by
      simp only [retWord, sliceInf_length]; omega
    constructor
    · cases hr : retWord hq hw0 s with
      | nil => simp [hr] at hlen_pos
      | cons x u =>
        have hx : x = a := by
          have h0 : (retWord hq hw0 s)[0]'hlen_pos = w (aPos hq hw0 s + 0) := sliceInf_getElem ..
          simp only [Nat.add_zero] at h0
          have ha : w (aPos hq hw0 s) = a := aPos_eq_a hq hw0 s
          rw [ha] at h0
          have h0' : (retWord hq hw0 s)[0]'hlen_pos = x := by grind
          exact h0'.symm.trans h0
        subst hx
        refine ⟨u, rfl, fun j hj => ?_⟩
        have hj1 : j + 1 < (retWord hq hw0 s).length := by rw [hr]; simp; omega
        have h1 : (retWord hq hw0 s)[j + 1]'hj1 = w (aPos hq hw0 s + (j + 1)) := sliceInf_getElem ..
        have h2 : (retWord hq hw0 s)[j + 1]'hj1 = u[j] := by grind
        rw [← h2, h1]
        have hlen_eq : (retWord hq hw0 s).length = aPos hq hw0 (s + 1) - aPos hq hw0 s :=
          sliceInf_length ..
        exact aPos_no_between hq hw0 s (aPos hq hw0 s + (j + 1)) (by omega) (by omega)
    · intro j hj
      rw [List.length_append, List.length_singleton] at hj
      by_cases hltj : j < (retWord hq hw0 s).length
      · rw [List.getElem_append_left hltj]
        exact (sliceInf_getElem ..).symm
      · have hjeq : j = (retWord hq hw0 s).length := by omega
        subst hjeq
        rw [List.getElem_append_right (Nat.le_refl _)]
        simp only [Nat.sub_self, List.getElem_cons_zero]
        have hsum : aPos hq hw0 s + (retWord hq hw0 s).length = aPos hq hw0 (s + 1) := by
          simp only [retWord, sliceInf_length]; omega
        rw [hsum]
        exact aPos_eq_a hq hw0 (s + 1)
  obtain ⟨⟨u₁, hu₁_eq, hu₁_ne⟩, hfac₁⟩ := hret_props 0
  obtain ⟨⟨u₂, hu₂_eq, hu₂_ne⟩, hfac₂⟩ := hret_props t
  have hr₁_ne : r₁ ≠ [] := by rw [show r₁ = retWord hq hw0 0 from rfl, hu₁_eq]; exact List.cons_ne_nil _ _
  have hr₂_ne : r₂ ≠ [] := by rw [show r₂ = retWord hq hw0 t from rfl, hu₂_eq]; exact List.cons_ne_nil _ _
  have hne_cons : a :: u₁ ≠ a :: u₂ := by
    intro h
    apply ht_ne
    rw [hu₁_eq, hu₂_eq]
    exact h.symm
  have hnqp_z : ¬ IsQuasiperiodic (ultPer r₁ r₂ hr₂_ne) := by
    have h := not_qp_ultPer_returns a u₁ u₂ hu₁_ne hu₂_ne hne_cons
    have heq : ultPer r₁ r₂ hr₂_ne = ultPer (a :: u₁) (a :: u₂) (List.cons_ne_nil a u₂) := by
      funext n
      simp only [ultPer, r₁, r₂, hu₁_eq, hu₂_eq]
    rwa [heq]
  -- Choose `k = q.length`, so `g = f^k` satisfies `q` is a prefix of `g(a)`.
  let k := q.length
  let g := morphIter f k
  have hg : NonErasing g := morphIter_nonErasing hf k
  have hga_len : q.length ≤ (g a).length := by
    have : k + 1 ≤ (g a).length := morphIter_length_ge hf hp k
    omega
  have hqa : ∃ s, g a = q ++ s := by
    refine ⟨(g a).drop q.length, ?_⟩
    have hpref_ga := fixedPoint_prefix hf hp k
    have hpref_q := quasiperiod_isPrefix hq
    apply List.ext_getElem
    · rw [List.length_append, List.length_drop]; omega
    · intro j hj1 hj2
      by_cases hj : j < q.length
      · rw [List.getElem_append_left hj]
        have h1 := hpref_ga j hj1
        have h2 := hpref_q j hj
        exact h1.symm.trans h2
      · rw [List.getElem_append_right (Nat.not_lt.mp hj), List.getElem_drop]
        congr 1; omega
  have hfix_g : morphInf g hg w = w := fixedPoint_iter_fixed hf hp k
  -- Show `g(r₁ r₂^ω) = g(r₁) g(r₂)^ω` is `q`-quasiperiodic!
  have hqp_img : IsQuasiperiodic (morphInf g hg (ultPer r₁ r₂ hr₂_ne)) := by
    rw [morphInf_ultPer]
    let gr₁ := morphWord g r₁
    let gr₂ := morphWord g r₂
    have hgr₂_ne : gr₂ ≠ [] := morphWord_ne_nil hg hr₂_ne
    have hgr₂_pos : 0 < gr₂.length := List.length_pos_iff.mpr hgr₂_ne
    have hgr₂_starts : ∃ s, gr₂ = g a ++ s := ⟨morphWord g u₂, by
      show morphWord g r₂ = g a ++ morphWord g u₂
      rw [show r₂ = a :: u₂ from hu₂_eq, morphWord_cons]⟩
    obtain ⟨s₂, hs₂⟩ := hgr₂_starts
    have hga_le_gr₂ : (g a).length ≤ gr₂.length := by rw [hs₂, List.length_append]; omega
    refine ⟨q, hq.1, fun n => ?_⟩
    by_cases hn : n < gr₁.length
    · obtain ⟨i, hi_le, hi_lt, hi_bd, hi_fac⟩ :=
        block_cover hg hq hfix_g hqa ⟨u₁, hu₁_eq⟩ hfac₁ hn
      refine ⟨i, hi_le, hi_lt, fun j hj => ?_⟩
      by_cases hij : i + j < gr₁.length
      · rw [ultPer_lt gr₁ gr₂ hgr₂_ne hij]
        have h1 := hi_fac j hj
        rw [List.getElem_append_left hij] at h1
        exact h1
      · have hij_ge : gr₁.length ≤ i + j := Nat.not_lt.mp hij
        rw [ultPer_ge gr₁ gr₂ hgr₂_ne hij_ge]
        have h1 := hi_fac j hj
        rw [List.getElem_append_right hij_ge] at h1
        have hsub_lt : i + j - gr₁.length < (g a).length := by
          rw [List.length_append] at hi_bd; omega
        have hsub_lt2 : i + j - gr₁.length < gr₂.length := by omega
        simp only [Nat.mod_eq_of_lt hsub_lt2]
        have h2 : gr₂[i + j - gr₁.length]'hsub_lt2 = (g a)[i + j - gr₁.length]'hsub_lt := by
          have : gr₂[i + j - gr₁.length]'hsub_lt2 =
              (g a ++ s₂)[i + j - gr₁.length]'(by rwa [← hs₂]) := by grind
          rw [this, List.getElem_append_left hsub_lt]
        rw [h2, h1]
    · have hge : gr₁.length ≤ n := Nat.not_lt.mp hn
      let m := (n - gr₁.length) / gr₂.length
      let d := (n - gr₁.length) % gr₂.length
      have hd : d < gr₂.length := Nat.mod_lt _ hgr₂_pos
      have hn_decomp : gr₁.length + m * gr₂.length + d = n := by
        have h1 := Nat.div_add_mod (n - gr₁.length) gr₂.length
        change gr₂.length * m + d = n - gr₁.length at h1
        rw [Nat.mul_comm] at h1
        omega
      obtain ⟨i, hi_le, hi_lt, hi_bd, hi_fac⟩ :=
        block_cover hg hq hfix_g hqa ⟨u₂, hu₂_eq⟩ hfac₂ hd
      let base := gr₁.length + m * gr₂.length
      refine ⟨base + i, by omega, by omega, fun j hj => ?_⟩
      have hge_ij : gr₁.length ≤ base + i + j := by omega
      rw [ultPer_ge gr₁ gr₂ hgr₂_ne hge_ij]
      have hsub : base + i + j - gr₁.length = (i + j) + m * gr₂.length := by omega
      by_cases hij : i + j < gr₂.length
      · have hmod : (base + i + j - gr₁.length) % gr₂.length = i + j := by
          rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hij]
        have h1 := hi_fac j hj
        rw [List.getElem_append_left hij] at h1
        have h2 : gr₂[(base + i + j - gr₁.length) % gr₂.length]'(Nat.mod_lt _ hgr₂_pos) =
            gr₂[i + j]'hij := by simp [hmod]
        rw [h2, h1]
      · have hij_ge : gr₂.length ≤ i + j := Nat.not_lt.mp hij
        have hsub2_lt : i + j - gr₂.length < (g a).length := by
          rw [List.length_append] at hi_bd; omega
        have hsub2_lt2 : i + j - gr₂.length < gr₂.length := by omega
        have hmod : (base + i + j - gr₁.length) % gr₂.length = i + j - gr₂.length := by
          have hsub' : base + i + j - gr₁.length = (i + j - gr₂.length) + (m + 1) * gr₂.length := by
            rw [Nat.succ_mul]; omega
          rw [hsub', Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hsub2_lt2]
        have h1 := hi_fac j hj
        rw [List.getElem_append_right hij_ge] at h1
        have h2 : gr₂[(base + i + j - gr₁.length) % gr₂.length]'(Nat.mod_lt _ hgr₂_pos) =
            gr₂[i + j - gr₂.length]'hsub2_lt2 := by simp [hmod]
        have h3 : gr₂[i + j - gr₂.length]'hsub2_lt2 = (g a)[i + j - gr₂.length]'hsub2_lt := by
          have : gr₂[i + j - gr₂.length]'hsub2_lt2 =
              (g a ++ s₂)[i + j - gr₂.length]'(by rwa [← hs₂]) := by grind
          rw [this, List.getElem_append_left hsub2_lt]
        rw [h2, h3, h1]
  exact ultPer_witness_of_iter hf hr₁_ne hr₂_ne hnqp_z hqp_img

/-! ## Section 9: Main Theorems (Resolution of Conjecture 3.3.13.2) -/

/-- **Strengthened Conjecture 3.3.13.2 (Levé & Richomme, WORDS 2013):**
    Every non-erasing morphism `f` prolongable on `a` with `f(a)` not a power of `a`
    and `f^ω(a)` quasiperiodic possesses non-empty finite words `u, v` such that
    `u v^ω` is NOT quasiperiodic while `f(u v^ω)` IS quasiperiodic. -/
theorem conjecture_3_3_13_2_ultPer {α : Type} (f : α → List α) (a : α)
    (hf : NonErasing f) (hp : Prolongable f a)
    (hnotpow : ¬ IsPowerOf a (f a))
    (hqp : IsQuasiperiodic (fixedPoint f hf a hp)) :
    IsWeaklyQuasiperiodicInfUltPer f hf := by
  by_cases hper : IsPeriodic (fixedPoint f hf a hp)
  · exact case_periodic f a hf hp hnotpow hper
  · exact case_aperiodic f a hf hp hqp hper

/-- **Conjecture 3.3.13.2 (Levé & Richomme, WORDS 2013; Néraud arXiv:1705.04055, Section 3.3):**
    Let `f` be a non-erasing morphism prolongable on `a` generating a quasiperiodic
    infinite word `f^ω(a)`. If `f(a)` is not a power of `a`, then `f` is weakly
    quasiperiodic on infinite words. -/
theorem conjecture_3_3_13_2 {α : Type} (f : α → List α) (a : α)
    (hf : NonErasing f) (hp : Prolongable f a)
    (hnotpow : ¬ IsPowerOf a (f a))
    (hqp : IsQuasiperiodic (fixedPoint f hf a hp)) :
    IsWeaklyQuasiperiodicInf f hf :=
  weakly_qp_of_ultPer (conjecture_3_3_13_2_ultPer f a hf hp hnotpow hqp)

end Form20735

#print axioms Form20735.conjecture_3_3_13_2
#print axioms Form20735.conjecture_3_3_13_2_ultPer

