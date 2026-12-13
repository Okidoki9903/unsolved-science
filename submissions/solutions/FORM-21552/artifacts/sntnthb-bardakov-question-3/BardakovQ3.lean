/-
  Resolution of Question 3 from V. Bardakov (Section 8.3, Question 3) in
  R. Fenn, D. P. Ilyutko, L. H. Kauffman, and V. O. Manturov,
  "Unsolved Problems in Virtual Knot Theory and Combinatorial Knot Theory",
  arXiv:1409.2823.

  Question: Are there non-equivalent virtual links L_v = cl(beta_v) and
  L_v' = cl(beta_v') for virtual braids beta_v in VB_n, beta_v' in VB_m
  such that the welded links cl(rho_A(beta_v)) and cl(rho_A(beta_v'))
  are equivalent as welded links?

  Answer: YES, with explicit 4-strand virtual braids beta_v, beta_v' in VB_4
  (each of length 17, 8 classical crossings, writhe 0, closing to 1-component
  virtual knots):
    V1 := s2^{-1} s1^{-1} r2 s1 s2 r1
    V2 := r3 V1 r3
    gamma := r3 r2 r1
    beta_v  := V1 V2 gamma
    beta_v' := V2 V1 gamma
-/

namespace BardakovQ3

-- ============================================================================
-- Section 1: Free Group F_5 and Automorphisms Aut(F_5)
-- ============================================================================

/-- Letters of the free group F_5 = <x_1, x_2, x_3, x_4, y>, where
    index 0..3 represent x_1..x_4 and index 4 represents y. -/
inductive Lit where
  | pos : Fin 5 → Lit
  | neg : Fin 5 → Lit
  deriving DecidableEq, Repr

def Lit.inv : Lit → Lit
  | .pos i => .neg i
  | .neg i => .pos i

theorem lit_inv_inv (c : Lit) : c.inv.inv = c := by
  cases c <;> rfl

theorem lit_inv_inj {a b : Lit} (h : a.inv = b.inv) : a = b := by
  have := congrArg Lit.inv h
  simpa [lit_inv_inv] using this

theorem lit_inv_ne_self (c : Lit) : c.inv ≠ c := by
  cases c <;> simp [Lit.inv]

abbrev FWord := List Lit

def IsReduced : FWord → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => b ≠ a.inv ∧ IsReduced (b :: rest)

def reduceStep (c : Lit) : FWord → FWord
  | [] => [c]
  | d :: ds => if d = c.inv then ds else c :: d :: ds

def reduce : FWord → FWord
  | [] => []
  | c :: cs => reduceStep c (reduce cs)

def invWord (w : FWord) : FWord :=
  (w.reverse).map Lit.inv

theorem isReduced_tail {a : Lit} {w : FWord} (h : IsReduced (a :: w)) : IsReduced w := by
  cases w with
  | nil => trivial
  | cons b rest => exact h.2

theorem isReduced_reduceStep (c : Lit) {w : FWord} (hw : IsReduced w) :
    IsReduced (reduceStep c w) := by
  cases w with
  | nil => trivial
  | cons d ds =>
    simp [reduceStep]
    split
    · exact isReduced_tail hw
    · next h => exact ⟨h, hw⟩

theorem isReduced_reduce (w : FWord) : IsReduced (reduce w) := by
  induction w with
  | nil => trivial
  | cons c cs ih => exact isReduced_reduceStep c ih

theorem reduceStep_inv_self (c : Lit) {w : FWord} (hw : IsReduced w) :
    reduceStep c (reduceStep c.inv w) = w := by
  cases w with
  | nil => simp [reduceStep]
  | cons d ds =>
    simp only [reduceStep]
    by_cases h : d = c.inv.inv
    · rw [lit_inv_inv] at h
      subst h
      simp only [lit_inv_inv, ite_true]
      cases ds with
      | nil => rfl
      | cons e es =>
        have hne : e ≠ d.inv := hw.1
        simp [hne]
    · have hne : d ≠ c := by rwa [lit_inv_inv] at h
      simp [lit_inv_inv, hne]

theorem reduce_of_isReduced {w : FWord} (hw : IsReduced w) : reduce w = w := by
  induction w with
  | nil => rfl
  | cons c cs ih =>
    cases cs with
    | nil => rfl
    | cons d ds =>
      change reduceStep c (reduce (d :: ds)) = c :: d :: ds
      rw [ih hw.2]
      simp [reduceStep, hw.1]

theorem reduce_idem (w : FWord) : reduce (reduce w) = reduce w :=
  reduce_of_isReduced (isReduced_reduce w)

theorem reduce_cons_reduce (c : Lit) (w : FWord) :
    reduce (c :: reduce w) = reduce (c :: w) := by
  simp only [reduce, reduce_idem]

theorem reduce_append_left (u v : FWord) :
    reduce (reduce u ++ v) = reduce (u ++ v) := by
  induction u with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.cons_append, reduce]
    cases hr : reduce cs with
    | nil =>
      rw [← ih, hr]; rfl
    | cons d ds =>
      simp only [reduceStep]
      by_cases h : d = c.inv
      · subst h
        simp only [ite_true]
        have hred : IsReduced (c.inv :: ds) := hr ▸ isReduced_reduce cs
        have hds : IsReduced ds := isReduced_tail hred
        rw [← ih, hr]
        simp only [List.cons_append, reduce]
        exact (reduceStep_inv_self c (isReduced_reduce (ds ++ v))).symm
      · simp only [h, ite_false]
        rw [← ih, hr]
        rfl

theorem reduce_append_right (u v : FWord) :
    reduce (u ++ reduce v) = reduce (u ++ v) := by
  induction u with
  | nil => exact reduce_idem v
  | cons c cs ih =>
    simp only [List.cons_append, reduce, ih]

theorem reduce_append (u v : FWord) :
    reduce (reduce u ++ reduce v) = reduce (u ++ v) := by
  rw [reduce_append_left, reduce_append_right]

theorem invWord_cons (c : Lit) (cs : FWord) :
    invWord (c :: cs) = invWord cs ++ [c.inv] := by
  simp [invWord, List.reverse_cons, List.map_append]

theorem reduce_inv_cancel_right (w : FWord) :
    reduce (w ++ invWord w) = [] := by
  induction w with
  | nil => rfl
  | cons c cs ih =>
    rw [invWord_cons, List.cons_append]
    change reduceStep c (reduce (cs ++ (invWord cs ++ [c.inv]))) = []
    have h1 : reduce (cs ++ (invWord cs ++ [c.inv])) = [c.inv] := by
      rw [← List.append_assoc, ← reduce_append_left, ih]
      rfl
    rw [h1]
    simp [reduceStep]

theorem reduce_inv_cancel_left (w : FWord) :
    reduce (invWord w ++ w) = [] := by
  induction w with
  | nil => rfl
  | cons c cs ih =>
    rw [invWord_cons]
    have h1 : reduce ((invWord cs ++ [c.inv]) ++ (c :: cs)) =
              reduce (invWord cs ++ ([c.inv, c] ++ cs)) := by
      simp [List.append_assoc]
    rw [h1, ← reduce_append_right]
    have h2 : reduce ([c.inv, c] ++ cs) = reduce cs := by
      change reduceStep c.inv (reduceStep c (reduce cs)) = reduce cs
      have := reduceStep_inv_self c.inv (isReduced_reduce cs)
      rwa [lit_inv_inv] at this
    rw [h2, reduce_append_right]
    exact ih

theorem invWord_append (u v : FWord) :
    invWord (u ++ v) = invWord v ++ invWord u := by
  simp [invWord, List.reverse_append, List.map_append]

theorem invWord_invWord (w : FWord) : invWord (invWord w) = w := by
  induction w with
  | nil => rfl
  | cons c cs ih =>
    rw [invWord_cons, invWord_append, ih]
    simp [invWord, lit_inv_inv]

theorem invWord_reduceStep (c : Lit) {w : FWord} (_hw : IsReduced w) :
    reduce (invWord (reduceStep c w)) = reduce (invWord w ++ [c.inv]) := by
  cases w with
  | nil => rfl
  | cons d ds =>
    simp only [reduceStep]
    by_cases h : d = c.inv
    · subst h
      simp only [ite_true, invWord_cons, List.append_assoc]
      rw [← reduce_append_right]
      simp [reduce, reduceStep, lit_inv_inv]
    · simp only [h, ite_false, invWord_cons]

theorem reduce_invWord_reduce (w : FWord) :
    reduce (invWord (reduce w)) = reduce (invWord w) := by
  induction w with
  | nil => rfl
  | cons c cs ih =>
    change reduce (invWord (reduceStep c (reduce cs))) = reduce (invWord (c :: cs))
    rw [invWord_reduceStep c (isReduced_reduce cs), invWord_cons]
    rw [← reduce_append_left, ih, reduce_append_left]

/-- An endomorphism of F_5 specified by the reduced images of the 5 generators. -/
structure Aut5 where
  img : Fin 5 → FWord
  reduced : ∀ i, IsReduced (img i)

theorem Aut5.ext {a b : Aut5} (h : ∀ i, a.img i = b.img i) : a = b := by
  cases a; cases b; congr; funext i; exact h i

instance : DecidableEq Aut5 := fun a b =>
  if h : a.img 0 = b.img 0 ∧ a.img 1 = b.img 1 ∧ a.img 2 = b.img 2 ∧
         a.img 3 = b.img 3 ∧ a.img 4 = b.img 4 then
    isTrue (Aut5.ext fun i => match i with
      | ⟨0, _⟩ => h.1
      | ⟨1, _⟩ => h.2.1
      | ⟨2, _⟩ => h.2.2.1
      | ⟨3, _⟩ => h.2.2.2.1
      | ⟨4, _⟩ => h.2.2.2.2)
  else
    isFalse (fun heq => h (by subst heq; exact ⟨rfl, rfl, rfl, rfl, rfl⟩))

def applyLit (f : Aut5) : Lit → FWord
  | .pos i => f.img i
  | .neg i => invWord (f.img i)

def applyWord (f : Aut5) (w : FWord) : FWord :=
  reduce (w.flatMap (applyLit f))

/-- Right-action / left-to-right composition: (compAut f g)(x) = g(f(x)). -/
def compAut (f g : Aut5) : Aut5 :=
  ⟨fun i => applyWord g (f.img i), fun _ => isReduced_reduce _⟩

def idAut : Aut5 :=
  ⟨fun i => [.pos i], fun _ => trivial⟩

theorem applyWord_append (f : Aut5) (u v : FWord) :
    applyWord f (u ++ v) = reduce (applyWord f u ++ applyWord f v) := by
  simp [applyWord, List.flatMap_append, reduce_append]

theorem applyWord_reduceStep (f : Aut5) (c : Lit) (w : FWord) :
    applyWord f (reduceStep c w) = applyWord f (c :: w) := by
  cases w with
  | nil => rfl
  | cons d ds =>
    simp only [reduceStep]
    by_cases h : d = c.inv
    · subst h
      simp only [ite_true, applyWord, List.flatMap_cons, ← List.append_assoc]
      rw [← reduce_append_left]
      have hcancel : reduce (applyLit f c ++ applyLit f c.inv) = [] := by
        cases c with
        | pos i => exact reduce_inv_cancel_right (f.img i)
        | neg i => exact reduce_inv_cancel_left (f.img i)
      rw [hcancel]
      rfl
    · simp [h]

theorem applyWord_reduce (f : Aut5) (w : FWord) :
    applyWord f (reduce w) = applyWord f w := by
  induction w with
  | nil => rfl
  | cons c cs ih =>
    simp only [reduce]
    rw [applyWord_reduceStep]
    have h1 : applyWord f (c :: reduce cs) =
              reduce (applyLit f c ++ applyWord f (reduce cs)) := by
      simp [applyWord, List.flatMap_cons, reduce_append_right]
    have h2 : applyWord f (c :: cs) =
              reduce (applyLit f c ++ applyWord f cs) := by
      simp [applyWord, List.flatMap_cons, reduce_append_right]
    rw [h1, ih, ← h2]

theorem applyWord_invWord (f : Aut5) (w : FWord) :
    applyWord f (invWord w) = reduce (invWord (applyWord f w)) := by
  induction w with
  | nil => rfl
  | cons c cs ih =>
    rw [invWord_cons, applyWord_append]
    have h1 : applyWord f [c.inv] = reduce (invWord (applyLit f c)) := by
      cases c with
      | pos i => simp [applyWord, applyLit, Lit.inv]
      | neg i => simp [applyWord, applyLit, Lit.inv, invWord_invWord]
    rw [ih, h1, reduce_append]
    have h2 : applyWord f (c :: cs) = reduce (applyLit f c ++ applyWord f cs) := by
      simp [applyWord, List.flatMap_cons, reduce_append_right]
    rw [h2, reduce_invWord_reduce, invWord_append]

theorem applyWord_compAut (f g : Aut5) (w : FWord) :
    applyWord (compAut f g) w = applyWord g (applyWord f w) := by
  induction w with
  | nil => rfl
  | cons c cs ih =>
    have h1 : applyWord (compAut f g) (c :: cs) =
              reduce (applyLit (compAut f g) c ++ applyWord (compAut f g) cs) := by
      simp [applyWord, List.flatMap_cons, reduce_append_right]
    have h2 : applyWord f (c :: cs) = reduce (applyLit f c ++ applyWord f cs) := by
      simp [applyWord, List.flatMap_cons, reduce_append_right]
    rw [h1, ih, h2, applyWord_reduce, applyWord_append]
    have hlit : reduce (applyLit (compAut f g) c) = applyWord g (applyLit f c) := by
      cases c with
      | pos i => exact reduce_idem _
      | neg i =>
        simp only [applyLit, compAut]
        exact (applyWord_invWord g (f.img i)).symm
    rw [← reduce_append_left, hlit, ← applyWord_reduce, applyWord_reduce]

theorem compAut_assoc (f g h : Aut5) :
    compAut (compAut f g) h = compAut f (compAut g h) := by
  apply Aut5.ext; intro i
  change applyWord h (applyWord g (f.img i)) = applyWord (compAut g h) (f.img i)
  exact (applyWord_compAut g h (f.img i)).symm

theorem compAut_id_left (f : Aut5) : compAut idAut f = f := by
  apply Aut5.ext; intro i
  simp [compAut, idAut, applyWord, applyLit, reduce_of_isReduced (f.reduced i)]

theorem compAut_id_right (f : Aut5) : compAut f idAut = f := by
  apply Aut5.ext; intro i
  have hid : ∀ w : FWord, applyWord idAut w = reduce w := by
    intro w
    induction w with
    | nil => rfl
    | cons c cs ih =>
      have h1 : applyWord idAut (c :: cs) = reduce (applyLit idAut c ++ applyWord idAut cs) := by
        simp [applyWord, List.flatMap_cons, reduce_append_right]
      rw [h1, ih]
      cases c <;> simp [applyLit, idAut, invWord, Lit.inv, reduce, reduce_idem]
  simp [compAut, hid, reduce_of_isReduced (f.reduced i)]

private def x1 : Lit := .pos 0
private def x2 : Lit := .pos 1
private def x3 : Lit := .pos 2
private def x4 : Lit := .pos 3
private def y5 : Lit := .pos 4
private def X1 : Lit := .neg 0
private def X2 : Lit := .neg 1
private def X3 : Lit := .neg 2
private def X4 : Lit := .neg 3
private def Y5 : Lit := .neg 4

private def mkAut5 (w0 w1 w2 w3 w4 : FWord) : Aut5 :=
  ⟨fun i => match i with
    | ⟨0, _⟩ => reduce w0
    | ⟨1, _⟩ => reduce w1
    | ⟨2, _⟩ => reduce w2
    | ⟨3, _⟩ => reduce w3
    | ⟨4, _⟩ => reduce w4,
   fun i => by
     match i with
     | ⟨0, _⟩ => exact isReduced_reduce _
     | ⟨1, _⟩ => exact isReduced_reduce _
     | ⟨2, _⟩ => exact isReduced_reduce _
     | ⟨3, _⟩ => exact isReduced_reduce _
     | ⟨4, _⟩ => exact isReduced_reduce _⟩

-- ============================================================================
-- Section 2: Virtual Braid Group VB_4 and Welded Braid Group WB_5
-- ============================================================================

inductive VB4Gen where
  | s1 | s2 | s3
  | S1 | S2 | S3
  | r1 | r2 | r3
  deriving DecidableEq, Repr

/-- Bardakov's representation rho_A : VB_4 -> Aut(F_5) verbatim from arXiv:1409.2823
    (Section 8.3, Questions 2 and 3). -/
def rhoVBGen : VB4Gen → Aut5
  | .s1 => mkAut5 [x1, x2, X1] [x1] [x3] [x4] [y5]
  | .s2 => mkAut5 [x1] [x2, x3, X2] [x2] [x4] [y5]
  | .s3 => mkAut5 [x1] [x2] [x3, x4, X3] [x3] [y5]
  | .S1 => mkAut5 [x2] [X2, x1, x2] [x3] [x4] [y5]
  | .S2 => mkAut5 [x1] [x3] [X3, x2, x3] [x4] [y5]
  | .S3 => mkAut5 [x1] [x2] [x4] [X4, x3, x4] [y5]
  | .r1 => mkAut5 [y5, x2, Y5] [Y5, x1, y5] [x3] [x4] [y5]
  | .r2 => mkAut5 [x1] [y5, x3, Y5] [Y5, x2, y5] [x4] [y5]
  | .r3 => mkAut5 [x1] [x2] [y5, x4, Y5] [Y5, x3, y5] [y5]

def evalVB : List VB4Gen → Aut5
  | [] => idAut
  | g :: gs => compAut (rhoVBGen g) (evalVB gs)

theorem evalVB_append (u v : List VB4Gen) :
    evalVB (u ++ v) = compAut (evalVB u) (evalVB v) := by
  induction u with
  | nil => simp [evalVB, compAut_id_left]
  | cons g gs ih => simp [evalVB, ih, compAut_assoc]

/-- Defining relations of the virtual braid group VB_4. -/
inductive VB4Eq : List VB4Gen → List VB4Gen → Prop where
  | refl (w) : VB4Eq w w
  | symm {u v} : VB4Eq u v → VB4Eq v u
  | trans {u v w} : VB4Eq u v → VB4Eq v w → VB4Eq u w
  | congr {u₁ u₂ v₁ v₂} : VB4Eq u₁ u₂ → VB4Eq v₁ v₂ → VB4Eq (u₁ ++ v₁) (u₂ ++ v₂)
  | inv_s1_r : VB4Eq [.s1, .S1] []
  | inv_s1_l : VB4Eq [.S1, .s1] []
  | inv_s2_r : VB4Eq [.s2, .S2] []
  | inv_s2_l : VB4Eq [.S2, .s2] []
  | inv_s3_r : VB4Eq [.s3, .S3] []
  | inv_s3_l : VB4Eq [.S3, .s3] []
  | inv_r1 : VB4Eq [.r1, .r1] []
  | inv_r2 : VB4Eq [.r2, .r2] []
  | inv_r3 : VB4Eq [.r3, .r3] []
  | braid_s12 : VB4Eq [.s1, .s2, .s1] [.s2, .s1, .s2]
  | braid_s23 : VB4Eq [.s2, .s3, .s2] [.s3, .s2, .s3]
  | comm_s13 : VB4Eq [.s1, .s3] [.s3, .s1]
  | braid_r12 : VB4Eq [.r1, .r2, .r1] [.r2, .r1, .r2]
  | braid_r23 : VB4Eq [.r2, .r3, .r2] [.r3, .r2, .r3]
  | comm_r13 : VB4Eq [.r1, .r3] [.r3, .r1]
  | mixed_12 : VB4Eq [.s1, .r2, .r1] [.r2, .r1, .s2]
  | mixed_23 : VB4Eq [.s2, .r3, .r2] [.r3, .r2, .s3]
  | comm_s1r3 : VB4Eq [.s1, .r3] [.r3, .s1]
  | comm_r1s3 : VB4Eq [.r1, .s3] [.s3, .r1]

theorem rhoVB_respects_VB4Eq {u v : List VB4Gen} (h : VB4Eq u v) :
    evalVB u = evalVB v := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | congr _ _ ih1 ih2 => rw [evalVB_append, evalVB_append, ih1, ih2]
  | inv_s1_r => decide
  | inv_s1_l => decide
  | inv_s2_r => decide
  | inv_s2_l => decide
  | inv_s3_r => decide
  | inv_s3_l => decide
  | inv_r1 => decide
  | inv_r2 => decide
  | inv_r3 => decide
  | braid_s12 => decide
  | braid_s23 => decide
  | comm_s13 => decide
  | braid_r12 => decide
  | braid_r23 => decide
  | comm_r13 => decide
  | mixed_12 => decide
  | mixed_23 => decide
  | comm_s1r3 => decide
  | comm_r1s3 => decide

/-- Generators of the welded braid group WB_5. -/
inductive WB5Gen where
  | s1 | s2 | s3 | s4
  | S1 | S2 | S3 | S4
  | r1 | r2 | r3 | r4
  deriving DecidableEq, Repr

/-- Standard Artin-McCool representation iota : WB_5 -> Aut(F_5). -/
def iotaWBGen : WB5Gen → Aut5
  | .s1 => mkAut5 [x1, x2, X1] [x1] [x3] [x4] [y5]
  | .s2 => mkAut5 [x1] [x2, x3, X2] [x2] [x4] [y5]
  | .s3 => mkAut5 [x1] [x2] [x3, x4, X3] [x3] [y5]
  | .s4 => mkAut5 [x1] [x2] [x3] [x4, y5, X4] [x4]
  | .S1 => mkAut5 [x2] [X2, x1, x2] [x3] [x4] [y5]
  | .S2 => mkAut5 [x1] [x3] [X3, x2, x3] [x4] [y5]
  | .S3 => mkAut5 [x1] [x2] [x4] [X4, x3, x4] [y5]
  | .S4 => mkAut5 [x1] [x2] [x3] [y5] [Y5, x4, y5]
  | .r1 => mkAut5 [x2] [x1] [x3] [x4] [y5]
  | .r2 => mkAut5 [x1] [x3] [x2] [x4] [y5]
  | .r3 => mkAut5 [x1] [x2] [x4] [x3] [y5]
  | .r4 => mkAut5 [x1] [x2] [x3] [y5] [x4]

def evalWB : List WB5Gen → Aut5
  | [] => idAut
  | g :: gs => compAut (iotaWBGen g) (evalWB gs)

theorem evalWB_append (u v : List WB5Gen) :
    evalWB (u ++ v) = compAut (evalWB u) (evalWB v) := by
  induction u with
  | nil => simp [evalWB, compAut_id_left]
  | cons g gs ih => simp [evalWB, ih, compAut_assoc]

/-- Defining relations of the welded braid group WB_5 verbatim from arXiv:1409.2823
    (Section 8.3, Question 3). -/
inductive WB5Eq : List WB5Gen → List WB5Gen → Prop where
  | refl (w) : WB5Eq w w
  | symm {u v} : WB5Eq u v → WB5Eq v u
  | trans {u v w} : WB5Eq u v → WB5Eq v w → WB5Eq u w
  | congr {u₁ u₂ v₁ v₂} : WB5Eq u₁ u₂ → WB5Eq v₁ v₂ → WB5Eq (u₁ ++ v₁) (u₂ ++ v₂)
  -- Free inverses
  | inv_s1_r : WB5Eq [.s1, .S1] []
  | inv_s1_l : WB5Eq [.S1, .s1] []
  | inv_s2_r : WB5Eq [.s2, .S2] []
  | inv_s2_l : WB5Eq [.S2, .s2] []
  | inv_s3_r : WB5Eq [.s3, .S3] []
  | inv_s3_l : WB5Eq [.S3, .s3] []
  | inv_s4_r : WB5Eq [.s4, .S4] []
  | inv_s4_l : WB5Eq [.S4, .s4] []
  | inv_r1 : WB5Eq [.r1, .r1] []
  | inv_r2 : WB5Eq [.r2, .r2] []
  | inv_r3 : WB5Eq [.r3, .r3] []
  | inv_r4 : WB5Eq [.r4, .r4] []
  -- Braid relations
  | braid_s12 : WB5Eq [.s1, .s2, .s1] [.s2, .s1, .s2]
  | braid_s23 : WB5Eq [.s2, .s3, .s2] [.s3, .s2, .s3]
  | braid_s34 : WB5Eq [.s3, .s4, .s3] [.s4, .s3, .s4]
  | comm_s13 : WB5Eq [.s1, .s3] [.s3, .s1]
  | comm_s14 : WB5Eq [.s1, .s4] [.s4, .s1]
  | comm_s24 : WB5Eq [.s2, .s4] [.s4, .s2]
  -- Symmetric group relations
  | braid_r12 : WB5Eq [.r1, .r2, .r1] [.r2, .r1, .r2]
  | braid_r23 : WB5Eq [.r2, .r3, .r2] [.r3, .r2, .r3]
  | braid_r34 : WB5Eq [.r3, .r4, .r3] [.r4, .r3, .r4]
  | comm_r13 : WB5Eq [.r1, .r3] [.r3, .r1]
  | comm_r14 : WB5Eq [.r1, .r4] [.r4, .r1]
  | comm_r24 : WB5Eq [.r2, .r4] [.r4, .r2]
  -- Mixed virtual braid relations
  | mixed_12 : WB5Eq [.s1, .r2, .r1] [.r2, .r1, .s2]
  | mixed_23 : WB5Eq [.s2, .r3, .r2] [.r3, .r2, .s3]
  | mixed_34 : WB5Eq [.s3, .r4, .r3] [.r4, .r3, .s4]
  | comm_s1r3 : WB5Eq [.s1, .r3] [.r3, .s1]
  | comm_s1r4 : WB5Eq [.s1, .r4] [.r4, .s1]
  | comm_s2r4 : WB5Eq [.s2, .r4] [.r4, .s2]
  | comm_r1s3 : WB5Eq [.r1, .s3] [.s3, .r1]
  | comm_r1s4 : WB5Eq [.r1, .s4] [.s4, .r1]
  | comm_r2s4 : WB5Eq [.r2, .s4] [.s4, .r2]
  -- Welded (first forbidden) relations: rho_i sigma_{i+1} sigma_i = sigma_{i+1} sigma_i rho_{i+1}
  | weld_12 : WB5Eq [.r1, .s2, .s1] [.s2, .s1, .r2]
  | weld_23 : WB5Eq [.r2, .s3, .s2] [.s3, .s2, .r3]
  | weld_34 : WB5Eq [.r3, .s4, .s3] [.s4, .s3, .r4]

theorem iotaWB_respects_WB5Eq {u v : List WB5Gen} (h : WB5Eq u v) :
    evalWB u = evalWB v := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | congr _ _ ih1 ih2 => rw [evalWB_append, evalWB_append, ih1, ih2]
  | inv_s1_r => decide | inv_s1_l => decide
  | inv_s2_r => decide | inv_s2_l => decide
  | inv_s3_r => decide | inv_s3_l => decide
  | inv_s4_r => decide | inv_s4_l => decide
  | inv_r1 => decide | inv_r2 => decide | inv_r3 => decide | inv_r4 => decide
  | braid_s12 => decide | braid_s23 => decide | braid_s34 => decide
  | comm_s13 => decide | comm_s14 => decide | comm_s24 => decide
  | braid_r12 => decide | braid_r23 => decide | braid_r34 => decide
  | comm_r13 => decide | comm_r14 => decide | comm_r24 => decide
  | mixed_12 => decide | mixed_23 => decide | mixed_34 => decide
  | comm_s1r3 => decide | comm_s1r4 => decide | comm_s2r4 => decide
  | comm_r1s3 => decide | comm_r1s4 => decide | comm_r2s4 => decide
  | weld_12 => decide | weld_23 => decide | weld_34 => decide

/-- Explicit factorization toWB5 : VB_4 -> WB_5 of Bardakov's representation rho_A. -/
def alpha4 : List WB5Gen := [.s4, .r4]
def alpha4i : List WB5Gen := [.r4, .S4]
def alpha3 : List WB5Gen := [.r3] ++ alpha4 ++ [.r3]
def alpha3i : List WB5Gen := [.r3] ++ alpha4i ++ [.r3]
def alpha2 : List WB5Gen := [.r2] ++ alpha3 ++ [.r2]
def alpha2i : List WB5Gen := [.r2] ++ alpha3i ++ [.r2]
def alpha1 : List WB5Gen := [.r1] ++ alpha2 ++ [.r1]
def alpha1i : List WB5Gen := [.r1] ++ alpha2i ++ [.r1]

def toWB5Gen : VB4Gen → List WB5Gen
  | .s1 => [.s1]
  | .s2 => [.s2]
  | .s3 => [.s3]
  | .S1 => [.S1]
  | .S2 => [.S2]
  | .S3 => [.S3]
  | .r1 => alpha1 ++ alpha2i ++ [.r1]
  | .r2 => alpha2 ++ alpha3i ++ [.r2]
  | .r3 => alpha3 ++ alpha4i ++ [.r3]

def toWB5 (w : List VB4Gen) : List WB5Gen :=
  w.flatMap toWB5Gen

theorem evalWB_toWB5Gen (g : VB4Gen) : evalWB (toWB5Gen g) = rhoVBGen g := by
  cases g <;> decide

theorem evalWB_toWB5 (w : List VB4Gen) : evalWB (toWB5 w) = evalVB w := by
  induction w with
  | nil => rfl
  | cons g gs ih =>
    change evalWB (toWB5Gen g ++ toWB5 gs) = compAut (rhoVBGen g) (evalVB gs)
    rw [evalWB_append, evalWB_toWB5Gen, ih]

/-- Our explicit witness virtual braids in VB_4 (length 17, 8 classical crossings, writhe 0). -/
def V1 : List VB4Gen := [.S2, .S1, .r2, .s1, .s2, .r1]
def V2 : List VB4Gen := [.r3] ++ V1 ++ [.r3]
def gamma4 : List VB4Gen := [.r3, .r2, .r1]

def beta_v  : List VB4Gen := V1 ++ V2 ++ gamma4
def beta_v' : List VB4Gen := V2 ++ V1 ++ gamma4

theorem rho_beta_v_eq_rho_beta_v' : evalVB beta_v = evalVB beta_v' := by
  decide

-- ============================================================================
-- Section 2b: Direct derivation of WB5Eq (toWB5 beta_v) (toWB5 beta_v')
--             purely from the defining relations of WB_5
-- ============================================================================

private theorem wb_l (p : List WB5Gen) {u v : List WB5Gen} (h : WB5Eq u v) :
    WB5Eq (p ++ u) (p ++ v) := .congr (.refl p) h

private theorem wb_r {u v : List WB5Gen} (q : List WB5Gen) (h : WB5Eq u v) :
    WB5Eq (u ++ q) (v ++ q) := .congr h (.refl q)

private theorem wb_m (p : List WB5Gen) {u v : List WB5Gen} (q : List WB5Gen) (h : WB5Eq u v) :
    WB5Eq (p ++ u ++ q) (p ++ v ++ q) := .congr (.congr (.refl p) h) (.refl q)

private theorem wb_cancel_r {u v a b : List WB5Gen}
    (h : WB5Eq (u ++ a) (v ++ a)) (ha : WB5Eq (a ++ b) []) : WB5Eq u v := by
  have h1 : WB5Eq ((u ++ a) ++ b) ((v ++ a) ++ b) := wb_r b h
  have h2 : WB5Eq u ((u ++ a) ++ b) := by
    rw [List.append_assoc]
    simpa using (wb_l u ha.symm)
  have h3 : WB5Eq ((v ++ a) ++ b) v := by
    rw [List.append_assoc]
    simpa using (wb_l v ha)
  exact h2.trans (h1.trans h3)

private theorem wb_cancel_l {u v a b : List WB5Gen}
    (h : WB5Eq (a ++ u) (a ++ v)) (ha : WB5Eq (b ++ a) []) : WB5Eq u v := by
  have h1 : WB5Eq (b ++ (a ++ u)) (b ++ (a ++ v)) := wb_l b h
  have h2 : WB5Eq u (b ++ (a ++ u)) := by
    rw [← List.append_assoc]
    simpa using (wb_r u ha.symm)
  have h3 : WB5Eq (b ++ (a ++ v)) v := by
    rw [← List.append_assoc]
    simpa using (wb_r v ha)
  exact h2.trans (h1.trans h3)

private theorem wb_inv_comm_l {a a' b : List WB5Gen}
    (ha_l : WB5Eq (a' ++ a) []) (ha_r : WB5Eq (a ++ a') [])
    (hcomm : WB5Eq (a ++ b) (b ++ a)) : WB5Eq (a' ++ b) (b ++ a') := by
  have h1 : WB5Eq (a' ++ (a ++ b) ++ a') (a' ++ (b ++ a) ++ a') := wb_m a' a' hcomm
  have hl : WB5Eq (a' ++ (a ++ b) ++ a') (b ++ a') := by
    have : a' ++ (a ++ b) ++ a' = (a' ++ a) ++ (b ++ a') := by simp [List.append_assoc]
    rw [this]; simpa using wb_r (b ++ a') ha_l
  have hr : WB5Eq (a' ++ (b ++ a) ++ a') (a' ++ b) := by
    have : a' ++ (b ++ a) ++ a' = (a' ++ b) ++ (a ++ a') := by simp [List.append_assoc]
    rw [this]; simpa using wb_l (a' ++ b) ha_r
  exact hr.symm.trans (h1.symm.trans hl)

private theorem wb_inv_comm_r {a b b' : List WB5Gen}
    (hb_l : WB5Eq (b' ++ b) []) (hb_r : WB5Eq (b ++ b') [])
    (hcomm : WB5Eq (a ++ b) (b ++ a)) : WB5Eq (a ++ b') (b' ++ a) :=
  (wb_inv_comm_l hb_l hb_r hcomm.symm).symm

private theorem wb_comm_append_r {a b c : List WB5Gen}
    (h1 : WB5Eq (a ++ b) (b ++ a)) (h2 : WB5Eq (a ++ c) (c ++ a)) :
    WB5Eq (a ++ (b ++ c)) ((b ++ c) ++ a) := by
  have s1 : WB5Eq (a ++ (b ++ c)) ((a ++ b) ++ c) := by rw [List.append_assoc]; exact .refl _
  have s2 : WB5Eq ((a ++ b) ++ c) ((b ++ a) ++ c) := wb_r c h1
  have s3 : WB5Eq ((b ++ a) ++ c) (b ++ (a ++ c)) := by rw [List.append_assoc]; exact .refl _
  have s4 : WB5Eq (b ++ (a ++ c)) (b ++ (c ++ a)) := wb_l b h2
  have s5 : WB5Eq (b ++ (c ++ a)) ((b ++ c) ++ a) := by rw [List.append_assoc]; exact .refl _
  exact s1.trans (s2.trans (s3.trans (s4.trans s5)))

private theorem wb_comm_append_l {a b c : List WB5Gen}
    (h1 : WB5Eq (a ++ c) (c ++ a)) (h2 : WB5Eq (b ++ c) (c ++ b)) :
    WB5Eq ((a ++ b) ++ c) (c ++ (a ++ b)) :=
  (wb_comm_append_r h1.symm h2.symm).symm

private theorem wb_conj_comm {p a b : List WB5Gen}
    (hp : WB5Eq (p ++ p) []) (h : WB5Eq (a ++ b) (b ++ a)) :
    WB5Eq ((p ++ a ++ p) ++ (p ++ b ++ p)) ((p ++ b ++ p) ++ (p ++ a ++ p)) := by
  have h1 : WB5Eq ((p ++ a ++ p) ++ (p ++ b ++ p)) (p ++ (a ++ b) ++ p) := by
    have e1 : (p ++ a ++ p) ++ (p ++ b ++ p) = (p ++ a) ++ (p ++ p) ++ (b ++ p) := by
      simp [List.append_assoc]
    have e2 : (p ++ a) ++ [] ++ (b ++ p) = p ++ (a ++ b) ++ p := by simp [List.append_assoc]
    rw [e1, ← e2]
    exact wb_m (p ++ a) (b ++ p) hp
  have h2 : WB5Eq (p ++ (b ++ a) ++ p) ((p ++ b ++ p) ++ (p ++ a ++ p)) := by
    have e1 : (p ++ b ++ p) ++ (p ++ a ++ p) = (p ++ b) ++ (p ++ p) ++ (a ++ p) := by
      simp [List.append_assoc]
    have e2 : (p ++ b) ++ [] ++ (a ++ p) = p ++ (b ++ a) ++ p := by simp [List.append_assoc]
    rw [e1, ← e2]
    exact wb_m (p ++ b) (a ++ p) hp.symm
  exact h1.trans ((wb_m p p h).trans h2)

-- Pure welded generators c(i,j) in WB_5 and their inverses
private abbrev c45 : List WB5Gen := alpha4
private abbrev c45i : List WB5Gen := alpha4i
private abbrev c35 : List WB5Gen := alpha3
private abbrev c35i : List WB5Gen := alpha3i
private abbrev c25 : List WB5Gen := alpha2
private abbrev c25i : List WB5Gen := alpha2i
private abbrev c15 : List WB5Gen := alpha1
private abbrev c15i : List WB5Gen := alpha1i
private def c32 : List WB5Gen := [.r2, .s2]
private def c32i : List WB5Gen := [.S2, .r2]
private def c31 : List WB5Gen := [.r1] ++ c32 ++ [.r1]
private def c31i : List WB5Gen := [.r1] ++ c32i ++ [.r1]
private def c42 : List WB5Gen := [.r3] ++ c32 ++ [.r3]
private def c42i : List WB5Gen := [.r3] ++ c32i ++ [.r3]
private def c41 : List WB5Gen := [.r3] ++ c31 ++ [.r3]
private def c41i : List WB5Gen := [.r3] ++ c31i ++ [.r3]

private theorem inv_r1_app : WB5Eq ([.r1] ++ [.r1]) [] := .inv_r1
private theorem inv_r2_app : WB5Eq ([.r2] ++ [.r2]) [] := .inv_r2
private theorem inv_r3_app : WB5Eq ([.r3] ++ [.r3]) [] := .inv_r3

private theorem inv_pair_conj {p a a' : List WB5Gen}
    (hp : WB5Eq (p ++ p) []) (ha : WB5Eq (a ++ a') []) :
    WB5Eq ((p ++ a ++ p) ++ (p ++ a' ++ p)) [] := by
  have e1 : (p ++ a ++ p) ++ (p ++ a' ++ p) = (p ++ a) ++ (p ++ p) ++ (a' ++ p) := by
    simp [List.append_assoc]
  have e2 : (p ++ a) ++ [] ++ (a' ++ p) = p ++ (a ++ a') ++ p := by simp [List.append_assoc]
  rw [e1]
  have h1 : WB5Eq ((p ++ a) ++ (p ++ p) ++ (a' ++ p)) (p ++ (a ++ a') ++ p) := by
    rw [← e2]; exact wb_m (p ++ a) (a' ++ p) hp
  have h2 : WB5Eq (p ++ (a ++ a') ++ p) (p ++ p) := by
    simpa using wb_m p p ha
  exact h1.trans (h2.trans hp)

private theorem c45_inv_r : WB5Eq (c45 ++ c45i) [] := by
  have e1 : c45 ++ c45i = [.s4] ++ ([.r4, .r4] ++ [.S4]) := rfl
  rw [e1]
  have h1 : WB5Eq ([.s4] ++ ([.r4, .r4] ++ [.S4])) [.s4, .S4] := by
    simpa using wb_l [.s4] (wb_r [.S4] .inv_r4)
  exact h1.trans .inv_s4_r

private theorem c45_inv_l : WB5Eq (c45i ++ c45) [] := by
  have e1 : c45i ++ c45 = [.r4] ++ ([.S4, .s4] ++ [.r4]) := rfl
  rw [e1]
  have h1 : WB5Eq ([.r4] ++ ([.S4, .s4] ++ [.r4])) [.r4, .r4] := by
    simpa using wb_l [.r4] (wb_r [.r4] .inv_s4_l)
  exact h1.trans .inv_r4

private theorem c35_inv_r : WB5Eq (c35 ++ c35i) [] := inv_pair_conj inv_r3_app c45_inv_r
private theorem c35_inv_l : WB5Eq (c35i ++ c35) [] := inv_pair_conj inv_r3_app c45_inv_l
private theorem c25_inv_r : WB5Eq (c25 ++ c25i) [] := inv_pair_conj inv_r2_app c35_inv_r
private theorem c25_inv_l : WB5Eq (c25i ++ c25) [] := inv_pair_conj inv_r2_app c35_inv_l
private theorem c15_inv_r : WB5Eq (c15 ++ c15i) [] := inv_pair_conj inv_r1_app c25_inv_r
private theorem c15_inv_l : WB5Eq (c15i ++ c15) [] := inv_pair_conj inv_r1_app c25_inv_l

private theorem c32_inv_r : WB5Eq (c32 ++ c32i) [] := by
  have e1 : c32 ++ c32i = [.r2] ++ ([.s2, .S2] ++ [.r2]) := rfl
  rw [e1]
  have h1 : WB5Eq ([.r2] ++ ([.s2, .S2] ++ [.r2])) [.r2, .r2] := by
    simpa using wb_l [.r2] (wb_r [.r2] .inv_s2_r)
  exact h1.trans .inv_r2

private theorem c32_inv_l : WB5Eq (c32i ++ c32) [] := by
  have e1 : c32i ++ c32 = [.S2] ++ ([.r2, .r2] ++ [.s2]) := rfl
  rw [e1]
  have h1 : WB5Eq ([.S2] ++ ([.r2, .r2] ++ [.s2])) [.S2, .s2] := by
    simpa using wb_l [.S2] (wb_r [.s2] .inv_r2)
  exact h1.trans .inv_s2_l

private theorem c31_inv_r : WB5Eq (c31 ++ c31i) [] := inv_pair_conj inv_r1_app c32_inv_r
private theorem c31_inv_l : WB5Eq (c31i ++ c31) [] := inv_pair_conj inv_r1_app c32_inv_l
private theorem c42_inv_r : WB5Eq (c42 ++ c42i) [] := inv_pair_conj inv_r3_app c32_inv_r
private theorem c42_inv_l : WB5Eq (c42i ++ c42) [] := inv_pair_conj inv_r3_app c32_inv_l
private theorem c41_inv_r : WB5Eq (c41 ++ c41i) [] := inv_pair_conj inv_r3_app c31_inv_r
private theorem c41_inv_l : WB5Eq (c41i ++ c41) [] := inv_pair_conj inv_r3_app c31_inv_l

-- Fundamental 4-line welded lemma: c35 ++ c45 = s4 s3 r3 r4 = c45 ++ c35
private theorem c35_c45_eq : WB5Eq (c35 ++ c45) [.s4, .s3, .r3, .r4] := by
  have h1 : WB5Eq [.r3, .s4, .r4, .r3, .s4, .r4] [.r3, .s4, .s3, .r4, .r3, .r4] :=
    wb_m [.r3, .s4] [.r4] WB5Eq.mixed_34.symm
  have h2 : WB5Eq [.r3, .s4, .s3, .r4, .r3, .r4] [.s4, .s3, .r4, .r4, .r3, .r4] :=
    wb_r [.r4, .r3, .r4] .weld_34
  have h3 : WB5Eq [.s4, .s3, .r4, .r4, .r3, .r4] [.s4, .s3, .r3, .r4] := by
    simpa using wb_m [.s4, .s3] [.r3, .r4] .inv_r4
  exact h1.trans (h2.trans h3)

private theorem c45_c35_eq : WB5Eq (c45 ++ c35) [.s4, .s3, .r3, .r4] := by
  have h1 : WB5Eq [.s4, .r4, .r3, .s4, .r4, .r3] [.s4, .s3, .r4, .r3, .r4, .r3] :=
    wb_m [.s4] [.r4, .r3] WB5Eq.mixed_34.symm
  have h2 : WB5Eq [.s4, .s3, .r4, .r3, .r4, .r3] [.s4, .s3, .r3, .r4, .r3, .r3] :=
    wb_m [.s4, .s3] [.r3] WB5Eq.braid_r34.symm
  have h3 : WB5Eq [.s4, .s3, .r3, .r4, .r3, .r3] [.s4, .s3, .r3, .r4] := by
    simpa using wb_l [.s4, .s3, .r3, .r4] .inv_r3
  exact h1.trans (h2.trans h3)

private theorem comm_c35_c45 : WB5Eq (c35 ++ c45) (c45 ++ c35) :=
  c35_c45_eq.trans c45_c35_eq.symm

-- Helper: r_i commutes with c_{j,5} for far i, j
private theorem comm_r1_c45 : WB5Eq ([.r1] ++ c45) (c45 ++ [.r1]) := by
  have h1 : WB5Eq [.r1, .s4, .r4] [.s4, .r1, .r4] := wb_r [.r4] .comm_r1s4
  have h2 : WB5Eq [.s4, .r1, .r4] [.s4, .r4, .r1] := wb_l [.s4] .comm_r14
  exact h1.trans h2

private theorem comm_r2_c45 : WB5Eq ([.r2] ++ c45) (c45 ++ [.r2]) := by
  have h1 : WB5Eq [.r2, .s4, .r4] [.s4, .r2, .r4] := wb_r [.r4] .comm_r2s4
  have h2 : WB5Eq [.s4, .r2, .r4] [.s4, .r4, .r2] := wb_l [.s4] .comm_r24
  exact h1.trans h2

private theorem comm_r1_c35 : WB5Eq ([.r1] ++ c35) (c35 ++ [.r1]) := by
  have h1 : WB5Eq [.r1, .r3, .s4, .r4, .r3] [.r3, .r1, .s4, .r4, .r3] :=
    wb_r [.s4, .r4, .r3] .comm_r13
  have h2 : WB5Eq ([.r3] ++ ([.r1] ++ c45) ++ [.r3]) ([.r3] ++ (c45 ++ [.r1]) ++ [.r3]) :=
    wb_m [.r3] [.r3] comm_r1_c45
  have h3 : WB5Eq [.r3, .s4, .r4, .r1, .r3] [.r3, .s4, .r4, .r3, .r1] :=
    wb_l [.r3, .s4, .r4] .comm_r13
  exact h1.trans (h2.trans h3)

-- Commutation of c25 with c45, c15 with c45, c25 with c35, c15 with c35
private theorem comm_c25_c45 : WB5Eq (c25 ++ c45) (c45 ++ c25) := by
  have h1 : WB5Eq (c25 ++ c45) ([.r2] ++ c35 ++ ([.r2] ++ c45)) := by
    simp [alpha2, List.append_assoc]; exact .refl _
  have h2 : WB5Eq ([.r2] ++ c35 ++ ([.r2] ++ c45)) ([.r2] ++ (c35 ++ c45) ++ [.r2]) := by
    have := wb_l ([.r2] ++ c35) comm_r2_c45
    simpa [List.append_assoc] using this
  have h3 : WB5Eq ([.r2] ++ (c35 ++ c45) ++ [.r2]) ([.r2] ++ (c45 ++ c35) ++ [.r2]) :=
    wb_m [.r2] [.r2] comm_c35_c45
  have h4 : WB5Eq ([.r2] ++ (c45 ++ c35) ++ [.r2]) (c45 ++ c25) := by
    have := wb_r (c35 ++ [.r2]) comm_r2_c45
    simpa [alpha2, List.append_assoc] using this
  exact h1.trans (h2.trans (h3.trans h4))

private theorem comm_c15_c45 : WB5Eq (c15 ++ c45) (c45 ++ c15) := by
  have h1 : WB5Eq ([.r1] ++ c25 ++ ([.r1] ++ c45)) ([.r1] ++ (c25 ++ c45) ++ [.r1]) := by
    have := wb_l ([.r1] ++ c25) comm_r1_c45
    simpa [List.append_assoc] using this
  have h2 : WB5Eq ([.r1] ++ (c25 ++ c45) ++ [.r1]) ([.r1] ++ (c45 ++ c25) ++ [.r1]) :=
    wb_m [.r1] [.r1] comm_c25_c45
  have h3 : WB5Eq ([.r1] ++ (c45 ++ c25) ++ [.r1]) (c45 ++ c15) := by
    have := wb_r (c25 ++ [.r1]) comm_r1_c45
    simpa [alpha1, List.append_assoc] using this
  have h0 : WB5Eq (c15 ++ c45) ([.r1] ++ c25 ++ ([.r1] ++ c45)) := by
    simp [alpha1, List.append_assoc]; exact .refl _
  exact h0.trans (h1.trans (h2.trans h3))

private theorem comm_c25_c35 : WB5Eq (c25 ++ c35) (c35 ++ c25) := by
  have hr3_c25 : WB5Eq ([.r3] ++ c25 ++ [.r3]) c25 := by
    have s1 : WB5Eq ([.r3, .r2, .r3] ++ c45 ++ [.r3, .r2, .r3])
                    ([.r2, .r3, .r2] ++ c45 ++ [.r2, .r3, .r2]) :=
      .congr (.congr WB5Eq.braid_r23.symm (.refl c45)) WB5Eq.braid_r23.symm
    have s2 : WB5Eq ([.r2, .r3] ++ ([.r2] ++ c45) ++ [.r2, .r3, .r2])
                    ([.r2, .r3] ++ (c45 ++ [.r2]) ++ [.r2, .r3, .r2]) :=
      wb_m [.r2, .r3] [.r2, .r3, .r2] comm_r2_c45
    have s3 : WB5Eq ([.r2, .r3] ++ c45 ++ [.r2, .r2] ++ [.r3, .r2])
                    ([.r2, .r3] ++ c45 ++ [] ++ [.r3, .r2]) :=
      wb_m ([.r2, .r3] ++ c45) [.r3, .r2] .inv_r2
    exact s1.trans (s2.trans (by simpa [alpha2, alpha3, List.append_assoc] using s3))
  have hconj := wb_conj_comm inv_r3_app comm_c25_c45
  have hl : WB5Eq (c25 ++ c35) (([.r3] ++ c25 ++ [.r3]) ++ ([.r3] ++ c45 ++ [.r3])) :=
    .congr hr3_c25.symm (.refl c35)
  have hr : WB5Eq (([.r3] ++ c45 ++ [.r3]) ++ ([.r3] ++ c25 ++ [.r3])) (c35 ++ c25) :=
    .congr (.refl c35) hr3_c25
  exact hl.trans (hconj.trans hr)

private theorem comm_c15_c35 : WB5Eq (c15 ++ c35) (c35 ++ c15) := by
  have h0 : WB5Eq (c15 ++ c35) ([.r1] ++ c25 ++ ([.r1] ++ c35)) := by
    simp [alpha1, List.append_assoc]; exact .refl _
  have h1 : WB5Eq ([.r1] ++ c25 ++ ([.r1] ++ c35)) ([.r1] ++ (c25 ++ c35) ++ [.r1]) := by
    have := wb_l ([.r1] ++ c25) comm_r1_c35
    simpa [List.append_assoc] using this
  have h2 : WB5Eq ([.r1] ++ (c25 ++ c35) ++ [.r1]) ([.r1] ++ (c35 ++ c25) ++ [.r1]) :=
    wb_m [.r1] [.r1] comm_c25_c35
  have h3 : WB5Eq ([.r1] ++ (c35 ++ c25) ++ [.r1]) (c35 ++ c15) := by
    have := wb_r (c25 ++ [.r1]) comm_r1_c35
    simpa [alpha1, List.append_assoc] using this
  exact h0.trans (h1.trans (h2.trans h3))

private theorem mixed_34_alt : WB5Eq [.s4, .r3, .r4] [.r3, .r4, .s3] := by
  have h1 : WB5Eq [.r3, .r4, .s3, .r4, .r3] [.r3, .r4, .r4, .r3, .s4] :=
    wb_l [.r3, .r4] .mixed_34
  have h2 : WB5Eq [.r3, .r4, .r4, .r3, .s4] [.s4] := by
    have a : WB5Eq [.r3, .r4, .r4, .r3, .s4] [.r3, .r3, .s4] := by
      simpa using wb_m [.r3] [.r3, .s4] .inv_r4
    have b : WB5Eq [.r3, .r3, .s4] [.s4] := by
      simpa using wb_r [.s4] .inv_r3
    exact a.trans b
  have h3 : WB5Eq ([.r3, .r4, .s3, .r4, .r3] ++ [.r3, .r4]) ([.s4] ++ [.r3, .r4]) :=
    wb_r [.r3, .r4] (h1.trans h2)
  have h4 : WB5Eq [.r3, .r4, .s3] ([.r3, .r4, .s3, .r4, .r3] ++ [.r3, .r4]) := by
    have a : WB5Eq [.r3, .r4, .s3, .r4, .r3, .r3, .r4] [.r3, .r4, .s3, .r4, .r4] := by
      simpa using wb_m [.r3, .r4, .s3, .r4] [.r4] .inv_r3
    have b : WB5Eq [.r3, .r4, .s3, .r4, .r4] [.r3, .r4, .s3] := by
      simpa using wb_l [.r3, .r4, .s3] .inv_r4
    exact (a.trans b).symm
  exact (h4.trans h3).symm

private theorem comm_c34_c35c45 :
    WB5Eq ([.s3, .r3] ++ (c35 ++ c45)) ((c35 ++ c45) ++ [.s3, .r3]) := by
  have h1 : WB5Eq ([.s3, .r3] ++ (c35 ++ c45)) [.s3, .r3, .s4, .s3, .r3, .r4] :=
    wb_l [.s3, .r3] c35_c45_eq
  have h2 : WB5Eq [.s3, .r3, .s4, .s3, .r3, .r4] [.s3, .s4, .s3, .r4, .r3, .r4] :=
    wb_m [.s3] [.r3, .r4] .weld_34
  have h3 : WB5Eq [.s3, .s4, .s3, .r4, .r3, .r4] [.s4, .s3, .s4, .r3, .r4, .r3] :=
    .congr .braid_s34 WB5Eq.braid_r34.symm
  have h4 : WB5Eq [.s4, .s3, .s4, .r3, .r4, .r3] [.s4, .s3, .r3, .r4, .s3, .r3] :=
    wb_m [.s4, .s3] [.r3] mixed_34_alt
  have h5 : WB5Eq [.s4, .s3, .r3, .r4, .s3, .r3] ((c35 ++ c45) ++ [.s3, .r3]) :=
    wb_r [.s3, .r3] c35_c45_eq.symm
  exact h1.trans (h2.trans (h3.trans (h4.trans h5)))

private theorem p24_inv : WB5Eq ([.r3, .r2, .r3] ++ [.r3, .r2, .r3]) [] := by
  have a : WB5Eq [.r3, .r2, .r3, .r3, .r2, .r3] [.r3, .r2, .r2, .r3] := by
    simpa using wb_m [.r3, .r2] [.r2, .r3] .inv_r3
  have b : WB5Eq [.r3, .r2, .r2, .r3] [.r3, .r3] := by
    simpa using wb_m [.r3] [.r3] .inv_r2
  exact a.trans (b.trans .inv_r3)

private theorem p24_conj_c34 : WB5Eq ([.r3, .r2, .r3] ++ [.s3, .r3] ++ [.r3, .r2, .r3]) c32 := by
  have s1 : WB5Eq [.r3, .r2, .r3, .s3, .r3, .r3, .r2, .r3] [.r3, .r2, .r3, .s3, .r2, .r3] := by
    simpa using wb_m [.r3, .r2, .r3, .s3] [.r2, .r3] .inv_r3
  have s2 : WB5Eq [.r3, .r2, .r3, .s3, .r2, .r3] [.r2, .r3, .r2, .s3, .r2, .r3] :=
    wb_r [.s3, .r2, .r3] WB5Eq.braid_r23.symm
  have s3 : WB5Eq [.r2, .r3, .r2, .s3, .r2, .r3] [.r2, .s2, .r3, .r2, .r2, .r3] :=
    wb_m [.r2] [.r2, .r3] WB5Eq.mixed_23.symm
  have s4 : WB5Eq [.r2, .s2, .r3, .r2, .r2, .r3] [.r2, .s2, .r3, .r3] := by
    simpa using wb_m [.r2, .s2, .r3] [.r3] .inv_r2
  have s5 : WB5Eq [.r2, .s2, .r3, .r3] [.r2, .s2] := by
    simpa using wb_l [.r2, .s2] .inv_r3
  exact s1.trans (s2.trans (s3.trans (s4.trans s5)))

private theorem p24_conj_c35 : WB5Eq ([.r3, .r2, .r3] ++ c35 ++ [.r3, .r2, .r3]) c35 := by
  have s1 : WB5Eq ([.r3, .r2] ++ [.r3, .r3] ++ c45 ++ [.r3, .r3] ++ [.r2, .r3])
                  ([.r3, .r2] ++ [] ++ c45 ++ [] ++ [.r2, .r3]) :=
    .congr (.congr (.congr (wb_l [.r3, .r2] .inv_r3) (.refl c45)) .inv_r3) (.refl [.r2, .r3])
  have s2 : WB5Eq ([.r3] ++ ([.r2] ++ c45) ++ [.r2, .r3])
                  ([.r3] ++ (c45 ++ [.r2]) ++ [.r2, .r3]) :=
    wb_m [.r3] [.r2, .r3] comm_r2_c45
  have s3 : WB5Eq ([.r3] ++ c45 ++ [.r2, .r2] ++ [.r3]) ([.r3] ++ c45 ++ [] ++ [.r3]) :=
    wb_m ([.r3] ++ c45) [.r3] .inv_r2
  have h1 : WB5Eq ([.r3, .r2, .r3] ++ c35 ++ [.r3, .r2, .r3]) ([.r3] ++ ([.r2] ++ c45) ++ [.r2, .r3]) := by
    simpa [alpha3, List.append_assoc] using s1
  exact h1.trans (s2.trans (by simpa [alpha3, List.append_assoc] using s3))

private theorem p24_conj_c45 : WB5Eq ([.r3, .r2, .r3] ++ c45 ++ [.r3, .r2, .r3]) c25 := by
  have s1 : WB5Eq ([.r3, .r2, .r3] ++ c45 ++ [.r3, .r2, .r3])
                  ([.r2, .r3, .r2] ++ c45 ++ [.r2, .r3, .r2]) :=
    .congr (.congr WB5Eq.braid_r23.symm (.refl c45)) WB5Eq.braid_r23.symm
  have s2 : WB5Eq ([.r2, .r3] ++ ([.r2] ++ c45) ++ [.r2, .r3, .r2])
                  ([.r2, .r3] ++ (c45 ++ [.r2]) ++ [.r2, .r3, .r2]) :=
    wb_m [.r2, .r3] [.r2, .r3, .r2] comm_r2_c45
  have s3 : WB5Eq ([.r2, .r3] ++ c45 ++ [.r2, .r2] ++ [.r3, .r2])
                  ([.r2, .r3] ++ c45 ++ [] ++ [.r3, .r2]) :=
    wb_m ([.r2, .r3] ++ c45) [.r3, .r2] .inv_r2
  exact s1.trans (s2.trans (by simpa [alpha2, alpha3, List.append_assoc] using s3))

private theorem comm_c32_c35c25 :
    WB5Eq (c32 ++ (c35 ++ c25)) ((c35 ++ c25) ++ c32) := by
  have hconj := wb_conj_comm p24_inv comm_c34_c35c45
  have hp_c35c45 : WB5Eq ([.r3, .r2, .r3] ++ (c35 ++ c45) ++ [.r3, .r2, .r3]) (c35 ++ c25) := by
    have e1 : WB5Eq ([.r3, .r2, .r3] ++ (c35 ++ c45) ++ [.r3, .r2, .r3])
                    (([.r3, .r2, .r3] ++ c35 ++ [.r3, .r2, .r3]) ++ ([.r3, .r2, .r3] ++ c45 ++ [.r3, .r2, .r3])) := by
      have a : WB5Eq (([.r3, .r2, .r3] ++ c35) ++ [] ++ (c45 ++ [.r3, .r2, .r3]))
                     (([.r3, .r2, .r3] ++ c35) ++ ([.r3, .r2, .r3] ++ [.r3, .r2, .r3]) ++ (c45 ++ [.r3, .r2, .r3])) :=
        wb_m ([.r3, .r2, .r3] ++ c35) (c45 ++ [.r3, .r2, .r3]) p24_inv.symm
      simpa [List.append_assoc] using a
    exact e1.trans (.congr p24_conj_c35 p24_conj_c45)
  have hl : WB5Eq (c32 ++ (c35 ++ c25))
                  (([.r3, .r2, .r3] ++ [.s3, .r3] ++ [.r3, .r2, .r3]) ++
                   ([.r3, .r2, .r3] ++ (c35 ++ c45) ++ [.r3, .r2, .r3])) :=
    .congr p24_conj_c34.symm hp_c35c45.symm
  have hr : WB5Eq (([.r3, .r2, .r3] ++ (c35 ++ c45) ++ [.r3, .r2, .r3]) ++
                   ([.r3, .r2, .r3] ++ [.s3, .r3] ++ [.r3, .r2, .r3]))
                  ((c35 ++ c25) ++ c32) :=
    .congr hp_c35c45 p24_conj_c34
  exact hl.trans (hconj.trans hr)

private theorem comm_c31_c35c15 :
    WB5Eq (c31 ++ (c35 ++ c15)) ((c35 ++ c15) ++ c31) := by
  have hconj := wb_conj_comm inv_r1_app comm_c32_c35c25
  have hr1_c35c25 : WB5Eq ([.r1] ++ (c35 ++ c25) ++ [.r1]) (c35 ++ c15) := by
    have e1 : WB5Eq ([.r1] ++ (c35 ++ c25) ++ [.r1]) (([.r1] ++ c35 ++ [.r1]) ++ c15) := by
      have a : WB5Eq (([.r1] ++ c35) ++ [] ++ (c25 ++ [.r1]))
                     (([.r1] ++ c35) ++ [.r1, .r1] ++ (c25 ++ [.r1])) :=
        wb_m ([.r1] ++ c35) (c25 ++ [.r1]) WB5Eq.inv_r1.symm
      simpa [alpha1, List.append_assoc] using a
    have e2 : WB5Eq ([.r1] ++ c35 ++ [.r1]) c35 := by
      have a : WB5Eq (([.r1] ++ c35) ++ [.r1]) ((c35 ++ [.r1]) ++ [.r1]) := wb_r [.r1] comm_r1_c35
      have b : WB5Eq ((c35 ++ [.r1]) ++ [.r1]) c35 := by
        have := wb_l c35 .inv_r1; simpa [List.append_assoc] using this
      exact a.trans b
    exact e1.trans (wb_r c15 e2)
  have hl : WB5Eq (c31 ++ (c35 ++ c15))
                  (([.r1] ++ c32 ++ [.r1]) ++ ([.r1] ++ (c35 ++ c25) ++ [.r1])) :=
    .congr (.refl c31) hr1_c35c25.symm
  have hr : WB5Eq (([.r1] ++ (c35 ++ c25) ++ [.r1]) ++ ([.r1] ++ c32 ++ [.r1]))
                  ((c35 ++ c15) ++ c31) :=
    .congr hr1_c35c25 (.refl c31)
  exact hl.trans (hconj.trans hr)

-- Remaining commutation lemmas between {c31, c32, c35} and {c41, c42, c45}
private theorem comm_c32_c45 : WB5Eq (c32 ++ c45) (c45 ++ c32) := by
  have h1 : WB5Eq [.r2, .s2, .s4, .r4] [.r2, .s4, .s2, .r4] := wb_m [.r2] [.r4] .comm_s24
  have h2 : WB5Eq [.r2, .s4, .s2, .r4] [.s4, .r2, .s2, .r4] := wb_r [.s2, .r4] .comm_r2s4
  have h3 : WB5Eq [.s4, .r2, .s2, .r4] [.s4, .r2, .r4, .s2] := wb_l [.s4, .r2] .comm_s2r4
  have h4 : WB5Eq [.s4, .r2, .r4, .s2] [.s4, .r4, .r2, .s2] := wb_m [.s4] [.s2] .comm_r24
  exact h1.trans (h2.trans (h3.trans h4))

private theorem comm_c31_c45 : WB5Eq (c31 ++ c45) (c45 ++ c31) := by
  have h0 : WB5Eq (c31 ++ c45) ([.r1] ++ c32 ++ ([.r1] ++ c45)) := by
    simp [c31, List.append_assoc]; exact .refl _
  have h1 : WB5Eq ([.r1] ++ c32 ++ ([.r1] ++ c45)) ([.r1] ++ (c32 ++ c45) ++ [.r1]) := by
    have := wb_l ([.r1] ++ c32) comm_r1_c45; simpa [List.append_assoc] using this
  have h2 : WB5Eq ([.r1] ++ (c32 ++ c45) ++ [.r1]) ([.r1] ++ (c45 ++ c32) ++ [.r1]) :=
    wb_m [.r1] [.r1] comm_c32_c45
  have h3 : WB5Eq ([.r1] ++ (c45 ++ c32) ++ [.r1]) (c45 ++ c31) := by
    have := wb_r (c32 ++ [.r1]) comm_r1_c45; simpa [c31, List.append_assoc] using this
  exact h0.trans (h1.trans (h2.trans h3))

private theorem comm_c35_c42 : WB5Eq (c35 ++ c42) (c42 ++ c35) :=
  (wb_conj_comm inv_r3_app comm_c32_c45).symm

private theorem comm_c35_c41 : WB5Eq (c35 ++ c41) (c41 ++ c35) :=
  (wb_conj_comm inv_r3_app comm_c31_c45).symm

private theorem comm_c32_c42 : WB5Eq (c32 ++ c42) (c42 ++ c32) := by
  have hl1 : WB5Eq [.r2, .s2, .r3, .r2, .s2, .r3] [.r2, .r3, .r2, .s3, .s2, .r3] :=
    wb_m [.r2] [.s2, .r3] .mixed_23
  have hl2 : WB5Eq [.r2, .r3, .r2, .s3, .s2, .r3] [.r2, .r3, .s3, .s2, .r3, .r3] :=
    wb_m [.r2, .r3] [.r3] .weld_23
  have hl3 : WB5Eq [.r2, .r3, .s3, .s2, .r3, .r3] [.r2, .r3, .s3, .s2] := by
    simpa using wb_l [.r2, .r3, .s3, .s2] .inv_r3
  have hr1 : WB5Eq [.r3, .r2, .s2, .r3, .r2, .s2] [.r3, .r2, .r3, .r2, .s3, .s2] :=
    wb_m [.r3, .r2] [.s2] .mixed_23
  have hr2 : WB5Eq [.r3, .r2, .r3, .r2, .s3, .s2] [.r2, .r3, .r2, .r2, .s3, .s2] :=
    wb_r [.r2, .s3, .s2] WB5Eq.braid_r23.symm
  have hr3 : WB5Eq [.r2, .r3, .r2, .r2, .s3, .s2] [.r2, .r3, .s3, .s2] := by
    simpa using wb_m [.r2, .r3] [.s3, .s2] .inv_r2
  exact (hl1.trans (hl2.trans hl3)).trans (hr1.trans (hr2.trans hr3)).symm

private theorem r1_conj_c42 : WB5Eq ([.r1] ++ c42 ++ [.r1]) c41 := by
  have h1 : WB5Eq [.r1, .r3, .r2, .s2, .r3, .r1] [.r3, .r1, .r2, .s2, .r3, .r1] :=
    wb_r [.r2, .s2, .r3, .r1] .comm_r13
  have h2 : WB5Eq [.r3, .r1, .r2, .s2, .r3, .r1] [.r3, .r1, .r2, .s2, .r1, .r3] :=
    wb_l [.r3, .r1, .r2, .s2] WB5Eq.comm_r13.symm
  exact h1.trans h2

private theorem comm_c31_c41 : WB5Eq (c31 ++ c41) (c41 ++ c31) := by
  have hconj := wb_conj_comm inv_r1_app comm_c32_c42
  have hl : WB5Eq (c31 ++ c41) (([.r1] ++ c32 ++ [.r1]) ++ ([.r1] ++ c42 ++ [.r1])) :=
    .congr (.refl c31) r1_conj_c42.symm
  have hr : WB5Eq (([.r1] ++ c42 ++ [.r1]) ++ ([.r1] ++ c32 ++ [.r1])) (c41 ++ c31) :=
    .congr r1_conj_c42 (.refl c31)
  exact hl.trans (hconj.trans hr)

private theorem comm_c21_c43 : WB5Eq ([.r1, .s1] ++ [.r3, .s3]) ([.r3, .s3] ++ [.r1, .s1]) := by
  have h1 : WB5Eq [.r1, .s1, .r3, .s3] [.r1, .r3, .s1, .s3] := wb_m [.r1] [.s3] .comm_s1r3
  have h2 : WB5Eq [.r1, .r3, .s1, .s3] [.r3, .r1, .s1, .s3] := wb_r [.s1, .s3] .comm_r13
  have h3 : WB5Eq [.r3, .r1, .s1, .s3] [.r3, .r1, .s3, .s1] := wb_l [.r3, .r1] .comm_s13
  have h4 : WB5Eq [.r3, .r1, .s3, .s1] [.r3, .s3, .r1, .s1] := wb_m [.r3] [.s1] .comm_r1s3
  exact h1.trans (h2.trans (h3.trans h4))

private theorem r2_conj_c21 : WB5Eq ([.r2] ++ [.r1, .s1] ++ [.r2]) c31 := by
  -- [r2, r1, s1, r2] = [r2, r1, s1, r2, r1, r1] = [r2, r1, r2, r1, s2, r1]
  -- = [r1, r2, r1, r1, s2, r1] = [r1, r2, s2, r1] = c31
  have s1 : WB5Eq [.r2, .r1, .s1, .r2] [.r2, .r1, .s1, .r2, .r1, .r1] := by
    simpa using wb_l [.r2, .r1, .s1, .r2] WB5Eq.inv_r1.symm
  have s2 : WB5Eq [.r2, .r1, .s1, .r2, .r1, .r1] [.r2, .r1, .r2, .r1, .s2, .r1] :=
    wb_m [.r2, .r1] [.r1] .mixed_12
  have s3 : WB5Eq [.r2, .r1, .r2, .r1, .s2, .r1] [.r1, .r2, .r1, .r1, .s2, .r1] :=
    wb_r [.r1, .s2, .r1] WB5Eq.braid_r12.symm
  have s4 : WB5Eq [.r1, .r2, .r1, .r1, .s2, .r1] [.r1, .r2, .s2, .r1] := by
    simpa using wb_m [.r1, .r2] [.s2, .r1] .inv_r1
  exact s1.trans (s2.trans (s3.trans s4))

private theorem r2_conj_c43 : WB5Eq ([.r2] ++ [.r3, .s3] ++ [.r2]) c42 := by
  -- [r3, r2, s2, r3] = [r3, r2, s2, r3, r2, r2] = [r3, r2, r3, r2, s3, r2]
  -- = [r2, r3, r2, r2, s3, r2] = [r2, r3, s3, r2]
  have s1 : WB5Eq [.r3, .r2, .s2, .r3] [.r3, .r2, .s2, .r3, .r2, .r2] := by
    simpa using wb_l [.r3, .r2, .s2, .r3] WB5Eq.inv_r2.symm
  have s2 : WB5Eq [.r3, .r2, .s2, .r3, .r2, .r2] [.r3, .r2, .r3, .r2, .s3, .r2] :=
    wb_m [.r3, .r2] [.r2] .mixed_23
  have s3 : WB5Eq [.r3, .r2, .r3, .r2, .s3, .r2] [.r2, .r3, .r2, .r2, .s3, .r2] :=
    wb_r [.r2, .s3, .r2] WB5Eq.braid_r23.symm
  have s4 : WB5Eq [.r2, .r3, .r2, .r2, .s3, .r2] [.r2, .r3, .s3, .r2] := by
    simpa using wb_m [.r2, .r3] [.s3, .r2] .inv_r2
  exact (s1.trans (s2.trans (s3.trans s4))).symm

private theorem comm_c31_c42 : WB5Eq (c31 ++ c42) (c42 ++ c31) := by
  have hconj := wb_conj_comm inv_r2_app comm_c21_c43
  have hl : WB5Eq (c31 ++ c42) (([.r2] ++ [.r1, .s1] ++ [.r2]) ++ ([.r2] ++ [.r3, .s3] ++ [.r2])) :=
    .congr r2_conj_c21.symm r2_conj_c43.symm
  have hr : WB5Eq (([.r2] ++ [.r3, .s3] ++ [.r2]) ++ ([.r2] ++ [.r1, .s1] ++ [.r2])) (c42 ++ c31) :=
    .congr r2_conj_c43 r2_conj_c21
  exact hl.trans (hconj.trans hr)

private theorem comm_c32_c41 : WB5Eq (c32 ++ c41) (c41 ++ c32) := by
  have hconj := wb_conj_comm inv_r3_app comm_c31_c42
  have hr3_c42 : WB5Eq ([.r3] ++ c42 ++ [.r3]) c32 := by
    have s1 : WB5Eq ([.r3, .r3] ++ c32 ++ [.r3, .r3]) ([] ++ c32 ++ []) :=
      .congr (.congr .inv_r3 (.refl c32)) .inv_r3
    simpa [c42, List.append_assoc] using s1
  have hl : WB5Eq (c32 ++ c41) (([.r3] ++ c42 ++ [.r3]) ++ ([.r3] ++ c31 ++ [.r3])) :=
    .congr hr3_c42.symm (.refl c41)
  have hr : WB5Eq (([.r3] ++ c31 ++ [.r3]) ++ ([.r3] ++ c42 ++ [.r3])) (c41 ++ c32) :=
    .congr (.refl c41) hr3_c42
  exact hl.trans (hconj.symm.trans hr)

-- Additional disjoint commutations for simplifying toWB5(V1):
-- c32 commutes with c15, c31 commutes with c25, c15 commutes with c25
private theorem comm_c32_c15 : WB5Eq (c32 ++ c15) (c15 ++ c32) := by
  -- Conjugate comm_c31_c45 by [r1] -> wait: c15 = r1 r2 r3 c45 r3 r2 r1!
  -- Simpler: conjugate comm_c32_c45 by p14 = [r1, r2, r3, r2, r1] (wait, r2 touches c32)!
  -- Even simpler: c32 = r2 s2, c15 = r1 r2 r3 s4 r4 r3 r2 r1;
  -- Conjugate comm_c42_c15? Better: we know c32 = [r2, s2] and c15 = [r1] ++ c25 ++ [r1].
  -- Wait: c15 commutes with c32 iff r3 c15 r3 (= c15!) commutes with r3 c32 r3 (= c42)!
  -- Even simpler: conjugate comm_c31_c45 by p = [r4, r1, r2, r3, r4]? No, let's check:
  -- c21 = [r1, s1] commutes with c45 = [s4, r4] (indices 1 vs 4: 4 lines!).
  -- No, we need (3,2) and (1,5). Conjugate comm([r2, s2], [s4, r4]) = comm_c32_c45?
  -- Map (3,2) -> (3,2) and (4,5) -> (1,5): we need a permutation fixing 2, 3, 5 and sending 4 -> 1!
  -- Wait: (1 4) = r1 r2 r3 r2 r1 swaps 1 <-> 4 and fixes 2, 3, 5! No, check:
  -- 1 -r1-> 2 -r2-> 3 -r3-> 4 -r2-> 4 -r1-> 4;
  -- 2 -r1-> 1 -r2-> 1 -r3-> 1 -r2-> 1 -r1-> 2;
  -- 3 -r1-> 3 -r2-> 2 -r3-> 2 -r2-> 3 -r1-> 3;
  -- 4 -r1-> 4 -r2-> 4 -r3-> 3 -r2-> 2 -r1-> 1;
  -- 5 -> 5!
  -- Wait: even simpler! Start with comm_c31_c45? No, start with comm([r3, s3], [s1, r1]) = comm(c43, c12):
  -- Even simpler: c15 = r1 c25 r1, and r1 r2 r3 = (1 2 3 4), wait:
  -- Start with comm_c32_c45 (on {2,3} and {4,5}).
  -- Conjugate by r1: still {1,3} and {4,5}.
  -- Better: start with comm([r2, s2], [s4, r4]) = comm(c32, c45).
  -- Actually: does r1 c25 r1 = c15, and what is r1 c32 r1 = c31.
  -- So comm_c32_c15 <-> comm_c31_c25 (by conjugating with r1)!
  -- And comm_c31_c25: c31 = r2 [r1, s1] r2, c25 = r2 c35 r2!
  -- SO CONJUGATING comm([r1, s1], c35) BY r2 GIVES comm_c31_c25 IN 2 LINES!!
  -- AND CONJUGATING comm_c31_c25 BY r1 GIVES comm_c32_c15 IN 2 LINES!!
  have comm_c21_c35 : WB5Eq ([.r1, .s1] ++ c35) (c35 ++ [.r1, .s1]) := by
    have s1_c45 : WB5Eq ([.s1] ++ c45) (c45 ++ [.s1]) := by
      have a : WB5Eq [.s1, .s4, .r4] [.s4, .s1, .r4] := wb_r [.r4] .comm_s14
      have b : WB5Eq [.s4, .s1, .r4] [.s4, .r4, .s1] := wb_l [.s4] .comm_s1r4
      exact a.trans b
    have s1_c35 : WB5Eq ([.s1] ++ c35) (c35 ++ [.s1]) := by
      have a : WB5Eq ([.s1, .r3] ++ c45 ++ [.r3]) ([.r3, .s1] ++ c45 ++ [.r3]) :=
        wb_r (c45 ++ [.r3]) .comm_s1r3
      have b : WB5Eq ([.r3] ++ ([.s1] ++ c45) ++ [.r3]) ([.r3] ++ (c45 ++ [.s1]) ++ [.r3]) :=
        wb_m [.r3] [.r3] s1_c45
      have c : WB5Eq ([.r3] ++ c45 ++ [.s1, .r3]) ([.r3] ++ c45 ++ [.r3, .s1]) :=
        wb_l ([.r3] ++ c45) .comm_s1r3
      have a' : WB5Eq ([.s1] ++ c35) ([.r3] ++ ([.s1] ++ c45) ++ [.r3]) := by
        simpa [alpha3, List.append_assoc] using a
      have b' : WB5Eq ([.r3] ++ ([.s1] ++ c45) ++ [.r3]) ([.r3] ++ c45 ++ [.s1, .r3]) := by
        simpa [List.append_assoc] using b
      have c' : WB5Eq ([.r3] ++ c45 ++ [.s1, .r3]) (c35 ++ [.s1]) := by
        simpa [alpha3, List.append_assoc] using c
      exact a'.trans (b'.trans c')
    exact wb_comm_append_l comm_r1_c35 s1_c35
  have comm_c31_c25 : WB5Eq (c31 ++ c25) (c25 ++ c31) := by
    have hconj := wb_conj_comm inv_r2_app comm_c21_c35
    have hl : WB5Eq (c31 ++ c25) (([.r2] ++ [.r1, .s1] ++ [.r2]) ++ ([.r2] ++ c35 ++ [.r2])) :=
      .congr r2_conj_c21.symm (.refl c25)
    have hr : WB5Eq (([.r2] ++ c35 ++ [.r2]) ++ ([.r2] ++ [.r1, .s1] ++ [.r2])) (c25 ++ c31) :=
      .congr (.refl c25) r2_conj_c21
    exact hl.trans (hconj.trans hr)
  have hconj := wb_conj_comm inv_r1_app comm_c31_c25
  have hr1_c31 : WB5Eq ([.r1] ++ c31 ++ [.r1]) c32 := by
    have s1 : WB5Eq ([.r1, .r1] ++ c32 ++ [.r1, .r1]) ([] ++ c32 ++ []) :=
      .congr (.congr .inv_r1 (.refl c32)) .inv_r1
    simpa [c31, List.append_assoc] using s1
  have hl : WB5Eq (c32 ++ c15) (([.r1] ++ c31 ++ [.r1]) ++ ([.r1] ++ c25 ++ [.r1])) :=
    .congr hr1_c31.symm (.refl c15)
  have hr : WB5Eq (([.r1] ++ c25 ++ [.r1]) ++ ([.r1] ++ c31 ++ [.r1])) (c15 ++ c32) :=
    .congr (.refl c15) hr1_c31
  exact hl.trans (hconj.trans hr)

private theorem comm_c31_c25 : WB5Eq (c31 ++ c25) (c25 ++ c31) := by
  have hconj := wb_conj_comm inv_r1_app comm_c32_c15
  have hr1_c15 : WB5Eq ([.r1] ++ c15 ++ [.r1]) c25 := by
    have s1 : WB5Eq ([.r1, .r1] ++ c25 ++ [.r1, .r1]) ([] ++ c25 ++ []) :=
      .congr (.congr .inv_r1 (.refl c25)) .inv_r1
    simpa [alpha1, List.append_assoc] using s1
  have hl : WB5Eq (c31 ++ c25) (([.r1] ++ c32 ++ [.r1]) ++ ([.r1] ++ c15 ++ [.r1])) :=
    .congr (.refl c31) hr1_c15.symm
  have hr : WB5Eq (([.r1] ++ c15 ++ [.r1]) ++ ([.r1] ++ c32 ++ [.r1])) (c25 ++ c31) :=
    .congr hr1_c15 (.refl c31)
  exact hl.trans (hconj.trans hr)

private theorem comm_c15_c25 : WB5Eq (c15 ++ c25) (c25 ++ c15) := by
  -- Conjugate comm_c25_c35 by r1 r2 r1! Wait: r1 c25 r1 = c15, r1 c35 r1 = c35 -> gives comm(c15, c35).
  -- Instead, conjugate comm_c15_c35 by r2 (fixes c15? Let's check: r2 c15 r2 = c15! r2 c35 r2 = c25!)!
  have hr2_c15 : WB5Eq ([.r2] ++ c15 ++ [.r2]) c15 := by
    have s1 : WB5Eq ([.r2, .r1, .r2] ++ c35 ++ [.r2, .r1, .r2])
                    ([.r1, .r2, .r1] ++ c35 ++ [.r1, .r2, .r1]) :=
      .congr (.congr WB5Eq.braid_r12.symm (.refl c35)) WB5Eq.braid_r12.symm
    have s2 : WB5Eq ([.r1, .r2] ++ ([.r1] ++ c35) ++ [.r1, .r2, .r1])
                    ([.r1, .r2] ++ (c35 ++ [.r1]) ++ [.r1, .r2, .r1]) :=
      wb_m [.r1, .r2] [.r1, .r2, .r1] comm_r1_c35
    have s3 : WB5Eq ([.r1, .r2] ++ c35 ++ [.r1, .r1] ++ [.r2, .r1])
                    ([.r1, .r2] ++ c35 ++ [] ++ [.r2, .r1]) :=
      wb_m ([.r1, .r2] ++ c35) [.r2, .r1] .inv_r1
    exact s1.trans (s2.trans (by simpa [alpha1, alpha2, List.append_assoc] using s3))
  have hconj := wb_conj_comm inv_r2_app comm_c15_c35
  have hl : WB5Eq (c15 ++ c25) (([.r2] ++ c15 ++ [.r2]) ++ ([.r2] ++ c35 ++ [.r2])) :=
    .congr hr2_c15.symm (.refl c25)
  have hr : WB5Eq (([.r2] ++ c35 ++ [.r2]) ++ ([.r2] ++ c15 ++ [.r2])) (c25 ++ c15) :=
    .congr (.refl c25) hr2_c15
  exact hl.trans (hconj.trans hr)

-- Now express toWB5 V1 as W3 (a word purely in {c31, c32, c35} and their inverses)!
private def W3 : List WB5Gen :=
  c32i ++ c31i ++ c35 ++ c32 ++ c35i ++ c35i ++ c31 ++ c35

private def W4 : List WB5Gen :=
  c42i ++ c41i ++ c45 ++ c42 ++ c45i ++ c45i ++ c41 ++ c45

-- Helper: pushing s1, s2, S1, S2 across r1, r2 to simplify toWB5 V1
private theorem toWB5_V1_step1 :
    WB5Eq (toWB5 V1) (c32i ++ c31i ++ c15 ++ c25i ++ c32 ++ c31 ++ c25 ++ c15i) := by
  -- toWB5 V1 = [.S2, .S1] ++ (c25 ++ c35i ++ [.r2]) ++ [.s1, .s2] ++ (c15 ++ c25i ++ [.r1])
  -- Strategy: rewrite S2 = c32i ++ [r2], S1 = [r1, r2] ++ c31i ++ [r2]?
  -- Even simpler: check directly!
  -- First, rewrite [.S2, .S1] = c32i ++ [.r2] ++ [.S1]
  -- Wait: [.S2] = c32i ++ [.r2] (since c32i = [.S2, .r2] and r2 r2 = []).
  -- And [.r2, .S1] = [.r1, .S2, .r2, .r1, .r1, .r2]? Let's check:
  -- c31i = [.r1, .S2, .r2, .r1]. Multiply right by [.r1, .r2]:
  -- c31i ++ [.r1, .r2] = [.r1, .S2, .r2, .r1, .r1, .r2] = [.r1, .S2]
  -- Wait: what is [.r2, .S1] in terms of c31i?
  -- From r2_conj_c21 : [.r2, .r1, .s1, .r2] = c31, taking inverses gives:
  -- [.r2, .S1, .r1, .r2] = c31i!
  -- So [.r2, .S1] = c31i ++ [.r2, .r1]!!
  have r2S1_eq : WB5Eq [.r2, .S1] (c31i ++ [.r2, .r1]) := by
    have hinv : WB5Eq ([.r2, .S1, .r1, .r2] ++ [.r2, .r1, .s1, .r2]) [] := by
      have a : WB5Eq [.r2, .S1, .r1, .r2, .r2, .r1, .s1, .r2] [.r2, .S1, .r1, .r1, .s1, .r2] := by
        simpa using wb_m [.r2, .S1, .r1] [.r1, .s1, .r2] .inv_r2
      have b : WB5Eq [.r2, .S1, .r1, .r1, .s1, .r2] [.r2, .S1, .s1, .r2] := by
        simpa using wb_m [.r2, .S1] [.s1, .r2] .inv_r1
      have c : WB5Eq [.r2, .S1, .s1, .r2] [.r2, .r2] := by
        simpa using wb_m [.r2] [.r2] .inv_s1_l
      exact a.trans (b.trans (c.trans .inv_r2))
    have hc31i : WB5Eq [.r2, .S1, .r1, .r2] c31i := by
      have h1 : WB5Eq ([.r2, .S1, .r1, .r2] ++ c31) (c31i ++ c31) :=
        ((wb_l [.r2, .S1, .r1, .r2] r2_conj_c21.symm).trans hinv).trans c31_inv_l.symm
      exact wb_cancel_r h1 c31_inv_r
    have h2 : WB5Eq ([.r2, .S1, .r1, .r2] ++ [.r2, .r1]) (c31i ++ [.r2, .r1]) :=
      wb_r [.r2, .r1] hc31i
    have h3 : WB5Eq [.r2, .S1] ([.r2, .S1, .r1, .r2] ++ [.r2, .r1]) := by
      have a : WB5Eq [.r2, .S1, .r1, .r2, .r2, .r1] [.r2, .S1, .r1, .r1] := by
        simpa using wb_m [.r2, .S1, .r1] [.r1] .inv_r2
      have b : WB5Eq [.r2, .S1, .r1, .r1] [.r2, .S1] := by
        simpa using wb_l [.r2, .S1] .inv_r1
      exact (a.trans b).symm
    exact h3.trans h2
  -- Next: [.S2, .S1] = c32i ++ c31i ++ [.r2, .r1]
  have S2S1_eq : WB5Eq [.S2, .S1] (c32i ++ c31i ++ [.r2, .r1]) := by
    have a : WB5Eq [.S2, .S1] ([.S2, .r2] ++ [.r2, .S1]) := by
      simpa using wb_m [.S2] [.S1] WB5Eq.inv_r2.symm
    have b : WB5Eq (c32i ++ [.r2, .S1]) (c32i ++ (c31i ++ [.r2, .r1])) := wb_l c32i r2S1_eq
    simpa [List.append_assoc] using a.trans b
  -- Next: [.r2, .r1] ++ (c25 ++ c35i ++ [.r2]) = c15 ++ c25i ++ [.r2, .r1, .r2]
  -- Check: [.r2, .r1] ++ c25 = c15 ++ [.r2, .r1]?
  -- Wait: [.r1] ++ c25 = c15 ++ [.r1], and [.r2] ++ c15 = c15 ++ [.r2]!
  have r2_comm_c15 : WB5Eq ([.r2] ++ c15) (c15 ++ [.r2]) := by
    have hr2_c15 : WB5Eq ([.r2] ++ c15 ++ [.r2]) c15 := by
      have s1 : WB5Eq ([.r2, .r1, .r2] ++ c35 ++ [.r2, .r1, .r2])
                      ([.r1, .r2, .r1] ++ c35 ++ [.r1, .r2, .r1]) :=
        .congr (.congr WB5Eq.braid_r12.symm (.refl c35)) WB5Eq.braid_r12.symm
      have s2 : WB5Eq ([.r1, .r2] ++ ([.r1] ++ c35) ++ [.r1, .r2, .r1])
                      ([.r1, .r2] ++ (c35 ++ [.r1]) ++ [.r1, .r2, .r1]) :=
        wb_m [.r1, .r2] [.r1, .r2, .r1] comm_r1_c35
      have s3 : WB5Eq ([.r1, .r2] ++ c35 ++ [.r1, .r1] ++ [.r2, .r1])
                      ([.r1, .r2] ++ c35 ++ [] ++ [.r2, .r1]) :=
        wb_m ([.r1, .r2] ++ c35) [.r2, .r1] .inv_r1
      exact s1.trans (s2.trans (by simpa [alpha1, alpha2, List.append_assoc] using s3))
    have h1 : WB5Eq (([.r2] ++ c15 ++ [.r2]) ++ [.r2]) (c15 ++ [.r2]) := wb_r [.r2] hr2_c15
    have h2 : WB5Eq ([.r2] ++ c15) (([.r2] ++ c15 ++ [.r2]) ++ [.r2]) := by
      have := wb_l ([.r2] ++ c15) WB5Eq.inv_r2.symm; simpa [List.append_assoc] using this
    exact h2.trans h1
  have r1_c25 : WB5Eq ([.r1] ++ c25) (c15 ++ [.r1]) := by
    have h := wb_l ([.r1] ++ c25) WB5Eq.inv_r1.symm
    simpa [alpha1, List.append_assoc] using h
  have r2r1_c25 : WB5Eq ([.r2, .r1] ++ c25) (c15 ++ [.r2, .r1]) := by
    have a : WB5Eq ([.r2] ++ ([.r1] ++ c25)) ([.r2] ++ (c15 ++ [.r1])) := wb_l [.r2] r1_c25
    have b : WB5Eq (([.r2] ++ c15) ++ [.r1]) ((c15 ++ [.r2]) ++ [.r1]) := wb_r [.r1] r2_comm_c15
    simpa [List.append_assoc] using a.trans (by simpa [List.append_assoc] using b)
  have r1_c35i : WB5Eq ([.r1] ++ c35i) (c35i ++ [.r1]) :=
    wb_inv_comm_r c35_inv_l c35_inv_r comm_r1_c35
  have r2_c35i : WB5Eq ([.r2] ++ c35i) (c25i ++ [.r2]) := by
    have h := wb_l ([.r2] ++ c35i) WB5Eq.inv_r2.symm
    simpa [alpha2i, List.append_assoc] using h
  have r2r1_c35i : WB5Eq ([.r2, .r1] ++ c35i) (c25i ++ [.r2, .r1]) := by
    have a : WB5Eq ([.r2] ++ ([.r1] ++ c35i)) ([.r2] ++ (c35i ++ [.r1])) := wb_l [.r2] r1_c35i
    have b : WB5Eq (([.r2] ++ c35i) ++ [.r1]) ((c25i ++ [.r2]) ++ [.r1]) := wb_r [.r1] r2_c35i
    simpa [List.append_assoc] using a.trans (by simpa [List.append_assoc] using b)
  -- Next: [.r2, .r1, .r2] ++ [.s1, .s2] = c32 ++ c31 ++ [.r1, .r2]
  -- Check: [.r2, .r1, .r2, .s1, .s2] = [.r2, .r1, .r2, .s1, .r1, .r2, .r2, .r1, .s2]
  -- Simpler: [.r2, .r1, .r2, .s1] = [.r1, .r2, .r1, .s1] = [.r1, .r2] ++ [.r1, .s1]
  -- Wait: c32 ++ c31 ++ [.r1, .r2] = [.r2, .s2] ++ ([.r2, .r1, .s1, .r2]) ++ [.r1, .r2]
  -- Wait: [.r2, .r1, .r2, .s1, .s2] = [.r2] ++ ([.r1, .r2, .s1])? No, mixed_12 : [s1, r2, r1] = [r2, r1, s2]!
  -- So [.r2, .r1, .r2, .s1, .s2] = [.r2, .s2, .r2, .r1, .s1, .r2, .r1, .r2]? Let's compute directly:
  -- [.r2, .r1, .r2, .s1, .s2]
  -- = [.r1, .r2, .r1, .s1, .s2] (braid_r12.symm)
  -- = [.r1, .r2, .r1, .s1, .r2, .r2, .s2] (inv_r2)
  -- Wait: we want c32 on the left: [.r2, .s2]!
  -- Notice: [.r2, .r1, .r2, .s1, .s2] = [.r2, .r1, .r2] ++ [.s1, .r2, .r1] ++ [.r1, .r2, .s2]
  -- = [.r2, .r1, .r2, .r2, .r1, .s2, .r1, .r2, .s2] = [.r2, .s2, .r1, .r2, .s2]!
  -- And [.r1, .r2, .s2] = c31 ++ [.r1]! Wait: c31 = [.r1, .r2, .s2, .r1]!
  -- SO [.r2, .r1, .r2, .s1, .s2] = c32 ++ c31 ++ [.r1]!!
  -- Check: c32 ++ c31 ++ [.r1] = [.r2, .s2, .r1, .r2, .s2, .r1, .r1] = [.r2, .s2, .r1, .r2, .s2]!
  have r2r1r2_s1s2 : WB5Eq [.r2, .r1, .r2, .s1, .s2] (c32 ++ c31 ++ [.r1]) := by
    have s1 : WB5Eq [.r2, .r1, .r2, .s1, .s2] [.r2, .r1, .r2, .s1, .r2, .r1, .r1, .r2, .s2] := by
      have a : WB5Eq [.r2, .r1, .r2, .s1, .s2] [.r2, .r1, .r2, .s1, .r2, .r2, .s2] := by
        simpa using wb_m [.r2, .r1, .r2, .s1] [.s2] WB5Eq.inv_r2.symm
      have b : WB5Eq [.r2, .r1, .r2, .s1, .r2, .r2, .s2] [.r2, .r1, .r2, .s1, .r2, .r1, .r1, .r2, .s2] := by
        simpa using wb_m [.r2, .r1, .r2, .s1, .r2] [.r2, .s2] WB5Eq.inv_r1.symm
      exact a.trans b
    have s2 : WB5Eq [.r2, .r1, .r2, .s1, .r2, .r1, .r1, .r2, .s2]
                    [.r2, .r1, .r2, .r2, .r1, .s2, .r1, .r2, .s2] :=
      wb_m [.r2, .r1, .r2] [.r1, .r2, .s2] .mixed_12
    have s3 : WB5Eq [.r2, .r1, .r2, .r2, .r1, .s2, .r1, .r2, .s2]
                    [.r2, .s2, .r1, .r2, .s2] := by
      have a : WB5Eq [.r2, .r1, .r2, .r2, .r1, .s2, .r1, .r2, .s2]
                     [.r2, .r1, .r1, .s2, .r1, .r2, .s2] := by
        simpa using wb_m [.r2, .r1] [.r1, .s2, .r1, .r2, .s2] .inv_r2
      have b : WB5Eq [.r2, .r1, .r1, .s2, .r1, .r2, .s2] [.r2, .s2, .r1, .r2, .s2] := by
        simpa using wb_m [.r2] [.s2, .r1, .r2, .s2] .inv_r1
      exact a.trans b
    have s4 : WB5Eq [.r2, .s2, .r1, .r2, .s2] (c32 ++ c31 ++ [.r1]) := by
      have := wb_l [.r2, .s2, .r1, .r2, .s2] WB5Eq.inv_r1.symm
      simpa [c32, c31, List.append_assoc] using this
    exact s1.trans (s2.trans (s3.trans s4))
  -- Finally, [.r1] ++ (c15 ++ c25i ++ [.r1]) = c25 ++ c15i!
  have r1_tail : WB5Eq ([.r1] ++ (c15 ++ c25i ++ [.r1])) (c25 ++ c15i) := by
    have a : WB5Eq ([.r1] ++ c15 ++ c25i ++ [.r1]) (([.r1] ++ c15 ++ [.r1]) ++ ([.r1] ++ c25i ++ [.r1])) := by
      have h := wb_m ([.r1] ++ c15) (c25i ++ [.r1]) WB5Eq.inv_r1.symm
      simpa [List.append_assoc] using h
    have b : WB5Eq ([.r1] ++ c15 ++ [.r1]) c25 := by
      have s1 : WB5Eq ([.r1, .r1] ++ c25 ++ [.r1, .r1]) ([] ++ c25 ++ []) :=
        .congr (.congr .inv_r1 (.refl c25)) .inv_r1
      simpa [alpha1, List.append_assoc] using s1
    have c : WB5Eq ([.r1] ++ c25i ++ [.r1]) c15i := .refl _
    simpa [List.append_assoc] using a.trans (.congr b c)
  -- Stitch all 4 pieces together!
  have e0 : toWB5 V1 = [.S2, .S1] ++ (c25 ++ c35i ++ [.r2]) ++ [.s1, .s2] ++ (c15 ++ c25i ++ [.r1]) := by
    simp [toWB5, V1, toWB5Gen, List.append_assoc]
  rw [e0]
  have p1 : WB5Eq ([.S2, .S1] ++ (c25 ++ c35i ++ [.r2]) ++ [.s1, .s2] ++ (c15 ++ c25i ++ [.r1]))
                  ((c32i ++ c31i) ++ ([.r2, .r1] ++ c25) ++ c35i ++ [.r2, .s1, .s2] ++ (c15 ++ c25i ++ [.r1])) := by
    have h := wb_r ((c25 ++ c35i ++ [.r2]) ++ [.s1, .s2] ++ (c15 ++ c25i ++ [.r1])) S2S1_eq
    simpa [List.append_assoc] using h
  have p2 : WB5Eq ((c32i ++ c31i) ++ ([.r2, .r1] ++ c25) ++ c35i ++ [.r2, .s1, .s2] ++ (c15 ++ c25i ++ [.r1]))
                  ((c32i ++ c31i ++ c15) ++ ([.r2, .r1] ++ c35i) ++ [.r2, .s1, .s2] ++ (c15 ++ c25i ++ [.r1])) := by
    have h := wb_m (c32i ++ c31i) (c35i ++ [.r2, .s1, .s2] ++ (c15 ++ c25i ++ [.r1])) r2r1_c25
    simpa [List.append_assoc] using h
  have p3 : WB5Eq ((c32i ++ c31i ++ c15) ++ ([.r2, .r1] ++ c35i) ++ [.r2, .s1, .s2] ++ (c15 ++ c25i ++ [.r1]))
                  ((c32i ++ c31i ++ c15 ++ c25i) ++ [.r2, .r1, .r2, .s1, .s2] ++ (c15 ++ c25i ++ [.r1])) := by
    have h := wb_m (c32i ++ c31i ++ c15) ([.r2, .s1, .s2] ++ (c15 ++ c25i ++ [.r1])) r2r1_c35i
    simpa [List.append_assoc] using h
  have p4 : WB5Eq ((c32i ++ c31i ++ c15 ++ c25i) ++ [.r2, .r1, .r2, .s1, .s2] ++ (c15 ++ c25i ++ [.r1]))
                  ((c32i ++ c31i ++ c15 ++ c25i ++ c32 ++ c31) ++ ([.r1] ++ (c15 ++ c25i ++ [.r1]))) := by
    have h := wb_m (c32i ++ c31i ++ c15 ++ c25i) (c15 ++ c25i ++ [.r1]) r2r1r2_s1s2
    simpa [List.append_assoc] using h
  have p5 : WB5Eq ((c32i ++ c31i ++ c15 ++ c25i ++ c32 ++ c31) ++ ([.r1] ++ (c15 ++ c25i ++ [.r1])))
                  (c32i ++ c31i ++ c15 ++ c25i ++ c32 ++ c31 ++ c25 ++ c15i) := by
    have h := wb_l (c32i ++ c31i ++ c15 ++ c25i ++ c32 ++ c31) r1_tail
    simpa [List.append_assoc] using h
  exact p1.trans (p2.trans (p3.trans (p4.trans p5)))

private theorem toWB5_V1_eq_W3 : WB5Eq (toWB5 V1) W3 := by
  -- From c15 ++ c25i ++ c32 ++ c31 ++ c25 ++ c15i:
  -- 1. Slide c25i right past c32 using: c25i ++ c32 = c35 ++ c32 ++ c35i ++ c25i
  have slide_c25i_c32 : WB5Eq (c25i ++ c32) (c35 ++ c32 ++ c35i ++ c25i) := by
    -- From comm_c32_c35c25 : c32 ++ (c35 ++ c25) = (c35 ++ c25) ++ c32
    -- Multiply left by c35i, right by c25i, etc.:
    -- c35 ++ c25 = c25 ++ c35 (comm_c25_c35.symm)
    -- So c25i ++ (c35i ++ (c35 ++ c25) ++ c32) = c25i ++ (c35i ++ c32 ++ c35 ++ c25) ->
    -- Actually simpler:
    -- (c35 ++ c32 ++ c35i ++ c25i) ++ (c25 ++ c35) = c35 ++ c32 ++ c35i ++ c35 = c35 ++ c32
    -- Wait: check! c35i ++ (c25i ++ c25) ++ c35 = c35i ++ c35 = []!
    -- Meanwhile (c25i ++ c32) ++ (c25 ++ c35):
    -- Wait: c35 ++ c25 = c25 ++ c35, so c32 ++ (c25 ++ c35) = (c25 ++ c35) ++ c32!
    -- Thus (c25i ++ c32) ++ (c25 ++ c35) = c25i ++ (c25 ++ c35) ++ c32 = c35 ++ c32!!
    have hcomm : WB5Eq (c32 ++ (c25 ++ c35)) ((c25 ++ c35) ++ c32) :=
      (wb_l c32 comm_c25_c35).trans (comm_c32_c35c25.trans (wb_r c32 comm_c25_c35.symm))
    have hl : WB5Eq ((c25i ++ c32) ++ (c25 ++ c35)) (c35 ++ c32) := by
      have a : WB5Eq ((c25i ++ c32) ++ (c25 ++ c35)) (c25i ++ (c32 ++ (c25 ++ c35))) := by
        rw [List.append_assoc]; exact .refl _
      have b : WB5Eq (c25i ++ (c32 ++ (c25 ++ c35))) (c25i ++ ((c25 ++ c35) ++ c32)) :=
        wb_l c25i hcomm
      have c : WB5Eq (c25i ++ ((c25 ++ c35) ++ c32)) (c35 ++ c32) := by
        have := wb_r (c35 ++ c32) c25_inv_l
        simpa [List.append_assoc] using this
      exact a.trans (b.trans c)
    have hr : WB5Eq ((c35 ++ c32 ++ c35i ++ c25i) ++ (c25 ++ c35)) (c35 ++ c32) := by
      have a : WB5Eq ((c35 ++ c32 ++ c35i ++ c25i) ++ (c25 ++ c35))
                     (c35 ++ c32 ++ c35i ++ c35) := by
        have := wb_m (c35 ++ c32 ++ c35i) c35 c25_inv_l
        simpa [List.append_assoc] using this
      have b : WB5Eq (c35 ++ c32 ++ c35i ++ c35) (c35 ++ c32) := by
        have := wb_l (c35 ++ c32) c35_inv_l
        simpa [List.append_assoc] using this
      exact a.trans b
    have hinv : WB5Eq ((c25 ++ c35) ++ (c35i ++ c25i)) [] := by
      have a : WB5Eq ((c25 ++ c35) ++ (c35i ++ c25i)) (c25 ++ c25i) := by
        have := wb_m c25 c25i c35_inv_r
        simpa [List.append_assoc] using this
      exact a.trans c25_inv_r
    exact wb_cancel_r (hl.trans hr.symm) hinv
  -- 2. Slide c15 right past c31 using: c15 ++ c31 = c35i ++ c31 ++ c35 ++ c15
  have slide_c15_c31 : WB5Eq (c15 ++ c31) (c35i ++ c31 ++ c35 ++ c15) := by
    have hl : WB5Eq (c35 ++ (c15 ++ c31)) ((c35 ++ c15) ++ c31) := by
      rw [List.append_assoc]; exact .refl _
    have hm : WB5Eq ((c35 ++ c15) ++ c31) (c31 ++ (c35 ++ c15)) := comm_c31_c35c15.symm
    have hr : WB5Eq (c35 ++ (c35i ++ c31 ++ c35 ++ c15)) (c31 ++ (c35 ++ c15)) := by
      have := wb_r (c31 ++ c35 ++ c15) c35_inv_r
      simpa [List.append_assoc] using this
    exact wb_cancel_l (hl.trans (hm.trans hr.symm)) c35_inv_l
  -- 3. Combine: c15 ++ c25i ++ c32 ++ c31 ++ c25 ++ c15i = c35 ++ c32 ++ c35i ++ c35i ++ c31 ++ c35
  have hmid : WB5Eq (c15 ++ c25i ++ c32 ++ c31 ++ c25 ++ c15i)
                    (c35 ++ c32 ++ c35i ++ c35i ++ c31 ++ c35) := by
    -- First replace c25i ++ c32 with c35 ++ c32 ++ c35i ++ c25i
    have s1 : WB5Eq (c15 ++ c25i ++ c32 ++ c31 ++ c25 ++ c15i)
                    (c15 ++ (c35 ++ c32 ++ c35i) ++ (c25i ++ c31) ++ c25 ++ c15i) := by
      have := wb_m c15 (c31 ++ c25 ++ c15i) slide_c25i_c32
      simpa [List.append_assoc] using this
    -- Slide c25i past c31 (comm_c31_c25) and cancel with c25!
    have comm_c25i_c31 : WB5Eq (c25i ++ c31) (c31 ++ c25i) :=
      wb_inv_comm_l c25_inv_l c25_inv_r comm_c31_c25.symm
    have s2 : WB5Eq (c15 ++ (c35 ++ c32 ++ c35i) ++ (c25i ++ c31) ++ c25 ++ c15i)
                    ((c15 ++ (c35 ++ c32 ++ c35i)) ++ c31 ++ c15i) := by
      have a : WB5Eq (c15 ++ (c35 ++ c32 ++ c35i) ++ (c25i ++ c31) ++ c25 ++ c15i)
                     (c15 ++ (c35 ++ c32 ++ c35i) ++ (c31 ++ c25i) ++ c25 ++ c15i) :=
        wb_m (c15 ++ (c35 ++ c32 ++ c35i)) (c25 ++ c15i) comm_c25i_c31
      have b : WB5Eq (c15 ++ (c35 ++ c32 ++ c35i) ++ (c31 ++ c25i) ++ c25 ++ c15i)
                     ((c15 ++ (c35 ++ c32 ++ c35i)) ++ c31 ++ c15i) := by
        have := wb_m (c15 ++ (c35 ++ c32 ++ c35i) ++ c31) c15i c25_inv_l
        simpa [List.append_assoc] using this
      exact a.trans b
    -- Slide c15 past c35 ++ c32 ++ c35i (all 3 commute with c15!)
    have comm_c15_c35i : WB5Eq (c15 ++ c35i) (c35i ++ c15) :=
      wb_inv_comm_r c35_inv_l c35_inv_r comm_c15_c35
    have comm_c15_block : WB5Eq (c15 ++ (c35 ++ c32 ++ c35i)) ((c35 ++ c32 ++ c35i) ++ c15) :=
      wb_comm_append_r (wb_comm_append_r comm_c15_c35 comm_c32_c15.symm) comm_c15_c35i
    have s3 : WB5Eq ((c15 ++ (c35 ++ c32 ++ c35i)) ++ c31 ++ c15i)
                    ((c35 ++ c32 ++ c35i) ++ (c15 ++ c31) ++ c15i) := by
      have := wb_r (c31 ++ c15i) comm_c15_block
      simpa [List.append_assoc] using this
    -- Replace c15 ++ c31 with c35i ++ c31 ++ c35 ++ c15, then cancel c15 ++ c15i!
    have s4 : WB5Eq ((c35 ++ c32 ++ c35i) ++ (c15 ++ c31) ++ c15i)
                    (c35 ++ c32 ++ c35i ++ c35i ++ c31 ++ c35) := by
      have a := wb_m (c35 ++ c32 ++ c35i) c15i slide_c15_c31
      have b := wb_l (c35 ++ c32 ++ c35i ++ c35i ++ c31 ++ c35) c15_inv_r
      exact a.trans (by simpa [List.append_assoc] using b)
    exact s1.trans (s2.trans (s3.trans s4))
  have hfinal : WB5Eq (c32i ++ c31i ++ c15 ++ c25i ++ c32 ++ c31 ++ c25 ++ c15i) W3 := by
    have := wb_l (c32i ++ c31i) hmid
    simpa [W3, List.append_assoc] using this
  exact toWB5_V1_step1.trans hfinal

-- Helper: W3 commutes with any element x that commutes with c31, c32, c35!
private theorem comm_W3_of {x : List WB5Gen}
    (h1 : WB5Eq (c31 ++ x) (x ++ c31))
    (h2 : WB5Eq (c32 ++ x) (x ++ c32))
    (h5 : WB5Eq (c35 ++ x) (x ++ c35)) :
    WB5Eq (W3 ++ x) (x ++ W3) := by
  have h1i : WB5Eq (c31i ++ x) (x ++ c31i) := wb_inv_comm_l c31_inv_l c31_inv_r h1
  have h2i : WB5Eq (c32i ++ x) (x ++ c32i) := wb_inv_comm_l c32_inv_l c32_inv_r h2
  have h5i : WB5Eq (c35i ++ x) (x ++ c35i) := wb_inv_comm_l c35_inv_l c35_inv_r h5
  exact wb_comm_append_l
    (wb_comm_append_l
      (wb_comm_append_l
        (wb_comm_append_l
          (wb_comm_append_l
            (wb_comm_append_l
              (wb_comm_append_l h2i h1i) h5) h2) h5i) h5i) h1) h5

-- W4 = r3 ++ W3 ++ r3
private theorem r3_conj_W3 : WB5Eq ([.r3] ++ W3 ++ [.r3]) W4 := by
  -- Helper: r3 ++ (a ++ b) ++ r3 = (r3 ++ a ++ r3) ++ (r3 ++ b ++ r3)
  have split : ∀ a b : List WB5Gen,
      WB5Eq ([.r3] ++ (a ++ b) ++ [.r3]) (([.r3] ++ a ++ [.r3]) ++ ([.r3] ++ b ++ [.r3])) := by
    intro a b
    have h := wb_m ([.r3] ++ a) (b ++ [.r3]) WB5Eq.inv_r3.symm
    simpa [List.append_assoc] using h
  have hr3_c35 : WB5Eq ([.r3] ++ c35 ++ [.r3]) c45 := by
    have s1 : WB5Eq ([.r3, .r3] ++ c45 ++ [.r3, .r3]) ([] ++ c45 ++ []) :=
      .congr (.congr .inv_r3 (.refl c45)) .inv_r3
    simpa [alpha3, List.append_assoc] using s1
  have hr3_c35i : WB5Eq ([.r3] ++ c35i ++ [.r3]) c45i := by
    have s1 : WB5Eq ([.r3, .r3] ++ c45i ++ [.r3, .r3]) ([] ++ c45i ++ []) :=
      .congr (.congr .inv_r3 (.refl c45i)) .inv_r3
    simpa [alpha3i, List.append_assoc] using s1
  -- Apply split 7 times!
  have s1 := split (c32i ++ c31i ++ c35 ++ c32 ++ c35i ++ c35i ++ c31) c35
  have s2 := split (c32i ++ c31i ++ c35 ++ c32 ++ c35i ++ c35i) c31
  have s3 := split (c32i ++ c31i ++ c35 ++ c32 ++ c35i) c35i
  have s4 := split (c32i ++ c31i ++ c35 ++ c32) c35i
  have s5 := split (c32i ++ c31i ++ c35) c32
  have s6 := split (c32i ++ c31i) c35
  have s7 := split c32i c31i
  have p1 : WB5Eq ([.r3] ++ (c32i ++ c31i) ++ [.r3]) (c42i ++ c41i) := s7
  have p2 : WB5Eq ([.r3] ++ (c32i ++ c31i ++ c35) ++ [.r3]) (c42i ++ c41i ++ c45) :=
    s6.trans (.congr p1 hr3_c35)
  have p3 : WB5Eq ([.r3] ++ (c32i ++ c31i ++ c35 ++ c32) ++ [.r3]) (c42i ++ c41i ++ c45 ++ c42) :=
    s5.trans (.congr p2 (.refl c42))
  have p4 : WB5Eq ([.r3] ++ (c32i ++ c31i ++ c35 ++ c32 ++ c35i) ++ [.r3])
                  (c42i ++ c41i ++ c45 ++ c42 ++ c45i) :=
    s4.trans (.congr p3 hr3_c35i)
  have p5 : WB5Eq ([.r3] ++ (c32i ++ c31i ++ c35 ++ c32 ++ c35i ++ c35i) ++ [.r3])
                  (c42i ++ c41i ++ c45 ++ c42 ++ c45i ++ c45i) :=
    s3.trans (.congr p4 hr3_c35i)
  have p6 : WB5Eq ([.r3] ++ (c32i ++ c31i ++ c35 ++ c32 ++ c35i ++ c35i ++ c31) ++ [.r3])
                  (c42i ++ c41i ++ c45 ++ c42 ++ c45i ++ c45i ++ c41) :=
    s2.trans (.congr p5 (.refl c41))
  exact s1.trans (.congr p6 hr3_c35)

-- W3 commutes with W4, c45, c45i!
private theorem comm_W3_c45 : WB5Eq (W3 ++ c45) (c45 ++ W3) :=
  comm_W3_of comm_c31_c45 comm_c32_c45 comm_c35_c45

private theorem comm_W3_c45i : WB5Eq (W3 ++ c45i) (c45i ++ W3) :=
  wb_inv_comm_r c45_inv_l c45_inv_r comm_W3_c45

private theorem comm_W3_c42 : WB5Eq (W3 ++ c42) (c42 ++ W3) :=
  comm_W3_of comm_c31_c42 comm_c32_c42 comm_c35_c42

private theorem comm_W3_c42i : WB5Eq (W3 ++ c42i) (c42i ++ W3) :=
  wb_inv_comm_r c42_inv_l c42_inv_r comm_W3_c42

private theorem comm_W3_c41 : WB5Eq (W3 ++ c41) (c41 ++ W3) :=
  comm_W3_of comm_c31_c41 comm_c32_c41 comm_c35_c41

private theorem comm_W3_c41i : WB5Eq (W3 ++ c41i) (c41i ++ W3) :=
  wb_inv_comm_r c41_inv_l c41_inv_r comm_W3_c41

private theorem comm_W3_W4 : WB5Eq (W3 ++ W4) (W4 ++ W3) :=
  wb_comm_append_r
    (wb_comm_append_r
      (wb_comm_append_r
        (wb_comm_append_r
          (wb_comm_append_r
            (wb_comm_append_r
              (wb_comm_append_r comm_W3_c42i comm_W3_c41i)
              comm_W3_c45)
            comm_W3_c42)
          comm_W3_c45i)
        comm_W3_c45i)
      comm_W3_c41)
    comm_W3_c45

-- Express toWB5 V2 as c45i ++ W4 ++ c45!
private theorem toWB5_V2_eq : WB5Eq (toWB5 V2) (c45i ++ W4 ++ c45) := by
  have e0 : toWB5 V2 = (c35 ++ c45i ++ [.r3]) ++ toWB5 V1 ++ (c35 ++ c45i ++ [.r3]) := by
    simp [toWB5, V2, toWB5Gen, List.append_assoc]
  rw [e0]
  -- Replace toWB5 V1 with W3
  have s1 : WB5Eq ((c35 ++ c45i ++ [.r3]) ++ toWB5 V1 ++ (c35 ++ c45i ++ [.r3]))
                  ((c35 ++ c45i) ++ ([.r3] ++ W3 ++ [.r3]) ++ ([.r3] ++ c35 ++ c45i ++ [.r3])) := by
    have a := wb_m (c35 ++ c45i ++ [.r3]) (c35 ++ c45i ++ [.r3]) toWB5_V1_eq_W3
    have b := wb_m (c35 ++ c45i ++ [.r3] ++ W3) (c35 ++ c45i ++ [.r3]) WB5Eq.inv_r3.symm
    simpa [List.append_assoc] using a.trans (by simpa [List.append_assoc] using b)
  -- Replace [.r3] ++ W3 ++ [.r3] with W4, and [.r3] ++ c35 ++ c45i ++ [.r3] with c45 ++ c35i!
  have r3_c35c45i : WB5Eq ([.r3] ++ c35 ++ c45i ++ [.r3]) (c45 ++ c35i) := by
    have a : WB5Eq ([.r3] ++ c35 ++ c45i ++ [.r3]) (([.r3] ++ c35 ++ [.r3]) ++ c35i) := by
      have h := wb_m ([.r3] ++ c35) (c45i ++ [.r3]) WB5Eq.inv_r3.symm
      simpa [alpha3i, List.append_assoc] using h
    have b : WB5Eq ([.r3] ++ c35 ++ [.r3]) c45 := by
      have s : WB5Eq ([.r3, .r3] ++ c45 ++ [.r3, .r3]) ([] ++ c45 ++ []) :=
        .congr (.congr .inv_r3 (.refl c45)) .inv_r3
      simpa [alpha3, List.append_assoc] using s
    exact a.trans (wb_r c35i b)
  have s2 : WB5Eq ((c35 ++ c45i) ++ ([.r3] ++ W3 ++ [.r3]) ++ ([.r3] ++ c35 ++ c45i ++ [.r3]))
                  (c35 ++ (c45i ++ W4 ++ c45) ++ c35i) := by
    have := wb_l (c35 ++ c45i) (.congr r3_conj_W3 r3_c35c45i)
    simpa [List.append_assoc] using this
  -- Now c35 commutes with c45i, W4, and c45!
  have comm_c35_c45i : WB5Eq (c35 ++ c45i) (c45i ++ c35) :=
    wb_inv_comm_r c45_inv_l c45_inv_r comm_c35_c45
  have comm_c35_c42i : WB5Eq (c35 ++ c42i) (c42i ++ c35) :=
    wb_inv_comm_r c42_inv_l c42_inv_r comm_c35_c42
  have comm_c35_c41i : WB5Eq (c35 ++ c41i) (c41i ++ c35) :=
    wb_inv_comm_r c41_inv_l c41_inv_r comm_c35_c41
  have comm_c35_W4 : WB5Eq (c35 ++ W4) (W4 ++ c35) :=
    wb_comm_append_r
      (wb_comm_append_r
        (wb_comm_append_r
          (wb_comm_append_r
            (wb_comm_append_r
              (wb_comm_append_r
                (wb_comm_append_r comm_c35_c42i comm_c35_c41i)
                comm_c35_c45)
              comm_c35_c42)
            comm_c35_c45i)
          comm_c35_c45i)
        comm_c35_c41)
      comm_c35_c45
  have comm_c35_block : WB5Eq (c35 ++ (c45i ++ W4 ++ c45)) ((c45i ++ W4 ++ c45) ++ c35) :=
    wb_comm_append_r (wb_comm_append_r comm_c35_c45i comm_c35_W4) comm_c35_c45
  have s3 : WB5Eq (c35 ++ (c45i ++ W4 ++ c45) ++ c35i) (c45i ++ W4 ++ c45) := by
    have a := wb_r c35i comm_c35_block
    have b := wb_l (c45i ++ W4 ++ c45) c35_inv_r
    exact a.trans (by simpa [List.append_assoc] using b)
  exact s1.trans (s2.trans s3)

/-- Main algebraic theorem for WB_5: toWB5(beta_v) and toWB5(beta_v') are equal
    directly in the presented welded braid group WB_5. -/
theorem toWB5_beta_v_eq_toWB5_beta_v' : WB5Eq (toWB5 beta_v) (toWB5 beta_v') := by
  have comm_W3_V2 : WB5Eq (W3 ++ (c45i ++ W4 ++ c45)) ((c45i ++ W4 ++ c45) ++ W3) :=
    wb_comm_append_r (wb_comm_append_r comm_W3_c45i comm_W3_W4) comm_W3_c45
  have h12 : WB5Eq (toWB5 V1 ++ toWB5 V2) (toWB5 V2 ++ toWB5 V1) :=
    (WB5Eq.congr toWB5_V1_eq_W3 toWB5_V2_eq).trans
      (comm_W3_V2.trans (WB5Eq.congr toWB5_V2_eq.symm toWB5_V1_eq_W3.symm))
  have e1 : toWB5 beta_v = (toWB5 V1 ++ toWB5 V2) ++ toWB5 gamma4 := by
    simp [toWB5, beta_v, List.flatMap_append]
  have e2 : toWB5 beta_v' = (toWB5 V2 ++ toWB5 V1) ++ toWB5 gamma4 := by
    simp [toWB5, beta_v', List.flatMap_append]
  rw [e1, e2]
  exact wb_r (toWB5 gamma4) h12

-- ============================================================================
-- Section 3: Abstract Virtual Link Diagrams, Reidemeister Moves, and
--            Normalized Kauffman Bracket mod 13 (at A = 2 in Z/13Z)
-- ============================================================================

abbrev Z13 := Fin 13

def zAdd (a b : Z13) : Z13 := ⟨(a.val + b.val) % 13, Nat.mod_lt _ (by decide)⟩
def zMul (a b : Z13) : Z13 := ⟨(a.val * b.val) % 13, Nat.mod_lt _ (by decide)⟩

private theorem zAdd_comm (a b : Z13) : zAdd a b = zAdd b a := by
  apply Fin.ext; simp [zAdd, Nat.add_comm]

private theorem zAdd_assoc (a b c : Z13) : zAdd (zAdd a b) c = zAdd a (zAdd b c) := by
  apply Fin.ext; simp only [zAdd]
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, Nat.add_mod,
      Nat.mod_eq_of_lt a.isLt]

private theorem zAdd_zero (a : Z13) : zAdd a 0 = a := by
  apply Fin.ext; simp [zAdd, Nat.mod_eq_of_lt a.isLt]

private theorem zZero_add (a : Z13) : zAdd 0 a = a := by
  rw [zAdd_comm, zAdd_zero]

private theorem zMul_comm (a b : Z13) : zMul a b = zMul b a := by
  apply Fin.ext; simp [zMul, Nat.mul_comm]

private theorem zMul_assoc (a b c : Z13) : zMul (zMul a b) c = zMul a (zMul b c) := by
  apply Fin.ext; simp only [zMul]
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc, Nat.mul_mod,
      Nat.mod_eq_of_lt a.isLt]

private theorem zMul_one (a : Z13) : zMul a 1 = a := by
  apply Fin.ext; simp [zMul, Nat.mod_eq_of_lt a.isLt]

private theorem zOne_mul (a : Z13) : zMul 1 a = a := by
  rw [zMul_comm, zMul_one]

private theorem zZero_mul (a : Z13) : zMul 0 a = 0 := by
  apply Fin.ext; simp [zMul]

private theorem zLeft_distrib (a b c : Z13) : zMul a (zAdd b c) = zAdd (zMul a b) (zMul a c) := by
  apply Fin.ext
  simp only [zMul, zAdd]
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_add, Nat.add_mod]

private theorem zRight_distrib (a b c : Z13) : zMul (zAdd a b) c = zAdd (zMul a c) (zMul b c) := by
  rw [zMul_comm, zLeft_distrib, zMul_comm c a, zMul_comm c b]

/-- Kauffman bracket constants at A = 2 in Z/13Z:
    A = 2, A^{-1} = 7, d = -A^2 - A^{-2} = -4 - 10 = 12 (= -1),
    (-A^3) = -8 = 5, (-A^3)^{-1} = 8. -/
def A13 : Z13 := 2
def Ainv13 : Z13 := 7
def d13 : Z13 := 12
def negA3 : Z13 := 5
def negAinv3 : Z13 := 8

def dPow (k : Nat) : Z13 := if k % 2 = 0 then 1 else 12

private theorem dPow_zero : dPow 0 = 1 := rfl
private theorem dPow_one : dPow 1 = 12 := rfl

private theorem dPow_add (a b : Nat) : dPow (a + b) = zMul (dPow a) (dPow b) := by
  unfold dPow
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    simp [ha, hb, Nat.add_mod] <;> decide

-- ----------------------------------------------------------------------------
-- Involution pairings and edge contraction
-- ----------------------------------------------------------------------------

/-- `ext` is a fixed-point-free involution on the set of ports satisfying `P`. -/
def IsInvOn (ext : Nat → Nat) (P : Nat → Prop) : Prop :=
  ∀ x, P x → ext (ext x) = x ∧ ext x ≠ x ∧ P (ext x)

def splice (ext : Nat → Nat) (a b : Nat) : Nat → Nat :=
  fun x =>
    if x = ext a then ext b
    else if x = ext b then ext a
    else ext x

def contract1 (ext : Nat → Nat) (a b : Nat) : Nat × (Nat → Nat) :=
  if ext a = b then (1, ext) else (0, splice ext a b)

def contractList (ext : Nat → Nat) : List (Nat × Nat) → Nat × (Nat → Nat)
  | [] => (0, ext)
  | (a, b) :: rest =>
    let r1 := contract1 ext a b
    let r2 := contractList r1.2 rest
    (r1.1 + r2.1, r2.2)

private theorem isInvOn_inj {ext : Nat → Nat} {P : Nat → Prop} (hinv : IsInvOn ext P)
    {x y : Nat} (hx : P x) (hy : P y) (heq : ext x = ext y) : x = y := by
  have := congrArg ext heq
  rw [(hinv x hx).1, (hinv y hy).1] at this
  exact this

private theorem contract1_symm {ext : Nat → Nat} {P : Nat → Prop} (hinv : IsInvOn ext P)
    {a b : Nat} (ha : P a) (hb : P b) :
    contract1 ext a b = contract1 ext b a := by
  unfold contract1
  have hab : ext a = b ↔ ext b = a := by
    constructor
    · intro h; rw [← h, (hinv a ha).1]
    · intro h; rw [← h, (hinv b hb).1]
  by_cases h : ext a = b
  · have h' : ext b = a := hab.mp h
    simp [h, h']
  · have h' : ext b ≠ a := fun h' => h (hab.mpr h')
    simp only [h, h', ite_false, Prod.mk.injEq, true_and]
    funext x
    unfold splice
    by_cases hx1 : x = ext a
    · by_cases hx2 : x = ext b
      · rw [hx1] at hx2
        have : a = b := isInvOn_inj hinv ha hb hx2
        subst this; simp [hx1]
      · simp [hx1, show ext a ≠ ext b from fun heq => hx2 (hx1.trans heq)]
    · by_cases hx2 : x = ext b
      · simp [hx2]
      · simp [hx1, hx2]

private theorem contract1_preserves_inv {ext : Nat → Nat} {P : Nat → Prop}
    (hinv : IsInvOn ext P) {a b : Nat} (ha : P a) (hb : P b) (hab : a ≠ b) :
    IsInvOn (contract1 ext a b).2 (fun x => P x ∧ x ≠ a ∧ x ≠ b) := by
  unfold contract1
  by_cases hloop : ext a = b
  · simp only [hloop, ite_true]
    intro x ⟨hx, hxa, hxb⟩
    have ⟨h1, h2, h3⟩ := hinv x hx
    refine ⟨h1, h2, h3, ?_, ?_⟩
    · intro heq; rw [heq] at h1; rw [hloop] at h1; exact hxb h1.symm
    · intro heq; have hba : ext b = a := by rw [← hloop, (hinv a ha).1]
      rw [heq, hba] at h1; exact hxa h1.symm
  · simp only [hloop, ite_false]
    have hba : ext b ≠ a := fun h => hloop (by rw [← h, (hinv b hb).1])
    have hea_ne_a : ext a ≠ a := (hinv a ha).2.1
    have heb_ne_b : ext b ≠ b := (hinv b hb).2.1
    have hea_ne_eb : ext a ≠ ext b := fun h => hab (isInvOn_inj hinv ha hb h)
    have hpa : P (ext a) := (hinv a ha).2.2
    have hpb : P (ext b) := (hinv b hb).2.2
    intro x ⟨hx, hxa, hxb⟩
    unfold splice
    by_cases h1 : x = ext a
    · subst h1
      simp only [ite_true, hea_ne_eb.symm, ite_false]
      exact ⟨trivial, hea_ne_eb.symm, hpb, hba, heb_ne_b⟩
    · by_cases h2 : x = ext b
      · subst h2
        simp only [h1, ite_false, ite_true]
        exact ⟨trivial, hea_ne_eb, hpa, hea_ne_a, hloop⟩
      · simp only [h1, h2, ite_false]
        have ⟨hi1, hi2, hi3⟩ := hinv x hx
        have hex_ne_a : ext x ≠ a := fun h => h1 (by rw [← h, hi1])
        have hex_ne_b : ext x ≠ b := fun h => h2 (by rw [← h, hi1])
        have hex_ne_ea : ext x ≠ ext a := fun h => hxa (isInvOn_inj hinv hx ha h)
        have hex_ne_eb : ext x ≠ ext b := fun h => hxb (isInvOn_inj hinv hx hb h)
        simp only [hex_ne_ea, hex_ne_eb, ite_false]
        exact ⟨hi1, hi2, hi3, hex_ne_a, hex_ne_b⟩

/-- Two functions agree on a predicate P. -/
def AgreesOn (f g : Nat → Nat) (P : Nat → Prop) : Prop :=
  ∀ x, P x → f x = g x

private theorem contract1_congr {ext₁ ext₂ : Nat → Nat} {P : Nat → Prop}
    (hag : AgreesOn ext₁ ext₂ P)
    {a b : Nat} (ha : P a) (hb : P b) :
    (contract1 ext₁ a b).1 = (contract1 ext₂ a b).1 ∧
    AgreesOn (contract1 ext₁ a b).2 (contract1 ext₂ a b).2 (fun x => P x ∧ x ≠ a ∧ x ≠ b) := by
  have hea : ext₁ a = ext₂ a := hag a ha
  have heb : ext₁ b = ext₂ b := hag b hb
  unfold contract1
  rw [hea]
  by_cases hloop : ext₂ a = b
  · simp only [hloop, ite_true, true_and]
    intro x ⟨hx, _, _⟩; exact hag x hx
  · simp only [hloop, ite_false, true_and]
    intro x ⟨hx, _, _⟩
    unfold splice
    rw [hea, heb, hag x hx]

/-- Bridge contraction lemma: if ext b = c (and a, b, c, d are 4 distinct ports in P),
    then contracting (a, b) followed by (c, d) gives the EXACT same loop count and
    the exact same residual involution on P \ {a, b, c, d} as contracting (a, d)! -/
private theorem contract1_bridge {ext : Nat → Nat} {P : Nat → Prop}
    (hinv : IsInvOn ext P) {a b c d : Nat}
    (ha : P a) (hb : P b) (hc : P c) (hd : P d)
    (hab : a ≠ b) (hac : a ≠ c) (_had : a ≠ d) (_hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hlink : ext b = c) :
    let r1 := contract1 ext a b
    let r2 := contract1 r1.2 c d
    let r0 := contract1 ext a d
    r1.1 + r2.1 = r0.1 ∧
    AgreesOn r2.2 r0.2 (fun x => P x ∧ x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d) := by
  have hcb : ext c = b := by rw [← hlink, (hinv b hb).1]
  have hea_ne_b : ext a ≠ b := fun h => hac (isInvOn_inj hinv ha hc (h.trans hcb.symm))
  have hea_ne_c : ext a ≠ c := fun h => hab (isInvOn_inj hinv ha hb (h.trans hlink.symm))
  have hea_ne_a : ext a ≠ a := (hinv a ha).2.1
  have hed_ne_b : ext d ≠ b := fun h => hcd (isInvOn_inj hinv hc hd (hcb.trans h.symm))
  have hed_ne_c : ext d ≠ c := fun h => hbd (isInvOn_inj hinv hb hd (hlink.trans h.symm))
  have hed_ne_d : ext d ≠ d := (hinv d hd).2.1
  -- Step 1: contract1 ext a b = (0, splice ext a b)
  -- Note splice ext a b c = ext a (since c = ext b and c ≠ ext a)
  -- Note splice ext a b d = ext d (if d ≠ ext a) or c (if d = ext a)
  dsimp only
  simp only [contract1, hea_ne_b, ite_false, Nat.zero_add]
  have hsc : splice ext a b c = ext a := by
    unfold splice
    simp [hea_ne_c.symm, hlink]
  by_cases hloop : ext a = d
  · simp only [hsc, hloop, ite_true, true_and]
    intro x ⟨hx, hxa, hxb, hxc, hxd⟩
    unfold splice
    have h1 : x ≠ ext a := by rw [hloop]; exact hxd
    have h2 : x ≠ ext b := by rw [hlink]; exact hxc
    simp [h1, h2]
  · simp only [hsc, hloop, ite_false, true_and]
    have hsd : splice ext a b d = ext d := by
      unfold splice
      have h1 : d ≠ ext a := fun h => hloop h.symm
      have h2 : d ≠ ext b := by rw [hlink]; exact hcd.symm
      simp [h1, h2]
    intro x ⟨hx, hxa, hxb, hxc, hxd⟩
    change (if x = splice ext a b c then splice ext a b d
            else if x = splice ext a b d then splice ext a b c
            else splice ext a b x) =
           (if x = ext a then ext d else if x = ext d then ext a else ext x)
    rw [hsc, hsd]
    have hx_ne_eb : x ≠ ext b := by rw [hlink]; exact hxc
    by_cases h1 : x = ext a
    · simp [h1]
    · by_cases h2 : x = ext d
      · simp [h2]
      · simp only [splice, h1, h2, hx_ne_eb, ite_false]

/-- Disjoint contraction commutativity: contracting (a, b) then (c, d) gives the
    exact same loop count and residual involution on P \ {a, b, c, d} as
    contracting (c, d) then (a, b). -/
private theorem contract1_comm {ext : Nat → Nat} {P : Nat → Prop}
    (hinv : IsInvOn ext P) {a b c d : Nat}
    (ha : P a) (hb : P b) (hc : P c) (hd : P d)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    let r1 := contract1 ext a b
    let r2 := contract1 r1.2 c d
    let s1 := contract1 ext c d
    let s2 := contract1 s1.2 a b
    r1.1 + r2.1 = s1.1 + s2.1 ∧
    AgreesOn r2.2 s2.2 (fun x => P x ∧ x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d) := by
  dsimp only
  -- Case 1: ext a = b
  by_cases h_ab : ext a = b
  · simp only [contract1, h_ab, ite_true]
    by_cases h_cd : ext c = d
    · simp only [h_cd, h_ab, ite_true, true_and]
      intro x _; rfl
    · simp only [h_cd, ite_false]
      have h_sa : splice ext c d a = b := by
        unfold splice
        have hba : ext b = a := by rw [← h_ab, (hinv a ha).1]
        have h1 : a ≠ ext c := fun h => hbc (isInvOn_inj hinv hb hc (hba.trans h))
        have h2 : a ≠ ext d := fun h => hbd (isInvOn_inj hinv hb hd (hba.trans h))
        simp [h1, h2, h_ab]
      simp only [h_sa, ite_true, Nat.add_comm, true_and]
      intro x _; rfl
  -- Case 2: ext c = d
  by_cases h_cd : ext c = d
  · simp only [contract1, h_ab, h_cd, ite_true, ite_false]
    have h_sc : splice ext a b c = d := by
      unfold splice
      have hdc : ext d = c := by rw [← h_cd, (hinv c hc).1]
      have h1 : c ≠ ext a := fun h => had (isInvOn_inj hinv ha hd (h.symm.trans hdc.symm))
      have h2 : c ≠ ext b := fun h => hbd (isInvOn_inj hinv hb hd (h.symm.trans hdc.symm))
      simp [h1, h2, h_cd]
    simp only [h_sc, ite_true, Nat.add_comm, true_and]
    intro x _; rfl
  -- Case 3: ext b = c (bridge!)
  by_cases h_bc : ext b = c
  · have hbr1 := contract1_bridge hinv ha hb hc hd hab hac had hbc hbd hcd h_bc
    have hcb : ext c = b := by rw [← h_bc, (hinv b hb).1]
    have hbr2 := contract1_bridge hinv hd hc hb ha hcd.symm hbd.symm had.symm hbc.symm hac.symm hab.symm hcb
    have hsym_cd := contract1_symm hinv hc hd
    have hsym_ad := contract1_symm hinv ha hd
    have hinv_cd := contract1_preserves_inv hinv hc hd hcd
    have hsym_ab := contract1_symm hinv_cd ⟨ha, hac, had⟩ ⟨hb, hbc, hbd⟩
    dsimp only at hbr1 hbr2
    rw [hsym_cd.symm] at hbr2
    rw [hsym_ab.symm] at hbr2
    rw [hsym_ad.symm] at hbr2
    exact ⟨hbr1.1.trans hbr2.1.symm, fun x hx =>
      (hbr1.2 x hx).trans (hbr2.2 x ⟨hx.1, hx.2.2.2.2, hx.2.2.2.1, hx.2.2.1, hx.2.1⟩).symm⟩
  -- Case 4: ext b = d (bridge with c <-> d!)
  by_cases h_bd : ext b = d
  · have hbr1 := contract1_bridge hinv ha hb hd hc hab had hac hbd hbc hcd.symm h_bd
    have hdb : ext d = b := by rw [← h_bd, (hinv b hb).1]
    have hbr2 := contract1_bridge hinv hc hd hb ha hcd hbc.symm hac.symm hbd.symm had.symm hab.symm hdb
    have hinv_ab := contract1_preserves_inv hinv ha hb hab
    have hsym_cd := contract1_symm hinv_ab ⟨hc, hac.symm, hbc.symm⟩ ⟨hd, had.symm, hbd.symm⟩
    have hinv_cd := contract1_preserves_inv hinv hc hd hcd
    have hsym_ab := contract1_symm hinv_cd ⟨ha, hac, had⟩ ⟨hb, hbc, hbd⟩
    have hsym_ac := contract1_symm hinv ha hc
    dsimp only at hbr1 hbr2
    rw [hsym_cd.symm] at hbr1
    rw [hsym_ab.symm] at hbr2
    rw [hsym_ac.symm] at hbr2
    exact ⟨hbr1.1.trans hbr2.1.symm, fun x hx =>
      (hbr1.2 x ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.2, hx.2.2.2.1⟩).trans
        (hbr2.2 x ⟨hx.1, hx.2.2.2.1, hx.2.2.2.2, hx.2.2.1, hx.2.1⟩).symm⟩
  -- Case 5: ext a = c (bridge with a <-> b!)
  by_cases h_ac : ext a = c
  · have hbr1 := contract1_bridge hinv hb ha hc hd hab.symm hbc hbd hac had hcd h_ac
    have hca : ext c = a := by rw [← h_ac, (hinv a ha).1]
    have hbr2 := contract1_bridge hinv hd hc ha hb hcd.symm had.symm hbd.symm hac.symm hbc.symm hab hca
    have hsym_ab := contract1_symm hinv ha hb
    have hsym_cd := contract1_symm hinv hc hd
    have hsym_bd := contract1_symm hinv hb hd
    dsimp only at hbr1 hbr2
    rw [hsym_ab.symm] at hbr1
    rw [hsym_cd.symm] at hbr2
    rw [hsym_bd.symm] at hbr2
    exact ⟨hbr1.1.trans hbr2.1.symm, fun x hx =>
      (hbr1.2 x ⟨hx.1, hx.2.2.1, hx.2.1, hx.2.2.2.1, hx.2.2.2.2⟩).trans
        (hbr2.2 x ⟨hx.1, hx.2.2.2.2, hx.2.2.2.1, hx.2.1, hx.2.2.1⟩).symm⟩
  -- Case 6: ext a = d (bridge with a <-> b, c <-> d!)
  by_cases h_ad : ext a = d
  · have hbr1 := contract1_bridge hinv hb ha hd hc hab.symm hbd hbc had hac hcd.symm h_ad
    have hda : ext d = a := by rw [← h_ad, (hinv a ha).1]
    have hbr2 := contract1_bridge hinv hc hd ha hb hcd hac.symm hbc.symm had.symm hbd.symm hab hda
    have hsym_ab := contract1_symm hinv ha hb
    have hinv_ab := contract1_preserves_inv hinv ha hb hab
    have hsym_cd := contract1_symm hinv_ab ⟨hc, hac.symm, hbc.symm⟩ ⟨hd, had.symm, hbd.symm⟩
    have hsym_bc := contract1_symm hinv hb hc
    dsimp only at hbr1 hbr2
    rw [hsym_ab.symm] at hbr1
    rw [hsym_cd.symm] at hbr1
    rw [hsym_bc.symm] at hbr2
    exact ⟨hbr1.1.trans hbr2.1.symm, fun x hx =>
      (hbr1.2 x ⟨hx.1, hx.2.2.1, hx.2.1, hx.2.2.2.2, hx.2.2.2.1⟩).trans
        (hbr2.2 x ⟨hx.1, hx.2.2.2.1, hx.2.2.2.2, hx.2.1, hx.2.2.1⟩).symm⟩
  -- Case 7: Completely disjoint!
  · have hea_ne_c : ext a ≠ c := h_ac
    have hea_ne_d : ext a ≠ d := h_ad
    have heb_ne_c : ext b ≠ c := h_bc
    have heb_ne_d : ext b ≠ d := h_bd
    have hec_ne_a : ext c ≠ a := fun h => h_ac (by rw [← h, (hinv c hc).1])
    have hec_ne_b : ext c ≠ b := fun h => h_bc (by rw [← h, (hinv c hc).1])
    have hed_ne_a : ext d ≠ a := fun h => h_ad (by rw [← h, (hinv d hd).1])
    have hed_ne_b : ext d ≠ b := fun h => h_bd (by rw [← h, (hinv d hd).1])
    have hea_ne_ec : ext a ≠ ext c := fun h => hac (isInvOn_inj hinv ha hc h)
    have hea_ne_ed : ext a ≠ ext d := fun h => had (isInvOn_inj hinv ha hd h)
    have heb_ne_ec : ext b ≠ ext c := fun h => hbc (isInvOn_inj hinv hb hc h)
    have heb_ne_ed : ext b ≠ ext d := fun h => hbd (isInvOn_inj hinv hb hd h)
    have h_sc : splice ext a b c = ext c := by
      unfold splice; simp [hea_ne_c.symm, heb_ne_c.symm]
    have h_sd : splice ext a b d = ext d := by
      unfold splice; simp [hea_ne_d.symm, heb_ne_d.symm]
    have h_sa : splice ext c d a = ext a := by
      unfold splice; simp [hec_ne_a.symm, hed_ne_a.symm]
    have h_sb : splice ext c d b = ext b := by
      unfold splice; simp [hec_ne_b.symm, hed_ne_b.symm]
    simp only [contract1, h_ab, h_cd, h_sc, h_sa, ite_false, true_and]
    intro x _
    change (if x = splice ext a b c then splice ext a b d
            else if x = splice ext a b d then splice ext a b c
            else splice ext a b x) =
           (if x = splice ext c d a then splice ext c d b
            else if x = splice ext c d b then splice ext c d a
            else splice ext c d x)
    rw [h_sc, h_sd, h_sa, h_sb]
    by_cases h1 : x = ext c
    · simp [h1, splice, hea_ne_ec.symm, heb_ne_ec.symm]
    · by_cases h2 : x = ext d
      · simp [h2, splice, hea_ne_ed.symm, heb_ne_ed.symm]
      · by_cases h3 : x = ext a
        · simp [h3, splice, hea_ne_ec, hea_ne_ed]
        · by_cases h4 : x = ext b
          · simp [h4, splice, heb_ne_ec, heb_ne_ed]
          · simp only [splice, h1, h2, h3, h4, ite_false]

-- ----------------------------------------------------------------------------
-- Abstract virtual link diagrams, Reidemeister moves, and kauffman13
-- ----------------------------------------------------------------------------

/-- A classical crossing with sign (true = positive, false = negative) and 4 ports. -/
structure Crossing where
  sign : Bool
  tl : Nat
  tr : Nat
  bl : Nat
  br : Nat
  deriving DecidableEq, Repr

def Crossing.ports (c : Crossing) : List Nat :=
  [c.tl, c.tr, c.bl, c.br]

def Crossing.smoothEdges (c : Crossing) (isA : Bool) : List (Nat × Nat) :=
  if c.sign == isA then [(c.tl, c.bl), (c.tr, c.br)]
  else [(c.tl, c.tr), (c.bl, c.br)]

def allPorts (cs : List Crossing) : List Nat :=
  cs.flatMap Crossing.ports

/-- An abstract virtual link diagram (encoding a virtual link diagram modulo
    detour moves VR1, VR2, VR3, Mixed): a finite list of signed classical
    crossings with pairwise distinct ports, a fixed-point-free external pairing
    involution on those ports, and a count of crossingless free loops. -/
structure VDiagram where
  crossings : List Crossing
  ext : Nat → Nat
  freeLoops : Nat
  ports_nodup : (allPorts crossings).Nodup
  ext_inv : IsInvOn ext (fun x => x ∈ allPorts crossings)

def bracketSum (ext : Nat → Nat) : List Crossing → Z13
  | [] => 1
  | c :: cs =>
    let rA := contractList ext (c.smoothEdges true)
    let rB := contractList ext (c.smoothEdges false)
    zAdd (zMul (zMul A13 (dPow rA.1)) (bracketSum rA.2 cs))
         (zMul (zMul Ainv13 (dPow rB.1)) (bracketSum rB.2 cs))

def writheFactor : List Crossing → Z13
  | [] => 1
  | c :: cs => zMul (if c.sign then negAinv3 else negA3) (writheFactor cs)

/-- Normalized Kauffman bracket evaluated at A = 2 in Z/13Z:
    V(D) = (-A^3)^{-w(D)} * <D> mod 13, normalized so V(unknot) = 1. -/
def kauffman13 (D : VDiagram) : Z13 :=
  zMul 12 (zMul (writheFactor D.crossings) (zMul (dPow D.freeLoops) (bracketSum D.ext D.crossings)))

-- Helper: contracting two edges (a, b) and (c, d)
private theorem contractList_two (ext : Nat → Nat) (a b c d : Nat) :
    contractList ext [(a, b), (c, d)] =
    let r1 := contract1 ext a b
    let r2 := contract1 r1.2 c d
    (r1.1 + r2.1, r2.2) := by
  simp [contractList]

private theorem contract2_congr {ext₁ ext₂ : Nat → Nat} {P : Nat → Prop}
    (hag : AgreesOn ext₁ ext₂ P) {a b c d : Nat}
    (ha : P a) (hb : P b) (hc : P c) (hd : P d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    (contractList ext₁ [(a, b), (c, d)]).1 = (contractList ext₂ [(a, b), (c, d)]).1 ∧
    AgreesOn (contractList ext₁ [(a, b), (c, d)]).2 (contractList ext₂ [(a, b), (c, d)]).2
      (fun x => P x ∧ x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d) := by
  have h1 := contract1_congr hag ha hb
  have h2 := contract1_congr h1.2 ⟨hc, hac.symm, hbc.symm⟩ ⟨hd, had.symm, hbd.symm⟩
  simp only [contractList, Nat.add_zero]
  refine ⟨by rw [h1.1, h2.1], fun x hx => h2.2 x ⟨⟨hx.1, hx.2.1, hx.2.2.1⟩, hx.2.2.2.1, hx.2.2.2.2⟩⟩

private theorem contract2_preserves_inv {ext : Nat → Nat} {P : Nat → Prop}
    (hinv : IsInvOn ext P) {a b c d : Nat}
    (ha : P a) (hb : P b) (hc : P c) (hd : P d)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    IsInvOn (contractList ext [(a, b), (c, d)]).2
      (fun x => P x ∧ x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d) := by
  have h1 := contract1_preserves_inv hinv ha hb hab
  have h2 := contract1_preserves_inv h1 ⟨hc, hac.symm, hbc.symm⟩ ⟨hd, had.symm, hbd.symm⟩ hcd
  simp only [contractList]
  intro x hx
  have ⟨i1, i2, ⟨⟨i3, i4, i5⟩, i6, i7⟩⟩ := h2 x ⟨⟨hx.1, hx.2.1, hx.2.2.1⟩, hx.2.2.2.1, hx.2.2.2.2⟩
  exact ⟨i1, i2, i3, i4, i5, i6, i7⟩

private theorem bracketSum_congr {ext₁ ext₂ : Nat → Nat} {cs : List Crossing}
    (hnd : (allPorts cs).Nodup)
    (hag : AgreesOn ext₁ ext₂ (fun x => x ∈ allPorts cs)) :
    bracketSum ext₁ cs = bracketSum ext₂ cs := by
  induction cs generalizing ext₁ ext₂ with
  | nil => rfl
  | cons c rest ih =>
    simp only [allPorts, List.flatMap_cons, Crossing.ports, List.cons_append, List.nil_append] at hnd hag
    rw [List.nodup_cons] at hnd
    have ⟨h_tl, hnd1⟩ := hnd
    rw [List.nodup_cons] at hnd1
    have ⟨h_tr, hnd2⟩ := hnd1
    rw [List.nodup_cons] at hnd2
    have ⟨h_bl, hnd3⟩ := hnd2
    rw [List.nodup_cons] at hnd3
    have ⟨h_br, hnd_rest⟩ := hnd3
    have h_ne : c.tl ≠ c.tr ∧ c.tl ≠ c.bl ∧ c.tl ≠ c.br ∧
                c.tr ≠ c.bl ∧ c.tr ≠ c.br ∧ c.bl ≠ c.br := by
      simp only [List.mem_cons, not_or] at h_tl h_tr h_bl h_br
      exact ⟨h_tl.1, h_tl.2.1, h_tl.2.2.1, h_tr.1, h_tr.2.1, h_bl.1⟩
    have hnot_mem : ∀ x, x ∈ allPorts rest → x ≠ c.tl ∧ x ≠ c.tr ∧ x ≠ c.bl ∧ x ≠ c.br := by
      intro x hx
      simp only [List.mem_cons, not_or] at h_tl h_tr h_bl h_br
      refine ⟨fun h => h_tl.2.2.2 (h ▸ hx), fun h => h_tr.2.2 (h ▸ hx),
              fun h => h_bl.2 (h ▸ hx), fun h => h_br (h ▸ hx)⟩
    have hmem : ∀ b,
        (contractList ext₁ (c.smoothEdges b)).1 = (contractList ext₂ (c.smoothEdges b)).1 ∧
        AgreesOn (contractList ext₁ (c.smoothEdges b)).2 (contractList ext₂ (c.smoothEdges b)).2
          (fun x => x ∈ allPorts rest) := by
      intro b
      unfold Crossing.smoothEdges
      split
      · have hc := contract2_congr hag
          (by simp) (by simp) (by simp) (by simp)
          h_ne.1 h_ne.2.2.1 h_ne.2.2.2.1.symm h_ne.2.2.2.2.2
        refine ⟨hc.1, fun x hx => hc.2 x ⟨?_, (hnot_mem x hx).1, (hnot_mem x hx).2.2.1,
                                             (hnot_mem x hx).2.1, (hnot_mem x hx).2.2.2⟩⟩
        simp only [List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr hx)))
      · have hc := contract2_congr hag
          (by simp) (by simp) (by simp) (by simp)
          h_ne.2.1 h_ne.2.2.1 h_ne.2.2.2.1 h_ne.2.2.2.2.1
        refine ⟨hc.1, fun x hx => hc.2 x ⟨?_, (hnot_mem x hx).1, (hnot_mem x hx).2.1,
                                             (hnot_mem x hx).2.2.1, (hnot_mem x hx).2.2.2⟩⟩
        simp only [List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr hx)))
    have hA := hmem true
    have hB := hmem false
    simp only [bracketSum]
    rw [hA.1, hB.1, ih hnd_rest hA.2, ih hnd_rest hB.2]

-- Pure Init helper: Nodup of a list implies distinct elements at distinct indices
private theorem nodup_getElem_ne {l : List Nat} (hnd : l.Nodup) {i j : Nat}
    (hi : i < l.length) (hj : j < l.length) (hij : i ≠ j) : l[i] ≠ l[j] := by
  induction l generalizing i j with
  | nil => exact absurd hi (Nat.not_lt_zero _)
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hij
      | succ j' =>
        intro heq
        have hmem : rest[j']'(Nat.lt_of_succ_lt_succ hj) ∈ rest := List.getElem_mem _
        change a = rest[j']'(Nat.lt_of_succ_lt_succ hj) at heq
        rw [heq] at hnd
        exact hnd.1 hmem
    | succ i' =>
      cases j with
      | zero =>
        intro heq
        have hmem : rest[i']'(Nat.lt_of_succ_lt_succ hi) ∈ rest := List.getElem_mem _
        change rest[i']'(Nat.lt_of_succ_lt_succ hi) = a at heq
        rw [← heq] at hnd
        exact hnd.1 hmem
      | succ j' =>
        exact ih hnd.2 (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
          (fun h => hij (congrArg Nat.succ h))

-- Contracting 2 edges then 2 disjoint edges commutes!
private theorem contract2_comm {ext : Nat → Nat} {P : Nat → Prop}
    (hinv : IsInvOn ext P)
    {a1 b1 a2 b2 c1 d1 c2 d2 : Nat}
    (hmem : P a1 ∧ P b1 ∧ P a2 ∧ P b2 ∧ P c1 ∧ P d1 ∧ P c2 ∧ P d2)
    (hnd : [a1, b1, a2, b2, c1, d1, c2, d2].Nodup) :
    let r1 := contractList ext [(a1, b1), (a2, b2)]
    let r2 := contractList r1.2 [(c1, d1), (c2, d2)]
    let s1 := contractList ext [(c1, d1), (c2, d2)]
    let s2 := contractList s1.2 [(a1, b1), (a2, b2)]
    r1.1 + r2.1 = s1.1 + s2.1 ∧
    AgreesOn r2.2 s2.2 (fun x => P x ∧ x ∉ ([a1, b1, a2, b2, c1, d1, c2, d2] : List Nat)) := by
  have hab1 : a1 ≠ b1 := nodup_getElem_ne hnd (i := 0) (j := 1) (by simp) (by simp) (by decide)
  have ha1a2 : a1 ≠ a2 := nodup_getElem_ne hnd (i := 0) (j := 2) (by simp) (by simp) (by decide)
  have ha1b2 : a1 ≠ b2 := nodup_getElem_ne hnd (i := 0) (j := 3) (by simp) (by simp) (by decide)
  have ha1c1 : a1 ≠ c1 := nodup_getElem_ne hnd (i := 0) (j := 4) (by simp) (by simp) (by decide)
  have ha1d1 : a1 ≠ d1 := nodup_getElem_ne hnd (i := 0) (j := 5) (by simp) (by simp) (by decide)
  have ha1c2 : a1 ≠ c2 := nodup_getElem_ne hnd (i := 0) (j := 6) (by simp) (by simp) (by decide)
  have ha1d2 : a1 ≠ d2 := nodup_getElem_ne hnd (i := 0) (j := 7) (by simp) (by simp) (by decide)
  have hb1a2 : b1 ≠ a2 := nodup_getElem_ne hnd (i := 1) (j := 2) (by simp) (by simp) (by decide)
  have hb1b2 : b1 ≠ b2 := nodup_getElem_ne hnd (i := 1) (j := 3) (by simp) (by simp) (by decide)
  have hb1c1 : b1 ≠ c1 := nodup_getElem_ne hnd (i := 1) (j := 4) (by simp) (by simp) (by decide)
  have hb1d1 : b1 ≠ d1 := nodup_getElem_ne hnd (i := 1) (j := 5) (by simp) (by simp) (by decide)
  have hb1c2 : b1 ≠ c2 := nodup_getElem_ne hnd (i := 1) (j := 6) (by simp) (by simp) (by decide)
  have hb1d2 : b1 ≠ d2 := nodup_getElem_ne hnd (i := 1) (j := 7) (by simp) (by simp) (by decide)
  have hab2 : a2 ≠ b2 := nodup_getElem_ne hnd (i := 2) (j := 3) (by simp) (by simp) (by decide)
  have ha2c1 : a2 ≠ c1 := nodup_getElem_ne hnd (i := 2) (j := 4) (by simp) (by simp) (by decide)
  have ha2d1 : a2 ≠ d1 := nodup_getElem_ne hnd (i := 2) (j := 5) (by simp) (by simp) (by decide)
  have ha2c2 : a2 ≠ c2 := nodup_getElem_ne hnd (i := 2) (j := 6) (by simp) (by simp) (by decide)
  have ha2d2 : a2 ≠ d2 := nodup_getElem_ne hnd (i := 2) (j := 7) (by simp) (by simp) (by decide)
  have hb2c1 : b2 ≠ c1 := nodup_getElem_ne hnd (i := 3) (j := 4) (by simp) (by simp) (by decide)
  have hb2d1 : b2 ≠ d1 := nodup_getElem_ne hnd (i := 3) (j := 5) (by simp) (by simp) (by decide)
  have hb2c2 : b2 ≠ c2 := nodup_getElem_ne hnd (i := 3) (j := 6) (by simp) (by simp) (by decide)
  have hb2d2 : b2 ≠ d2 := nodup_getElem_ne hnd (i := 3) (j := 7) (by simp) (by simp) (by decide)
  have hcd1 : c1 ≠ d1 := nodup_getElem_ne hnd (i := 4) (j := 5) (by simp) (by simp) (by decide)
  have hc1c2 : c1 ≠ c2 := nodup_getElem_ne hnd (i := 4) (j := 6) (by simp) (by simp) (by decide)
  have hc1d2 : c1 ≠ d2 := nodup_getElem_ne hnd (i := 4) (j := 7) (by simp) (by simp) (by decide)
  have hd1c2 : d1 ≠ c2 := nodup_getElem_ne hnd (i := 5) (j := 6) (by simp) (by simp) (by decide)
  have hd1d2 : d1 ≠ d2 := nodup_getElem_ne hnd (i := 5) (j := 7) (by simp) (by simp) (by decide)
  have hcd2 : c2 ≠ d2 := nodup_getElem_ne hnd (i := 6) (j := 7) (by simp) (by simp) (by decide)
  have ⟨pa1, pb1, pa2, pb2, pc1, pd1, pc2, pd2⟩ := hmem
  -- Step 1: swap e2=(a2,b2) and f1=(c1,d1) after e1=(a1,b1)
  have hinv1 := contract1_preserves_inv hinv pa1 pb1 hab1
  have sw1 := contract1_comm hinv1
    ⟨pa2, ha1a2.symm, hb1a2.symm⟩ ⟨pb2, ha1b2.symm, hb1b2.symm⟩
    ⟨pc1, ha1c1.symm, hb1c1.symm⟩ ⟨pd1, ha1d1.symm, hb1d1.symm⟩
    hab2 ha2c1 ha2d1 hb2c1 hb2d1 hcd1
  have p1 := contract1_congr sw1.2
    ⟨⟨pc2, ha1c2.symm, hb1c2.symm⟩, ha2c2.symm, hb2c2.symm, hc1c2.symm, hd1c2.symm⟩
    ⟨⟨pd2, ha1d2.symm, hb1d2.symm⟩, ha2d2.symm, hb2d2.symm, hc1d2.symm, hd1d2.symm⟩
  -- Step 2: swap e1=(a1,b1) and f1=(c1,d1) at start
  have sw2 := contract1_comm hinv pa1 pb1 pc1 pd1 hab1 ha1c1 ha1d1 hb1c1 hb1d1 hcd1
  have p2a := contract1_congr sw2.2
    ⟨pa2, ha1a2.symm, hb1a2.symm, ha2c1, ha2d1⟩
    ⟨pb2, ha1b2.symm, hb1b2.symm, hb2c1, hb2d1⟩
  have p2b := contract1_congr p2a.2
    ⟨⟨pc2, ha1c2.symm, hb1c2.symm, hc1c2.symm, hd1c2.symm⟩, ha2c2.symm, hb2c2.symm⟩
    ⟨⟨pd2, ha1d2.symm, hb1d2.symm, hc1d2.symm, hd1d2.symm⟩, ha2d2.symm, hb2d2.symm⟩
  -- Step 3: swap e2=(a2,b2) and f2=(c2,d2) after f1=(c1,d1), e1=(a1,b1)
  have hinv_f1 := contract1_preserves_inv hinv pc1 pd1 hcd1
  have hinv_f1e1 := contract1_preserves_inv hinv_f1 ⟨pa1, ha1c1, ha1d1⟩ ⟨pb1, hb1c1, hb1d1⟩ hab1
  have sw3 := contract1_comm hinv_f1e1
    ⟨⟨pa2, ha2c1, ha2d1⟩, ha1a2.symm, hb1a2.symm⟩
    ⟨⟨pb2, hb2c1, hb2d1⟩, ha1b2.symm, hb1b2.symm⟩
    ⟨⟨pc2, hc1c2.symm, hd1c2.symm⟩, ha1c2.symm, hb1c2.symm⟩
    ⟨⟨pd2, hc1d2.symm, hd1d2.symm⟩, ha1d2.symm, hb1d2.symm⟩
    hab2 ha2c2 ha2d2 hb2c2 hb2d2 hcd2
  -- Step 4: swap e1=(a1,b1) and f2=(c2,d2) after f1=(c1,d1)
  have sw4 := contract1_comm hinv_f1
    ⟨pa1, ha1c1, ha1d1⟩ ⟨pb1, hb1c1, hb1d1⟩
    ⟨pc2, hc1c2.symm, hd1c2.symm⟩ ⟨pd2, hc1d2.symm, hd1d2.symm⟩
    hab1 ha1c2 ha1d2 hb1c2 hb1d2 hcd2
  have p4 := contract1_congr sw4.2
    ⟨⟨pa2, ha2c1, ha2d1⟩, ha1a2.symm, hb1a2.symm, ha2c2, ha2d2⟩
    ⟨⟨pb2, hb2c1, hb2d1⟩, ha1b2.symm, hb1b2.symm, hb2c2, hb2d2⟩
  simp only [contractList, Nat.add_zero]
  refine ⟨?_, ?_⟩
  · dsimp only at sw1 p1 sw2 p2a p2b sw3 sw4 p4
    omega
  · intro x ⟨hx, hnot⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot
    obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩ := hnot
    dsimp only at sw1 p1 sw2 p2a p2b sw3 sw4 p4
    have h1 := p1.2 x ⟨⟨⟨hx, n1, n2⟩, n3, n4, n5, n6⟩, n7, n8⟩
    have h2 := p2b.2 x ⟨⟨⟨hx, n1, n2, n5, n6⟩, n3, n4⟩, n7, n8⟩
    have h3 := sw3.2 x ⟨⟨⟨hx, n5, n6⟩, n1, n2⟩, n3, n4, n7, n8⟩
    have h4 := p4.2 x ⟨⟨⟨hx, n5, n6⟩, n1, n2, n7, n8⟩, n3, n4⟩
    exact h1.trans (h2.trans (h3.trans h4))

-- Swapping two adjacent crossings preserves bracketSum!
private theorem bracketSum_swap {ext : Nat → Nat} {c₁ c₂ : Crossing} {rest : List Crossing}
    (hnd : (allPorts (c₁ :: c₂ :: rest)).Nodup)
    (hinv : IsInvOn ext (fun x => x ∈ allPorts (c₁ :: c₂ :: rest))) :
    bracketSum ext (c₁ :: c₂ :: rest) = bracketSum ext (c₂ :: c₁ :: rest) := by
  have hnd_list : (c₁.ports ++ c₂.ports ++ allPorts rest).Nodup := by
    simpa [allPorts, List.flatMap_cons, List.append_assoc] using hnd
  have hnd8 : (c₁.ports ++ c₂.ports).Nodup := (List.nodup_append.mp hnd_list).1
  have hnd_rest : (allPorts rest).Nodup := (List.nodup_append.mp hnd_list).2.1
  have hdisj : ∀ x, x ∈ c₁.ports ++ c₂.ports → x ∉ allPorts rest :=
    fun x hx hmem => (List.nodup_append.mp hnd_list).2.2 x hx x hmem rfl
  have hterm : ∀ b1 b2 : Bool,
      let r1 := contractList ext (c₁.smoothEdges b1)
      let r2 := contractList r1.2 (c₂.smoothEdges b2)
      let s1 := contractList ext (c₂.smoothEdges b2)
      let s2 := contractList s1.2 (c₁.smoothEdges b1)
      r1.1 + r2.1 = s1.1 + s2.1 ∧ bracketSum r2.2 rest = bracketSum s2.2 rest := by
    intro b1 b2
    have hnd_swap4 : ∀ a b c d : Nat, ∀ tail : List Nat,
        (a :: b :: c :: d :: tail).Nodup → (a :: c :: b :: d :: tail).Nodup := by
      intro a b c d tail h
      simp only [List.nodup_cons, List.mem_cons, not_or] at h ⊢
      obtain ⟨⟨h1, h2, h3, h4⟩, ⟨h5, h6, h7⟩, ⟨h8, h9⟩, ⟨h10, h11⟩⟩ := h
      exact ⟨⟨h2, h1, h3, h4⟩, ⟨Ne.symm h5, h8, h9⟩, ⟨h6, h7⟩, ⟨h10, h11⟩⟩
    have hnd_edges : ∀ (e1 e2 : List (Nat × Nat)),
        (c₁.smoothEdges b1 = e1) → (c₂.smoothEdges b2 = e2) →
        ∃ a1 b1' a2 b2' c1' d1' c2' d2',
          e1 = [(a1, b1'), (a2, b2')] ∧ e2 = [(c1', d1'), (c2', d2')] ∧
          (∀ x, x ∈ [a1, b1', a2, b2', c1', d1', c2', d2'] ↔ x ∈ c₁.ports ++ c₂.ports) ∧
          [a1, b1', a2, b2', c1', d1', c2', d2'].Nodup := by
      intro e1 e2 he1 he2
      have hnd8' : [c₁.tl, c₁.tr, c₁.bl, c₁.br, c₂.tl, c₂.tr, c₂.bl, c₂.br].Nodup := by
        simpa [Crossing.ports] using hnd8
      have hnd_tail : ∀ a b c d : Nat, ∀ l1 l2 : List Nat,
          (a :: b :: c :: d :: l1).Nodup →
          (∀ x, x ∈ l1 ↔ x ∈ l2) → l2.Nodup →
          (a :: b :: c :: d :: l2).Nodup := by
        intro a b c d l1 l2 h hiff hl2
        simp only [List.nodup_cons, List.mem_cons, not_or] at h ⊢
        obtain ⟨⟨h1, h2, h3, h4⟩, ⟨h5, h6, h7⟩, ⟨h8, h9⟩, ⟨h10, _⟩⟩ := h
        exact ⟨⟨h1, h2, h3, fun hm => h4 ((hiff _).mpr hm)⟩,
               ⟨h5, h6, fun hm => h7 ((hiff _).mpr hm)⟩,
               ⟨h8, fun hm => h9 ((hiff _).mpr hm)⟩,
               ⟨fun hm => h10 ((hiff _).mpr hm), hl2⟩⟩
      unfold Crossing.smoothEdges at he1 he2
      split at he1 <;> split at he2 <;> subst he1 <;> subst he2
      · refine ⟨c₁.tl, c₁.bl, c₁.tr, c₁.br, c₂.tl, c₂.bl, c₂.tr, c₂.br, rfl, rfl, ?_, ?_⟩
        · intro x; simp only [Crossing.ports, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
          constructor <;> (intro h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
        · have h1 := hnd_swap4 c₁.tl c₁.tr c₁.bl c₁.br [c₂.tl, c₂.tr, c₂.bl, c₂.br] hnd8'
          have h2 : [c₂.tl, c₂.tr, c₂.bl, c₂.br].Nodup := by
            have := hnd8'; rw [List.nodup_cons, List.nodup_cons, List.nodup_cons, List.nodup_cons] at this
            exact this.2.2.2.2
          have h3 := hnd_swap4 c₂.tl c₂.tr c₂.bl c₂.br [] h2
          exact hnd_tail c₁.tl c₁.bl c₁.tr c₁.br [c₂.tl, c₂.tr, c₂.bl, c₂.br] [c₂.tl, c₂.bl, c₂.tr, c₂.br] h1
            (fun x => by simp only [List.mem_cons, List.not_mem_nil, or_false]; constructor <;> (intro h; rcases h with rfl | rfl | rfl | rfl <;> simp)) h3
      · refine ⟨c₁.tl, c₁.bl, c₁.tr, c₁.br, c₂.tl, c₂.tr, c₂.bl, c₂.br, rfl, rfl, ?_, ?_⟩
        · intro x; simp only [Crossing.ports, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
          constructor <;> (intro h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
        · exact hnd_swap4 c₁.tl c₁.tr c₁.bl c₁.br [c₂.tl, c₂.tr, c₂.bl, c₂.br] hnd8'
      · refine ⟨c₁.tl, c₁.tr, c₁.bl, c₁.br, c₂.tl, c₂.bl, c₂.tr, c₂.br, rfl, rfl, ?_, ?_⟩
        · intro x; simp only [Crossing.ports, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
          constructor <;> (intro h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
        · have h2 : [c₂.tl, c₂.tr, c₂.bl, c₂.br].Nodup := by
            have := hnd8'; rw [List.nodup_cons, List.nodup_cons, List.nodup_cons, List.nodup_cons] at this
            exact this.2.2.2.2
          have h3 := hnd_swap4 c₂.tl c₂.tr c₂.bl c₂.br [] h2
          exact hnd_tail c₁.tl c₁.tr c₁.bl c₁.br [c₂.tl, c₂.tr, c₂.bl, c₂.br] [c₂.tl, c₂.bl, c₂.tr, c₂.br] hnd8'
            (fun x => by simp only [List.mem_cons, List.not_mem_nil, or_false]; constructor <;> (intro h; rcases h with rfl | rfl | rfl | rfl <;> simp)) h3
      · refine ⟨c₁.tl, c₁.tr, c₁.bl, c₁.br, c₂.tl, c₂.tr, c₂.bl, c₂.br, rfl, rfl, ?_, hnd8'⟩
        intro x; simp only [Crossing.ports, List.cons_append, List.nil_append]
    obtain ⟨a1, b1', a2, b2', c1', d1', c2', d2', he1, he2, hiff, hnd'⟩ := hnd_edges _ _ rfl rfl
    rw [he1, he2]
    have hP : ∀ x, x ∈ [a1, b1', a2, b2', c1', d1', c2', d2'] → x ∈ allPorts (c₁ :: c₂ :: rest) := by
      intro x hx
      have := (hiff x).mp hx
      simp only [allPorts, List.flatMap_cons, List.mem_append] at this ⊢
      rcases this with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    have hcomm := contract2_comm hinv
      ⟨hP _ (by simp), hP _ (by simp), hP _ (by simp), hP _ (by simp),
       hP _ (by simp), hP _ (by simp), hP _ (by simp), hP _ (by simp)⟩ hnd'
    refine ⟨hcomm.1, bracketSum_congr hnd_rest fun x hx => ?_⟩
    apply hcomm.2 x
    refine ⟨?_, fun hmem => hdisj x ((hiff x).mp hmem) hx⟩
    simp only [allPorts, List.flatMap_cons, List.mem_append]; exact Or.inr (Or.inr hx)
  have hTT := hterm true true
  have hTF := hterm true false
  have hFT := hterm false true
  have hFF := hterm false false
  dsimp only [bracketSum]
  rw [zLeft_distrib, zLeft_distrib, zLeft_distrib, zLeft_distrib]
  have rearr : ∀ (w1 w2 : Z13) (k1 k2 : Nat) (b : Z13),
      zMul (zMul w1 (dPow k1)) (zMul (zMul w2 (dPow k2)) b) =
      zMul (zMul (zMul w1 w2) (dPow (k1 + k2))) b := by
    intro w1 w2 k1 k2 b
    rw [← zMul_assoc, dPow_add]
    congr 1
    rw [zMul_assoc, ← zMul_assoc (dPow k1), zMul_comm (dPow k1) w2, zMul_assoc w2, ← zMul_assoc]
  rw [rearr, rearr, rearr, rearr, rearr, rearr, rearr, rearr]
  rw [hTT.1, hTT.2, hTF.1, hTF.2, hFT.1, hFT.2, hFF.1, hFF.2]
  rw [zMul_comm Ainv13 A13]
  rw [zAdd_assoc, zAdd_assoc, ← zAdd_assoc (zMul (zMul (zMul A13 Ainv13) _) _),
      zAdd_comm (zMul (zMul (zMul A13 Ainv13) _) _), zAdd_assoc]

-- Relabeling ports by a bijection preserves contract1 and bracketSum!
private def relabCrossing (f : Nat → Nat) (c : Crossing) : Crossing :=
  ⟨c.sign, f c.tl, f c.tr, f c.bl, f c.br⟩

private theorem contract1_relab {ext : Nat → Nat} {f g : Nat → Nat}
    (hfg : ∀ x, f (g x) = x) (hgf : ∀ x, g (f x) = x) (a b : Nat) :
    let ext' := fun y => f (ext (g y))
    (contract1 ext' (f a) (f b)).1 = (contract1 ext a b).1 ∧
    ∀ y, (contract1 ext' (f a) (f b)).2 y = f ((contract1 ext a b).2 (g y)) := by
  dsimp only [contract1]
  have heq : (f (ext (g (f a))) = f b) ↔ (ext a = b) := by
    rw [hgf]
    constructor
    · intro h; have := congrArg g h; rwa [hgf, hgf] at this
    · intro h; rw [h]
  by_cases h : ext a = b
  · have h' : f (ext (g (f a))) = f b := heq.mpr h
    simp [h, h']
  · have h' : f (ext (g (f a))) ≠ f b := fun hc => h (heq.mp hc)
    simp only [h, h', ite_false, true_and]
    intro y
    unfold splice
    dsimp only
    simp only [hgf]
    have h1 : (y = f (ext a)) ↔ (g y = ext a) := by
      constructor
      · intro hy; rw [hy, hgf]
      · intro hy; rw [← hy, hfg]
    have h2 : (y = f (ext b)) ↔ (g y = ext b) := by
      constructor
      · intro hy; rw [hy, hgf]
      · intro hy; rw [← hy, hfg]
    by_cases hy1 : g y = ext a
    · simp [h1.mpr hy1, hgf]
    · by_cases hy2 : g y = ext b
      · have hy1' : f (ext b) ≠ f (ext a) := fun hc => hy1 (hy2.trans (by have := congrArg g hc; rwa [hgf, hgf] at this))
        simp [h2.mpr hy2, hy1', hgf, show ext b ≠ ext a from fun hc => hy1 (hy2.trans hc)]
      · have hy1' : y ≠ f (ext a) := fun hc => hy1 (h1.mp hc)
        have hy2' : y ≠ f (ext b) := fun hc => hy2 (h2.mp hc)
        simp [hy1, hy1', hy2, hy2']

private theorem bracketSum_relab {ext : Nat → Nat} {f g : Nat → Nat}
    (hfg : ∀ x, f (g x) = x) (hgf : ∀ x, g (f x) = x) (cs : List Crossing) :
    bracketSum (fun y => f (ext (g y))) (cs.map (relabCrossing f)) = bracketSum ext cs := by
  induction cs generalizing ext with
  | nil => rfl
  | cons c rest ih =>
    have hsmooth : ∀ b,
        let r' := contractList (fun y => f (ext (g y))) ((relabCrossing f c).smoothEdges b)
        let r := contractList ext (c.smoothEdges b)
        r'.1 = r.1 ∧ r'.2 = fun y => f (r.2 (g y)) := by
      intro b
      unfold Crossing.smoothEdges relabCrossing
      dsimp only
      split
      · simp only [contractList, Nat.add_zero]
        have h1 := contract1_relab (ext := ext) hfg hgf c.tl c.bl
        have h2 := contract1_relab (ext := (contract1 ext c.tl c.bl).2) hfg hgf c.tr c.br
        have hfun : (contract1 (fun y => f (ext (g y))) (f c.tl) (f c.bl)).2 =
                    fun y => f ((contract1 ext c.tl c.bl).2 (g y)) := funext h1.2
        rw [hfun]
        exact ⟨by rw [h1.1, h2.1], funext h2.2⟩
      · simp only [contractList, Nat.add_zero]
        have h1 := contract1_relab (ext := ext) hfg hgf c.tl c.tr
        have h2 := contract1_relab (ext := (contract1 ext c.tl c.tr).2) hfg hgf c.bl c.br
        have hfun : (contract1 (fun y => f (ext (g y))) (f c.tl) (f c.tr)).2 =
                    fun y => f ((contract1 ext c.tl c.tr).2 (g y)) := funext h1.2
        rw [hfun]
        exact ⟨by rw [h1.1, h2.1], funext h2.2⟩
    have hA := hsmooth true
    have hB := hsmooth false
    simp only [List.map_cons, bracketSum]
    rw [hA.1, hA.2, hB.1, hB.2, ih, ih]

private theorem writheFactor_map_relab (f : Nat → Nat) (cs : List Crossing) :
    writheFactor (cs.map (relabCrossing f)) = writheFactor cs := by
  induction cs with
  | nil => rfl
  | cons c rest ih => simp [writheFactor, relabCrossing, ih]

-- R1 invariance lemma (right curl: ext c.tr = c.br; left curl is symmetric!)
private theorem bracketSum_r1_right {ext : Nat → Nat} {c : Crossing} {rest : List Crossing}
    (hnd : (allPorts (c :: rest)).Nodup)
    (hinv : IsInvOn ext (fun x => x ∈ allPorts (c :: rest)))
    (hcurl : ext c.tr = c.br) :
    let r := contract1 ext c.tl c.bl
    zMul (if c.sign then negAinv3 else negA3) (bracketSum ext (c :: rest)) =
    zMul (dPow r.1) (bracketSum r.2 rest) := by
  simp only [allPorts, List.flatMap_cons, Crossing.ports, List.cons_append, List.nil_append] at hnd hinv
  rw [List.nodup_cons] at hnd; have ⟨h_tl, hnd1⟩ := hnd
  rw [List.nodup_cons] at hnd1; have ⟨h_tr, hnd2⟩ := hnd1
  rw [List.nodup_cons] at hnd2; have ⟨h_bl, hnd3⟩ := hnd2
  rw [List.nodup_cons] at hnd3; have ⟨h_br, hnd_rest⟩ := hnd3
  have hne : c.tl ≠ c.tr ∧ c.tl ≠ c.bl ∧ c.tl ≠ c.br ∧
             c.tr ≠ c.bl ∧ c.tr ≠ c.br ∧ c.bl ≠ c.br := by
    simp only [List.mem_cons, not_or] at h_tl h_tr h_bl h_br
    exact ⟨h_tl.1, h_tl.2.1, h_tl.2.2.1, h_tr.1, h_tr.2.1, h_bl.1⟩
  have hnot_mem : ∀ x, x ∈ allPorts rest → x ≠ c.tl ∧ x ≠ c.tr ∧ x ≠ c.bl ∧ x ≠ c.br := by
    intro x hx
    simp only [List.mem_cons, not_or] at h_tl h_tr h_bl h_br
    refine ⟨fun h => h_tl.2.2.2 (h ▸ hx), fun h => h_tr.2.2 (h ▸ hx),
            fun h => h_bl.2 (h ▸ hx), fun h => h_br (h ▸ hx)⟩
  have hP : ∀ x, x ∈ [c.tl, c.tr, c.bl, c.br] → x ∈ c.tl :: c.tr :: c.bl :: c.br :: allPorts rest := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp
  -- Vertical smoothing: contract (tl, bl) then (tr, br). Since ext tr = br, second gives +1 loop!
  have hvert :
      let rv := contractList ext [(c.tl, c.bl), (c.tr, c.br)]
      let r0 := contract1 ext c.tl c.bl
      rv.1 = r0.1 + 1 ∧ AgreesOn rv.2 r0.2 (fun x => x ∈ allPorts rest) := by
    simp only [contractList, Nat.add_zero]
    have hsc : (contract1 ext c.tl c.bl).2 c.tr = c.br := by
      unfold contract1
      by_cases hloop : ext c.tl = c.bl
      · simp [hloop, hcurl]
      · simp only [hloop, ite_false]
        unfold splice
        have hbr : ext c.br = c.tr := by rw [← hcurl, (hinv c.tr (hP _ (by simp))).1]
        have h1 : c.tr ≠ ext c.tl := fun h => hne.2.2.1 (isInvOn_inj hinv (hP _ (by simp)) (hP _ (by simp)) (h.symm.trans hbr.symm))
        have h2 : c.tr ≠ ext c.bl := fun h => hne.2.2.2.2.2 (isInvOn_inj hinv (hP _ (by simp)) (hP _ (by simp)) (h.symm.trans hbr.symm))
        simp [h1, h2, hcurl]
    have hstep : contract1 (contract1 ext c.tl c.bl).2 c.tr c.br = (1, (contract1 ext c.tl c.bl).2) := by
      generalize (contract1 ext c.tl c.bl).2 = e at hsc ⊢
      simp [contract1, hsc]
    rw [hstep]
    exact ⟨rfl, fun _ _ => rfl⟩
  -- Cup/cap smoothing: contract (tl, tr) then (bl, br) -> by bridge (ext tr = br) + symm, equals contract1 ext tl bl!
  have hcup :
      let rc := contractList ext [(c.tl, c.tr), (c.bl, c.br)]
      let r0 := contract1 ext c.tl c.bl
      rc.1 = r0.1 ∧ AgreesOn rc.2 r0.2 (fun x => x ∈ allPorts rest) := by
    simp only [contractList, Nat.add_zero]
    have hbr := contract1_bridge hinv (hP _ (by simp)) (hP _ (by simp)) (hP _ (by simp)) (hP _ (by simp))
      hne.1 hne.2.2.1 hne.2.1 hne.2.2.2.2.1 hne.2.2.2.1 hne.2.2.2.2.2.symm hcurl
    have hinv1 := contract1_preserves_inv hinv (hP _ (by simp)) (hP _ (by simp)) hne.1
    have hsym := contract1_symm hinv1 ⟨hP _ (by simp), hne.2.1.symm, hne.2.2.2.1.symm⟩
                                      ⟨hP _ (by simp), hne.2.2.1.symm, hne.2.2.2.2.1.symm⟩
    dsimp only at hbr
    rw [hsym]
    refine ⟨hbr.1, fun x hx => hbr.2 x ⟨?_, (hnot_mem x hx).1, (hnot_mem x hx).2.1,
                                          (hnot_mem x hx).2.2.2, (hnot_mem x hx).2.2.1⟩⟩
    simp only [List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr hx)))
  cases hc : c.sign
  · -- Negative crossing: A = cup/cap, B = vertical; writheFactor = negA3 = 5
    dsimp only [bracketSum, Crossing.smoothEdges]
    simp only [hc, beq_self_eq_true, beq_iff_eq, Bool.false_eq_true, ↓reduceIte]
    rw [hcup.1, hvert.1, bracketSum_congr hnd_rest hcup.2, bracketSum_congr hnd_rest hvert.2]
    rw [dPow_add, dPow_one]
    rw [← zRight_distrib, ← zMul_assoc]
    have hcalc : zMul negA3 (zAdd (zMul A13 (dPow (contract1 ext c.tl c.bl).1))
                                  (zMul Ainv13 (zMul (dPow (contract1 ext c.tl c.bl).1) 12))) =
                 dPow (contract1 ext c.tl c.bl).1 := by
      generalize dPow (contract1 ext c.tl c.bl).1 = d
      rw [zMul_comm d 12, ← zMul_assoc Ainv13 12 d, ← zRight_distrib, ← zMul_assoc]
      have : zMul negA3 (zAdd A13 (zMul Ainv13 12)) = 1 := by decide
      rw [this, zOne_mul]
    rw [hcalc]
  · -- Positive crossing: A = vertical, B = cup/cap; writheFactor = negAinv3 = 8
    dsimp only [bracketSum, Crossing.smoothEdges]
    simp only [hc, beq_self_eq_true, beq_iff_eq, Bool.true_eq_false, ↓reduceIte]
    rw [hvert.1, hcup.1, bracketSum_congr hnd_rest hvert.2, bracketSum_congr hnd_rest hcup.2]
    rw [dPow_add, dPow_one]
    rw [← zRight_distrib, ← zMul_assoc]
    have hcalc : zMul negAinv3 (zAdd (zMul A13 (zMul (dPow (contract1 ext c.tl c.bl).1) 12))
                                     (zMul Ainv13 (dPow (contract1 ext c.tl c.bl).1))) =
                 dPow (contract1 ext c.tl c.bl).1 := by
      generalize dPow (contract1 ext c.tl c.bl).1 = d
      rw [zMul_comm d 12, ← zMul_assoc A13 12 d, ← zRight_distrib, ← zMul_assoc]
      have : zMul negAinv3 (zAdd (zMul A13 12) Ainv13) = 1 := by decide
      rw [this, zOne_mul]
    rw [hcalc]

-- R2 invariance lemma: two opposite-sign crossings c1, c2 with ext c1.bl = c2.tl and ext c1.br = c2.tr
private theorem bracketSum_r2 {ext : Nat → Nat} {c₁ c₂ : Crossing} {rest : List Crossing}
    (hnd : (allPorts (c₁ :: c₂ :: rest)).Nodup)
    (hinv : IsInvOn ext (fun x => x ∈ allPorts (c₁ :: c₂ :: rest)))
    (hopp : c₁.sign ≠ c₂.sign)
    (hlink1 : ext c₁.bl = c₂.tl) (hlink2 : ext c₁.br = c₂.tr) :
    let r := contractList ext [(c₁.tl, c₂.bl), (c₁.tr, c₂.br)]
    bracketSum ext (c₁ :: c₂ :: rest) = zMul (dPow r.1) (bracketSum r.2 rest) := by
  have hnd_list : (c₁.ports ++ c₂.ports ++ allPorts rest).Nodup := by
    simpa [allPorts, List.flatMap_cons, List.append_assoc] using hnd
  have hnd8 : [c₁.tl, c₁.tr, c₁.bl, c₁.br, c₂.tl, c₂.tr, c₂.bl, c₂.br].Nodup :=
    (List.nodup_append.mp hnd_list).1
  have hnd_rest : (allPorts rest).Nodup := (List.nodup_append.mp hnd_list).2.1
  have hdisj : ∀ x, x ∈ [c₁.tl, c₁.tr, c₁.bl, c₁.br, c₂.tl, c₂.tr, c₂.bl, c₂.br] → x ∉ allPorts rest :=
    fun x hx hmem => (List.nodup_append.mp hnd_list).2.2 x hx x hmem rfl
  have hP : ∀ x, x ∈ [c₁.tl, c₁.tr, c₁.bl, c₁.br, c₂.tl, c₂.tr, c₂.bl, c₂.br] →
      x ∈ allPorts (c₁ :: c₂ :: rest) := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [allPorts, List.flatMap_cons, Crossing.ports]
  have hne_raw : ∀ (i j : Nat) (hi : i < 8) (hj : j < 8), i ≠ j →
      ([c₁.tl, c₁.tr, c₁.bl, c₁.br, c₂.tl, c₂.tr, c₂.bl, c₂.br][i]'(by simp [hi])) ≠
      ([c₁.tl, c₁.tr, c₁.bl, c₁.br, c₂.tl, c₂.tr, c₂.bl, c₂.br][j]'(by simp [hj])) :=
    fun i j hi hj hij => nodup_getElem_ne hnd8 (by simp [hi]) (by simp [hj]) hij
  have h01 : c₁.tl ≠ c₁.tr := hne_raw 0 1 (by decide) (by decide) (by decide)
  have h02 : c₁.tl ≠ c₁.bl := hne_raw 0 2 (by decide) (by decide) (by decide)
  have h03 : c₁.tl ≠ c₁.br := hne_raw 0 3 (by decide) (by decide) (by decide)
  have h04 : c₁.tl ≠ c₂.tl := hne_raw 0 4 (by decide) (by decide) (by decide)
  have h05 : c₁.tl ≠ c₂.tr := hne_raw 0 5 (by decide) (by decide) (by decide)
  have h06 : c₁.tl ≠ c₂.bl := hne_raw 0 6 (by decide) (by decide) (by decide)
  have h07 : c₁.tl ≠ c₂.br := hne_raw 0 7 (by decide) (by decide) (by decide)
  have h12 : c₁.tr ≠ c₁.bl := hne_raw 1 2 (by decide) (by decide) (by decide)
  have h13 : c₁.tr ≠ c₁.br := hne_raw 1 3 (by decide) (by decide) (by decide)
  have h14 : c₁.tr ≠ c₂.tl := hne_raw 1 4 (by decide) (by decide) (by decide)
  have h15 : c₁.tr ≠ c₂.tr := hne_raw 1 5 (by decide) (by decide) (by decide)
  have h16 : c₁.tr ≠ c₂.bl := hne_raw 1 6 (by decide) (by decide) (by decide)
  have h17 : c₁.tr ≠ c₂.br := hne_raw 1 7 (by decide) (by decide) (by decide)
  have h23 : c₁.bl ≠ c₁.br := hne_raw 2 3 (by decide) (by decide) (by decide)
  have h24 : c₁.bl ≠ c₂.tl := hne_raw 2 4 (by decide) (by decide) (by decide)
  have h25 : c₁.bl ≠ c₂.tr := hne_raw 2 5 (by decide) (by decide) (by decide)
  have h26 : c₁.bl ≠ c₂.bl := hne_raw 2 6 (by decide) (by decide) (by decide)
  have h27 : c₁.bl ≠ c₂.br := hne_raw 2 7 (by decide) (by decide) (by decide)
  have h34 : c₁.br ≠ c₂.tl := hne_raw 3 4 (by decide) (by decide) (by decide)
  have h35 : c₁.br ≠ c₂.tr := hne_raw 3 5 (by decide) (by decide) (by decide)
  have h36 : c₁.br ≠ c₂.bl := hne_raw 3 6 (by decide) (by decide) (by decide)
  have h37 : c₁.br ≠ c₂.br := hne_raw 3 7 (by decide) (by decide) (by decide)
  have h45 : c₂.tl ≠ c₂.tr := hne_raw 4 5 (by decide) (by decide) (by decide)
  have h46 : c₂.tl ≠ c₂.bl := hne_raw 4 6 (by decide) (by decide) (by decide)
  have h47 : c₂.tl ≠ c₂.br := hne_raw 4 7 (by decide) (by decide) (by decide)
  have h56 : c₂.tr ≠ c₂.bl := hne_raw 5 6 (by decide) (by decide) (by decide)
  have h57 : c₂.tr ≠ c₂.br := hne_raw 5 7 (by decide) (by decide) (by decide)
  have h67 : c₂.bl ≠ c₂.br := hne_raw 6 7 (by decide) (by decide) (by decide)
  have hrest_in : ∀ x, x ∈ allPorts rest → x ∈ allPorts (c₁ :: c₂ :: rest) := by
    intro x hx; simp only [allPorts, List.flatMap_cons, List.mem_append]; exact Or.inr (Or.inr hx)
  -- 1. Vertical + Vertical = contractList ext [(c1.tl, c2.bl), (c1.tr, c2.br)]
  have hVV :
      let r1 := contractList ext [(c₁.tl, c₁.bl), (c₁.tr, c₁.br)]
      let r2 := contractList r1.2 [(c₂.tl, c₂.bl), (c₂.tr, c₂.br)]
      let r0 := contractList ext [(c₁.tl, c₂.bl), (c₁.tr, c₂.br)]
      r1.1 + r2.1 = r0.1 ∧ AgreesOn r2.2 r0.2 (fun x => x ∈ allPorts rest) := by
    simp only [contractList, Nat.add_zero]
    have hinv1 := contract1_preserves_inv hinv (hP _ (by simp)) (hP _ (by simp)) h02
    have sw := contract1_comm hinv1
      ⟨hP _ (by simp), h01.symm, h12⟩ ⟨hP _ (by simp), h03.symm, h23.symm⟩
      ⟨hP _ (by simp), h04.symm, h24.symm⟩ ⟨hP _ (by simp), h06.symm, h26.symm⟩
      h13 h14 h16 h34 h36 h46
    have p_sw := contract1_congr sw.2
      ⟨⟨hP _ (by simp), h05.symm, h25.symm⟩, h15.symm, h35.symm, h45.symm, h56⟩
      ⟨⟨hP _ (by simp), h07.symm, h27.symm⟩, h17.symm, h37.symm, h47.symm, h67.symm⟩
    have br1 := contract1_bridge hinv
      (hP _ (by simp)) (hP _ (by simp)) (hP _ (by simp)) (hP _ (by simp))
      h02 h04 h06 h24 h26 h46 hlink1
    have p_br1 := contract2_congr br1.2
      ⟨hP _ (by simp), h01.symm, h12, h14, h16⟩
      ⟨hP _ (by simp), h03.symm, h23.symm, h34, h36⟩
      ⟨hP _ (by simp), h05.symm, h25.symm, h45.symm, h56⟩
      ⟨hP _ (by simp), h07.symm, h27.symm, h47.symm, h67.symm⟩
      h15 h17 h35 h37
    have hinv_a := contract1_preserves_inv hinv (hP _ (by simp)) (hP _ (by simp)) h06
    have hlink2' : (contract1 ext c₁.tl c₂.bl).2 c₁.br = c₂.tr := by
      unfold contract1
      by_cases hloop : ext c₁.tl = c₂.bl
      · simp [hloop, hlink2]
      · simp only [hloop, ite_false]
        unfold splice
        have htr : ext c₂.tr = c₁.br := by rw [← hlink2, (hinv c₁.br (hP _ (by simp))).1]
        have h1 : c₁.br ≠ ext c₁.tl := fun h => h05 (isInvOn_inj hinv (hP _ (by simp)) (hP _ (by simp)) (h.symm.trans htr.symm))
        have h2 : c₁.br ≠ ext c₂.bl := fun h => h56.symm (isInvOn_inj hinv (hP _ (by simp)) (hP _ (by simp)) (h.symm.trans htr.symm))
        simp [h1, h2, hlink2]
    have br2 := contract1_bridge hinv_a
      ⟨hP _ (by simp), h01.symm, h16⟩ ⟨hP _ (by simp), h03.symm, h36⟩
      ⟨hP _ (by simp), h05.symm, h56⟩ ⟨hP _ (by simp), h07.symm, h67.symm⟩
      h13 h15 h17 h35 h37 h57 hlink2'
    dsimp only [contractList, Nat.add_zero] at sw p_sw br1 p_br1 br2
    refine ⟨by omega, fun x hx => ?_⟩
    have hnot : x ∉ [c₁.tl, c₁.tr, c₁.bl, c₁.br, c₂.tl, c₂.tr, c₂.bl, c₂.br] :=
      fun hm => hdisj x hm hx
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot
    obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7⟩ := hnot
    have hxP := hrest_in x hx
    exact (p_sw.2 x ⟨⟨⟨hxP, n0, n2⟩, n1, n3, n4, n6⟩, n5, n7⟩).trans
      ((p_br1.2 x ⟨⟨hxP, n0, n2, n4, n6⟩, n1, n3, n5, n7⟩).trans
        (br2.2 x ⟨⟨hxP, n0, n6⟩, n1, n3, n5, n7⟩))
  -- 2. Vertical + Cup/Cap = contractList ext [(c1.tl, c1.tr), (c2.bl, c2.br)]
  have hVC :
      let r1 := contractList ext [(c₁.tl, c₁.bl), (c₁.tr, c₁.br)]
      let r2 := contractList r1.2 [(c₂.tl, c₂.tr), (c₂.bl, c₂.br)]
      let r0 := contractList ext [(c₁.tl, c₁.tr), (c₂.bl, c₂.br)]
      r1.1 + r2.1 = r0.1 ∧ AgreesOn r2.2 r0.2 (fun x => x ∈ allPorts rest) := by
    simp only [contractList, Nat.add_zero]
    have hinv1 := contract1_preserves_inv hinv (hP _ (by simp)) (hP _ (by simp)) h02
    have sw := contract1_comm hinv1
      ⟨hP _ (by simp), h01.symm, h12⟩ ⟨hP _ (by simp), h03.symm, h23.symm⟩
      ⟨hP _ (by simp), h04.symm, h24.symm⟩ ⟨hP _ (by simp), h05.symm, h25.symm⟩
      h13 h14 h15 h34 h35 h45
    have p_sw := contract1_congr sw.2
      ⟨⟨hP _ (by simp), h06.symm, h26.symm⟩, h16.symm, h36.symm, h46.symm, h56.symm⟩
      ⟨⟨hP _ (by simp), h07.symm, h27.symm⟩, h17.symm, h37.symm, h47.symm, h57.symm⟩
    have br1 := contract1_bridge hinv
      (hP _ (by simp)) (hP _ (by simp)) (hP _ (by simp)) (hP _ (by simp))
      h02 h04 h05 h24 h25 h45 hlink1
    have p_br1 := contract2_congr br1.2
      ⟨hP _ (by simp), h01.symm, h12, h14, h15⟩
      ⟨hP _ (by simp), h03.symm, h23.symm, h34, h35⟩
      ⟨hP _ (by simp), h06.symm, h26.symm, h46.symm, h56.symm⟩
      ⟨hP _ (by simp), h07.symm, h27.symm, h47.symm, h57.symm⟩
      h16 h17 h36 h37
    have htr : ext c₂.tr = c₁.br := by rw [← hlink2, (hinv c₁.br (hP _ (by simp))).1]
    have br2 := contract1_bridge hinv
      (hP _ (by simp)) (hP _ (by simp)) (hP _ (by simp)) (hP _ (by simp))
      h05 h03 h01 h35.symm h15.symm h13.symm htr
    have hinv_a := contract1_preserves_inv hinv (hP _ (by simp)) (hP _ (by simp)) h05
    have hsym := contract1_symm hinv_a
      ⟨hP _ (by simp), h01.symm, h15⟩ ⟨hP _ (by simp), h03.symm, h35⟩
    dsimp only at br2
    rw [hsym.symm] at br2
    have p_br2 := contract1_congr br2.2
      ⟨hP _ (by simp), h06.symm, h56.symm, h36.symm, h16.symm⟩
      ⟨hP _ (by simp), h07.symm, h57.symm, h37.symm, h17.symm⟩
    dsimp only [contractList, Nat.add_zero] at sw p_sw br1 p_br1 br2 p_br2
    refine ⟨by omega, fun x hx => ?_⟩
    have hnot : x ∉ [c₁.tl, c₁.tr, c₁.bl, c₁.br, c₂.tl, c₂.tr, c₂.bl, c₂.br] :=
      fun hm => hdisj x hm hx
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot
    obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7⟩ := hnot
    have hxP := hrest_in x hx
    exact (p_sw.2 x ⟨⟨⟨hxP, n0, n2⟩, n1, n3, n4, n5⟩, n6, n7⟩).trans
      ((p_br1.2 x ⟨⟨hxP, n0, n2, n4, n5⟩, n1, n3, n6, n7⟩).trans
        (p_br2.2 x ⟨⟨hxP, n0, n5, n3, n1⟩, n6, n7⟩))
  -- 3. Cup/Cap + Vertical = contractList ext [(c1.tl, c1.tr), (c2.bl, c2.br)]
  have hlink_keep : ∀ p q, p ∈ [c₁.bl, c₁.br] → q ∈ [c₂.tl, c₂.tr] → ext p = q →
      (contract1 ext c₁.tl c₁.tr).2 p = q := by
    intro p q hp hq hpq
    unfold contract1
    by_cases hloop : ext c₁.tl = c₁.tr
    · simp [hloop, hpq]
    · simp only [hloop, ite_false]
      unfold splice
      have hp_mem : p ∈ allPorts (c₁ :: c₂ :: rest) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> exact hP _ (by simp)
      have hq_mem : q ∈ allPorts (c₁ :: c₂ :: rest) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> exact hP _ (by simp)
      have hqp : ext q = p := by rw [← hpq, (hinv p hp_mem).1]
      have h1 : p ≠ ext c₁.tl := fun h => by
        have : c₁.tl = q := isInvOn_inj hinv (hP _ (by simp)) hq_mem (h.symm.trans hqp.symm)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact h04 this
        · exact h05 this
      have h2 : p ≠ ext c₁.tr := fun h => by
        have : c₁.tr = q := isInvOn_inj hinv (hP _ (by simp)) hq_mem (h.symm.trans hqp.symm)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact h14 this
        · exact h15 this
      simp [h1, h2, hpq]
  have hCV :
      let r1 := contractList ext [(c₁.tl, c₁.tr), (c₁.bl, c₁.br)]
      let r2 := contractList r1.2 [(c₂.tl, c₂.bl), (c₂.tr, c₂.br)]
      let r0 := contractList ext [(c₁.tl, c₁.tr), (c₂.bl, c₂.br)]
      r1.1 + r2.1 = r0.1 ∧ AgreesOn r2.2 r0.2 (fun x => x ∈ allPorts rest) := by
    simp only [contractList, Nat.add_zero]
    have hinv1 := contract1_preserves_inv hinv (hP _ (by simp)) (hP _ (by simp)) h01
    have hl1' := hlink_keep c₁.bl c₂.tl (by simp) (by simp) hlink1
    have hl2' := hlink_keep c₁.br c₂.tr (by simp) (by simp) hlink2
    have hsym1 := contract1_symm hinv1
      ⟨hP _ (by simp), h02.symm, h12.symm⟩ ⟨hP _ (by simp), h03.symm, h13.symm⟩
    have br1 := contract1_bridge hinv1
      ⟨hP _ (by simp), h03.symm, h13.symm⟩ ⟨hP _ (by simp), h02.symm, h12.symm⟩
      ⟨hP _ (by simp), h04.symm, h14.symm⟩ ⟨hP _ (by simp), h06.symm, h16.symm⟩
      h23.symm h34 h36 h24 h26 h46 hl1'
    have p_br1 := contract1_congr br1.2
      ⟨⟨hP _ (by simp), h05.symm, h15.symm⟩, h35.symm, h25.symm, h45.symm, h56⟩
      ⟨⟨hP _ (by simp), h07.symm, h17.symm⟩, h37.symm, h27.symm, h47.symm, h67.symm⟩
    have hsym2 := contract1_symm hinv1
      ⟨hP _ (by simp), h03.symm, h13.symm⟩ ⟨hP _ (by simp), h06.symm, h16.symm⟩
    have br2 := contract1_bridge hinv1
      ⟨hP _ (by simp), h06.symm, h16.symm⟩ ⟨hP _ (by simp), h03.symm, h13.symm⟩
      ⟨hP _ (by simp), h05.symm, h15.symm⟩ ⟨hP _ (by simp), h07.symm, h17.symm⟩
      h36.symm h56.symm h67 h35 h37 h57 hl2'
    dsimp only at br1 p_br1 br2
    rw [hsym1] at *
    rw [hsym2] at br1 p_br1
    refine ⟨by omega, fun x hx => ?_⟩
    have hnot : x ∉ [c₁.tl, c₁.tr, c₁.bl, c₁.br, c₂.tl, c₂.tr, c₂.bl, c₂.br] :=
      fun hm => hdisj x hm hx
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot
    obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7⟩ := hnot
    have hxP := hrest_in x hx
    exact (p_br1.2 x ⟨⟨⟨hxP, n0, n1⟩, n3, n2, n4, n6⟩, n5, n7⟩).trans
      (br2.2 x ⟨⟨hxP, n0, n1⟩, n6, n3, n5, n7⟩)
  -- 4. Cup/Cap + Cup/Cap = contractList ext [(c1.tl, c1.tr), (c2.bl, c2.br)] + 1 internal loop!
  have hCC :
      let r1 := contractList ext [(c₁.tl, c₁.tr), (c₁.bl, c₁.br)]
      let r2 := contractList r1.2 [(c₂.tl, c₂.tr), (c₂.bl, c₂.br)]
      let r0 := contractList ext [(c₁.tl, c₁.tr), (c₂.bl, c₂.br)]
      r1.1 + r2.1 = r0.1 + 1 ∧ AgreesOn r2.2 r0.2 (fun x => x ∈ allPorts rest) := by
    simp only [contractList, Nat.add_zero]
    have hl1' := hlink_keep c₁.bl c₂.tl (by simp) (by simp) hlink1
    have hl2' := hlink_keep c₁.br c₂.tr (by simp) (by simp) hlink2
    let ext1 := (contract1 ext c₁.tl c₁.tr).2
    have hne_bl_br : ext1 c₁.bl ≠ c₁.br := by dsimp only [ext1]; rw [hl1']; exact h34.symm
    have h1_eq : contract1 ext1 c₁.bl c₁.br = (0, splice ext1 c₁.bl c₁.br) := by
      simp [contract1, hne_bl_br]
    have hsp_loop : splice ext1 c₁.bl c₁.br c₂.tl = c₂.tr := by
      unfold splice; dsimp only [ext1]; simp [hl1', hl2']
    have h2_eq : contract1 (splice ext1 c₁.bl c₁.br) c₂.tl c₂.tr = (1, splice ext1 c₁.bl c₁.br) := by
      simp [contract1, hsp_loop]
    have hsp_ag : AgreesOn (splice ext1 c₁.bl c₁.br) ext1
        (fun x => x ∈ allPorts (c₁ :: c₂ :: rest) ∧ x ≠ c₁.tl ∧ x ≠ c₁.tr ∧ x ≠ c₁.bl ∧ x ≠ c₁.br ∧ x ≠ c₂.tl ∧ x ≠ c₂.tr) := by
      intro x ⟨_, _, _, _, _, n4, n5⟩
      unfold splice; dsimp only [ext1]; simp [hl1', hl2', n4, n5]
    have p3 := contract1_congr hsp_ag
      ⟨hP _ (by simp), h06.symm, h16.symm, h26.symm, h36.symm, h46.symm, h56.symm⟩
      ⟨hP _ (by simp), h07.symm, h17.symm, h27.symm, h37.symm, h47.symm, h57.symm⟩
    change (contract1 ext c₁.tl c₁.tr).1 + (contract1 ext1 c₁.bl c₁.br).1 +
           ((contract1 (contract1 ext1 c₁.bl c₁.br).2 c₂.tl c₂.tr).1 +
            (contract1 (contract1 (contract1 ext1 c₁.bl c₁.br).2 c₂.tl c₂.tr).2 c₂.bl c₂.br).1) =
           (contract1 ext c₁.tl c₁.tr).1 + (contract1 ext1 c₂.bl c₂.br).1 + 1 ∧
           AgreesOn (contract1 (contract1 (contract1 ext1 c₁.bl c₁.br).2 c₂.tl c₂.tr).2 c₂.bl c₂.br).2
                    (contract1 ext1 c₂.bl c₂.br).2 (fun x => x ∈ allPorts rest)
    rw [h1_eq, h2_eq]
    refine ⟨by dsimp only; omega, fun x hx => ?_⟩
    have hnot : x ∉ [c₁.tl, c₁.tr, c₁.bl, c₁.br, c₂.tl, c₂.tr, c₂.bl, c₂.br] :=
      fun hm => hdisj x hm hx
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot
    obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7⟩ := hnot
    have hxP := hrest_in x hx
    exact p3.2 x ⟨⟨hxP, n0, n1, n2, n3, n4, n5⟩, n6, n7⟩
  -- Combine the 4 states!
  cases hs1 : c₁.sign <;> cases hs2 : c₂.sign
  · exact absurd (hs1.trans hs2.symm) hopp
  · -- c1.sign = false, c2.sign = true:
    dsimp only [bracketSum, Crossing.smoothEdges]
    simp only [hs1, hs2, beq_self_eq_true, beq_iff_eq, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
    rw [zLeft_distrib, zLeft_distrib]
    have rearr : ∀ (w1 w2 : Z13) (k1 k2 : Nat) (b : Z13),
        zMul (zMul w1 (dPow k1)) (zMul (zMul w2 (dPow k2)) b) =
        zMul (zMul (zMul w1 w2) (dPow (k1 + k2))) b := by
      intro w1 w2 k1 k2 b; rw [← zMul_assoc, dPow_add]; congr 1
      rw [zMul_assoc, ← zMul_assoc (dPow k1), zMul_comm (dPow k1) w2, zMul_assoc w2, ← zMul_assoc]
    rw [rearr, rearr, rearr, rearr]
    rw [hCV.1, hCC.1, hVV.1, hVC.1,
        bracketSum_congr hnd_rest hCV.2, bracketSum_congr hnd_rest hCC.2,
        bracketSum_congr hnd_rest hVV.2, bracketSum_congr hnd_rest hVC.2]
    rw [dPow_add _ 1, dPow_one]
    generalize (contractList ext [(c₁.tl, c₂.bl), (c₁.tr, c₂.br)]).1 = kV
    generalize bracketSum (contractList ext [(c₁.tl, c₂.bl), (c₁.tr, c₂.br)]).2 rest = bV
    generalize (contractList ext [(c₁.tl, c₁.tr), (c₂.bl, c₂.br)]).1 = kC
    generalize bracketSum (contractList ext [(c₁.tl, c₁.tr), (c₂.bl, c₂.br)]).2 rest = bC
    have hV_w : zMul Ainv13 A13 = 1 := by decide
    rw [hV_w, zOne_mul]
    have hC_sum : zAdd (zAdd (zMul (zMul (zMul A13 A13) (dPow kC)) bC)
                             (zMul (zMul (zMul A13 Ainv13) (zMul (dPow kC) 12)) bC))
                       (zMul (zMul (zMul Ainv13 Ainv13) (dPow kC)) bC) = 0 := by
      rw [← zRight_distrib, ← zRight_distrib]
      have hcoef : zAdd (zAdd (zMul (zMul A13 A13) (dPow kC))
                              (zMul (zMul A13 Ainv13) (zMul (dPow kC) 12)))
                        (zMul (zMul Ainv13 Ainv13) (dPow kC)) = 0 := by
        rw [zMul_comm (dPow kC) 12, ← zMul_assoc (zMul A13 Ainv13) 12, ← zRight_distrib, ← zRight_distrib]
        have : zAdd (zAdd (zMul A13 A13) (zMul (zMul A13 Ainv13) 12)) (zMul Ainv13 Ainv13) = 0 := by decide
        rw [this, zZero_mul]
      rw [hcoef, zZero_mul]
    rw [zAdd_comm (zMul (dPow kV) bV), ← zAdd_assoc, hC_sum, zZero_add]
  · -- c1.sign = true, c2.sign = false:
    dsimp only [bracketSum, Crossing.smoothEdges]
    simp only [hs1, hs2, beq_self_eq_true, beq_iff_eq, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
    rw [zLeft_distrib, zLeft_distrib]
    have rearr : ∀ (w1 w2 : Z13) (k1 k2 : Nat) (b : Z13),
        zMul (zMul w1 (dPow k1)) (zMul (zMul w2 (dPow k2)) b) =
        zMul (zMul (zMul w1 w2) (dPow (k1 + k2))) b := by
      intro w1 w2 k1 k2 b; rw [← zMul_assoc, dPow_add]; congr 1
      rw [zMul_assoc, ← zMul_assoc (dPow k1), zMul_comm (dPow k1) w2, zMul_assoc w2, ← zMul_assoc]
    rw [rearr, rearr, rearr, rearr]
    rw [hVC.1, hVV.1, hCC.1, hCV.1,
        bracketSum_congr hnd_rest hVC.2, bracketSum_congr hnd_rest hVV.2,
        bracketSum_congr hnd_rest hCC.2, bracketSum_congr hnd_rest hCV.2]
    rw [dPow_add _ 1, dPow_one]
    generalize (contractList ext [(c₁.tl, c₂.bl), (c₁.tr, c₂.br)]).1 = kV
    generalize bracketSum (contractList ext [(c₁.tl, c₂.bl), (c₁.tr, c₂.br)]).2 rest = bV
    generalize (contractList ext [(c₁.tl, c₁.tr), (c₂.bl, c₂.br)]).1 = kC
    generalize bracketSum (contractList ext [(c₁.tl, c₁.tr), (c₂.bl, c₂.br)]).2 rest = bC
    have hV_w : zMul A13 Ainv13 = 1 := by decide
    rw [hV_w, zOne_mul]
    have hC_sum : zAdd (zMul (zMul (zMul A13 A13) (dPow kC)) bC)
                       (zAdd (zMul (zMul (zMul Ainv13 A13) (zMul (dPow kC) 12)) bC)
                             (zMul (zMul (zMul Ainv13 Ainv13) (dPow kC)) bC)) = 0 := by
      rw [← zRight_distrib, ← zRight_distrib]
      have hcoef : zAdd (zMul (zMul A13 A13) (dPow kC))
                        (zAdd (zMul (zMul Ainv13 A13) (zMul (dPow kC) 12))
                              (zMul (zMul Ainv13 Ainv13) (dPow kC))) = 0 := by
        rw [zMul_comm (dPow kC) 12, ← zMul_assoc (zMul Ainv13 A13) 12, ← zRight_distrib, ← zRight_distrib]
        have : zAdd (zMul A13 A13) (zAdd (zMul (zMul Ainv13 A13) 12) (zMul Ainv13 Ainv13)) = 0 := by decide
        rw [this, zZero_mul]
      rw [hcoef, zZero_mul]
    rw [zAdd_comm (zMul (zMul (zMul A13 A13) (dPow kC)) bC), zAdd_assoc, hC_sum, zAdd_zero]
  · exact absurd (hs1.trans hs2.symm) hopp

-- Symmetry of a single crossing (horizontal flip and 90-degree rotations) preserves bracketSum!
private theorem bracketSum_crossing_equiv {ext : Nat → Nat} {c₁ c₂ : Crossing} {rest : List Crossing}
    (hnd1 : (allPorts (c₁ :: rest)).Nodup)
    (hinv1 : IsInvOn ext (fun x => x ∈ allPorts (c₁ :: rest)))
    (hA : let r1 := contractList ext (c₁.smoothEdges true)
          let r2 := contractList ext (c₂.smoothEdges true)
          r1.1 = r2.1 ∧ AgreesOn r1.2 r2.2 (fun x => x ∈ allPorts rest))
    (hB : let r1 := contractList ext (c₁.smoothEdges false)
          let r2 := contractList ext (c₂.smoothEdges false)
          r1.1 = r2.1 ∧ AgreesOn r1.2 r2.2 (fun x => x ∈ allPorts rest)) :
    bracketSum ext (c₁ :: rest) = bracketSum ext (c₂ :: rest) := by
  have hnd_rest : (allPorts rest).Nodup := by
    simp only [allPorts, List.flatMap_cons, Crossing.ports, List.cons_append, List.nil_append] at hnd1
    rw [List.nodup_cons, List.nodup_cons, List.nodup_cons, List.nodup_cons] at hnd1
    exact hnd1.2.2.2.2
  have _ := hinv1
  simp only [bracketSum]
  rw [hA.1, hB.1, bracketSum_congr hnd_rest hA.2, bracketSum_congr hnd_rest hB.2]

private theorem contract2_swap_order {ext : Nat → Nat} {P : Nat → Prop}
    (hinv : IsInvOn ext P) {a b c d : Nat}
    (ha : P a) (hb : P b) (hc : P c) (hd : P d)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (contractList ext [(a, b), (c, d)]).1 = (contractList ext [(c, d), (a, b)]).1 ∧
    AgreesOn (contractList ext [(a, b), (c, d)]).2 (contractList ext [(c, d), (a, b)]).2
      (fun x => P x ∧ x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d) := by
  simp only [contractList, Nat.add_zero]
  exact contract1_comm hinv ha hb hc hd hab hac had hbc hbd hcd

private theorem contract2_symm_both {ext : Nat → Nat} {P : Nat → Prop}
    (hinv : IsInvOn ext P) {a b c d : Nat}
    (ha : P a) (hb : P b) (hc : P c) (hd : P d)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    contractList ext [(a, b), (c, d)] = contractList ext [(b, a), (d, c)] := by
  simp only [contractList, Nat.add_zero]
  have h1 := contract1_symm hinv ha hb
  have hinv1 := contract1_preserves_inv hinv ha hb hab
  have h2 := contract1_symm hinv1 ⟨hc, hac.symm, hbc.symm⟩ ⟨hd, had.symm, hbd.symm⟩
  rw [h1] at h2 ⊢
  rw [h2]

-- Horizontal flip: swaps tl <-> tr and bl <-> br (preserves sign and bracketSum!)
private def flipH (c : Crossing) : Crossing := ⟨c.sign, c.tr, c.tl, c.br, c.bl⟩

private theorem bracketSum_flipH {ext : Nat → Nat} {c : Crossing} {rest : List Crossing}
    (hnd : (allPorts (c :: rest)).Nodup)
    (hinv : IsInvOn ext (fun x => x ∈ allPorts (c :: rest))) :
    bracketSum ext (c :: rest) = bracketSum ext (flipH c :: rest) := by
  have hnd' := hnd
  simp only [allPorts, List.flatMap_cons, Crossing.ports, List.cons_append, List.nil_append] at hnd'
  rw [List.nodup_cons] at hnd'; have ⟨h_tl, hnd1⟩ := hnd'
  rw [List.nodup_cons] at hnd1; have ⟨h_tr, hnd2⟩ := hnd1
  rw [List.nodup_cons] at hnd2; have ⟨h_bl, hnd3⟩ := hnd2
  rw [List.nodup_cons] at hnd3; have ⟨h_br, _⟩ := hnd3
  simp only [List.mem_cons, not_or] at h_tl h_tr h_bl h_br
  have h01 := h_tl.1; have h02 := h_tl.2.1; have h03 := h_tl.2.2.1
  have h12 := h_tr.1; have h13 := h_tr.2.1; have h23 := h_bl.1
  have hP : ∀ x, x ∈ [c.tl, c.tr, c.bl, c.br] → x ∈ allPorts (c :: rest) := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp [allPorts, List.flatMap_cons, Crossing.ports]
  have hnot : ∀ x, x ∈ allPorts rest → x ≠ c.tl ∧ x ≠ c.tr ∧ x ≠ c.bl ∧ x ≠ c.br := by
    intro x hx
    exact ⟨fun h => h_tl.2.2.2 (h ▸ hx), fun h => h_tr.2.2 (h ▸ hx),
           fun h => h_bl.2 (h ▸ hx), fun h => h_br (h ▸ hx)⟩
  have hrest_in : ∀ x, x ∈ allPorts rest → x ∈ allPorts (c :: rest) := by
    intro x hx; simp only [allPorts, List.flatMap_cons, List.mem_append]; exact Or.inr hx
  have hbranch : ∀ b : Bool,
      (contractList ext (c.smoothEdges b)).1 = (contractList ext ((flipH c).smoothEdges b)).1 ∧
      AgreesOn (contractList ext (c.smoothEdges b)).2 (contractList ext ((flipH c).smoothEdges b)).2
        (fun x => x ∈ allPorts rest) := by
    intro b
    unfold Crossing.smoothEdges flipH
    dsimp only
    split
    · have hc := contract2_swap_order hinv (hP _ (by simp)) (hP _ (by simp)) (hP _ (by simp)) (hP _ (by simp))
        h02 h01 h03 (Ne.symm h12) h23 h13
      exact ⟨hc.1, fun x hx => hc.2 x ⟨hrest_in x hx, (hnot x hx).1, (hnot x hx).2.2.1,
                                        (hnot x hx).2.1, (hnot x hx).2.2.2⟩⟩
    · have hc := contract2_symm_both hinv (hP _ (by simp)) (hP _ (by simp)) (hP _ (by simp)) (hP _ (by simp))
        h01 h02 h03 h12 h13
      rw [hc]; exact ⟨rfl, fun _ _ => rfl⟩
  exact bracketSum_crossing_equiv hnd hinv (hbranch true) (hbranch false)

-- R1 left curl: ext c.tl = c.bl (immediate from bracketSum_flipH + bracketSum_r1_right!)
private theorem bracketSum_r1_left {ext : Nat → Nat} {c : Crossing} {rest : List Crossing}
    (hnd : (allPorts (c :: rest)).Nodup)
    (hinv : IsInvOn ext (fun x => x ∈ allPorts (c :: rest)))
    (hcurl : ext c.tl = c.bl) :
    let r := contract1 ext c.tr c.br
    zMul (if c.sign then negAinv3 else negA3) (bracketSum ext (c :: rest)) =
    zMul (dPow r.1) (bracketSum r.2 rest) := by
  rw [bracketSum_flipH hnd hinv]
  have hnd' : (allPorts (flipH c :: rest)).Nodup := by
    have hnd_app : (c.ports ++ allPorts rest).Nodup := by simpa [allPorts, List.flatMap_cons] using hnd
    rw [List.nodup_append] at hnd_app
    have hnd_f : (flipH c).ports.Nodup := by
      have h4 := hnd_app.1
      simp only [Crossing.ports, flipH, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h4 ⊢
      obtain ⟨⟨h1, h2, h3⟩, ⟨h5, h6⟩, h8, _⟩ := h4
      exact ⟨⟨Ne.symm h1, h6, h5⟩, ⟨h3, h2⟩, Ne.symm h8, fun h => h, List.nodup_nil⟩
    have hiff : ∀ x, x ∈ (flipH c).ports ↔ x ∈ c.ports := by
      intro x; simp only [Crossing.ports, flipH, List.mem_cons, List.not_mem_nil, or_false]
      constructor <;> (intro h; rcases h with rfl | rfl | rfl | rfl <;> simp)
    have : ((flipH c).ports ++ allPorts rest).Nodup :=
      List.nodup_append.mpr ⟨hnd_f, hnd_app.2.1, fun a ha b hb => hnd_app.2.2 a ((hiff a).mp ha) b hb⟩
    simpa [allPorts, List.flatMap_cons] using this
  have hinv' : IsInvOn ext (fun x => x ∈ allPorts (flipH c :: rest)) := by
    have hiff : ∀ x, x ∈ allPorts (flipH c :: rest) ↔ x ∈ allPorts (c :: rest) := by
      intro x
      simp only [allPorts, List.flatMap_cons, Crossing.ports, flipH, List.cons_append,
                 List.nil_append, List.mem_cons]
      constructor
      · intro h; rcases h with rfl | rfl | rfl | rfl | h
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
      · intro h; rcases h with rfl | rfl | rfl | rfl | h
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    intro x hx
    have ⟨a, b, c⟩ := hinv x ((hiff x).mp hx)
    exact ⟨a, b, (hiff _).mpr c⟩
  have hr := bracketSum_r1_right hnd' hinv' hcurl
  dsimp only [flipH] at hr
  exact hr

-- 90-degree rotation of a crossing (negates sign, preserves bracketSum!)
private def rot90 (c : Crossing) : Crossing := ⟨!c.sign, c.bl, c.tl, c.br, c.tr⟩
private def rot90b (c : Crossing) : Crossing := ⟨!c.sign, c.bl, c.br, c.tl, c.tr⟩

private theorem bracketSum_rot90 {ext : Nat → Nat} {c : Crossing} {rest : List Crossing}
    (hnd : (allPorts (c :: rest)).Nodup)
    (hinv : IsInvOn ext (fun x => x ∈ allPorts (c :: rest))) :
    bracketSum ext (c :: rest) = bracketSum ext (rot90 c :: rest) := by
  have hnd' := hnd
  simp only [allPorts, List.flatMap_cons, Crossing.ports, List.cons_append, List.nil_append] at hnd'
  rw [List.nodup_cons] at hnd'; have ⟨h_tl, hnd1⟩ := hnd'
  rw [List.nodup_cons] at hnd1; have ⟨h_tr, hnd2⟩ := hnd1
  rw [List.nodup_cons] at hnd2; have ⟨h_bl, hnd3⟩ := hnd2
  rw [List.nodup_cons] at hnd3; have ⟨h_br, _⟩ := hnd3
  simp only [List.mem_cons, not_or] at h_tl h_tr h_bl h_br
  have h01 := h_tl.1; have h02 := h_tl.2.1; have h03 := h_tl.2.2.1
  have h12 := h_tr.1; have h13 := h_tr.2.1; have h23 := h_bl.1
  have hP : ∀ x, x ∈ [c.tl, c.tr, c.bl, c.br] → x ∈ allPorts (c :: rest) := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp [allPorts, List.flatMap_cons, Crossing.ports]
  have hnot : ∀ x, x ∈ allPorts rest → x ≠ c.tl ∧ x ≠ c.tr ∧ x ≠ c.bl ∧ x ≠ c.br := by
    intro x hx
    exact ⟨fun h => h_tl.2.2.2 (h ▸ hx), fun h => h_tr.2.2 (h ▸ hx),
           fun h => h_bl.2 (h ▸ hx), fun h => h_br (h ▸ hx)⟩
  have hrest_in : ∀ x, x ∈ allPorts rest → x ∈ allPorts (c :: rest) := by
    intro x hx; simp only [allPorts, List.flatMap_cons, List.mem_append]; exact Or.inr hx
  have hbranch : ∀ b : Bool,
      (contractList ext (c.smoothEdges b)).1 = (contractList ext ((rot90 c).smoothEdges b)).1 ∧
      AgreesOn (contractList ext (c.smoothEdges b)).2 (contractList ext ((rot90 c).smoothEdges b)).2
        (fun x => x ∈ allPorts rest) := by
    intro b
    unfold Crossing.smoothEdges rot90
    dsimp only
    cases hs : c.sign <;> cases b <;> simp only [Bool.not_true, Bool.not_false, beq_self_eq_true,
      beq_iff_eq, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
    · -- false, false: vertical [(tl, bl), (tr, br)] vs [(bl, tl), (br, tr)]
      have hc := contract2_symm_both hinv (hP _ (by simp)) (hP _ (by simp)) (hP _ (by simp)) (hP _ (by simp))
        h02 h01 h03 (Ne.symm h12) h23
      rw [hc]; exact ⟨rfl, fun _ _ => rfl⟩
    · -- false, true: cup [(tl, tr), (bl, br)] vs [(bl, br), (tl, tr)]
      have hc := contract2_swap_order hinv (hP _ (by simp)) (hP _ (by simp)) (hP _ (by simp)) (hP _ (by simp))
        h01 h02 h03 h12 h13 h23
      exact ⟨hc.1, fun x hx => hc.2 x ⟨hrest_in x hx, (hnot x hx).1, (hnot x hx).2.1,
                                        (hnot x hx).2.2.1, (hnot x hx).2.2.2⟩⟩
    · -- true, false: cup [(tl, tr), (bl, br)] vs [(bl, br), (tl, tr)]
      have hc := contract2_swap_order hinv (hP _ (by simp)) (hP _ (by simp)) (hP _ (by simp)) (hP _ (by simp))
        h01 h02 h03 h12 h13 h23
      exact ⟨hc.1, fun x hx => hc.2 x ⟨hrest_in x hx, (hnot x hx).1, (hnot x hx).2.1,
                                        (hnot x hx).2.2.1, (hnot x hx).2.2.2⟩⟩
    · -- true, true: vertical [(tl, bl), (tr, br)] vs [(bl, tl), (br, tr)]
      have hc := contract2_symm_both hinv (hP _ (by simp)) (hP _ (by simp)) (hP _ (by simp)) (hP _ (by simp))
        h02 h01 h03 (Ne.symm h12) h23
      rw [hc]; exact ⟨rfl, fun _ _ => rfl⟩
  exact bracketSum_crossing_equiv hnd hinv (hbranch true) (hbranch false)

/-- Equivalence relation on abstract virtual link diagrams generated by:
    - Crossing reordering (`swap`) and bijective port relabeling (`relab`)
      (virtual detour moves VR1, VR2, VR3, Mixed are built into `VDiagram`!)
    - Classical Reidemeister I (`r1Right`, `r1Left`, both signs)
    - Classical Reidemeister II (`r2`, both sign orders)
    - Classical Reidemeister III (`r3`, braid-like `s1 s2 s1 <-> s2 s1 s2`, both signs;
      recall Polyak 2010: R1 + R2 + braid-like R3 generate all oriented R3 moves). -/
inductive VDiagramEquiv : VDiagram → VDiagram → Prop where
  | refl (D) : VDiagramEquiv D D
  | symm {D₁ D₂} : VDiagramEquiv D₁ D₂ → VDiagramEquiv D₂ D₁
  | trans {D₁ D₂ D₃} : VDiagramEquiv D₁ D₂ → VDiagramEquiv D₂ D₃ → VDiagramEquiv D₁ D₃
  | swap (c₁ c₂ : Crossing) (rest : List Crossing) (ext : Nat → Nat) (fl : Nat)
      (hnd1 : (allPorts (c₁ :: c₂ :: rest)).Nodup)
      (hinv1 : IsInvOn ext (fun x => x ∈ allPorts (c₁ :: c₂ :: rest)))
      (hnd2 : (allPorts (c₂ :: c₁ :: rest)).Nodup)
      (hinv2 : IsInvOn ext (fun x => x ∈ allPorts (c₂ :: c₁ :: rest))) :
      VDiagramEquiv ⟨c₁ :: c₂ :: rest, ext, fl, hnd1, hinv1⟩
                    ⟨c₂ :: c₁ :: rest, ext, fl, hnd2, hinv2⟩
  | relab (D : VDiagram) (f g : Nat → Nat)
      (hfg : ∀ x, f (g x) = x) (hgf : ∀ x, g (f x) = x)
      (hnd2 : (allPorts (D.crossings.map (relabCrossing f))).Nodup)
      (hinv2 : IsInvOn (fun y => f (D.ext (g y)))
                 (fun x => x ∈ allPorts (D.crossings.map (relabCrossing f)))) :
      VDiagramEquiv D ⟨D.crossings.map (relabCrossing f), fun y => f (D.ext (g y)),
                       D.freeLoops, hnd2, hinv2⟩
  | r1Right (c : Crossing) (rest : List Crossing) (ext : Nat → Nat) (fl : Nat)
      (hnd1 : (allPorts (c :: rest)).Nodup)
      (hinv1 : IsInvOn ext (fun x => x ∈ allPorts (c :: rest)))
      (hcurl : ext c.tr = c.br)
      (hnd2 : (allPorts rest).Nodup)
      (hinv2 : IsInvOn (contract1 ext c.tl c.bl).2 (fun x => x ∈ allPorts rest)) :
      VDiagramEquiv ⟨c :: rest, ext, fl, hnd1, hinv1⟩
                    ⟨rest, (contract1 ext c.tl c.bl).2, fl + (contract1 ext c.tl c.bl).1, hnd2, hinv2⟩
  | r1Left (c : Crossing) (rest : List Crossing) (ext : Nat → Nat) (fl : Nat)
      (hnd1 : (allPorts (c :: rest)).Nodup)
      (hinv1 : IsInvOn ext (fun x => x ∈ allPorts (c :: rest)))
      (hcurl : ext c.tl = c.bl)
      (hnd2 : (allPorts rest).Nodup)
      (hinv2 : IsInvOn (contract1 ext c.tr c.br).2 (fun x => x ∈ allPorts rest)) :
      VDiagramEquiv ⟨c :: rest, ext, fl, hnd1, hinv1⟩
                    ⟨rest, (contract1 ext c.tr c.br).2, fl + (contract1 ext c.tr c.br).1, hnd2, hinv2⟩
  | r2 (c₁ c₂ : Crossing) (rest : List Crossing) (ext : Nat → Nat) (fl : Nat)
      (hnd1 : (allPorts (c₁ :: c₂ :: rest)).Nodup)
      (hinv1 : IsInvOn ext (fun x => x ∈ allPorts (c₁ :: c₂ :: rest)))
      (hopp : c₁.sign ≠ c₂.sign)
      (hlink1 : ext c₁.bl = c₂.tl) (hlink2 : ext c₁.br = c₂.tr)
      (hnd2 : (allPorts rest).Nodup)
      (hinv2 : IsInvOn (contractList ext [(c₁.tl, c₂.bl), (c₁.tr, c₂.br)]).2
                 (fun x => x ∈ allPorts rest)) :
      VDiagramEquiv ⟨c₁ :: c₂ :: rest, ext, fl, hnd1, hinv1⟩
                    ⟨rest, (contractList ext [(c₁.tl, c₂.bl), (c₁.tr, c₂.br)]).2,
                     fl + (contractList ext [(c₁.tl, c₂.bl), (c₁.tr, c₂.br)]).1, hnd2, hinv2⟩
  | r3 (sg : Bool) (t0 t1 t2 b0 b1 b2 m0 m0' m1 m1' n1 n1' p1 p1' p2 p2' q1 q1' : Nat)
      (rest : List Crossing) (extL extR : Nat → Nat) (fl : Nat)
      (hndL : (allPorts (⟨sg, t0, t1, m0, m1⟩ :: ⟨sg, m1', t2, n1, b2⟩ :: ⟨sg, m0', n1', b0, b1⟩ :: rest)).Nodup)
      (hinvL : IsInvOn extL (fun x => x ∈ allPorts (⟨sg, t0, t1, m0, m1⟩ :: ⟨sg, m1', t2, n1, b2⟩ :: ⟨sg, m0', n1', b0, b1⟩ :: rest)))
      (hndR : (allPorts (⟨sg, t1, t2, p1, p2⟩ :: ⟨sg, t0, p1', b0, q1⟩ :: ⟨sg, q1', p2', b1, b2⟩ :: rest)).Nodup)
      (hinvR : IsInvOn extR (fun x => x ∈ allPorts (⟨sg, t1, t2, p1, p2⟩ :: ⟨sg, t0, p1', b0, q1⟩ :: ⟨sg, q1', p2', b1, b2⟩ :: rest)))
      (hLm0 : extL m0 = m0') (hLm1 : extL m1 = m1') (hLn1 : extL n1 = n1')
      (hRp1 : extR p1 = p1') (hRp2 : extR p2 = p2') (hRq1 : extR q1 = q1')
      (hag : AgreesOn extL extR (fun x => x ∈ [t0, t1, t2, b0, b1, b2] ++ allPorts rest)) :
      VDiagramEquiv
        ⟨⟨sg, t0, t1, m0, m1⟩ :: ⟨sg, m1', t2, n1, b2⟩ :: ⟨sg, m0', n1', b0, b1⟩ :: rest, extL, fl, hndL, hinvL⟩
        ⟨⟨sg, t1, t2, p1, p2⟩ :: ⟨sg, t0, p1', b0, q1⟩ :: ⟨sg, q1', p2', b1, b2⟩ :: rest, extR, fl, hndR, hinvR⟩

-- Local isomorphism invariance of bracketSum (only needs f injective on allPorts cs!)
private theorem contract1_iso {ext₁ ext₂ : Nat → Nat} {P : Nat → Prop}
    {f : Nat → Nat} (hinj : ∀ x y, P x → P y → f x = f y → x = y)
    (hinv1 : IsInvOn ext₁ P)
    (hmap : ∀ x, P x → ext₂ (f x) = f (ext₁ x))
    {a b : Nat} (ha : P a) (hb : P b) :
    (contract1 ext₂ (f a) (f b)).1 = (contract1 ext₁ a b).1 ∧
    ∀ x, P x → x ≠ a → x ≠ b → (contract1 ext₂ (f a) (f b)).2 (f x) = f ((contract1 ext₁ a b).2 x) := by
  have heq : (ext₂ (f a) = f b) ↔ (ext₁ a = b) := by
    rw [hmap a ha]
    exact ⟨fun h => hinj _ _ (hinv1 a ha).2.2 hb h, fun h => by rw [h]⟩
  unfold contract1
  by_cases h : ext₁ a = b
  · have h' : ext₂ (f a) = f b := heq.mpr h
    simp only [h, h', ite_true, true_and]
    intro x hx _ _; exact hmap x hx
  · have h' : ext₂ (f a) ≠ f b := fun hc => h (heq.mp hc)
    simp only [h, h', ite_false, true_and]
    intro x hx _ _
    unfold splice
    rw [hmap a ha, hmap b hb, hmap x hx]
    have h1 : (f x = f (ext₁ a)) ↔ (x = ext₁ a) :=
      ⟨fun hc => hinj _ _ hx (hinv1 a ha).2.2 hc, fun hc => by rw [hc]⟩
    have h2 : (f x = f (ext₁ b)) ↔ (x = ext₁ b) :=
      ⟨fun hc => hinj _ _ hx (hinv1 b hb).2.2 hc, fun hc => by rw [hc]⟩
    by_cases hx1 : x = ext₁ a
    · simp [hx1]
    · by_cases hx2 : x = ext₁ b
      · have hne1 : ext₁ b ≠ ext₁ a := fun hc => hx1 (hx2.trans hc)
        have hne2 : f (ext₁ b) ≠ f (ext₁ a) := fun hc => hne1 (hinj _ _ (hinv1 b hb).2.2 (hinv1 a ha).2.2 hc)
        simp [hx2, hne1, hne2]
      · have hx1' : f x ≠ f (ext₁ a) := fun hc => hx1 (h1.mp hc)
        have hx2' : f x ≠ f (ext₁ b) := fun hc => hx2 (h2.mp hc)
        simp [hx1, hx1', hx2, hx2']

private theorem bracketSum_iso {ext₁ ext₂ : Nat → Nat} {cs : List Crossing} {f : Nat → Nat}
    (hnd : (allPorts cs).Nodup)
    (hinv1 : IsInvOn ext₁ (fun x => x ∈ allPorts cs))
    (hinj : ∀ x y, x ∈ allPorts cs → y ∈ allPorts cs → f x = f y → x = y)
    (hmap : ∀ x, x ∈ allPorts cs → ext₂ (f x) = f (ext₁ x)) :
    bracketSum ext₂ (cs.map (relabCrossing f)) = bracketSum ext₁ cs := by
  induction cs generalizing ext₁ ext₂ with
  | nil => rfl
  | cons c rest ih =>
    have hnd' := hnd
    simp only [allPorts, List.flatMap_cons, Crossing.ports, List.cons_append, List.nil_append] at hnd'
    rw [List.nodup_cons] at hnd'; have ⟨h_tl, hnd1⟩ := hnd'
    rw [List.nodup_cons] at hnd1; have ⟨h_tr, hnd2⟩ := hnd1
    rw [List.nodup_cons] at hnd2; have ⟨h_bl, hnd3⟩ := hnd2
    rw [List.nodup_cons] at hnd3; have ⟨h_br, hnd_rest⟩ := hnd3
    simp only [List.mem_cons, not_or] at h_tl h_tr h_bl h_br
    have h01 := h_tl.1; have h02 := h_tl.2.1; have h03 := h_tl.2.2.1
    have h12 := h_tr.1; have h13 := h_tr.2.1; have h23 := h_bl.1
    have hnot : ∀ x, x ∈ allPorts rest → x ≠ c.tl ∧ x ≠ c.tr ∧ x ≠ c.bl ∧ x ≠ c.br := by
      intro x hx
      exact ⟨fun h => h_tl.2.2.2 (h ▸ hx), fun h => h_tr.2.2 (h ▸ hx),
             fun h => h_bl.2 (h ▸ hx), fun h => h_br (h ▸ hx)⟩
    have hrest_in : ∀ x, x ∈ allPorts rest → x ∈ allPorts (c :: rest) := by
      intro x hx; simp only [allPorts, List.flatMap_cons, List.mem_append]; exact Or.inr hx
    have hP : ∀ x, x ∈ [c.tl, c.tr, c.bl, c.br] → x ∈ allPorts (c :: rest) := by
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> simp [allPorts, List.flatMap_cons, Crossing.ports]
    have hstep : ∀ b : Bool,
        let r1 := contractList ext₁ (c.smoothEdges b)
        let r2 := contractList ext₂ ((relabCrossing f c).smoothEdges b)
        r2.1 = r1.1 ∧ bracketSum r2.2 (rest.map (relabCrossing f)) = bracketSum r1.2 rest := by
      intro b
      unfold Crossing.smoothEdges relabCrossing
      dsimp only
      split
      · simp only [contractList, Nat.add_zero]
        have s1 := contract1_iso hinj hinv1 hmap (a := c.tl) (b := c.bl) (hP _ (by simp)) (hP _ (by simp))
        have hinv_a := contract1_preserves_inv hinv1 (hP _ (by simp)) (hP _ (by simp)) h02
        have s2 := contract1_iso (fun x y hx hy => hinj x y hx.1 hy.1) hinv_a
          (fun x hx => s1.2 x hx.1 hx.2.1 hx.2.2) (a := c.tr) (b := c.br)
          ⟨hP _ (by simp), Ne.symm h01, h12⟩ ⟨hP _ (by simp), Ne.symm h03, Ne.symm h23⟩
        refine ⟨by rw [s1.1, s2.1], ih hnd_rest ?_ (fun x y hx hy => hinj x y (hrest_in x hx) (hrest_in y hy)) ?_⟩
        · have hinv_b := contract1_preserves_inv hinv_a
            ⟨hP _ (by simp), Ne.symm h01, h12⟩ ⟨hP _ (by simp), Ne.symm h03, Ne.symm h23⟩ h13
          intro x hx
          have ⟨i1, i2, ⟨⟨i3, i4, i5⟩, i6, i7⟩⟩ := hinv_b x
            ⟨⟨hrest_in x hx, (hnot x hx).1, (hnot x hx).2.2.1⟩, (hnot x hx).2.1, (hnot x hx).2.2.2⟩
          refine ⟨i1, i2, ?_⟩
          simp only [allPorts, List.flatMap_cons, Crossing.ports, List.cons_append, List.nil_append,
                     List.mem_cons] at i3
          rcases i3 with h | h | h | h | h
          · exact absurd h i4
          · exact absurd h i6
          · exact absurd h i5
          · exact absurd h i7
          · exact h
        · intro x hx
          exact s2.2 x ⟨hrest_in x hx, (hnot x hx).1, (hnot x hx).2.2.1⟩ (hnot x hx).2.1 (hnot x hx).2.2.2
      · simp only [contractList, Nat.add_zero]
        have s1 := contract1_iso hinj hinv1 hmap (a := c.tl) (b := c.tr) (hP _ (by simp)) (hP _ (by simp))
        have hinv_a := contract1_preserves_inv hinv1 (hP _ (by simp)) (hP _ (by simp)) h01
        have s2 := contract1_iso (fun x y hx hy => hinj x y hx.1 hy.1) hinv_a
          (fun x hx => s1.2 x hx.1 hx.2.1 hx.2.2) (a := c.bl) (b := c.br)
          ⟨hP _ (by simp), Ne.symm h02, Ne.symm h12⟩ ⟨hP _ (by simp), Ne.symm h03, Ne.symm h13⟩
        refine ⟨by rw [s1.1, s2.1], ih hnd_rest ?_ (fun x y hx hy => hinj x y (hrest_in x hx) (hrest_in y hy)) ?_⟩
        · have hinv_b := contract1_preserves_inv hinv_a
            ⟨hP _ (by simp), Ne.symm h02, Ne.symm h12⟩ ⟨hP _ (by simp), Ne.symm h03, Ne.symm h13⟩ h23
          intro x hx
          have ⟨i1, i2, ⟨⟨i3, i4, i5⟩, i6, i7⟩⟩ := hinv_b x
            ⟨⟨hrest_in x hx, (hnot x hx).1, (hnot x hx).2.1⟩, (hnot x hx).2.2.1, (hnot x hx).2.2.2⟩
          refine ⟨i1, i2, ?_⟩
          simp only [allPorts, List.flatMap_cons, Crossing.ports, List.cons_append, List.nil_append,
                     List.mem_cons] at i3
          rcases i3 with h | h | h | h | h
          · exact absurd h i4
          · exact absurd h i5
          · exact absurd h i6
          · exact absurd h i7
          · exact h
        · intro x hx
          exact s2.2 x ⟨hrest_in x hx, (hnot x hx).1, (hnot x hx).2.1⟩ (hnot x hx).2.2.1 (hnot x hx).2.2.2
    have hA := hstep true
    have hB := hstep false
    simp only [List.map_cons, bracketSum]
    rw [hA.1, hA.2, hB.1, hB.2]

-- R3 invariance via Kauffman's 1987 reduction to R2 + local isomorphism!
-- Helper: contracting (a, b) where ext a = c (c != b) gives k = 0 and splices c <-> ext b
private theorem contract1_splice_one {ext : Nat → Nat} {P : Nat → Prop}
    (_hinv : IsInvOn ext P) {a b c : Nat}
    (_ha : P a) (_hb : P b) (_hc : P c) (_hab : a ≠ b) (hbc : b ≠ c) (hac : ext a = c) :
    (contract1 ext a b).1 = 0 ∧
    (contract1 ext a b).2 = splice ext a b := by
  have hne : ext a ≠ b := by rw [hac]; exact hbc.symm
  simp [contract1, hne]

private theorem bracketSum_r3_vert_phiL
    (sg : Bool) (t0 t1 t2 b0 b1 b2 m0 m0' m1 m1' n1 n1' p1 p1' p2 p2' q1 q1' : Nat)
    (rest : List Crossing) (extL extR : Nat → Nat)
    (hndL : (allPorts (⟨sg, t0, t1, m0, m1⟩ :: ⟨sg, m1', t2, n1, b2⟩ :: ⟨sg, m0', n1', b0, b1⟩ :: rest)).Nodup)
    (hinvL : IsInvOn extL (fun x => x ∈ allPorts (⟨sg, t0, t1, m0, m1⟩ :: ⟨sg, m1', t2, n1, b2⟩ :: ⟨sg, m0', n1', b0, b1⟩ :: rest)))
    (hndR : (allPorts (⟨sg, t1, t2, p1, p2⟩ :: ⟨sg, t0, p1', b0, q1⟩ :: ⟨sg, q1', p2', b1, b2⟩ :: rest)).Nodup)
    (hinvR : IsInvOn extR (fun x => x ∈ allPorts (⟨sg, t1, t2, p1, p2⟩ :: ⟨sg, t0, p1', b0, q1⟩ :: ⟨sg, q1', p2', b1, b2⟩ :: rest)))
    (hLm0 : extL m0 = m0') (hLm1 : extL m1 = m1') (hLn1 : extL n1 = n1')
    (hRp1 : extR p1 = p1') (hRp2 : extR p2 = p2') (hRq1 : extR q1 = q1')
    (hag : AgreesOn extL extR (fun x => x ∈ [t0, t1, t2, b0, b1, b2] ++ allPorts rest))
    (y : Nat) (hy : y ∈ [t0, t1, t2, b0, b1, b2] ++ allPorts rest) :
    splice (splice extL m0' b0) n1' b1 (if y = b0 then m0 else if y = b1 then n1 else y) =
    (if extL y = b0 then m0 else if extL y = b1 then n1 else extL y) := by
  let c1 : Crossing := ⟨sg, t0, t1, m0, m1⟩
  let c2 : Crossing := ⟨sg, m1', t2, n1, b2⟩
  let c3 : Crossing := ⟨sg, m0', n1', b0, b1⟩
  let d1 : Crossing := ⟨sg, t1, t2, p1, p2⟩
  let d2 : Crossing := ⟨sg, t0, p1', b0, q1⟩
  let d3 : Crossing := ⟨sg, q1', p2', b1, b2⟩
  -- Swap c3 to the front of LHS: c1 :: c2 :: c3 :: rest -> c3 :: c1 :: c2 :: rest
  have hndL_list : ([t0, t1, m0, m1, m1', t2, n1, b2, m0', n1', b0, b1] ++ allPorts rest).Nodup := by
    simpa [allPorts, List.flatMap_cons, Crossing.ports, List.append_assoc] using hndL
  have hndR_list : ([t1, t2, p1, p2, t0, p1', b0, q1, q1', p2', b1, b2] ++ allPorts rest).Nodup := by
    simpa [allPorts, List.flatMap_cons, Crossing.ports, List.append_assoc] using hndR
  have hndL12 : [t0, t1, m0, m1, m1', t2, n1, b2, m0', n1', b0, b1].Nodup := (List.nodup_append.mp hndL_list).1
  have hndR12 : [t1, t2, p1, p2, t0, p1', b0, q1, q1', p2', b1, b2].Nodup := (List.nodup_append.mp hndR_list).1
  have hnd_rest : (allPorts rest).Nodup := (List.nodup_append.mp hndL_list).2.1
  have hdisjL : ∀ x, x ∈ [t0, t1, m0, m1, m1', t2, n1, b2, m0', n1', b0, b1] → x ∉ allPorts rest :=
    fun x hx hm => (List.nodup_append.mp hndL_list).2.2 x hx x hm rfl
  have hdisjR : ∀ x, x ∈ [t1, t2, p1, p2, t0, p1', b0, q1, q1', p2', b1, b2] → x ∉ allPorts rest :=
    fun x hx hm => (List.nodup_append.mp hndR_list).2.2 x hx x hm rfl
  have hneL : ∀ (i j : Nat) (hi : i < 12) (hj : j < 12), i ≠ j →
      ([t0, t1, m0, m1, m1', t2, n1, b2, m0', n1', b0, b1][i]'(by simp [hi])) ≠
      ([t0, t1, m0, m1, m1', t2, n1, b2, m0', n1', b0, b1][j]'(by simp [hj])) :=
    fun i j hi hj hij => nodup_getElem_ne hndL12 (by simp [hi]) (by simp [hj]) hij
  have hneR : ∀ (i j : Nat) (hi : i < 12) (hj : j < 12), i ≠ j →
      ([t1, t2, p1, p2, t0, p1', b0, q1, q1', p2', b1, b2][i]'(by simp [hi])) ≠
      ([t1, t2, p1, p2, t0, p1', b0, q1, q1', p2', b1, b2][j]'(by simp [hj])) :=
    fun i j hi hj hij => nodup_getElem_ne hndR12 (by simp [hi]) (by simp [hj]) hij
  -- Both rL.1 and rR.1 are 0!
  have hPL_all : ∀ x, x ∈ [t0, t1, m0, m1, m1', t2, n1, b2, m0', n1', b0, b1] →
      x ∈ allPorts (c1 :: c2 :: c3 :: rest) := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [allPorts, List.flatMap_cons, Crossing.ports, c1, c2, c3]
  have hPR_all : ∀ x, x ∈ [t1, t2, p1, p2, t0, p1', b0, q1, q1', p2', b1, b2] →
      x ∈ allPorts (d1 :: d2 :: d3 :: rest) := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [allPorts, List.flatMap_cons, Crossing.ports, d1, d2, d3]
  have hLm0' : extL m0' = m0 := by rw [← hLm0, (hinvL m0 (hPL_all _ (by simp))).1]
  have hLn1' : extL n1' = n1 := by rw [← hLn1, (hinvL n1 (hPL_all _ (by simp))).1]
  have hRp1' : extR p1' = p1 := by rw [← hRp1, (hinvR p1 (hPR_all _ (by simp))).1]
  have hRp2' : extR p2' = p2 := by rw [← hRp2, (hinvR p2 (hPR_all _ (by simp))).1]
  have hLm0'_ne_b0 : extL m0' ≠ b0 := by rw [hLm0']; exact hneL 2 10 (by decide) (by decide) (by decide)
  have hL_s1 : contract1 extL m0' b0 = (0, splice extL m0' b0) := by simp [contract1, hLm0'_ne_b0]
  have hL_eb0_ne_n1' : extL b0 ≠ n1' := fun h => hneL 6 10 (by decide) (by decide) (by decide)
    (isInvOn_inj hinvL (hPL_all _ (by simp)) (hPL_all _ (by simp)) (hLn1.trans h.symm))
  have hL_sn1' : splice extL m0' b0 n1' = n1 := by
    unfold splice; rw [hLm0']
    have h1 : n1' ≠ m0 := hneL 9 2 (by decide) (by decide) (by decide)
    have h2 : n1' ≠ extL b0 := hL_eb0_ne_n1'.symm
    simp [h1, h2, hLn1']
  have hnot_m0n1 : y ≠ m0 ∧ y ≠ n1 ∧ y ≠ m0' ∧ y ≠ n1' := by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with (rfl | rfl | rfl | rfl | rfl | rfl) | h
    · exact ⟨hneL 0 2 (by decide) (by decide) (by decide), hneL 0 6 (by decide) (by decide) (by decide),
             hneL 0 8 (by decide) (by decide) (by decide), hneL 0 9 (by decide) (by decide) (by decide)⟩
    · exact ⟨hneL 1 2 (by decide) (by decide) (by decide), hneL 1 6 (by decide) (by decide) (by decide),
             hneL 1 8 (by decide) (by decide) (by decide), hneL 1 9 (by decide) (by decide) (by decide)⟩
    · exact ⟨hneL 5 2 (by decide) (by decide) (by decide), hneL 5 6 (by decide) (by decide) (by decide),
             hneL 5 8 (by decide) (by decide) (by decide), hneL 5 9 (by decide) (by decide) (by decide)⟩
    · exact ⟨hneL 10 2 (by decide) (by decide) (by decide), hneL 10 6 (by decide) (by decide) (by decide),
             hneL 10 8 (by decide) (by decide) (by decide), hneL 10 9 (by decide) (by decide) (by decide)⟩
    · exact ⟨hneL 11 2 (by decide) (by decide) (by decide), hneL 11 6 (by decide) (by decide) (by decide),
             hneL 11 8 (by decide) (by decide) (by decide), hneL 11 9 (by decide) (by decide) (by decide)⟩
    · exact ⟨hneL 7 2 (by decide) (by decide) (by decide), hneL 7 6 (by decide) (by decide) (by decide),
             hneL 7 8 (by decide) (by decide) (by decide), hneL 7 9 (by decide) (by decide) (by decide)⟩
    · exact ⟨fun hc => hdisjL m0 (by simp) (hc ▸ h), fun hc => hdisjL n1 (by simp) (hc ▸ h),
             fun hc => hdisjL m0' (by simp) (hc ▸ h), fun hc => hdisjL n1' (by simp) (hc ▸ h)⟩
  have hsb1 : splice extL m0' b0 b1 = if b1 = extL b0 then m0 else extL b1 := by
    unfold splice; rw [hLm0']
    have : b1 ≠ m0 := hneL 11 2 (by decide) (by decide) (by decide)
    simp [this]
  have hsp_outer : ∀ z, splice (splice extL m0' b0) n1' b1 z =
      if z = n1 then (if b1 = extL b0 then m0 else extL b1)
      else if z = (if b1 = extL b0 then m0 else extL b1) then n1
      else splice extL m0' b0 z := by
    intro z; rw [splice, hL_sn1', hsb1]
  rw [hsp_outer]
  by_cases hb0 : y = b0
  · subst y
    have hm0_ne_n1 : m0 ≠ n1 := hneL 2 6 (by decide) (by decide) (by decide)
    have heb0_ne_b0 : extL b0 ≠ b0 := (hinvL b0 (hPL_all _ (by simp))).2.1
    have hb1_ne_b0 : b1 ≠ b0 := hneL 11 10 (by decide) (by decide) (by decide)
    by_cases h01 : extL b0 = b1
    · simp [hm0_ne_n1, h01, hb1_ne_b0]
    · have h10 : b1 ≠ extL b0 := fun h => h01 h.symm
      have hm0_ne_eb1 : m0 ≠ extL b1 := fun h => hneL 8 11 (by decide) (by decide) (by decide)
        (isInvOn_inj hinvL (hPL_all _ (by simp)) (hPL_all _ (by simp)) (hLm0'.trans h))
      simp [hm0_ne_n1, h10, hm0_ne_eb1, h01, heb0_ne_b0, splice, hLm0']
  · by_cases hb1 : y = b1
    · subst y
      have heb1_ne_b1 : extL b1 ≠ b1 := (hinvL b1 (hPL_all _ (by simp))).2.1
      by_cases h01 : extL b0 = b1
      · have heb1_eq_b0 : extL b1 = b0 := by rw [← h01, (hinvL b0 (hPL_all _ (by simp))).1]
        simp [hb0, h01, heb1_eq_b0]
      · have h10 : b1 ≠ extL b0 := fun h => h01 h.symm
        have heb1_ne_b0 : extL b1 ≠ b0 := fun h => h01 (by rw [← h, (hinvL b1 (hPL_all _ (by simp))).1])
        simp [hb0, h10, heb1_ne_b0, heb1_ne_b1]
    · simp only [hb0, hb1, ite_false, hnot_m0n1.2.1]
      by_cases hye0 : y = extL b0
      · have hey_eq_b0 : extL y = b0 := by rw [hye0, (hinvL b0 (hPL_all _ (by simp))).1]
        have h10 : b1 ≠ extL b0 := fun h => hb1 (hye0.trans h.symm)
        have hy_ne_eb1 : y ≠ extL b1 := fun h => hneL 10 11 (by decide) (by decide) (by decide)
          (isInvOn_inj hinvL (hPL_all _ (by simp)) (hPL_all _ (by simp)) (hye0.symm.trans h))
        rw [hey_eq_b0]
        have heb0_ne_eb1 : extL b0 ≠ extL b1 := hye0 ▸ hy_ne_eb1
        have heb0_ne_m0 : extL b0 ≠ m0 := hye0 ▸ hnot_m0n1.1
        simp [h10, heb0_ne_eb1, heb0_ne_m0, splice, hLm0', hye0]
      · have hey_ne_b0 : extL y ≠ b0 := fun h => hye0 (by rw [← h, (hinvL y (by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with (rfl | rfl | rfl | rfl | rfl | rfl) | h
          · exact hPL_all _ (by simp)
          · exact hPL_all _ (by simp)
          · exact hPL_all _ (by simp)
          · exact hPL_all _ (by simp)
          · exact hPL_all _ (by simp)
          · exact hPL_all _ (by simp)
          · simp only [allPorts, List.flatMap_cons, List.mem_append]; exact Or.inr (Or.inr (Or.inr h)))).1])
        by_cases hye1 : y = extL b1
        · have hey_eq_b1 : extL y = b1 := by rw [hye1, (hinvL b1 (hPL_all _ (by simp))).1]
          have h10 : b1 ≠ extL b0 := fun h => by
            have : extL b1 = b0 := by rw [h, (hinvL b0 (hPL_all _ (by simp))).1]
            exact hb0 (hye1.trans this)
          have hb1_ne_b0 : b1 ≠ b0 := hneL 11 10 (by decide) (by decide) (by decide)
          rw [hey_eq_b1]
          simp [h10, hye1, hb1_ne_b0]
        · have hey_ne_b1 : extL y ≠ b1 := fun h => hye1 (by rw [← h, (hinvL y (by
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with (rfl | rfl | rfl | rfl | rfl | rfl) | h
            · exact hPL_all _ (by simp)
            · exact hPL_all _ (by simp)
            · exact hPL_all _ (by simp)
            · exact hPL_all _ (by simp)
            · exact hPL_all _ (by simp)
            · exact hPL_all _ (by simp)
            · simp only [allPorts, List.flatMap_cons, List.mem_append]; exact Or.inr (Or.inr (Or.inr h)))).1])
          by_cases h10 : b1 = extL b0
          · have hey_ne_eb0 : extL y ≠ extL b0 := h10 ▸ hey_ne_b1
            simp only [h10, ite_true]
            simp [hnot_m0n1.1, hey_ne_b0, hey_ne_eb0, splice, hLm0', hye0]
          · simp [h10, hye1, hey_ne_b0, hey_ne_b1, splice, hLm0', hnot_m0n1.1, hye0]

private theorem bracketSum_r3_vert_phiR
    (sg : Bool) (t0 t1 t2 b0 b1 b2 m0 m0' m1 m1' n1 n1' p1 p1' p2 p2' q1 q1' : Nat)
    (rest : List Crossing) (extL extR : Nat → Nat)
    (hndL : (allPorts (⟨sg, t0, t1, m0, m1⟩ :: ⟨sg, m1', t2, n1, b2⟩ :: ⟨sg, m0', n1', b0, b1⟩ :: rest)).Nodup)
    (hinvL : IsInvOn extL (fun x => x ∈ allPorts (⟨sg, t0, t1, m0, m1⟩ :: ⟨sg, m1', t2, n1, b2⟩ :: ⟨sg, m0', n1', b0, b1⟩ :: rest)))
    (hndR : (allPorts (⟨sg, t1, t2, p1, p2⟩ :: ⟨sg, t0, p1', b0, q1⟩ :: ⟨sg, q1', p2', b1, b2⟩ :: rest)).Nodup)
    (hinvR : IsInvOn extR (fun x => x ∈ allPorts (⟨sg, t1, t2, p1, p2⟩ :: ⟨sg, t0, p1', b0, q1⟩ :: ⟨sg, q1', p2', b1, b2⟩ :: rest)))
    (hLm0 : extL m0 = m0') (hLm1 : extL m1 = m1') (hLn1 : extL n1 = n1')
    (hRp1 : extR p1 = p1') (hRp2 : extR p2 = p2') (hRq1 : extR q1 = q1')
    (hag : AgreesOn extL extR (fun x => x ∈ [t0, t1, t2, b0, b1, b2] ++ allPorts rest))
    (y : Nat) (hy : y ∈ [t0, t1, t2, b0, b1, b2] ++ allPorts rest) :
    splice (splice extR t1 p1) t2 p2 (if y = t1 then p1' else if y = t2 then p2' else y) =
    (if extR y = t1 then p1' else if extR y = t2 then p2' else extR y) := by
  let c1 : Crossing := ⟨sg, t0, t1, m0, m1⟩
  let c2 : Crossing := ⟨sg, m1', t2, n1, b2⟩
  let c3 : Crossing := ⟨sg, m0', n1', b0, b1⟩
  let d1 : Crossing := ⟨sg, t1, t2, p1, p2⟩
  let d2 : Crossing := ⟨sg, t0, p1', b0, q1⟩
  let d3 : Crossing := ⟨sg, q1', p2', b1, b2⟩
  -- Swap c3 to the front of LHS: c1 :: c2 :: c3 :: rest -> c3 :: c1 :: c2 :: rest
  have hndL_list : ([t0, t1, m0, m1, m1', t2, n1, b2, m0', n1', b0, b1] ++ allPorts rest).Nodup := by
    simpa [allPorts, List.flatMap_cons, Crossing.ports, List.append_assoc] using hndL
  have hndR_list : ([t1, t2, p1, p2, t0, p1', b0, q1, q1', p2', b1, b2] ++ allPorts rest).Nodup := by
    simpa [allPorts, List.flatMap_cons, Crossing.ports, List.append_assoc] using hndR
  have hndL12 : [t0, t1, m0, m1, m1', t2, n1, b2, m0', n1', b0, b1].Nodup := (List.nodup_append.mp hndL_list).1
  have hndR12 : [t1, t2, p1, p2, t0, p1', b0, q1, q1', p2', b1, b2].Nodup := (List.nodup_append.mp hndR_list).1
  have hnd_rest : (allPorts rest).Nodup := (List.nodup_append.mp hndL_list).2.1
  have hdisjL : ∀ x, x ∈ [t0, t1, m0, m1, m1', t2, n1, b2, m0', n1', b0, b1] → x ∉ allPorts rest :=
    fun x hx hm => (List.nodup_append.mp hndL_list).2.2 x hx x hm rfl
  have hdisjR : ∀ x, x ∈ [t1, t2, p1, p2, t0, p1', b0, q1, q1', p2', b1, b2] → x ∉ allPorts rest :=
    fun x hx hm => (List.nodup_append.mp hndR_list).2.2 x hx x hm rfl
  have hneL : ∀ (i j : Nat) (hi : i < 12) (hj : j < 12), i ≠ j →
      ([t0, t1, m0, m1, m1', t2, n1, b2, m0', n1', b0, b1][i]'(by simp [hi])) ≠
      ([t0, t1, m0, m1, m1', t2, n1, b2, m0', n1', b0, b1][j]'(by simp [hj])) :=
    fun i j hi hj hij => nodup_getElem_ne hndL12 (by simp [hi]) (by simp [hj]) hij
  have hneR : ∀ (i j : Nat) (hi : i < 12) (hj : j < 12), i ≠ j →
      ([t1, t2, p1, p2, t0, p1', b0, q1, q1', p2', b1, b2][i]'(by simp [hi])) ≠
      ([t1, t2, p1, p2, t0, p1', b0, q1, q1', p2', b1, b2][j]'(by simp [hj])) :=
    fun i j hi hj hij => nodup_getElem_ne hndR12 (by simp [hi]) (by simp [hj]) hij
  -- Both rL.1 and rR.1 are 0!
  have hPL_all : ∀ x, x ∈ [t0, t1, m0, m1, m1', t2, n1, b2, m0', n1', b0, b1] →
      x ∈ allPorts (c1 :: c2 :: c3 :: rest) := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [allPorts, List.flatMap_cons, Crossing.ports, c1, c2, c3]
  have hPR_all : ∀ x, x ∈ [t1, t2, p1, p2, t0, p1', b0, q1, q1', p2', b1, b2] →
      x ∈ allPorts (d1 :: d2 :: d3 :: rest) := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [allPorts, List.flatMap_cons, Crossing.ports, d1, d2, d3]
  have hLm0' : extL m0' = m0 := by rw [← hLm0, (hinvL m0 (hPL_all _ (by simp))).1]
  have hLn1' : extL n1' = n1 := by rw [← hLn1, (hinvL n1 (hPL_all _ (by simp))).1]
  have hRp1' : extR p1' = p1 := by rw [← hRp1, (hinvR p1 (hPR_all _ (by simp))).1]
  have hRp2' : extR p2' = p2 := by rw [← hRp2, (hinvR p2 (hPR_all _ (by simp))).1]
  have hLm0'_ne_b0 : extL m0' ≠ b0 := by rw [hLm0']; exact hneL 2 10 (by decide) (by decide) (by decide)
  have hL_s1 : contract1 extL m0' b0 = (0, splice extL m0' b0) := by simp [contract1, hLm0'_ne_b0]
  have hL_eb0_ne_n1' : extL b0 ≠ n1' := fun h => hneL 6 10 (by decide) (by decide) (by decide)
    (isInvOn_inj hinvL (hPL_all _ (by simp)) (hPL_all _ (by simp)) (hLn1.trans h.symm))
  have hL_sn1' : splice extL m0' b0 n1' = n1 := by
    unfold splice; rw [hLm0']
    have h1 : n1' ≠ m0 := hneL 9 2 (by decide) (by decide) (by decide)
    have h2 : n1' ≠ extL b0 := hL_eb0_ne_n1'.symm
    simp [h1, h2, hLn1']
  have hL_s2 : contract1 (splice extL m0' b0) n1' b1 = (0, splice (splice extL m0' b0) n1' b1) := by
    have hne : n1 ≠ b1 := hneL 6 11 (by decide) (by decide) (by decide)
    simp [contract1, hL_sn1', hne]
  have hR_et1_ne_p1 : extR t1 ≠ p1 := fun h => hneR 0 5 (by decide) (by decide) (by decide)
    (isInvOn_inj hinvR (hPR_all _ (by simp)) (hPR_all _ (by simp)) (h.trans hRp1'.symm))
  have hR_s1 : contract1 extR t1 p1 = (0, splice extR t1 p1) := by simp [contract1, hR_et1_ne_p1]
  have hR_et1_ne_p2 : extR t1 ≠ p2 := fun h => hneR 0 9 (by decide) (by decide) (by decide)
    (isInvOn_inj hinvR (hPR_all _ (by simp)) (hPR_all _ (by simp)) (h.trans hRp2'.symm))
  have hR_sp2 : splice extR t1 p1 p2 = p2' := by
    unfold splice; rw [hRp1]
    have h1 : p2 ≠ extR t1 := hR_et1_ne_p2.symm
    have h2 : p2 ≠ p1' := hneR 3 5 (by decide) (by decide) (by decide)
    simp [h1, h2, hRp2]
  have hR_st2_ne_p2 : splice extR t1 p1 t2 ≠ p2 := by
    unfold splice; rw [hRp1]
    by_cases h : t2 = extR t1
    · have hne : p1' ≠ p2 := hneR 5 3 (by decide) (by decide) (by decide)
      simp [h, hne]
    · have h2 : t2 ≠ p1' := hneR 1 5 (by decide) (by decide) (by decide)
      simp only [h, h2, ite_false]
      exact fun hc => hneR 1 9 (by decide) (by decide) (by decide)
        (isInvOn_inj hinvR (hPR_all _ (by simp)) (hPR_all _ (by simp)) (hc.trans hRp2'.symm))
  have hR_s2 : contract1 (splice extR t1 p1) t2 p2 = (0, splice (splice extR t1 p1) t2 p2) := by
    simp [contract1, hR_st2_ne_p2]
  have hnot_p1p2 : y ≠ p1' ∧ y ≠ p2' ∧ y ≠ p1 ∧ y ≠ p2 := by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with (rfl | rfl | rfl | rfl | rfl | rfl) | h
    · exact ⟨hneR 4 5 (by decide) (by decide) (by decide), hneR 4 9 (by decide) (by decide) (by decide),
             hneR 4 2 (by decide) (by decide) (by decide), hneR 4 3 (by decide) (by decide) (by decide)⟩
    · exact ⟨hneR 0 5 (by decide) (by decide) (by decide), hneR 0 9 (by decide) (by decide) (by decide),
             hneR 0 2 (by decide) (by decide) (by decide), hneR 0 3 (by decide) (by decide) (by decide)⟩
    · exact ⟨hneR 1 5 (by decide) (by decide) (by decide), hneR 1 9 (by decide) (by decide) (by decide),
             hneR 1 2 (by decide) (by decide) (by decide), hneR 1 3 (by decide) (by decide) (by decide)⟩
    · exact ⟨hneR 6 5 (by decide) (by decide) (by decide), hneR 6 9 (by decide) (by decide) (by decide),
             hneR 6 2 (by decide) (by decide) (by decide), hneR 6 3 (by decide) (by decide) (by decide)⟩
    · exact ⟨hneR 10 5 (by decide) (by decide) (by decide), hneR 10 9 (by decide) (by decide) (by decide),
             hneR 10 2 (by decide) (by decide) (by decide), hneR 10 3 (by decide) (by decide) (by decide)⟩
    · exact ⟨hneR 11 5 (by decide) (by decide) (by decide), hneR 11 9 (by decide) (by decide) (by decide),
             hneR 11 2 (by decide) (by decide) (by decide), hneR 11 3 (by decide) (by decide) (by decide)⟩
    · exact ⟨fun hc => hdisjR p1' (by simp) (hc ▸ h), fun hc => hdisjR p2' (by simp) (hc ▸ h),
             fun hc => hdisjR p1 (by simp) (hc ▸ h), fun hc => hdisjR p2 (by simp) (hc ▸ h)⟩
  have hst2 : splice extR t1 p1 t2 = if t2 = extR t1 then p1' else extR t2 := by
    unfold splice; rw [hRp1]
    have : t2 ≠ p1' := hneR 1 5 (by decide) (by decide) (by decide)
    simp [this]
  have hsp_outer : ∀ z, splice (splice extR t1 p1) t2 p2 z =
      if z = (if t2 = extR t1 then p1' else extR t2) then p2'
      else if z = p2' then (if t2 = extR t1 then p1' else extR t2)
      else splice extR t1 p1 z := by
    intro z; rw [splice, hR_sp2, hst2]
  rw [hsp_outer]
  by_cases ht1 : y = t1
  · subst y
    have hp1'_ne_p2' : p1' ≠ p2' := hneR 5 9 (by decide) (by decide) (by decide)
    have het1_ne_t1 : extR t1 ≠ t1 := (hinvR t1 (hPR_all _ (by simp))).2.1
    have ht2_ne_t1 : t2 ≠ t1 := hneR 1 0 (by decide) (by decide) (by decide)
    by_cases h12 : extR t1 = t2
    · simp [h12, ht2_ne_t1]
    · have h21 : t2 ≠ extR t1 := fun h => h12 h.symm
      have hp1'_ne_et2 : p1' ≠ extR t2 := fun h => hneR 2 1 (by decide) (by decide) (by decide)
        (isInvOn_inj hinvR (hPR_all _ (by simp)) (hPR_all _ (by simp)) (hRp1.trans h))
      simp [h21, hp1'_ne_et2, hp1'_ne_p2', h12, het1_ne_t1, splice, hRp1,
            show p1' ≠ extR t1 from fun h => hneR 0 2 (by decide) (by decide) (by decide)
              (isInvOn_inj hinvR (hPR_all _ (by simp)) (hPR_all _ (by simp)) (h.symm.trans hRp1.symm))]
  · by_cases ht2 : y = t2
    · subst y
      have het2_ne_t2 : extR t2 ≠ t2 := (hinvR t2 (hPR_all _ (by simp))).2.1
      by_cases h12 : extR t1 = t2
      · have het2_eq_t1 : extR t2 = t1 := by rw [← h12, (hinvR t1 (hPR_all _ (by simp))).1]
        have hp2'_ne_p1' : p2' ≠ p1' := hneR 9 5 (by decide) (by decide) (by decide)
        simp [ht1, h12, hp2'_ne_p1', het2_eq_t1]
      · have h21 : t2 ≠ extR t1 := fun h => h12 h.symm
        have het2_ne_t1 : extR t2 ≠ t1 := fun h => h12 (by rw [← h, (hinvR t2 (hPR_all _ (by simp))).1])
        have hp2'_ne_et2 : p2' ≠ extR t2 := fun h => hneR 3 1 (by decide) (by decide) (by decide)
          (isInvOn_inj hinvR (hPR_all _ (by simp)) (hPR_all _ (by simp)) (hRp2.trans h))
        simp [ht1, h21, hp2'_ne_et2, het2_ne_t1, het2_ne_t2]
    · simp only [ht1, ht2, ite_false, hnot_p1p2.2.1]
      by_cases hye1 : y = extR t1
      · have hey_eq_t1 : extR y = t1 := by rw [hye1, (hinvR t1 (hPR_all _ (by simp))).1]
        have h21 : t2 ≠ extR t1 := fun h => ht2 (hye1.trans h.symm)
        have hy_ne_et2 : y ≠ extR t2 := fun h => hneR 0 1 (by decide) (by decide) (by decide)
          (isInvOn_inj hinvR (hPR_all _ (by simp)) (hPR_all _ (by simp)) (hye1.symm.trans h))
        rw [hey_eq_t1]
        have het1_ne_et2 : extR t1 ≠ extR t2 := hye1 ▸ hy_ne_et2
        simp [h21, het1_ne_et2, splice, hRp1, hye1]
      · have hey_ne_t1 : extR y ≠ t1 := fun h => hye1 (by rw [← h, (hinvR y (by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with (rfl | rfl | rfl | rfl | rfl | rfl) | h
          · exact hPR_all _ (by simp)
          · exact hPR_all _ (by simp)
          · exact hPR_all _ (by simp)
          · exact hPR_all _ (by simp)
          · exact hPR_all _ (by simp)
          · exact hPR_all _ (by simp)
          · simp only [allPorts, List.flatMap_cons, List.mem_append]; exact Or.inr (Or.inr (Or.inr h)))).1])
        by_cases hye2 : y = extR t2
        · have hey_eq_t2 : extR y = t2 := by rw [hye2, (hinvR t2 (hPR_all _ (by simp))).1]
          have h21 : t2 ≠ extR t1 := fun h => by
            have : extR t2 = t1 := by rw [h, (hinvR t1 (hPR_all _ (by simp))).1]
            exact ht1 (hye2.trans this)
          have ht2_ne_t1 : t2 ≠ t1 := hneR 1 0 (by decide) (by decide) (by decide)
          rw [hey_eq_t2]
          simp [h21, hye2, ht2_ne_t1]
        · have hey_ne_t2 : extR y ≠ t2 := fun h => hye2 (by rw [← h, (hinvR y (by
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with (rfl | rfl | rfl | rfl | rfl | rfl) | h
            · exact hPR_all _ (by simp)
            · exact hPR_all _ (by simp)
            · exact hPR_all _ (by simp)
            · exact hPR_all _ (by simp)
            · exact hPR_all _ (by simp)
            · exact hPR_all _ (by simp)
            · simp only [allPorts, List.flatMap_cons, List.mem_append]; exact Or.inr (Or.inr (Or.inr h)))).1])
          by_cases h21 : t2 = extR t1
          · have hey_ne_et1 : extR y ≠ extR t1 := h21 ▸ hey_ne_t2
            simp only [h21, ite_true]
            simp [hnot_p1p2.1, hey_ne_t1, hey_ne_et1, splice, hRp1, hye1]
          · simp [h21, hye2, hey_ne_t1, hey_ne_t2, splice, hRp1, hnot_p1p2.1, hye1]

private def r3VertF (t1 t2 m0 n1 m1 m1' p1' p2' b0 b1 q1 q1' x : Nat) : Nat :=
  if x = t1 then p1'
  else if x = t2 then p2'
  else if x = m0 then b0
  else if x = n1 then b1
  else if x = m1 then q1
  else if x = m1' then q1'
  else x

private theorem bracketSum_r3_vert_ext
    (sg : Bool) (t0 t1 t2 b0 b1 b2 m0 m0' m1 m1' n1 n1' p1 p1' p2 p2' q1 q1' : Nat)
    (rest : List Crossing) (extL extR : Nat → Nat)
    (hndL : (allPorts (⟨sg, t0, t1, m0, m1⟩ :: ⟨sg, m1', t2, n1, b2⟩ :: ⟨sg, m0', n1', b0, b1⟩ :: rest)).Nodup)
    (hinvL : IsInvOn extL (fun x => x ∈ allPorts (⟨sg, t0, t1, m0, m1⟩ :: ⟨sg, m1', t2, n1, b2⟩ :: ⟨sg, m0', n1', b0, b1⟩ :: rest)))
    (hndR : (allPorts (⟨sg, t1, t2, p1, p2⟩ :: ⟨sg, t0, p1', b0, q1⟩ :: ⟨sg, q1', p2', b1, b2⟩ :: rest)).Nodup)
    (hinvR : IsInvOn extR (fun x => x ∈ allPorts (⟨sg, t1, t2, p1, p2⟩ :: ⟨sg, t0, p1', b0, q1⟩ :: ⟨sg, q1', p2', b1, b2⟩ :: rest)))
    (hLm0 : extL m0 = m0') (hLm1 : extL m1 = m1') (hLn1 : extL n1 = n1')
    (hRp1 : extR p1 = p1') (hRp2 : extR p2 = p2') (hRq1 : extR q1 = q1')
    (hag : AgreesOn extL extR (fun x => x ∈ [t0, t1, t2, b0, b1, b2] ++ allPorts rest))
    (x : Nat) (hx : x ∈ allPorts (⟨sg, t0, t1, m0, m1⟩ :: ⟨sg, m1', t2, n1, b2⟩ :: rest)) :
    splice (splice extR t1 p1) t2 p2 (r3VertF t1 t2 m0 n1 m1 m1' p1' p2' b0 b1 q1 q1' x) =
    r3VertF t1 t2 m0 n1 m1 m1' p1' p2' b0 b1 q1 q1' (splice (splice extL m0' b0) n1' b1 x) := by
  let c1 : Crossing := ⟨sg, t0, t1, m0, m1⟩
  let c2 : Crossing := ⟨sg, m1', t2, n1, b2⟩
  let c3 : Crossing := ⟨sg, m0', n1', b0, b1⟩
  let d1 : Crossing := ⟨sg, t1, t2, p1, p2⟩
  let d2 : Crossing := ⟨sg, t0, p1', b0, q1⟩
  let d3 : Crossing := ⟨sg, q1', p2', b1, b2⟩
  -- Swap c3 to the front of LHS: c1 :: c2 :: c3 :: rest -> c3 :: c1 :: c2 :: rest
  have hndL_list : ([t0, t1, m0, m1, m1', t2, n1, b2, m0', n1', b0, b1] ++ allPorts rest).Nodup := by
    simpa [allPorts, List.flatMap_cons, Crossing.ports, List.append_assoc] using hndL
  have hndR_list : ([t1, t2, p1, p2, t0, p1', b0, q1, q1', p2', b1, b2] ++ allPorts rest).Nodup := by
    simpa [allPorts, List.flatMap_cons, Crossing.ports, List.append_assoc] using hndR
  have hndL12 : [t0, t1, m0, m1, m1', t2, n1, b2, m0', n1', b0, b1].Nodup := (List.nodup_append.mp hndL_list).1
  have hndR12 : [t1, t2, p1, p2, t0, p1', b0, q1, q1', p2', b1, b2].Nodup := (List.nodup_append.mp hndR_list).1
  have hnd_rest : (allPorts rest).Nodup := (List.nodup_append.mp hndL_list).2.1
  have hdisjL : ∀ x, x ∈ [t0, t1, m0, m1, m1', t2, n1, b2, m0', n1', b0, b1] → x ∉ allPorts rest :=
    fun x hx hm => (List.nodup_append.mp hndL_list).2.2 x hx x hm rfl
  have hdisjR : ∀ x, x ∈ [t1, t2, p1, p2, t0, p1', b0, q1, q1', p2', b1, b2] → x ∉ allPorts rest :=
    fun x hx hm => (List.nodup_append.mp hndR_list).2.2 x hx x hm rfl
  have hneL : ∀ (i j : Nat) (hi : i < 12) (hj : j < 12), i ≠ j →
      ([t0, t1, m0, m1, m1', t2, n1, b2, m0', n1', b0, b1][i]'(by simp [hi])) ≠
      ([t0, t1, m0, m1, m1', t2, n1, b2, m0', n1', b0, b1][j]'(by simp [hj])) :=
    fun i j hi hj hij => nodup_getElem_ne hndL12 (by simp [hi]) (by simp [hj]) hij
  have hneR : ∀ (i j : Nat) (hi : i < 12) (hj : j < 12), i ≠ j →
      ([t1, t2, p1, p2, t0, p1', b0, q1, q1', p2', b1, b2][i]'(by simp [hi])) ≠
      ([t1, t2, p1, p2, t0, p1', b0, q1, q1', p2', b1, b2][j]'(by simp [hj])) :=
    fun i j hi hj hij => nodup_getElem_ne hndR12 (by simp [hi]) (by simp [hj]) hij
  -- Both rL.1 and rR.1 are 0!
  have hPL_all : ∀ x, x ∈ [t0, t1, m0, m1, m1', t2, n1, b2, m0', n1', b0, b1] →
      x ∈ allPorts (c1 :: c2 :: c3 :: rest) := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [allPorts, List.flatMap_cons, Crossing.ports, c1, c2, c3]
  have hPR_all : ∀ x, x ∈ [t1, t2, p1, p2, t0, p1', b0, q1, q1', p2', b1, b2] →
      x ∈ allPorts (d1 :: d2 :: d3 :: rest) := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [allPorts, List.flatMap_cons, Crossing.ports, d1, d2, d3]
  have hLm0' : extL m0' = m0 := by rw [← hLm0, (hinvL m0 (hPL_all _ (by simp))).1]
  have hLn1' : extL n1' = n1 := by rw [← hLn1, (hinvL n1 (hPL_all _ (by simp))).1]
  have hRp1' : extR p1' = p1 := by rw [← hRp1, (hinvR p1 (hPR_all _ (by simp))).1]
  have hRp2' : extR p2' = p2 := by rw [← hRp2, (hinvR p2 (hPR_all _ (by simp))).1]
  have hLm0'_ne_b0 : extL m0' ≠ b0 := by rw [hLm0']; exact hneL 2 10 (by decide) (by decide) (by decide)
  have hL_s1 : contract1 extL m0' b0 = (0, splice extL m0' b0) := by simp [contract1, hLm0'_ne_b0]
  have hL_eb0_ne_n1' : extL b0 ≠ n1' := fun h => hneL 6 10 (by decide) (by decide) (by decide)
    (isInvOn_inj hinvL (hPL_all _ (by simp)) (hPL_all _ (by simp)) (hLn1.trans h.symm))
  have hL_sn1' : splice extL m0' b0 n1' = n1 := by
    unfold splice; rw [hLm0']
    have h1 : n1' ≠ m0 := hneL 9 2 (by decide) (by decide) (by decide)
    have h2 : n1' ≠ extL b0 := hL_eb0_ne_n1'.symm
    simp [h1, h2, hLn1']
  have hL_s2 : contract1 (splice extL m0' b0) n1' b1 = (0, splice (splice extL m0' b0) n1' b1) := by
    have hne : n1 ≠ b1 := hneL 6 11 (by decide) (by decide) (by decide)
    simp [contract1, hL_sn1', hne]
  have hR_et1_ne_p1 : extR t1 ≠ p1 := fun h => hneR 0 5 (by decide) (by decide) (by decide)
    (isInvOn_inj hinvR (hPR_all _ (by simp)) (hPR_all _ (by simp)) (h.trans hRp1'.symm))
  have hR_s1 : contract1 extR t1 p1 = (0, splice extR t1 p1) := by simp [contract1, hR_et1_ne_p1]
  have hR_et1_ne_p2 : extR t1 ≠ p2 := fun h => hneR 0 9 (by decide) (by decide) (by decide)
    (isInvOn_inj hinvR (hPR_all _ (by simp)) (hPR_all _ (by simp)) (h.trans hRp2'.symm))
  have hR_sp2 : splice extR t1 p1 p2 = p2' := by
    unfold splice; rw [hRp1]
    have h1 : p2 ≠ extR t1 := hR_et1_ne_p2.symm
    have h2 : p2 ≠ p1' := hneR 3 5 (by decide) (by decide) (by decide)
    simp [h1, h2, hRp2]
  have hR_st2_ne_p2 : splice extR t1 p1 t2 ≠ p2 := by
    unfold splice; rw [hRp1]
    by_cases h : t2 = extR t1
    · have hne : p1' ≠ p2 := hneR 5 3 (by decide) (by decide) (by decide)
      simp [h, hne]
    · have h2 : t2 ≠ p1' := hneR 1 5 (by decide) (by decide) (by decide)
      simp only [h, h2, ite_false]
      exact fun hc => hneR 1 9 (by decide) (by decide) (by decide)
        (isInvOn_inj hinvR (hPR_all _ (by simp)) (hPR_all _ (by simp)) (hc.trans hRp2'.symm))
  have hR_s2 : contract1 (splice extR t1 p1) t2 p2 = (0, splice (splice extR t1 p1) t2 p2) := by
    simp [contract1, hR_st2_ne_p2]
  let f : Nat → Nat := r3VertF t1 t2 m0 n1 m1 m1' p1' p2' b0 b1 q1 q1'
  have hf_t0 : f t0 = t0 := by
    have h1 : t0 ≠ t1 := hneL 0 1 (by decide) (by decide) (by decide)
    have h2 : t0 ≠ t2 := hneL 0 5 (by decide) (by decide) (by decide)
    have h3 : t0 ≠ m0 := hneL 0 2 (by decide) (by decide) (by decide)
    have h4 : t0 ≠ n1 := hneL 0 6 (by decide) (by decide) (by decide)
    have h5 : t0 ≠ m1 := hneL 0 3 (by decide) (by decide) (by decide)
    have h6 : t0 ≠ m1' := hneL 0 4 (by decide) (by decide) (by decide)
    simp [f, r3VertF, h1, h2, h3, h4, h5, h6]
  have hf_t1 : f t1 = p1' := by simp [f, r3VertF]
  have hf_m0 : f m0 = b0 := by
    have h1 : m0 ≠ t1 := hneL 2 1 (by decide) (by decide) (by decide)
    have h2 : m0 ≠ t2 := hneL 2 5 (by decide) (by decide) (by decide)
    simp [f, r3VertF, h1, h2]
  have hf_m1 : f m1 = q1 := by
    have h1 : m1 ≠ t1 := hneL 3 1 (by decide) (by decide) (by decide)
    have h2 : m1 ≠ t2 := hneL 3 5 (by decide) (by decide) (by decide)
    have h3 : m1 ≠ m0 := hneL 3 2 (by decide) (by decide) (by decide)
    have h4 : m1 ≠ n1 := hneL 3 6 (by decide) (by decide) (by decide)
    simp [f, r3VertF, h1, h2, h3, h4]
  have hf_m1' : f m1' = q1' := by
    have h1 : m1' ≠ t1 := hneL 4 1 (by decide) (by decide) (by decide)
    have h2 : m1' ≠ t2 := hneL 4 5 (by decide) (by decide) (by decide)
    have h3 : m1' ≠ m0 := hneL 4 2 (by decide) (by decide) (by decide)
    have h4 : m1' ≠ n1 := hneL 4 6 (by decide) (by decide) (by decide)
    have h5 : m1' ≠ m1 := hneL 4 3 (by decide) (by decide) (by decide)
    simp [f, r3VertF, h1, h2, h3, h4, h5]
  have hf_t2 : f t2 = p2' := by
    have h1 : t2 ≠ t1 := hneL 5 1 (by decide) (by decide) (by decide)
    simp [f, r3VertF, h1]
  have hf_n1 : f n1 = b1 := by
    have h1 : n1 ≠ t1 := hneL 6 1 (by decide) (by decide) (by decide)
    have h2 : n1 ≠ t2 := hneL 6 5 (by decide) (by decide) (by decide)
    have h3 : n1 ≠ m0 := hneL 6 2 (by decide) (by decide) (by decide)
    simp [f, r3VertF, h1, h2, h3]
  have hf_b2 : f b2 = b2 := by
    have h1 : b2 ≠ t1 := hneL 7 1 (by decide) (by decide) (by decide)
    have h2 : b2 ≠ t2 := hneL 7 5 (by decide) (by decide) (by decide)
    have h3 : b2 ≠ m0 := hneL 7 2 (by decide) (by decide) (by decide)
    have h4 : b2 ≠ n1 := hneL 7 6 (by decide) (by decide) (by decide)
    have h5 : b2 ≠ m1 := hneL 7 3 (by decide) (by decide) (by decide)
    have h6 : b2 ≠ m1' := hneL 7 4 (by decide) (by decide) (by decide)
    simp [f, r3VertF, h1, h2, h3, h4, h5, h6]
  change splice (splice extR t1 p1) t2 p2 (f x) = f (splice (splice extL m0' b0) n1' b1 x)
  -- Key facts about extL and extR on external ports {t0, t1, t2, b0, b1, b2} ++ allPorts rest:
  -- Any external port y has extL y = extR y, and extL y is also an external port!
  have hext_closed : ∀ y, y ∈ [t0, t1, t2, b0, b1, b2] ++ allPorts rest →
      extL y ∈ [t0, t1, t2, b0, b1, b2] ++ allPorts rest := by
    intro y hy
    have hyL : y ∈ allPorts (c1 :: c2 :: c3 :: rest) := by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with (rfl | rfl | rfl | rfl | rfl | rfl) | h
      · exact hPL_all _ (by simp)
      · exact hPL_all _ (by simp)
      · exact hPL_all _ (by simp)
      · exact hPL_all _ (by simp)
      · exact hPL_all _ (by simp)
      · exact hPL_all _ (by simp)
      · simp only [allPorts, List.flatMap_cons, List.mem_append]; exact Or.inr (Or.inr (Or.inr h))
    have hmem := (hinvL y hyL).2.2
    have hne_int : extL y ≠ m0 ∧ extL y ≠ m0' ∧ extL y ≠ m1 ∧ extL y ≠ m1' ∧
                   extL y ≠ n1 ∧ extL y ≠ n1' := by
      have hno : ∀ a b, extL a = b → a ∉ [t0, t1, t2, b0, b1, b2] ++ allPorts rest →
          b ∉ [t0, t1, t2, b0, b1, b2] ++ allPorts rest → extL y ≠ a := by
        intro a b hab _ hb hya
        have : y = b := by rw [← (hinvL y hyL).1, hya, hab]
        exact hb (this ▸ hy)
      have hLm1' : extL m1' = m1 := by rw [← hLm1, (hinvL m1 (hPL_all _ (by simp))).1]
      have hnot_ext : ∀ z, z ∈ [m0, m0', m1, m1', n1, n1'] →
          z ∉ [t0, t1, t2, b0, b1, b2] ++ allPorts rest := by
        have hidxL : ∀ a, a ∈ [t0, t1, t2, b0, b1, b2] →
            ∃ i : Nat, ∃ hi : i < 12,
              [t0, t1, m0, m1, m1', t2, n1, b2, m0', n1', b0, b1][i]'(by simp [hi]) = a ∧
              i ∈ [0, 1, 5, 10, 11, 7] := by
          intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨0, by decide, rfl, by decide⟩
          · exact ⟨1, by decide, rfl, by decide⟩
          · exact ⟨5, by decide, rfl, by decide⟩
          · exact ⟨10, by decide, rfl, by decide⟩
          · exact ⟨11, by decide, rfl, by decide⟩
          · exact ⟨7, by decide, rfl, by decide⟩
        have hidxI : ∀ b, b ∈ [m0, m0', m1, m1', n1, n1'] →
            ∃ j : Nat, ∃ hj : j < 12,
              [t0, t1, m0, m1, m1', t2, n1, b2, m0', n1', b0, b1][j]'(by simp [hj]) = b ∧
              j ∈ [2, 8, 3, 4, 6, 9] := by
          intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨2, by decide, rfl, by decide⟩
          · exact ⟨8, by decide, rfl, by decide⟩
          · exact ⟨3, by decide, rfl, by decide⟩
          · exact ⟨4, by decide, rfl, by decide⟩
          · exact ⟨6, by decide, rfl, by decide⟩
          · exact ⟨9, by decide, rfl, by decide⟩
        intro z hz hm
        obtain ⟨j, hj, rfl, hjm⟩ := hidxI z hz
        rw [List.mem_append] at hm
        rcases hm with h6 | hr
        · obtain ⟨i, hi, heq, him⟩ := hidxL _ h6
          have hij : i ≠ j := by
            intro h; subst h
            have : ∀ k ∈ [0, 1, 5, 10, 11, 7], k ∉ [2, 8, 3, 4, 6, 9] := by decide
            exact this i him hjm
          exact hneL i j hi hj hij heq
        · exact hdisjL _ (List.getElem_mem (by simp [hj])) hr
      exact ⟨hno m0 m0' hLm0 (hnot_ext _ (by simp)) (hnot_ext _ (by simp)),
             hno m0' m0 hLm0' (hnot_ext _ (by simp)) (hnot_ext _ (by simp)),
             hno m1 m1' hLm1 (hnot_ext _ (by simp)) (hnot_ext _ (by simp)),
             hno m1' m1 hLm1' (hnot_ext _ (by simp)) (hnot_ext _ (by simp)),
             hno n1 n1' hLn1 (hnot_ext _ (by simp)) (hnot_ext _ (by simp)),
             hno n1' n1 hLn1' (hnot_ext _ (by simp)) (hnot_ext _ (by simp))⟩
    simp only [allPorts, List.flatMap_cons, Crossing.ports, List.mem_append,
               List.mem_cons, List.not_mem_nil, or_false] at hmem ⊢
    rcases hmem with (h | h | h | h) | (h | h | h | h) | (h | h | h | h) | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Or.inl h))
    · exact absurd h hne_int.1
    · exact absurd h hne_int.2.2.1
    · exact absurd h hne_int.2.2.2.1
    · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
    · exact absurd h hne_int.2.2.2.2.1
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
    · exact absurd h hne_int.2.1
    · exact absurd h hne_int.2.2.2.2.2
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inr h
  -- Now for any external port y ∈ {t0, t1, t2, b0, b1, b2} ++ allPorts rest,
  -- define phiL(y) = if y = b0 then m0 else if y = b1 then n1 else y
  -- and phiR(y) = if y = t1 then p1' else if y = t2 then p2' else y!
  -- Notice: f (phiL y) = phiR y ALWAYS!
  -- And extL_V (phiL y) = phiL (extL y), extR_V (phiR y) = phiR (extR y)!
  have hphi_eq : ∀ y, y ∈ [t0, t1, t2, b0, b1, b2] ++ allPorts rest →
      f (if y = b0 then m0 else if y = b1 then n1 else y) =
      (if y = t1 then p1' else if y = t2 then p2' else y) := by
    intro y hy
    by_cases hb0 : y = b0
    · subst y
      have h1 : b0 ≠ t1 := hneL 10 1 (by decide) (by decide) (by decide)
      have h2 : b0 ≠ t2 := hneL 10 5 (by decide) (by decide) (by decide)
      simp [hf_m0, h1, h2]
    · by_cases hb1 : y = b1
      · subst y
        have h1 : b1 ≠ t1 := hneL 11 1 (by decide) (by decide) (by decide)
        have h2 : b1 ≠ t2 := hneL 11 5 (by decide) (by decide) (by decide)
        simp [hb0, hf_n1, h1, h2]
      · simp only [hb0, hb1, ite_false]
        have hnot_int : y ≠ m0 ∧ y ≠ n1 ∧ y ≠ m1 ∧ y ≠ m1' := by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with (rfl | rfl | rfl | rfl | rfl | rfl) | h
          · exact ⟨hneL 0 2 (by decide) (by decide) (by decide), hneL 0 6 (by decide) (by decide) (by decide),
                   hneL 0 3 (by decide) (by decide) (by decide), hneL 0 4 (by decide) (by decide) (by decide)⟩
          · exact ⟨hneL 1 2 (by decide) (by decide) (by decide), hneL 1 6 (by decide) (by decide) (by decide),
                   hneL 1 3 (by decide) (by decide) (by decide), hneL 1 4 (by decide) (by decide) (by decide)⟩
          · exact ⟨hneL 5 2 (by decide) (by decide) (by decide), hneL 5 6 (by decide) (by decide) (by decide),
                   hneL 5 3 (by decide) (by decide) (by decide), hneL 5 4 (by decide) (by decide) (by decide)⟩
          · exact absurd rfl hb0
          · exact absurd rfl hb1
          · exact ⟨hneL 7 2 (by decide) (by decide) (by decide), hneL 7 6 (by decide) (by decide) (by decide),
                   hneL 7 3 (by decide) (by decide) (by decide), hneL 7 4 (by decide) (by decide) (by decide)⟩
          · exact ⟨fun hc => hdisjL m0 (by simp) (hc ▸ h), fun hc => hdisjL n1 (by simp) (hc ▸ h),
                   fun hc => hdisjL m1 (by simp) (hc ▸ h), fun hc => hdisjL m1' (by simp) (hc ▸ h)⟩
        simp [f, r3VertF, hnot_int.1, hnot_int.2.1, hnot_int.2.2.1, hnot_int.2.2.2]
  have hphiL_ext := bracketSum_r3_vert_phiL sg t0 t1 t2 b0 b1 b2 m0 m0' m1 m1' n1 n1' p1 p1' p2 p2' q1 q1'
    rest extL extR hndL hinvL hndR hinvR hLm0 hLm1 hLn1 hRp1 hRp2 hRq1 hag
  have hphiR_ext := bracketSum_r3_vert_phiR sg t0 t1 t2 b0 b1 b2 m0 m0' m1 m1' n1 n1' p1 p1' p2 p2' q1 q1'
    rest extL extR hndL hinvL hndR hinvR hLm0 hLm1 hLn1 hRp1 hRp2 hRq1 hag
  -- Now prove hmap_ext for each x ∈ allPorts (c1 :: c2 :: rest)!
  -- First handle m1 and m1' (mapped to q1 and q1'):
  by_cases hm1 : x = m1
  · subst x
    rw [hf_m1]
    have hL_m1 : splice (splice extL m0' b0) n1' b1 m1 = m1' := by
      have h1 : m1 ≠ extL b0 := fun h => hneL 4 10 (by decide) (by decide) (by decide)
        (isInvOn_inj hinvL (hPL_all _ (by simp)) (hPL_all _ (by simp)) ((by rw [← hLm1, (hinvL m1 (hPL_all _ (by simp))).1] : extL m1' = m1).trans h))
      have h2 : m1 ≠ extL b1 := fun h => hneL 4 11 (by decide) (by decide) (by decide)
        (isInvOn_inj hinvL (hPL_all _ (by simp)) (hPL_all _ (by simp)) ((by rw [← hLm1, (hinvL m1 (hPL_all _ (by simp))).1] : extL m1' = m1).trans h))
      have h3 : splice extL m0' b0 m1 = m1' := by
        unfold splice; rw [hLm0']
        have : m1 ≠ m0 := hneL 3 2 (by decide) (by decide) (by decide)
        simp [this, h1, hLm1]
      have hsb1 : splice extL m0' b0 b1 = if b1 = extL b0 then m0 else extL b1 := by
        unfold splice; rw [hLm0']
        have : b1 ≠ m0 := hneL 11 2 (by decide) (by decide) (by decide)
        simp [this]
      rw [splice, hL_sn1', hsb1, h3]
      have hm1_n1 : m1 ≠ n1 := hneL 3 6 (by decide) (by decide) (by decide)
      have hm1_m0 : m1 ≠ m0 := hneL 3 2 (by decide) (by decide) (by decide)
      by_cases h01 : b1 = extL b0
      · simp [h01, hm1_n1, hm1_m0]
      · simp [h01, hm1_n1, h2]
    have hR_q1 : splice (splice extR t1 p1) t2 p2 q1 = q1' := by
      have h1 : q1 ≠ extR t1 := fun h => hneR 8 0 (by decide) (by decide) (by decide)
        (isInvOn_inj hinvR (hPR_all _ (by simp)) (hPR_all _ (by simp)) ((by rw [← hRq1, (hinvR q1 (hPR_all _ (by simp))).1] : extR q1' = q1).trans h))
      have h2 : q1 ≠ extR t2 := fun h => hneR 8 1 (by decide) (by decide) (by decide)
        (isInvOn_inj hinvR (hPR_all _ (by simp)) (hPR_all _ (by simp)) ((by rw [← hRq1, (hinvR q1 (hPR_all _ (by simp))).1] : extR q1' = q1).trans h))
      have h3 : splice extR t1 p1 q1 = q1' := by
        unfold splice; rw [hRp1]
        have : q1 ≠ p1' := hneR 7 5 (by decide) (by decide) (by decide)
        simp [h1, this, hRq1]
      have hst2 : splice extR t1 p1 t2 = if t2 = extR t1 then p1' else extR t2 := by
        unfold splice; rw [hRp1]
        have : t2 ≠ p1' := hneR 1 5 (by decide) (by decide) (by decide)
        simp [this]
      rw [splice, hR_sp2, hst2, h3]
      have hq1_p1' : q1 ≠ p1' := hneR 7 5 (by decide) (by decide) (by decide)
      have hq1_p2' : q1 ≠ p2' := hneR 7 9 (by decide) (by decide) (by decide)
      by_cases h12 : t2 = extR t1
      · simp [h12, hq1_p1', hq1_p2']
      · simp [h12, h2, hq1_p2']
    rw [hL_m1, hR_q1, hf_m1']
  by_cases hm1' : x = m1'
  · subst x
    rw [hf_m1']
    have hLm1' : extL m1' = m1 := by rw [← hLm1, (hinvL m1 (hPL_all _ (by simp))).1]
    have hRq1' : extR q1' = q1 := by rw [← hRq1, (hinvR q1 (hPR_all _ (by simp))).1]
    have hL_m1' : splice (splice extL m0' b0) n1' b1 m1' = m1 := by
      have h1 : m1' ≠ extL b0 := fun h => hneL 3 10 (by decide) (by decide) (by decide)
        (isInvOn_inj hinvL (hPL_all _ (by simp)) (hPL_all _ (by simp)) (hLm1.trans h))
      have h2 : m1' ≠ extL b1 := fun h => hneL 3 11 (by decide) (by decide) (by decide)
        (isInvOn_inj hinvL (hPL_all _ (by simp)) (hPL_all _ (by simp)) (hLm1.trans h))
      have h3 : splice extL m0' b0 m1' = m1 := by
        unfold splice; rw [hLm0']
        have : m1' ≠ m0 := hneL 4 2 (by decide) (by decide) (by decide)
        simp [this, h1, hLm1']
      have hsb1 : splice extL m0' b0 b1 = if b1 = extL b0 then m0 else extL b1 := by
        unfold splice; rw [hLm0']
        have : b1 ≠ m0 := hneL 11 2 (by decide) (by decide) (by decide)
        simp [this]
      rw [splice, hL_sn1', hsb1, h3]
      have hm1'_n1 : m1' ≠ n1 := hneL 4 6 (by decide) (by decide) (by decide)
      have hm1'_m0 : m1' ≠ m0 := hneL 4 2 (by decide) (by decide) (by decide)
      by_cases h01 : b1 = extL b0
      · simp [h01, hm1'_n1, hm1'_m0]
      · simp [h01, hm1'_n1, h2]
    have hR_q1' : splice (splice extR t1 p1) t2 p2 q1' = q1 := by
      have h1 : q1' ≠ extR t1 := fun h => hneR 7 0 (by decide) (by decide) (by decide)
        (isInvOn_inj hinvR (hPR_all _ (by simp)) (hPR_all _ (by simp)) (hRq1.trans h))
      have h2 : q1' ≠ extR t2 := fun h => hneR 7 1 (by decide) (by decide) (by decide)
        (isInvOn_inj hinvR (hPR_all _ (by simp)) (hPR_all _ (by simp)) (hRq1.trans h))
      have h3 : splice extR t1 p1 q1' = q1 := by
        unfold splice; rw [hRp1]
        have : q1' ≠ p1' := hneR 8 5 (by decide) (by decide) (by decide)
        simp [h1, this, hRq1']
      have hst2 : splice extR t1 p1 t2 = if t2 = extR t1 then p1' else extR t2 := by
        unfold splice; rw [hRp1]
        have : t2 ≠ p1' := hneR 1 5 (by decide) (by decide) (by decide)
        simp [this]
      rw [splice, hR_sp2, hst2, h3]
      have hq1'_p1' : q1' ≠ p1' := hneR 8 5 (by decide) (by decide) (by decide)
      have hq1'_p2' : q1' ≠ p2' := hneR 8 9 (by decide) (by decide) (by decide)
      by_cases h12 : t2 = extR t1
      · simp [h12, hq1'_p1', hq1'_p2']
      · simp [h12, h2, hq1'_p2']
    rw [hL_m1', hR_q1', hf_m1]
  -- All remaining x ∈ allPorts (c1 :: c2 :: rest) are of the form phiL y for some external y!
  have hex_y : ∃ y, y ∈ [t0, t1, t2, b0, b1, b2] ++ allPorts rest ∧
      x = (if y = b0 then m0 else if y = b1 then n1 else y) := by
    simp only [allPorts, List.flatMap_cons, Crossing.ports, List.mem_append,
               List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with (h | h | h | h) | (h | h | h | h) | hx
    · subst x; exact ⟨t0, by simp, by simp [show t0 ≠ b0 from hneL 0 10 (by decide) (by decide) (by decide), show t0 ≠ b1 from hneL 0 11 (by decide) (by decide) (by decide)]⟩
    · subst x; exact ⟨t1, by simp, by simp [show t1 ≠ b0 from hneL 1 10 (by decide) (by decide) (by decide), show t1 ≠ b1 from hneL 1 11 (by decide) (by decide) (by decide)]⟩
    · subst x; exact ⟨b0, by simp, by simp⟩
    · exact absurd h hm1
    · exact absurd h hm1'
    · subst x; exact ⟨t2, by simp, by simp [show t2 ≠ b0 from hneL 5 10 (by decide) (by decide) (by decide), show t2 ≠ b1 from hneL 5 11 (by decide) (by decide) (by decide)]⟩
    · subst x; exact ⟨b1, by simp, by simp [show b1 ≠ b0 from hneL 11 10 (by decide) (by decide) (by decide)]⟩
    · subst x; exact ⟨b2, by simp, by simp [show b2 ≠ b0 from hneL 7 10 (by decide) (by decide) (by decide), show b2 ≠ b1 from hneL 7 11 (by decide) (by decide) (by decide)]⟩
    · have hx' : x ∈ allPorts rest := hx
      have u0 : x ≠ b0 := fun h => hdisjL b0 (by simp) (h ▸ hx')
      have u1 : x ≠ b1 := fun h => hdisjL b1 (by simp) (h ▸ hx')
      exact ⟨x, by simp [hx'], by simp [u0, u1]⟩
  obtain ⟨y, hy, rfl⟩ := hex_y
  rw [hphi_eq y hy, hphiR_ext y hy, hphiL_ext y hy, ← hag y hy, hphi_eq (extL y) (hext_closed y hy)]

private theorem bracketSum_r3_vert
    (sg : Bool) (t0 t1 t2 b0 b1 b2 m0 m0' m1 m1' n1 n1' p1 p1' p2 p2' q1 q1' : Nat)
    (rest : List Crossing) (extL extR : Nat → Nat)
    (hndL : (allPorts (⟨sg, t0, t1, m0, m1⟩ :: ⟨sg, m1', t2, n1, b2⟩ :: ⟨sg, m0', n1', b0, b1⟩ :: rest)).Nodup)
    (hinvL : IsInvOn extL (fun x => x ∈ allPorts (⟨sg, t0, t1, m0, m1⟩ :: ⟨sg, m1', t2, n1, b2⟩ :: ⟨sg, m0', n1', b0, b1⟩ :: rest)))
    (hndR : (allPorts (⟨sg, t1, t2, p1, p2⟩ :: ⟨sg, t0, p1', b0, q1⟩ :: ⟨sg, q1', p2', b1, b2⟩ :: rest)).Nodup)
    (hinvR : IsInvOn extR (fun x => x ∈ allPorts (⟨sg, t1, t2, p1, p2⟩ :: ⟨sg, t0, p1', b0, q1⟩ :: ⟨sg, q1', p2', b1, b2⟩ :: rest)))
    (hLm0 : extL m0 = m0') (hLm1 : extL m1 = m1') (hLn1 : extL n1 = n1')
    (hRp1 : extR p1 = p1') (hRp2 : extR p2 = p2') (hRq1 : extR q1 = q1')
    (hag : AgreesOn extL extR (fun x => x ∈ [t0, t1, t2, b0, b1, b2] ++ allPorts rest)) :
    let rL := contractList extL [(m0', b0), (n1', b1)]
    let rR := contractList extR [(t1, p1), (t2, p2)]
    rL.1 = rR.1 ∧
    bracketSum rL.2 (⟨sg, t0, t1, m0, m1⟩ :: ⟨sg, m1', t2, n1, b2⟩ :: rest) =
    bracketSum rR.2 (⟨sg, t0, p1', b0, q1⟩ :: ⟨sg, q1', p2', b1, b2⟩ :: rest) := by
  let c1 : Crossing := ⟨sg, t0, t1, m0, m1⟩
  let c2 : Crossing := ⟨sg, m1', t2, n1, b2⟩
  let c3 : Crossing := ⟨sg, m0', n1', b0, b1⟩
  let d1 : Crossing := ⟨sg, t1, t2, p1, p2⟩
  let d2 : Crossing := ⟨sg, t0, p1', b0, q1⟩
  let d3 : Crossing := ⟨sg, q1', p2', b1, b2⟩
  -- Swap c3 to the front of LHS: c1 :: c2 :: c3 :: rest -> c3 :: c1 :: c2 :: rest
  have hndL_list : ([t0, t1, m0, m1, m1', t2, n1, b2, m0', n1', b0, b1] ++ allPorts rest).Nodup := by
    simpa [allPorts, List.flatMap_cons, Crossing.ports, List.append_assoc] using hndL
  have hndR_list : ([t1, t2, p1, p2, t0, p1', b0, q1, q1', p2', b1, b2] ++ allPorts rest).Nodup := by
    simpa [allPorts, List.flatMap_cons, Crossing.ports, List.append_assoc] using hndR
  have hndL12 : [t0, t1, m0, m1, m1', t2, n1, b2, m0', n1', b0, b1].Nodup := (List.nodup_append.mp hndL_list).1
  have hndR12 : [t1, t2, p1, p2, t0, p1', b0, q1, q1', p2', b1, b2].Nodup := (List.nodup_append.mp hndR_list).1
  have hnd_rest : (allPorts rest).Nodup := (List.nodup_append.mp hndL_list).2.1
  have hdisjL : ∀ x, x ∈ [t0, t1, m0, m1, m1', t2, n1, b2, m0', n1', b0, b1] → x ∉ allPorts rest :=
    fun x hx hm => (List.nodup_append.mp hndL_list).2.2 x hx x hm rfl
  have hdisjR : ∀ x, x ∈ [t1, t2, p1, p2, t0, p1', b0, q1, q1', p2', b1, b2] → x ∉ allPorts rest :=
    fun x hx hm => (List.nodup_append.mp hndR_list).2.2 x hx x hm rfl
  have hneL : ∀ (i j : Nat) (hi : i < 12) (hj : j < 12), i ≠ j →
      ([t0, t1, m0, m1, m1', t2, n1, b2, m0', n1', b0, b1][i]'(by simp [hi])) ≠
      ([t0, t1, m0, m1, m1', t2, n1, b2, m0', n1', b0, b1][j]'(by simp [hj])) :=
    fun i j hi hj hij => nodup_getElem_ne hndL12 (by simp [hi]) (by simp [hj]) hij
  have hneR : ∀ (i j : Nat) (hi : i < 12) (hj : j < 12), i ≠ j →
      ([t1, t2, p1, p2, t0, p1', b0, q1, q1', p2', b1, b2][i]'(by simp [hi])) ≠
      ([t1, t2, p1, p2, t0, p1', b0, q1, q1', p2', b1, b2][j]'(by simp [hj])) :=
    fun i j hi hj hij => nodup_getElem_ne hndR12 (by simp [hi]) (by simp [hj]) hij
  -- Both rL.1 and rR.1 are 0!
  have hPL_all : ∀ x, x ∈ [t0, t1, m0, m1, m1', t2, n1, b2, m0', n1', b0, b1] →
      x ∈ allPorts (c1 :: c2 :: c3 :: rest) := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [allPorts, List.flatMap_cons, Crossing.ports, c1, c2, c3]
  have hPR_all : ∀ x, x ∈ [t1, t2, p1, p2, t0, p1', b0, q1, q1', p2', b1, b2] →
      x ∈ allPorts (d1 :: d2 :: d3 :: rest) := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [allPorts, List.flatMap_cons, Crossing.ports, d1, d2, d3]
  have hLm0' : extL m0' = m0 := by rw [← hLm0, (hinvL m0 (hPL_all _ (by simp))).1]
  have hLn1' : extL n1' = n1 := by rw [← hLn1, (hinvL n1 (hPL_all _ (by simp))).1]
  have hRp1' : extR p1' = p1 := by rw [← hRp1, (hinvR p1 (hPR_all _ (by simp))).1]
  have hRp2' : extR p2' = p2 := by rw [← hRp2, (hinvR p2 (hPR_all _ (by simp))).1]
  have hLm0'_ne_b0 : extL m0' ≠ b0 := by rw [hLm0']; exact hneL 2 10 (by decide) (by decide) (by decide)
  have hL_s1 : contract1 extL m0' b0 = (0, splice extL m0' b0) := by simp [contract1, hLm0'_ne_b0]
  have hL_eb0_ne_n1' : extL b0 ≠ n1' := fun h => hneL 6 10 (by decide) (by decide) (by decide)
    (isInvOn_inj hinvL (hPL_all _ (by simp)) (hPL_all _ (by simp)) (hLn1.trans h.symm))
  have hL_sn1' : splice extL m0' b0 n1' = n1 := by
    unfold splice; rw [hLm0']
    have h1 : n1' ≠ m0 := hneL 9 2 (by decide) (by decide) (by decide)
    have h2 : n1' ≠ extL b0 := hL_eb0_ne_n1'.symm
    simp [h1, h2, hLn1']
  have hL_s2 : contract1 (splice extL m0' b0) n1' b1 = (0, splice (splice extL m0' b0) n1' b1) := by
    have hne : n1 ≠ b1 := hneL 6 11 (by decide) (by decide) (by decide)
    simp [contract1, hL_sn1', hne]
  have hR_et1_ne_p1 : extR t1 ≠ p1 := fun h => hneR 0 5 (by decide) (by decide) (by decide)
    (isInvOn_inj hinvR (hPR_all _ (by simp)) (hPR_all _ (by simp)) (h.trans hRp1'.symm))
  have hR_s1 : contract1 extR t1 p1 = (0, splice extR t1 p1) := by simp [contract1, hR_et1_ne_p1]
  have hR_et1_ne_p2 : extR t1 ≠ p2 := fun h => hneR 0 9 (by decide) (by decide) (by decide)
    (isInvOn_inj hinvR (hPR_all _ (by simp)) (hPR_all _ (by simp)) (h.trans hRp2'.symm))
  have hR_sp2 : splice extR t1 p1 p2 = p2' := by
    unfold splice; rw [hRp1]
    have h1 : p2 ≠ extR t1 := hR_et1_ne_p2.symm
    have h2 : p2 ≠ p1' := hneR 3 5 (by decide) (by decide) (by decide)
    simp [h1, h2, hRp2]
  have hR_st2_ne_p2 : splice extR t1 p1 t2 ≠ p2 := by
    unfold splice; rw [hRp1]
    by_cases h : t2 = extR t1
    · have hne : p1' ≠ p2 := hneR 5 3 (by decide) (by decide) (by decide)
      simp [h, hne]
    · have h2 : t2 ≠ p1' := hneR 1 5 (by decide) (by decide) (by decide)
      simp only [h, h2, ite_false]
      exact fun hc => hneR 1 9 (by decide) (by decide) (by decide)
        (isInvOn_inj hinvR (hPR_all _ (by simp)) (hPR_all _ (by simp)) (hc.trans hRp2'.symm))
  have hR_s2 : contract1 (splice extR t1 p1) t2 p2 = (0, splice (splice extR t1 p1) t2 p2) := by
    simp [contract1, hR_st2_ne_p2]
  simp only [contractList, hL_s1, hL_s2, hR_s1, hR_s2, Nat.add_zero]
  refine ⟨trivial, ?_⟩
  -- Define the local bijection f mapping (c1 :: c2 :: rest) to (d2 :: d3 :: rest)!
  let f : Nat → Nat := r3VertF t1 t2 m0 n1 m1 m1' p1' p2' b0 b1 q1 q1'
  have hf_t0 : f t0 = t0 := by
    have h1 : t0 ≠ t1 := hneL 0 1 (by decide) (by decide) (by decide)
    have h2 : t0 ≠ t2 := hneL 0 5 (by decide) (by decide) (by decide)
    have h3 : t0 ≠ m0 := hneL 0 2 (by decide) (by decide) (by decide)
    have h4 : t0 ≠ n1 := hneL 0 6 (by decide) (by decide) (by decide)
    have h5 : t0 ≠ m1 := hneL 0 3 (by decide) (by decide) (by decide)
    have h6 : t0 ≠ m1' := hneL 0 4 (by decide) (by decide) (by decide)
    simp [f, r3VertF, h1, h2, h3, h4, h5, h6]
  have hf_t1 : f t1 = p1' := by simp [f, r3VertF]
  have hf_m0 : f m0 = b0 := by
    have h1 : m0 ≠ t1 := hneL 2 1 (by decide) (by decide) (by decide)
    have h2 : m0 ≠ t2 := hneL 2 5 (by decide) (by decide) (by decide)
    simp [f, r3VertF, h1, h2]
  have hf_m1 : f m1 = q1 := by
    have h1 : m1 ≠ t1 := hneL 3 1 (by decide) (by decide) (by decide)
    have h2 : m1 ≠ t2 := hneL 3 5 (by decide) (by decide) (by decide)
    have h3 : m1 ≠ m0 := hneL 3 2 (by decide) (by decide) (by decide)
    have h4 : m1 ≠ n1 := hneL 3 6 (by decide) (by decide) (by decide)
    simp [f, r3VertF, h1, h2, h3, h4]
  have hf_m1' : f m1' = q1' := by
    have h1 : m1' ≠ t1 := hneL 4 1 (by decide) (by decide) (by decide)
    have h2 : m1' ≠ t2 := hneL 4 5 (by decide) (by decide) (by decide)
    have h3 : m1' ≠ m0 := hneL 4 2 (by decide) (by decide) (by decide)
    have h4 : m1' ≠ n1 := hneL 4 6 (by decide) (by decide) (by decide)
    have h5 : m1' ≠ m1 := hneL 4 3 (by decide) (by decide) (by decide)
    simp [f, r3VertF, h1, h2, h3, h4, h5]
  have hf_t2 : f t2 = p2' := by
    have h1 : t2 ≠ t1 := hneL 5 1 (by decide) (by decide) (by decide)
    simp [f, r3VertF, h1]
  have hf_n1 : f n1 = b1 := by
    have h1 : n1 ≠ t1 := hneL 6 1 (by decide) (by decide) (by decide)
    have h2 : n1 ≠ t2 := hneL 6 5 (by decide) (by decide) (by decide)
    have h3 : n1 ≠ m0 := hneL 6 2 (by decide) (by decide) (by decide)
    simp [f, r3VertF, h1, h2, h3]
  have hf_b2 : f b2 = b2 := by
    have h1 : b2 ≠ t1 := hneL 7 1 (by decide) (by decide) (by decide)
    have h2 : b2 ≠ t2 := hneL 7 5 (by decide) (by decide) (by decide)
    have h3 : b2 ≠ m0 := hneL 7 2 (by decide) (by decide) (by decide)
    have h4 : b2 ≠ n1 := hneL 7 6 (by decide) (by decide) (by decide)
    have h5 : b2 ≠ m1 := hneL 7 3 (by decide) (by decide) (by decide)
    have h6 : b2 ≠ m1' := hneL 7 4 (by decide) (by decide) (by decide)
    simp [f, r3VertF, h1, h2, h3, h4, h5, h6]
  have hmap_cs : (c1 :: c2 :: rest).map (relabCrossing f) = d2 :: d3 :: rest := by
    have hf_rest : rest.map (relabCrossing f) = rest := by
      have hfix : ∀ c ∈ rest, relabCrossing f c = c := by
        intro c hc
        have hmem_p : ∀ x ∈ c.ports, x ∈ allPorts rest := by
          intro x hx; simp only [allPorts, List.mem_flatMap]; exact ⟨c, hc, hx⟩
        have hfx : ∀ x ∈ c.ports, f x = x := by
          intro x hx
          have hm := hmem_p x hx
          have u1 : x ≠ t1 := fun h => hdisjL t1 (by simp) (h ▸ hm)
          have u2 : x ≠ t2 := fun h => hdisjL t2 (by simp) (h ▸ hm)
          have u3 : x ≠ m0 := fun h => hdisjL m0 (by simp) (h ▸ hm)
          have u4 : x ≠ n1 := fun h => hdisjL n1 (by simp) (h ▸ hm)
          have u5 : x ≠ m1 := fun h => hdisjL m1 (by simp) (h ▸ hm)
          have u6 : x ≠ m1' := fun h => hdisjL m1' (by simp) (h ▸ hm)
          simp [f, r3VertF, u1, u2, u3, u4, u5, u6]
        cases c with | mk s a b c' d =>
        simp only [relabCrossing, Crossing.ports] at hfx ⊢
        rw [hfx a (by simp), hfx b (by simp), hfx c' (by simp), hfx d (by simp)]
      have hmap_id : ∀ l : List Crossing, (∀ c ∈ l, relabCrossing f c = c) → l.map (relabCrossing f) = l := by
        intro l hl
        induction l with
        | nil => rfl
        | cons r rs ih_r =>
          simp only [List.map_cons]
          rw [hl r (by simp), ih_r (fun c hc => hl c (by simp [hc]))]
      exact hmap_id rest hfix
    simp only [List.map_cons, relabCrossing, c1, c2, d2, d3, hf_t0, hf_t1, hf_m0, hf_m1,
               hf_m1', hf_t2, hf_n1, hf_b2, hf_rest]
  rw [← hmap_cs]
  -- Apply bracketSum_iso!
  have hndL12_sub : (allPorts (c1 :: c2 :: rest)).Nodup := by
    have hsub : ([t0, t1, m0, m1, m1', t2, n1, b2] ++ allPorts rest).Nodup := by
      rw [List.nodup_append]
      refine ⟨?_, hnd_rest, fun a ha b hb heq => hdisjL a (by simp at ha ⊢; rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp) (heq ▸ hb)⟩
      have := hndL12
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at this ⊢
      obtain ⟨⟨a01,a02,a03,a04,a05,a06,a07,_⟩, ⟨a12,a13,a14,a15,a16,a17,_⟩,
              ⟨a23,a24,a25,a26,a27,_⟩, ⟨a34,a35,a36,a37,_⟩, ⟨a45,a46,a47,_⟩,
              ⟨a56,a57,_⟩, ⟨a67,_⟩, _⟩ := this
      exact ⟨⟨a01,a02,a03,a04,a05,a06,a07⟩, ⟨a12,a13,a14,a15,a16,a17⟩,
             ⟨a23,a24,a25,a26,a27⟩, ⟨a34,a35,a36,a37⟩, ⟨a45,a46,a47⟩, ⟨a56,a57⟩, a67, fun h => h, List.nodup_nil⟩
    simpa [allPorts, List.flatMap_cons, Crossing.ports, c1, c2, List.append_assoc] using hsub
  have hinvL_sub : IsInvOn (splice (splice extL m0' b0) n1' b1) (fun x => x ∈ allPorts (c1 :: c2 :: rest)) := by
    have h1 := contract2_preserves_inv hinvL
      (hPL_all _ (by simp)) (hPL_all _ (by simp)) (hPL_all _ (by simp)) (hPL_all _ (by simp))
      (show m0' ≠ b0 from hneL 8 10 (by decide) (by decide) (by decide))
      (show m0' ≠ n1' from hneL 8 9 (by decide) (by decide) (by decide))
      (show m0' ≠ b1 from hneL 8 11 (by decide) (by decide) (by decide))
      (show b0 ≠ n1' from hneL 10 9 (by decide) (by decide) (by decide))
      (show b0 ≠ b1 from hneL 10 11 (by decide) (by decide) (by decide))
      (show n1' ≠ b1 from hneL 9 11 (by decide) (by decide) (by decide))
    simp only [contractList, hL_s1, hL_s2] at h1
    intro x hx
    have hx8 : x ∈ [t0, t1, m0, m1, m1', t2, n1, b2] ∨ x ∈ allPorts rest := by
      simp only [allPorts, List.flatMap_cons, Crossing.ports, c1, c2, List.mem_append,
                 List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl) | h
      · simp
      · simp
      · simp
      · simp
      · simp
      · simp
      · simp
      · simp
      · exact Or.inr h
    have hnot4 : x ≠ m0' ∧ x ≠ b0 ∧ x ≠ n1' ∧ x ≠ b1 := by
      rcases hx8 with h | h
      · have hnd_split : ([t0, t1, m0, m1, m1', t2, n1, b2] ++ [m0', n1', b0, b1]).Nodup := hndL12
        have hdisj4 := (List.nodup_append.mp hnd_split).2.2
        exact ⟨hdisj4 x h m0' (by simp), hdisj4 x h b0 (by simp),
               hdisj4 x h n1' (by simp), hdisj4 x h b1 (by simp)⟩
      · exact ⟨fun hc => hdisjL m0' (by simp) (hc ▸ h), fun hc => hdisjL b0 (by simp) (hc ▸ h),
               fun hc => hdisjL n1' (by simp) (hc ▸ h), fun hc => hdisjL b1 (by simp) (hc ▸ h)⟩
    have hxL : x ∈ allPorts (c1 :: c2 :: c3 :: rest) := by
      rcases hx8 with h | h
      · exact hPL_all x (by simp at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
      · simp only [allPorts, List.flatMap_cons, List.mem_append]; exact Or.inr (Or.inr (Or.inr h))
    have ⟨i1, i2, i3, i4, i5, i6, i7⟩ := h1 x ⟨hxL, hnot4.1, hnot4.2.1, hnot4.2.2.1, hnot4.2.2.2⟩
    refine ⟨i1, i2, ?_⟩
    simp only [allPorts, List.flatMap_cons, Crossing.ports, c1, c2, List.mem_append,
               List.mem_cons, List.not_mem_nil, or_false] at i3 ⊢
    rcases i3 with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · rcases h with h | h | h | h
      · exact absurd h i4
      · exact absurd h i6
      · exact absurd h i5
      · exact absurd h i7
    · exact Or.inr (Or.inr h)
  -- Injectivity of f on allPorts (c1 :: c2 :: rest): follows from hndR on d2 :: d3 :: rest!
  have hinj_f : ∀ x y, x ∈ allPorts (c1 :: c2 :: rest) → y ∈ allPorts (c1 :: c2 :: rest) →
      f x = f y → x = y := by
    have hf_vals : f t0 = t0 ∧ f t1 = p1' ∧ f m0 = b0 ∧ f m1 = q1 ∧
                   f m1' = q1' ∧ f t2 = p2' ∧ f n1 = b1 ∧ f b2 = b2 :=
      ⟨hf_t0, hf_t1, hf_m0, hf_m1, hf_m1', hf_t2, hf_n1, hf_b2⟩
    have hf_rest_id : ∀ x, x ∈ allPorts rest → f x = x := by
      intro x hm
      have u1 : x ≠ t1 := fun h => hdisjL t1 (by simp) (h ▸ hm)
      have u2 : x ≠ t2 := fun h => hdisjL t2 (by simp) (h ▸ hm)
      have u3 : x ≠ m0 := fun h => hdisjL m0 (by simp) (h ▸ hm)
      have u4 : x ≠ n1 := fun h => hdisjL n1 (by simp) (h ▸ hm)
      have u5 : x ≠ m1 := fun h => hdisjL m1 (by simp) (h ▸ hm)
      have u6 : x ≠ m1' := fun h => hdisjL m1' (by simp) (h ▸ hm)
      simp [f, r3VertF, u1, u2, u3, u4, u5, u6]
    intro x y hx hy hfeq
    have hR_pair_ne : ∀ (a b : Nat), a ∈ [t0, p1', b0, q1, q1', p2', b1, b2] →
        b ∈ [t0, p1', b0, q1, q1', p2', b1, b2] → a ≠ b → a ≠ b := fun _ _ _ _ h => h
    have hndR8 : [t0, p1', b0, q1, q1', p2', b1, b2].Nodup := by
      have := hndR12; rw [List.nodup_cons, List.nodup_cons, List.nodup_cons, List.nodup_cons] at this
      exact this.2.2.2.2
    have hfx_rest : ∀ z, z ∈ [t0, p1', b0, q1, q1', p2', b1, b2] → ∀ w, w ∈ allPorts rest → z ≠ w := by
      intro z hz w hw heq
      exact hdisjR z (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp) (heq ▸ hw)
    -- Use a uniform index function idxL : x -> Fin 8 for [t0, t1, m0, m1, m1', t2, n1, b2]
    have hidx : ∀ z, z ∈ [t0, t1, m0, m1, m1', t2, n1, b2] →
        ∃ i : Nat, ∃ hi : i < 8,
          [t0, t1, m0, m1, m1', t2, n1, b2][i]'(by simp [hi]) = z ∧
          [t0, p1', b0, q1, q1', p2', b1, b2][i]'(by simp [hi]) = f z := by
      intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, by decide, rfl, hf_vals.1.symm⟩
      · exact ⟨1, by decide, rfl, hf_vals.2.1.symm⟩
      · exact ⟨2, by decide, rfl, hf_vals.2.2.1.symm⟩
      · exact ⟨3, by decide, rfl, hf_vals.2.2.2.1.symm⟩
      · exact ⟨4, by decide, rfl, hf_vals.2.2.2.2.1.symm⟩
      · exact ⟨5, by decide, rfl, hf_vals.2.2.2.2.2.1.symm⟩
      · exact ⟨6, by decide, rfl, hf_vals.2.2.2.2.2.2.1.symm⟩
      · exact ⟨7, by decide, rfl, hf_vals.2.2.2.2.2.2.2.symm⟩
    have hx_split : x ∈ [t0, t1, m0, m1, m1', t2, n1, b2] ∨ x ∈ allPorts rest := by
      simp only [allPorts, List.flatMap_cons, Crossing.ports, c1, c2, List.mem_append,
                 List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl) | h
      all_goals first | (left; simp) | exact Or.inr h
    have hy_split : y ∈ [t0, t1, m0, m1, m1', t2, n1, b2] ∨ y ∈ allPorts rest := by
      simp only [allPorts, List.flatMap_cons, Crossing.ports, c1, c2, List.mem_append,
                 List.mem_cons, List.not_mem_nil, or_false] at hy ⊢
      rcases hy with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl) | h
      all_goals first | (left; simp) | exact Or.inr h
    rcases hx_split with hx8 | hxr <;> rcases hy_split with hy8 | hyr
    · obtain ⟨i, hi, rfl, hfi⟩ := hidx x hx8
      obtain ⟨j, hj, rfl, hfj⟩ := hidx y hy8
      by_cases hij : i = j
      · subst hij; rfl
      · exact absurd (hfi.trans (hfeq.trans hfj.symm))
          (nodup_getElem_ne hndR8 (by simp [hi]) (by simp [hj]) hij)
    · obtain ⟨i, hi, _, hfi⟩ := hidx x hx8
      have hfx_mem : f x ∈ [t0, p1', b0, q1, q1', p2', b1, b2] := hfi ▸ List.getElem_mem (by simp [hi])
      rw [hf_rest_id y hyr] at hfeq
      exact absurd hfeq (hfx_rest (f x) hfx_mem y hyr)
    · obtain ⟨j, hj, _, hfj⟩ := hidx y hy8
      have hfy_mem : f y ∈ [t0, p1', b0, q1, q1', p2', b1, b2] := hfj ▸ List.getElem_mem (by simp [hj])
      rw [hf_rest_id x hxr] at hfeq
      exact absurd hfeq.symm (hfx_rest (f y) hfy_mem x hxr)
    · rw [hf_rest_id x hxr, hf_rest_id y hyr] at hfeq; exact hfeq
  -- Equivariance: extR_V (f x) = f (extL_V x) for all x in allPorts (c1 :: c2 :: rest)!
  have hmap_ext : ∀ x, x ∈ allPorts (c1 :: c2 :: rest) →
      splice (splice extR t1 p1) t2 p2 (f x) = f (splice (splice extL m0' b0) n1' b1 x) :=
    bracketSum_r3_vert_ext sg t0 t1 t2 b0 b1 b2 m0 m0' m1 m1' n1 n1' p1 p1' p2 p2' q1 q1'
      rest extL extR hndL hinvL hndR hinvR hLm0 hLm1 hLn1 hRp1 hRp2 hRq1 hag
  exact (bracketSum_iso hndL12_sub hinvL_sub hinj_f hmap_ext).symm

private theorem bracketSum_r3_cup_lhs
    (sg : Bool) (t0 t1 t2 b0 b1 b2 m0 m0' m1 m1' n1 n1' p1 p1' p2 p2' q1 q1' : Nat)
    (rest : List Crossing) (extL extR : Nat → Nat)
    (hndL : (allPorts (⟨sg, t0, t1, m0, m1⟩ :: ⟨sg, m1', t2, n1, b2⟩ :: ⟨sg, m0', n1', b0, b1⟩ :: rest)).Nodup)
    (hinvL : IsInvOn extL (fun x => x ∈ allPorts (⟨sg, t0, t1, m0, m1⟩ :: ⟨sg, m1', t2, n1, b2⟩ :: ⟨sg, m0', n1', b0, b1⟩ :: rest)))
    (hndR : (allPorts (⟨sg, t1, t2, p1, p2⟩ :: ⟨sg, t0, p1', b0, q1⟩ :: ⟨sg, q1', p2', b1, b2⟩ :: rest)).Nodup)
    (hinvR : IsInvOn extR (fun x => x ∈ allPorts (⟨sg, t1, t2, p1, p2⟩ :: ⟨sg, t0, p1', b0, q1⟩ :: ⟨sg, q1', p2', b1, b2⟩ :: rest)))
    (hLm0 : extL m0 = m0') (hLm1 : extL m1 = m1') (hLn1 : extL n1 = n1')
    (hRp1 : extR p1 = p1') (hRp2 : extR p2 = p2') (hRq1 : extR q1 = q1')
    (hag : AgreesOn extL extR (fun x => x ∈ [t0, t1, t2, b0, b1, b2] ++ allPorts rest)) :
    let rL := contractList extL [(m0', n1'), (b0, b1)]
    let rL2 := contractList rL.2 [(t0, b2), (t1, t2)]
    bracketSum rL.2 (⟨sg, t0, t1, m0, m1⟩ :: ⟨sg, m1', t2, n1, b2⟩ :: rest) =
    zMul (dPow rL2.1) (bracketSum rL2.2 rest) := by
  let c1 : Crossing := ⟨sg, t0, t1, m0, m1⟩
  let c2 : Crossing := ⟨sg, m1', t2, n1, b2⟩
  let c3 : Crossing := ⟨sg, m0', n1', b0, b1⟩
  let d1 : Crossing := ⟨sg, t1, t2, p1, p2⟩
  let d2 : Crossing := ⟨sg, t0, p1', b0, q1⟩
  let d3 : Crossing := ⟨sg, q1', p2', b1, b2⟩
  -- Swap c3 to the front of LHS: c1 :: c2 :: c3 :: rest -> c3 :: c1 :: c2 :: rest
  have hndL_list : ([t0, t1, m0, m1, m1', t2, n1, b2, m0', n1', b0, b1] ++ allPorts rest).Nodup := by
    simpa [allPorts, List.flatMap_cons, Crossing.ports, List.append_assoc] using hndL
  have hndR_list : ([t1, t2, p1, p2, t0, p1', b0, q1, q1', p2', b1, b2] ++ allPorts rest).Nodup := by
    simpa [allPorts, List.flatMap_cons, Crossing.ports, List.append_assoc] using hndR
  have hndL12 : [t0, t1, m0, m1, m1', t2, n1, b2, m0', n1', b0, b1].Nodup := (List.nodup_append.mp hndL_list).1
  have hndR12 : [t1, t2, p1, p2, t0, p1', b0, q1, q1', p2', b1, b2].Nodup := (List.nodup_append.mp hndR_list).1
  have hnd_rest : (allPorts rest).Nodup := (List.nodup_append.mp hndL_list).2.1
  have hdisjL : ∀ x, x ∈ [t0, t1, m0, m1, m1', t2, n1, b2, m0', n1', b0, b1] → x ∉ allPorts rest :=
    fun x hx hm => (List.nodup_append.mp hndL_list).2.2 x hx x hm rfl
  have hdisjR : ∀ x, x ∈ [t1, t2, p1, p2, t0, p1', b0, q1, q1', p2', b1, b2] → x ∉ allPorts rest :=
    fun x hx hm => (List.nodup_append.mp hndR_list).2.2 x hx x hm rfl
  have hneL : ∀ (i j : Nat) (hi : i < 12) (hj : j < 12), i ≠ j →
      ([t0, t1, m0, m1, m1', t2, n1, b2, m0', n1', b0, b1][i]'(by simp [hi])) ≠
      ([t0, t1, m0, m1, m1', t2, n1, b2, m0', n1', b0, b1][j]'(by simp [hj])) :=
    fun i j hi hj hij => nodup_getElem_ne hndL12 (by simp [hi]) (by simp [hj]) hij
  have hneR : ∀ (i j : Nat) (hi : i < 12) (hj : j < 12), i ≠ j →
      ([t1, t2, p1, p2, t0, p1', b0, q1, q1', p2', b1, b2][i]'(by simp [hi])) ≠
      ([t1, t2, p1, p2, t0, p1', b0, q1, q1', p2', b1, b2][j]'(by simp [hj])) :=
    fun i j hi hj hij => nodup_getElem_ne hndR12 (by simp [hi]) (by simp [hj]) hij
  have hPL_all : ∀ x, x ∈ [t0, t1, m0, m1, m1', t2, n1, b2, m0', n1', b0, b1] →
      x ∈ allPorts (c1 :: c2 :: c3 :: rest) := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [allPorts, List.flatMap_cons, Crossing.ports, c1, c2, c3]
  have hPR_all : ∀ x, x ∈ [t1, t2, p1, p2, t0, p1', b0, q1, q1', p2', b1, b2] →
      x ∈ allPorts (d1 :: d2 :: d3 :: rest) := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [allPorts, List.flatMap_cons, Crossing.ports, d1, d2, d3]
  have hLm0' : extL m0' = m0 := by rw [← hLm0, (hinvL m0 (hPL_all _ (by simp))).1]
  have hLn1' : extL n1' = n1 := by rw [← hLn1, (hinvL n1 (hPL_all _ (by simp))).1]
  -- On LHS: contract1 extL m0' n1' gives (0, splice extL m0' n1') which splices m0 <-> n1!
  -- After also contracting (b0, b1), we still have extL_C m0 = n1 and extL_C m1 = m1'!
  have hL_c1 : contract1 extL m0' n1' = (0, splice extL m0' n1') := by
    have hne : m0 ≠ n1' := hneL 2 9 (by decide) (by decide) (by decide)
    simp [contract1, hLm0', hne]
  have hL_inv1 := contract2_preserves_inv hinvL
    (hPL_all _ (by simp)) (hPL_all _ (by simp)) (hPL_all _ (by simp)) (hPL_all _ (by simp))
    (show m0' ≠ n1' from hneL 8 9 (by decide) (by decide) (by decide))
    (show m0' ≠ b0 from hneL 8 10 (by decide) (by decide) (by decide))
    (show m0' ≠ b1 from hneL 8 11 (by decide) (by decide) (by decide))
    (show n1' ≠ b0 from hneL 9 10 (by decide) (by decide) (by decide))
    (show n1' ≠ b1 from hneL 9 11 (by decide) (by decide) (by decide))
    (show b0 ≠ b1 from hneL 10 11 (by decide) (by decide) (by decide))
  let rL := contractList extL [(m0', n1'), (b0, b1)]
  have hL_inv_sub : IsInvOn rL.2 (fun x => x ∈ allPorts (c1 :: c2 :: rest)) := by
    intro x hx
    have hx8 : x ∈ [t0, t1, m0, m1, m1', t2, n1, b2] ∨ x ∈ allPorts rest := by
      simp only [allPorts, List.flatMap_cons, Crossing.ports, c1, c2, List.mem_append,
                 List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl) | h
      all_goals first | (left; simp) | exact Or.inr h
    have hnot4 : x ≠ m0' ∧ x ≠ n1' ∧ x ≠ b0 ∧ x ≠ b1 := by
      rcases hx8 with h | h
      · have hnd_split : ([t0, t1, m0, m1, m1', t2, n1, b2] ++ [m0', n1', b0, b1]).Nodup := hndL12
        have hdisj4 := (List.nodup_append.mp hnd_split).2.2
        exact ⟨hdisj4 x h m0' (by simp), hdisj4 x h n1' (by simp),
               hdisj4 x h b0 (by simp), hdisj4 x h b1 (by simp)⟩
      · exact ⟨fun hc => hdisjL m0' (by simp) (hc ▸ h), fun hc => hdisjL n1' (by simp) (hc ▸ h),
               fun hc => hdisjL b0 (by simp) (hc ▸ h), fun hc => hdisjL b1 (by simp) (hc ▸ h)⟩
    have hxL : x ∈ allPorts (c1 :: c2 :: c3 :: rest) := by
      rcases hx8 with h | h
      · exact hPL_all x (by simp at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
      · simp only [allPorts, List.flatMap_cons, List.mem_append]; exact Or.inr (Or.inr (Or.inr h))
    have ⟨i1, i2, i3, i4, i5, i6, i7⟩ := hL_inv1 x ⟨hxL, hnot4.1, hnot4.2.1, hnot4.2.2.1, hnot4.2.2.2⟩
    refine ⟨i1, i2, ?_⟩
    simp only [allPorts, List.flatMap_cons, Crossing.ports, c1, c2, List.mem_append,
               List.mem_cons, List.not_mem_nil, or_false] at i3 ⊢
    rcases i3 with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · rcases h with h | h | h | h
      · exact absurd h i4
      · exact absurd h i5
      · exact absurd h i6
      · exact absurd h i7
    · exact Or.inr (Or.inr h)
  have hL_nd_sub : (allPorts (c1 :: c2 :: rest)).Nodup := by
    have hsub : ([t0, t1, m0, m1, m1', t2, n1, b2] ++ allPorts rest).Nodup := by
      rw [List.nodup_append]
      refine ⟨?_, hnd_rest, fun a ha b hb heq => hdisjL a (by simp at ha ⊢; rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp) (heq ▸ hb)⟩
      have := hndL12
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at this ⊢
      obtain ⟨⟨a01,a02,a03,a04,a05,a06,a07,_⟩, ⟨a12,a13,a14,a15,a16,a17,_⟩,
              ⟨a23,a24,a25,a26,a27,_⟩, ⟨a34,a35,a36,a37,_⟩, ⟨a45,a46,a47,_⟩,
              ⟨a56,a57,_⟩, ⟨a67,_⟩, _⟩ := this
      exact ⟨⟨a01,a02,a03,a04,a05,a06,a07⟩, ⟨a12,a13,a14,a15,a16,a17⟩,
             ⟨a23,a24,a25,a26,a27⟩, ⟨a34,a35,a36,a37⟩, ⟨a45,a46,a47⟩, ⟨a56,a57⟩, a67, fun h => h, List.nodup_nil⟩
    simpa [allPorts, List.flatMap_cons, Crossing.ports, c1, c2, List.append_assoc] using hsub
  -- Rotate c2 by 90 degrees! (swap c1 and c2, apply rot90, swap back -> bracketSum_r2!)
  have hL_rot : bracketSum rL.2 (c1 :: c2 :: rest) = bracketSum rL.2 (c1 :: rot90 c2 :: rest) := by
    have hnd21 : (allPorts (c2 :: c1 :: rest)).Nodup := by
      have hsub : ([m1', t2, n1, b2, t0, t1, m0, m1] ++ allPorts rest).Nodup := by
        rw [List.nodup_append]
        refine ⟨?_, hnd_rest, fun a ha b hb heq => hdisjL a (by simp at ha ⊢; rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp) (heq ▸ hb)⟩
        have h8 : ([t0, t1, m0, m1] ++ [m1', t2, n1, b2]).Nodup := by
          have hnd_a : ([t0, t1, m0, m1, m1', t2, n1, b2] ++ allPorts rest).Nodup := by
            simpa [allPorts, List.flatMap_cons, Crossing.ports, c1, c2, List.append_assoc] using hL_nd_sub
          exact (List.nodup_append.mp hnd_a).1
        rw [List.nodup_append] at h8
        exact List.nodup_append.mpr ⟨h8.2.1, h8.1, fun a ha b hb => (h8.2.2 b hb a ha).symm⟩
      simpa [allPorts, List.flatMap_cons, Crossing.ports, c1, c2, List.append_assoc] using hsub
    have hinv21 : IsInvOn rL.2 (fun x => x ∈ allPorts (c2 :: c1 :: rest)) := by
      have hiff : ∀ x, x ∈ allPorts (c2 :: c1 :: rest) ↔ x ∈ allPorts (c1 :: c2 :: rest) := by
        intro x; simp only [allPorts, List.flatMap_cons, List.mem_append]; constructor <;>
          (intro h; rcases h with h | h | h; exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr h))
      intro x hx; have ⟨a, b, c⟩ := hL_inv_sub x ((hiff x).mp hx); exact ⟨a, b, (hiff _).mpr c⟩
    have hnd_r21 : (allPorts (rot90 c2 :: c1 :: rest)).Nodup := by
      have hiff : ∀ x, x ∈ (rot90 c2).ports ↔ x ∈ c2.ports := by
        intro x; simp only [Crossing.ports, rot90, c2, List.mem_cons, List.not_mem_nil, or_false]
        constructor <;> (intro h; rcases h with rfl | rfl | rfl | rfl <;> simp)
      have hnd_a : (rot90 c2).ports.Nodup := by
        have := hnd21
        simp only [allPorts, List.flatMap_cons, Crossing.ports, c2, List.cons_append, List.nil_append,
                   List.nodup_cons, List.mem_cons, not_or] at this
        obtain ⟨⟨a1,a2,a3,_⟩, ⟨b1,b2,_⟩, ⟨c1',_⟩, _⟩ := this
        simp only [Crossing.ports, rot90, c2, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨⟨Ne.symm a2, c1', Ne.symm b1⟩, ⟨a3, a1⟩, Ne.symm b2, fun h => h, List.nodup_nil⟩
      have h21_app : (c2.ports ++ allPorts (c1 :: rest)).Nodup := by
        simpa [allPorts, List.flatMap_cons] using hnd21
      rw [List.nodup_append] at h21_app
      have : ((rot90 c2).ports ++ allPorts (c1 :: rest)).Nodup := by
        rw [List.nodup_append]
        exact ⟨hnd_a, h21_app.2.1, fun a ha b hb => h21_app.2.2 a ((hiff a).mp ha) b hb⟩
      simpa [allPorts, List.flatMap_cons] using this
    have hinv_r21 : IsInvOn rL.2 (fun x => x ∈ allPorts (rot90 c2 :: c1 :: rest)) := by
      have hiff : ∀ x, x ∈ allPorts (rot90 c2 :: c1 :: rest) ↔ x ∈ allPorts (c2 :: c1 :: rest) := by
        intro x; simp only [allPorts, List.flatMap_cons, Crossing.ports, rot90, c2, List.mem_append,
                            List.mem_cons, List.not_mem_nil, or_false]
        constructor <;> (intro h; rcases h with (rfl | rfl | rfl | rfl) | h
                         all_goals first | (left; simp) | exact Or.inr ‹_›)
      intro x hx; have ⟨a, b, c⟩ := hinv21 x ((hiff x).mp hx); exact ⟨a, b, (hiff _).mpr c⟩
    exact (bracketSum_swap hL_nd_sub hL_inv_sub).trans
      ((bracketSum_rot90 hnd21 hinv21).trans (bracketSum_swap hnd_r21 hinv_r21))
  have hL_nd_r12 : (allPorts (c1 :: rot90 c2 :: rest)).Nodup := by
    have hiff : ∀ x, x ∈ (rot90 c2).ports ↔ x ∈ c2.ports := by
      intro x; simp only [Crossing.ports, rot90, c2, List.mem_cons, List.not_mem_nil, or_false]
      constructor <;> (intro h; rcases h with rfl | rfl | rfl | rfl <;> simp)
    have hnd_a : (rot90 c2).ports.Nodup := by
      have := hL_nd_sub
      simp only [allPorts, List.flatMap_cons, Crossing.ports, c1, c2, List.cons_append, List.nil_append,
                 List.nodup_cons, List.mem_cons, not_or] at this
      obtain ⟨_, _, _, _, ⟨a1,a2,a3,_⟩, ⟨b1,b2,_⟩, ⟨c1',_⟩, _⟩ := this
      simp only [Crossing.ports, rot90, c2, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨⟨Ne.symm a2, c1', Ne.symm b1⟩, ⟨a3, a1⟩, Ne.symm b2, fun h => h, List.nodup_nil⟩
    have h12_app : (c1.ports ++ (c2.ports ++ allPorts rest)).Nodup := by
      simpa [allPorts, List.flatMap_cons, List.append_assoc] using hL_nd_sub
    rw [List.nodup_append] at h12_app
    have h2_app := List.nodup_append.mp h12_app.2.1
    have h2_new : ((rot90 c2).ports ++ allPorts rest).Nodup :=
      List.nodup_append.mpr ⟨hnd_a, h2_app.2.1, fun a ha b hb => h2_app.2.2 a ((hiff a).mp ha) b hb⟩
    have : (c1.ports ++ ((rot90 c2).ports ++ allPorts rest)).Nodup :=
      List.nodup_append.mpr ⟨h12_app.1, h2_new, fun a ha b hb =>
        h12_app.2.2 a ha b (by simp only [List.mem_append] at hb ⊢; rcases hb with h | h; exact Or.inl ((hiff b).mp h); exact Or.inr h)⟩
    simpa [allPorts, List.flatMap_cons, List.append_assoc] using this
  have hL_inv_r12 : IsInvOn rL.2 (fun x => x ∈ allPorts (c1 :: rot90 c2 :: rest)) := by
    have hiff : ∀ x, x ∈ allPorts (c1 :: rot90 c2 :: rest) ↔ x ∈ allPorts (c1 :: c2 :: rest) := by
      intro x; simp only [allPorts, List.flatMap_cons, Crossing.ports, rot90, c2, List.mem_append,
                          List.mem_cons, List.not_mem_nil, or_false]
      constructor <;> (intro h; rcases h with h | (rfl | rfl | rfl | rfl) | h
                       all_goals first | exact Or.inl ‹_› | (right; left; simp) | exact Or.inr (Or.inr ‹_›))
    intro x hx; have ⟨a, b, c⟩ := hL_inv_sub x ((hiff x).mp hx); exact ⟨a, b, (hiff _).mpr c⟩
  -- Check the two R2 links for (c1, rot90 c2): rL.2 m0 = n1 and rL.2 m1 = m1'!
  have hL_link1 : rL.2 m0 = n1 := by
    dsimp only [rL, contractList]
    rw [hL_c1]
    have hsp : splice extL m0' n1' m0 = n1 := by unfold splice; rw [hLm0', hLn1']; simp
    have hne_m0 : m0 ≠ splice extL m0' n1' b0 := fun h => by
      have h1 : splice extL m0' n1' b0 = extL b0 := by
        unfold splice; rw [hLm0', hLn1']
        have u1 : b0 ≠ m0 := hneL 10 2 (by decide) (by decide) (by decide)
        have u2 : b0 ≠ n1 := hneL 10 6 (by decide) (by decide) (by decide)
        simp [u1, u2]
      rw [h1] at h
      exact hneL 8 10 (by decide) (by decide) (by decide)
        (isInvOn_inj hinvL (hPL_all _ (by simp)) (hPL_all _ (by simp)) (hLm0'.trans h))
    have hne_m0' : m0 ≠ splice extL m0' n1' b1 := fun h => by
      have h1 : splice extL m0' n1' b1 = extL b1 := by
        unfold splice; rw [hLm0', hLn1']
        have u1 : b1 ≠ m0 := hneL 11 2 (by decide) (by decide) (by decide)
        have u2 : b1 ≠ n1 := hneL 11 6 (by decide) (by decide) (by decide)
        simp [u1, u2]
      rw [h1] at h
      exact hneL 8 11 (by decide) (by decide) (by decide)
        (isInvOn_inj hinvL (hPL_all _ (by simp)) (hPL_all _ (by simp)) (hLm0'.trans h))
    unfold contract1
    split
    · exact hsp
    · dsimp only; rw [splice]; simp [hne_m0, hne_m0', hsp]
  have hL_link2 : rL.2 m1 = m1' := by
    dsimp only [rL, contractList]
    rw [hL_c1]
    have hsp : splice extL m0' n1' m1 = m1' := by
      unfold splice; rw [hLm0', hLn1']
      have u1 : m1 ≠ m0 := hneL 3 2 (by decide) (by decide) (by decide)
      have u2 : m1 ≠ n1 := hneL 3 6 (by decide) (by decide) (by decide)
      simp [u1, u2, hLm1]
    have hne_m1 : m1 ≠ splice extL m0' n1' b0 := fun h => by
      have h1 : splice extL m0' n1' b0 = extL b0 := by
        unfold splice; rw [hLm0', hLn1']
        have u1 : b0 ≠ m0 := hneL 10 2 (by decide) (by decide) (by decide)
        have u2 : b0 ≠ n1 := hneL 10 6 (by decide) (by decide) (by decide)
        simp [u1, u2]
      rw [h1] at h
      exact hneL 4 10 (by decide) (by decide) (by decide)
        (isInvOn_inj hinvL (hPL_all _ (by simp)) (hPL_all _ (by simp)) ((by rw [← hLm1, (hinvL m1 (hPL_all _ (by simp))).1] : extL m1' = m1).trans h))
    have hne_m1' : m1 ≠ splice extL m0' n1' b1 := fun h => by
      have h1 : splice extL m0' n1' b1 = extL b1 := by
        unfold splice; rw [hLm0', hLn1']
        have u1 : b1 ≠ m0 := hneL 11 2 (by decide) (by decide) (by decide)
        have u2 : b1 ≠ n1 := hneL 11 6 (by decide) (by decide) (by decide)
        simp [u1, u2]
      rw [h1] at h
      exact hneL 4 11 (by decide) (by decide) (by decide)
        (isInvOn_inj hinvL (hPL_all _ (by simp)) (hPL_all _ (by simp)) ((by rw [← hLm1, (hinvL m1 (hPL_all _ (by simp))).1] : extL m1' = m1).trans h))
    unfold contract1
    split
    · exact hsp
    · dsimp only; rw [splice]; simp [hne_m1, hne_m1', hsp]
  have hL_r2 := bracketSum_r2 hL_nd_r12 hL_inv_r12 (by cases sg <;> simp [c1, rot90, c2]) hL_link1 hL_link2
  dsimp only [rL, c1, c2, rot90] at hL_rot hL_r2 ⊢
  rw [hL_rot, hL_r2]

private theorem bracketSum_r3_cup_rhs
    (sg : Bool) (t0 t1 t2 b0 b1 b2 m0 m0' m1 m1' n1 n1' p1 p1' p2 p2' q1 q1' : Nat)
    (rest : List Crossing) (extL extR : Nat → Nat)
    (hndL : (allPorts (⟨sg, t0, t1, m0, m1⟩ :: ⟨sg, m1', t2, n1, b2⟩ :: ⟨sg, m0', n1', b0, b1⟩ :: rest)).Nodup)
    (hinvL : IsInvOn extL (fun x => x ∈ allPorts (⟨sg, t0, t1, m0, m1⟩ :: ⟨sg, m1', t2, n1, b2⟩ :: ⟨sg, m0', n1', b0, b1⟩ :: rest)))
    (hndR : (allPorts (⟨sg, t1, t2, p1, p2⟩ :: ⟨sg, t0, p1', b0, q1⟩ :: ⟨sg, q1', p2', b1, b2⟩ :: rest)).Nodup)
    (hinvR : IsInvOn extR (fun x => x ∈ allPorts (⟨sg, t1, t2, p1, p2⟩ :: ⟨sg, t0, p1', b0, q1⟩ :: ⟨sg, q1', p2', b1, b2⟩ :: rest)))
    (hLm0 : extL m0 = m0') (hLm1 : extL m1 = m1') (hLn1 : extL n1 = n1')
    (hRp1 : extR p1 = p1') (hRp2 : extR p2 = p2') (hRq1 : extR q1 = q1')
    (hag : AgreesOn extL extR (fun x => x ∈ [t0, t1, t2, b0, b1, b2] ++ allPorts rest)) :
    let rR := contractList extR [(t1, t2), (p1, p2)]
    let rR2 := contractList rR.2 [(b0, b1), (t0, b2)]
    bracketSum rR.2 (⟨sg, t0, p1', b0, q1⟩ :: ⟨sg, q1', p2', b1, b2⟩ :: rest) =
    zMul (dPow rR2.1) (bracketSum rR2.2 rest) := by
  let c1 : Crossing := ⟨sg, t0, t1, m0, m1⟩
  let c2 : Crossing := ⟨sg, m1', t2, n1, b2⟩
  let c3 : Crossing := ⟨sg, m0', n1', b0, b1⟩
  let d1 : Crossing := ⟨sg, t1, t2, p1, p2⟩
  let d2 : Crossing := ⟨sg, t0, p1', b0, q1⟩
  let d3 : Crossing := ⟨sg, q1', p2', b1, b2⟩
  -- Swap c3 to the front of LHS: c1 :: c2 :: c3 :: rest -> c3 :: c1 :: c2 :: rest
  have hndL_list : ([t0, t1, m0, m1, m1', t2, n1, b2, m0', n1', b0, b1] ++ allPorts rest).Nodup := by
    simpa [allPorts, List.flatMap_cons, Crossing.ports, List.append_assoc] using hndL
  have hndR_list : ([t1, t2, p1, p2, t0, p1', b0, q1, q1', p2', b1, b2] ++ allPorts rest).Nodup := by
    simpa [allPorts, List.flatMap_cons, Crossing.ports, List.append_assoc] using hndR
  have hndL12 : [t0, t1, m0, m1, m1', t2, n1, b2, m0', n1', b0, b1].Nodup := (List.nodup_append.mp hndL_list).1
  have hndR12 : [t1, t2, p1, p2, t0, p1', b0, q1, q1', p2', b1, b2].Nodup := (List.nodup_append.mp hndR_list).1
  have hnd_rest : (allPorts rest).Nodup := (List.nodup_append.mp hndL_list).2.1
  have hdisjL : ∀ x, x ∈ [t0, t1, m0, m1, m1', t2, n1, b2, m0', n1', b0, b1] → x ∉ allPorts rest :=
    fun x hx hm => (List.nodup_append.mp hndL_list).2.2 x hx x hm rfl
  have hdisjR : ∀ x, x ∈ [t1, t2, p1, p2, t0, p1', b0, q1, q1', p2', b1, b2] → x ∉ allPorts rest :=
    fun x hx hm => (List.nodup_append.mp hndR_list).2.2 x hx x hm rfl
  have hneL : ∀ (i j : Nat) (hi : i < 12) (hj : j < 12), i ≠ j →
      ([t0, t1, m0, m1, m1', t2, n1, b2, m0', n1', b0, b1][i]'(by simp [hi])) ≠
      ([t0, t1, m0, m1, m1', t2, n1, b2, m0', n1', b0, b1][j]'(by simp [hj])) :=
    fun i j hi hj hij => nodup_getElem_ne hndL12 (by simp [hi]) (by simp [hj]) hij
  have hneR : ∀ (i j : Nat) (hi : i < 12) (hj : j < 12), i ≠ j →
      ([t1, t2, p1, p2, t0, p1', b0, q1, q1', p2', b1, b2][i]'(by simp [hi])) ≠
      ([t1, t2, p1, p2, t0, p1', b0, q1, q1', p2', b1, b2][j]'(by simp [hj])) :=
    fun i j hi hj hij => nodup_getElem_ne hndR12 (by simp [hi]) (by simp [hj]) hij
  have hPL_all : ∀ x, x ∈ [t0, t1, m0, m1, m1', t2, n1, b2, m0', n1', b0, b1] →
      x ∈ allPorts (c1 :: c2 :: c3 :: rest) := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [allPorts, List.flatMap_cons, Crossing.ports, c1, c2, c3]
  have hPR_all : ∀ x, x ∈ [t1, t2, p1, p2, t0, p1', b0, q1, q1', p2', b1, b2] →
      x ∈ allPorts (d1 :: d2 :: d3 :: rest) := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [allPorts, List.flatMap_cons, Crossing.ports, d1, d2, d3]
  have hR_c1 : contract1 extR p1 p2 = (0, splice extR p1 p2) := by
    have hne : p1' ≠ p2 := hneR 5 3 (by decide) (by decide) (by decide)
    simp [contract1, hRp1, hne]
  let rR := contractList extR [(t1, t2), (p1, p2)]
  have hR_inv1 := contract2_preserves_inv hinvR
    (hPR_all _ (by simp)) (hPR_all _ (by simp)) (hPR_all _ (by simp)) (hPR_all _ (by simp))
    (show t1 ≠ t2 from hneR 0 1 (by decide) (by decide) (by decide))
    (show t1 ≠ p1 from hneR 0 2 (by decide) (by decide) (by decide))
    (show t1 ≠ p2 from hneR 0 3 (by decide) (by decide) (by decide))
    (show t2 ≠ p1 from hneR 1 2 (by decide) (by decide) (by decide))
    (show t2 ≠ p2 from hneR 1 3 (by decide) (by decide) (by decide))
    (show p1 ≠ p2 from hneR 2 3 (by decide) (by decide) (by decide))
  have hR_inv_sub : IsInvOn rR.2 (fun x => x ∈ allPorts (d2 :: d3 :: rest)) := by
    intro x hx
    have hx8 : x ∈ [t0, p1', b0, q1, q1', p2', b1, b2] ∨ x ∈ allPorts rest := by
      simp only [allPorts, List.flatMap_cons, Crossing.ports, d2, d3, List.mem_append,
                 List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl) | h
      all_goals first | (left; simp) | exact Or.inr h
    have hnot4 : x ≠ t1 ∧ x ≠ t2 ∧ x ≠ p1 ∧ x ≠ p2 := by
      rcases hx8 with h | h
      · have hnd_split : ([t1, t2, p1, p2] ++ [t0, p1', b0, q1, q1', p2', b1, b2]).Nodup := hndR12
        have hdisj4 := (List.nodup_append.mp hnd_split).2.2
        exact ⟨(hdisj4 t1 (by simp) x h).symm, (hdisj4 t2 (by simp) x h).symm,
               (hdisj4 p1 (by simp) x h).symm, (hdisj4 p2 (by simp) x h).symm⟩
      · exact ⟨fun hc => hdisjR t1 (by simp) (hc ▸ h), fun hc => hdisjR t2 (by simp) (hc ▸ h),
               fun hc => hdisjR p1 (by simp) (hc ▸ h), fun hc => hdisjR p2 (by simp) (hc ▸ h)⟩
    have hxR : x ∈ allPorts (d1 :: d2 :: d3 :: rest) := by
      rcases hx8 with h | h
      · exact hPR_all x (by simp at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
      · simp only [allPorts, List.flatMap_cons, List.mem_append]; exact Or.inr (Or.inr (Or.inr h))
    have ⟨i1, i2, i3, i4, i5, i6, i7⟩ := hR_inv1 x ⟨hxR, hnot4.1, hnot4.2.1, hnot4.2.2.1, hnot4.2.2.2⟩
    refine ⟨i1, i2, ?_⟩
    simp only [allPorts, List.flatMap_cons, Crossing.ports, d2, d3, List.mem_append,
               List.mem_cons, List.not_mem_nil, or_false] at i3 ⊢
    rcases i3 with h | h | h | h
    · rcases h with h | h | h | h
      · exact absurd h i4
      · exact absurd h i5
      · exact absurd h i6
      · exact absurd h i7
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hR_nd_sub : (allPorts (d2 :: d3 :: rest)).Nodup := by
    have := hndR_list
    simp only [List.cons_append, List.nil_append] at this
    rw [List.nodup_cons, List.nodup_cons, List.nodup_cons, List.nodup_cons] at this
    simpa [allPorts, List.flatMap_cons, Crossing.ports, d2, d3, List.append_assoc] using this.2.2.2.2
  -- Rotate d2 to d2' = flipH (rot90 (flipH d2))? Even simpler: d2' = ⟨!sg, b0, t0, q1, p1'⟩ = flipH (rot90 (flipH (flipH ...)))
  -- Check: flipH d2 = ⟨sg, p1', t0, q1, b0⟩; rot90 (flipH d2) = ⟨!sg, q1, p1', b0, t0⟩;
  -- Better: rot90 d2 = ⟨!sg, b0, t0, q1, p1'⟩!!
  -- CHECK THAT!! rot90 ⟨sg, t0, p1', b0, q1⟩ = ⟨!sg, b0, t0, q1, p1'⟩!!
  -- Its bl = q1 (linked to d3.tl = q1'!), its br = p1' (linked to d3.tr = p2'!)!!
  -- ZERO FLIPS NEEDED — JUST ONE SINGLE `bracketSum_rot90` ON d2!!
  have hR_rot : bracketSum rR.2 (d2 :: d3 :: rest) = bracketSum rR.2 (rot90 d2 :: d3 :: rest) :=
    bracketSum_rot90 hR_nd_sub hR_inv_sub
  have hR_nd_r12 : (allPorts (rot90 d2 :: d3 :: rest)).Nodup := by
    have hiff : ∀ x, x ∈ (rot90 d2).ports ↔ x ∈ d2.ports := by
      intro x; simp only [Crossing.ports, rot90, d2, List.mem_cons, List.not_mem_nil, or_false]
      constructor <;> (intro h; rcases h with rfl | rfl | rfl | rfl <;> simp)
    have hnd_a : (rot90 d2).ports.Nodup := by
      have := hR_nd_sub
      simp only [allPorts, List.flatMap_cons, Crossing.ports, d2, List.cons_append, List.nil_append,
                 List.nodup_cons, List.mem_cons, not_or] at this
      obtain ⟨⟨a1,a2,a3,_⟩, ⟨b1,b2,_⟩, ⟨c1',_⟩, _⟩ := this
      simp only [Crossing.ports, rot90, d2, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨⟨Ne.symm a2, c1', Ne.symm b1⟩, ⟨a3, a1⟩, Ne.symm b2, fun h => h, List.nodup_nil⟩
    have h12_app : (d2.ports ++ allPorts (d3 :: rest)).Nodup := by
      simpa [allPorts, List.flatMap_cons] using hR_nd_sub
    rw [List.nodup_append] at h12_app
    have : ((rot90 d2).ports ++ allPorts (d3 :: rest)).Nodup :=
      List.nodup_append.mpr ⟨hnd_a, h12_app.2.1, fun a ha b hb => h12_app.2.2 a ((hiff a).mp ha) b hb⟩
    simpa [allPorts, List.flatMap_cons] using this
  have hR_inv_r12 : IsInvOn rR.2 (fun x => x ∈ allPorts (rot90 d2 :: d3 :: rest)) := by
    have hiff : ∀ x, x ∈ allPorts (rot90 d2 :: d3 :: rest) ↔ x ∈ allPorts (d2 :: d3 :: rest) := by
      intro x; simp only [allPorts, List.flatMap_cons, Crossing.ports, rot90, d2, List.mem_append,
                          List.mem_cons, List.not_mem_nil, or_false]
      constructor <;> (intro h; rcases h with (rfl | rfl | rfl | rfl) | h
                       all_goals first | (left; simp) | exact Or.inr ‹_›)
    intro x hx; have ⟨a, b, c⟩ := hR_inv_sub x ((hiff x).mp hx); exact ⟨a, b, (hiff _).mpr c⟩
  have hR_link1 : rR.2 q1 = q1' := by
    dsimp only [rR, contractList]
    have h1 : (contract1 extR t1 t2).2 p1 = p1' := by
      unfold contract1; split
      · exact hRp1
      · unfold splice
        have ha : p1 ≠ extR t1 := fun h => hneR 5 0 (by decide) (by decide) (by decide)
          (isInvOn_inj hinvR (hPR_all _ (by simp)) (hPR_all _ (by simp)) ((by rw [← hRp1, (hinvR p1 (hPR_all _ (by simp))).1] : extR p1' = p1).trans h))
        have hb : p1 ≠ extR t2 := fun h => hneR 5 1 (by decide) (by decide) (by decide)
          (isInvOn_inj hinvR (hPR_all _ (by simp)) (hPR_all _ (by simp)) ((by rw [← hRp1, (hinvR p1 (hPR_all _ (by simp))).1] : extR p1' = p1).trans h))
        simp [ha, hb, hRp1]
    have h2 : (contract1 extR t1 t2).2 p2 = p2' := by
      unfold contract1; split
      · exact hRp2
      · unfold splice
        have ha : p2 ≠ extR t1 := fun h => hneR 9 0 (by decide) (by decide) (by decide)
          (isInvOn_inj hinvR (hPR_all _ (by simp)) (hPR_all _ (by simp)) ((by rw [← hRp2, (hinvR p2 (hPR_all _ (by simp))).1] : extR p2' = p2).trans h))
        have hb : p2 ≠ extR t2 := fun h => hneR 9 1 (by decide) (by decide) (by decide)
          (isInvOn_inj hinvR (hPR_all _ (by simp)) (hPR_all _ (by simp)) ((by rw [← hRp2, (hinvR p2 (hPR_all _ (by simp))).1] : extR p2' = p2).trans h))
        simp [ha, hb, hRp2]
    have h3 : (contract1 extR t1 t2).2 q1 = q1' := by
      unfold contract1; split
      · exact hRq1
      · unfold splice
        have ha : q1 ≠ extR t1 := fun h => hneR 8 0 (by decide) (by decide) (by decide)
          (isInvOn_inj hinvR (hPR_all _ (by simp)) (hPR_all _ (by simp)) ((by rw [← hRq1, (hinvR q1 (hPR_all _ (by simp))).1] : extR q1' = q1).trans h))
        have hb : q1 ≠ extR t2 := fun h => hneR 8 1 (by decide) (by decide) (by decide)
          (isInvOn_inj hinvR (hPR_all _ (by simp)) (hPR_all _ (by simp)) ((by rw [← hRq1, (hinvR q1 (hPR_all _ (by simp))).1] : extR q1' = q1).trans h))
        simp [ha, hb, hRq1]
    generalize (contract1 extR t1 t2).2 = e at h1 h2 h3 ⊢
    have hne : e p1 ≠ p2 := by rw [h1]; exact hneR 5 3 (by decide) (by decide) (by decide)
    simp only [contract1, hne, ite_false]
    unfold splice; rw [h1, h2]
    have u1 : q1 ≠ p1' := hneR 7 5 (by decide) (by decide) (by decide)
    have u2 : q1 ≠ p2' := hneR 7 9 (by decide) (by decide) (by decide)
    simp [u1, u2, h3]
  have hR_link2 : rR.2 p1' = p2' := by
    dsimp only [rR, contractList]
    have h1 : (contract1 extR t1 t2).2 p1 = p1' := by
      unfold contract1; split
      · exact hRp1
      · unfold splice
        have ha : p1 ≠ extR t1 := fun h => hneR 5 0 (by decide) (by decide) (by decide)
          (isInvOn_inj hinvR (hPR_all _ (by simp)) (hPR_all _ (by simp)) ((by rw [← hRp1, (hinvR p1 (hPR_all _ (by simp))).1] : extR p1' = p1).trans h))
        have hb : p1 ≠ extR t2 := fun h => hneR 5 1 (by decide) (by decide) (by decide)
          (isInvOn_inj hinvR (hPR_all _ (by simp)) (hPR_all _ (by simp)) ((by rw [← hRp1, (hinvR p1 (hPR_all _ (by simp))).1] : extR p1' = p1).trans h))
        simp [ha, hb, hRp1]
    have h2 : (contract1 extR t1 t2).2 p2 = p2' := by
      unfold contract1; split
      · exact hRp2
      · unfold splice
        have ha : p2 ≠ extR t1 := fun h => hneR 9 0 (by decide) (by decide) (by decide)
          (isInvOn_inj hinvR (hPR_all _ (by simp)) (hPR_all _ (by simp)) ((by rw [← hRp2, (hinvR p2 (hPR_all _ (by simp))).1] : extR p2' = p2).trans h))
        have hb : p2 ≠ extR t2 := fun h => hneR 9 1 (by decide) (by decide) (by decide)
          (isInvOn_inj hinvR (hPR_all _ (by simp)) (hPR_all _ (by simp)) ((by rw [← hRp2, (hinvR p2 (hPR_all _ (by simp))).1] : extR p2' = p2).trans h))
        simp [ha, hb, hRp2]
    generalize (contract1 extR t1 t2).2 = e at h1 h2 ⊢
    have hne : e p1 ≠ p2 := by rw [h1]; exact hneR 5 3 (by decide) (by decide) (by decide)
    simp only [contract1, hne, ite_false]
    unfold splice; rw [h1, h2]; simp
  have hR_r2 := bracketSum_r2 hR_nd_r12 hR_inv_r12 (by cases sg <;> simp [rot90, d2, d3]) hR_link1 hR_link2
  dsimp only [rR, d2, d3, rot90] at hR_rot hR_r2 ⊢
  rw [hR_rot, hR_r2]

private theorem bracketSum_r3_cup
    (sg : Bool) (t0 t1 t2 b0 b1 b2 m0 m0' m1 m1' n1 n1' p1 p1' p2 p2' q1 q1' : Nat)
    (rest : List Crossing) (extL extR : Nat → Nat)
    (hndL : (allPorts (⟨sg, t0, t1, m0, m1⟩ :: ⟨sg, m1', t2, n1, b2⟩ :: ⟨sg, m0', n1', b0, b1⟩ :: rest)).Nodup)
    (hinvL : IsInvOn extL (fun x => x ∈ allPorts (⟨sg, t0, t1, m0, m1⟩ :: ⟨sg, m1', t2, n1, b2⟩ :: ⟨sg, m0', n1', b0, b1⟩ :: rest)))
    (hndR : (allPorts (⟨sg, t1, t2, p1, p2⟩ :: ⟨sg, t0, p1', b0, q1⟩ :: ⟨sg, q1', p2', b1, b2⟩ :: rest)).Nodup)
    (hinvR : IsInvOn extR (fun x => x ∈ allPorts (⟨sg, t1, t2, p1, p2⟩ :: ⟨sg, t0, p1', b0, q1⟩ :: ⟨sg, q1', p2', b1, b2⟩ :: rest)))
    (hLm0 : extL m0 = m0') (hLm1 : extL m1 = m1') (hLn1 : extL n1 = n1')
    (hRp1 : extR p1 = p1') (hRp2 : extR p2 = p2') (hRq1 : extR q1 = q1')
    (hag : AgreesOn extL extR (fun x => x ∈ [t0, t1, t2, b0, b1, b2] ++ allPorts rest)) :
    let rL := contractList extL [(m0', n1'), (b0, b1)]
    let rR := contractList extR [(t1, t2), (p1, p2)]
    zMul (dPow rL.1) (bracketSum rL.2 (⟨sg, t0, t1, m0, m1⟩ :: ⟨sg, m1', t2, n1, b2⟩ :: rest)) =
    zMul (dPow rR.1) (bracketSum rR.2 (⟨sg, t0, p1', b0, q1⟩ :: ⟨sg, q1', p2', b1, b2⟩ :: rest)) := by
  let c1 : Crossing := ⟨sg, t0, t1, m0, m1⟩
  let c2 : Crossing := ⟨sg, m1', t2, n1, b2⟩
  let c3 : Crossing := ⟨sg, m0', n1', b0, b1⟩
  let d1 : Crossing := ⟨sg, t1, t2, p1, p2⟩
  let d2 : Crossing := ⟨sg, t0, p1', b0, q1⟩
  let d3 : Crossing := ⟨sg, q1', p2', b1, b2⟩
  -- Swap c3 to the front of LHS: c1 :: c2 :: c3 :: rest -> c3 :: c1 :: c2 :: rest
  have hndL_list : ([t0, t1, m0, m1, m1', t2, n1, b2, m0', n1', b0, b1] ++ allPorts rest).Nodup := by
    simpa [allPorts, List.flatMap_cons, Crossing.ports, List.append_assoc] using hndL
  have hndR_list : ([t1, t2, p1, p2, t0, p1', b0, q1, q1', p2', b1, b2] ++ allPorts rest).Nodup := by
    simpa [allPorts, List.flatMap_cons, Crossing.ports, List.append_assoc] using hndR
  have hndL12 : [t0, t1, m0, m1, m1', t2, n1, b2, m0', n1', b0, b1].Nodup := (List.nodup_append.mp hndL_list).1
  have hndR12 : [t1, t2, p1, p2, t0, p1', b0, q1, q1', p2', b1, b2].Nodup := (List.nodup_append.mp hndR_list).1
  have hnd_rest : (allPorts rest).Nodup := (List.nodup_append.mp hndL_list).2.1
  have hdisjL : ∀ x, x ∈ [t0, t1, m0, m1, m1', t2, n1, b2, m0', n1', b0, b1] → x ∉ allPorts rest :=
    fun x hx hm => (List.nodup_append.mp hndL_list).2.2 x hx x hm rfl
  have hdisjR : ∀ x, x ∈ [t1, t2, p1, p2, t0, p1', b0, q1, q1', p2', b1, b2] → x ∉ allPorts rest :=
    fun x hx hm => (List.nodup_append.mp hndR_list).2.2 x hx x hm rfl
  have hneL : ∀ (i j : Nat) (hi : i < 12) (hj : j < 12), i ≠ j →
      ([t0, t1, m0, m1, m1', t2, n1, b2, m0', n1', b0, b1][i]'(by simp [hi])) ≠
      ([t0, t1, m0, m1, m1', t2, n1, b2, m0', n1', b0, b1][j]'(by simp [hj])) :=
    fun i j hi hj hij => nodup_getElem_ne hndL12 (by simp [hi]) (by simp [hj]) hij
  have hneR : ∀ (i j : Nat) (hi : i < 12) (hj : j < 12), i ≠ j →
      ([t1, t2, p1, p2, t0, p1', b0, q1, q1', p2', b1, b2][i]'(by simp [hi])) ≠
      ([t1, t2, p1, p2, t0, p1', b0, q1, q1', p2', b1, b2][j]'(by simp [hj])) :=
    fun i j hi hj hij => nodup_getElem_ne hndR12 (by simp [hi]) (by simp [hj]) hij
  have hPL_all : ∀ x, x ∈ [t0, t1, m0, m1, m1', t2, n1, b2, m0', n1', b0, b1] →
      x ∈ allPorts (c1 :: c2 :: c3 :: rest) := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [allPorts, List.flatMap_cons, Crossing.ports, c1, c2, c3]
  have hPR_all : ∀ x, x ∈ [t1, t2, p1, p2, t0, p1', b0, q1, q1', p2', b1, b2] →
      x ∈ allPorts (d1 :: d2 :: d3 :: rest) := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [allPorts, List.flatMap_cons, Crossing.ports, d1, d2, d3]
  have hLm0' : extL m0' = m0 := by rw [← hLm0, (hinvL m0 (hPL_all _ (by simp))).1]
  have hLn1' : extL n1' = n1 := by rw [← hLn1, (hinvL n1 (hPL_all _ (by simp))).1]
  have hL_c1 : contract1 extL m0' n1' = (0, splice extL m0' n1') := by
    have hne : m0 ≠ n1' := hneL 2 9 (by decide) (by decide) (by decide)
    simp [contract1, hLm0', hne]
  have hL_red := bracketSum_r3_cup_lhs sg t0 t1 t2 b0 b1 b2 m0 m0' m1 m1' n1 n1' p1 p1' p2 p2' q1 q1'
    rest extL extR hndL hinvL hndR hinvR hLm0 hLm1 hLn1 hRp1 hRp2 hRq1 hag
  have hR_red := bracketSum_r3_cup_rhs sg t0 t1 t2 b0 b1 b2 m0 m0' m1 m1' n1 n1' p1 p1' p2 p2' q1 q1'
    rest extL extR hndL hinvL hndR hinvR hLm0 hLm1 hLn1 hRp1 hRp2 hRq1 hag
  dsimp only at hL_red hR_red ⊢
  rw [hL_red, hR_red, ← zMul_assoc, ← zMul_assoc, ← dPow_add, ← dPow_add]
  -- Now compare:
  -- LHS: contractList (contractList extL [(m0', n1'), (b0, b1)]).2 [(t0, b2), (t1, t2)]
  -- RHS: contractList (contractList extR [(t1, t2), (p1, p2)]).2 [(b0, b1), (t0, b2)]
  -- Step A: strip the internal contraction (m0', n1') on LHS and (p1, p2) on RHS (they agree with extL/extR on external ports!)
  have hL_ag_ext : AgreesOn (splice extL m0' n1') extL (fun x => x ∈ [t0, t1, t2, b0, b1, b2] ++ allPorts rest) := by
    intro x hx
    unfold splice; rw [hLm0', hLn1']
    have h1 : x ≠ m0 := by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with (rfl | rfl | rfl | rfl | rfl | rfl) | h
      · exact hneL 0 2 (by decide) (by decide) (by decide)
      · exact hneL 1 2 (by decide) (by decide) (by decide)
      · exact hneL 5 2 (by decide) (by decide) (by decide)
      · exact hneL 10 2 (by decide) (by decide) (by decide)
      · exact hneL 11 2 (by decide) (by decide) (by decide)
      · exact hneL 7 2 (by decide) (by decide) (by decide)
      · exact fun hc => hdisjL m0 (by simp) (hc ▸ h)
    have h2 : x ≠ n1 := by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with (rfl | rfl | rfl | rfl | rfl | rfl) | h
      · exact hneL 0 6 (by decide) (by decide) (by decide)
      · exact hneL 1 6 (by decide) (by decide) (by decide)
      · exact hneL 5 6 (by decide) (by decide) (by decide)
      · exact hneL 10 6 (by decide) (by decide) (by decide)
      · exact hneL 11 6 (by decide) (by decide) (by decide)
      · exact hneL 7 6 (by decide) (by decide) (by decide)
      · exact fun hc => hdisjL n1 (by simp) (hc ▸ h)
    simp [h1, h2]
  have hL_c_b0b1 := contract1_congr hL_ag_ext (a := b0) (b := b1) (by simp) (by simp)
  have hL_c_rest := contract2_congr hL_c_b0b1.2 (a := t0) (b := b2) (c := t1) (d := t2)
    ⟨by simp, hneL 0 10 (by decide) (by decide) (by decide), hneL 0 11 (by decide) (by decide) (by decide)⟩
    ⟨by simp, hneL 7 10 (by decide) (by decide) (by decide), hneL 7 11 (by decide) (by decide) (by decide)⟩
    ⟨by simp, hneL 1 10 (by decide) (by decide) (by decide), hneL 1 11 (by decide) (by decide) (by decide)⟩
    ⟨by simp, hneL 5 10 (by decide) (by decide) (by decide), hneL 5 11 (by decide) (by decide) (by decide)⟩
    (hneL 0 1 (by decide) (by decide) (by decide)) (hneL 0 5 (by decide) (by decide) (by decide))
    (hneL 7 1 (by decide) (by decide) (by decide)) (hneL 7 5 (by decide) (by decide) (by decide))
  -- On RHS: contract1 (contract1 extR t1 t2).2 p1 p2 gives (0, e') agreeing with (contract1 extR t1 t2).2 on {t0, b0, b1, b2} ++ allPorts rest!
  have hR_p1p2_k : (contract1 (contract1 extR t1 t2).2 p1 p2).1 = 0 ∧
      AgreesOn (contract1 (contract1 extR t1 t2).2 p1 p2).2 (contract1 extR t1 t2).2
        (fun x => x ∈ [t0, b0, b1, b2] ++ allPorts rest) := by
    have h1 : (contract1 extR t1 t2).2 p1 = p1' := by
      unfold contract1; split
      · exact hRp1
      · unfold splice
        have ha : p1 ≠ extR t1 := fun h => hneR 5 0 (by decide) (by decide) (by decide)
          (isInvOn_inj hinvR (hPR_all _ (by simp)) (hPR_all _ (by simp)) ((by rw [← hRp1, (hinvR p1 (hPR_all _ (by simp))).1] : extR p1' = p1).trans h))
        have hb : p1 ≠ extR t2 := fun h => hneR 5 1 (by decide) (by decide) (by decide)
          (isInvOn_inj hinvR (hPR_all _ (by simp)) (hPR_all _ (by simp)) ((by rw [← hRp1, (hinvR p1 (hPR_all _ (by simp))).1] : extR p1' = p1).trans h))
        simp [ha, hb, hRp1]
    have h2 : (contract1 extR t1 t2).2 p2 = p2' := by
      unfold contract1; split
      · exact hRp2
      · unfold splice
        have ha : p2 ≠ extR t1 := fun h => hneR 9 0 (by decide) (by decide) (by decide)
          (isInvOn_inj hinvR (hPR_all _ (by simp)) (hPR_all _ (by simp)) ((by rw [← hRp2, (hinvR p2 (hPR_all _ (by simp))).1] : extR p2' = p2).trans h))
        have hb : p2 ≠ extR t2 := fun h => hneR 9 1 (by decide) (by decide) (by decide)
          (isInvOn_inj hinvR (hPR_all _ (by simp)) (hPR_all _ (by simp)) ((by rw [← hRp2, (hinvR p2 (hPR_all _ (by simp))).1] : extR p2' = p2).trans h))
        simp [ha, hb, hRp2]
    generalize (contract1 extR t1 t2).2 = e at h1 h2 ⊢
    have hne : e p1 ≠ p2 := by rw [h1]; exact hneR 5 3 (by decide) (by decide) (by decide)
    simp only [contract1, hne, ite_false, true_and]
    intro x hx
    unfold splice; rw [h1, h2]
    have ha : x ≠ p1' := by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with (rfl | rfl | rfl | rfl) | h
      · exact hneR 4 5 (by decide) (by decide) (by decide)
      · exact hneR 6 5 (by decide) (by decide) (by decide)
      · exact hneR 10 5 (by decide) (by decide) (by decide)
      · exact hneR 11 5 (by decide) (by decide) (by decide)
      · exact fun hc => hdisjR p1' (by simp) (hc ▸ h)
    have hb : x ≠ p2' := by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with (rfl | rfl | rfl | rfl) | h
      · exact hneR 4 9 (by decide) (by decide) (by decide)
      · exact hneR 6 9 (by decide) (by decide) (by decide)
      · exact hneR 10 9 (by decide) (by decide) (by decide)
      · exact hneR 11 9 (by decide) (by decide) (by decide)
      · exact fun hc => hdisjR p2' (by simp) (hc ▸ h)
    simp [ha, hb]
  have hR_c_rest := contract2_congr hR_p1p2_k.2 (a := b0) (b := b1) (c := t0) (d := b2)
    (by simp) (by simp) (by simp) (by simp)
    (hneR 6 4 (by decide) (by decide) (by decide)) (hneR 6 11 (by decide) (by decide) (by decide))
    (hneR 10 4 (by decide) (by decide) (by decide)) (hneR 10 11 (by decide) (by decide) (by decide))
  -- Now compare extL [(b0, b1), (t0, b2), (t1, t2)] vs extR [(t1, t2), (b0, b1), (t0, b2)]!
  -- First replace extR by extL on [(t1, t2), (b0, b1), (t0, b2)] via hag!
  have hLR_1 := contract1_congr hag (a := t1) (b := t2) (by simp) (by simp)
  have hLR_2 := contract2_congr hLR_1.2 (a := b0) (b := b1) (c := t0) (d := b2)
    ⟨by simp, hneL 10 1 (by decide) (by decide) (by decide), hneL 10 5 (by decide) (by decide) (by decide)⟩
    ⟨by simp, hneL 11 1 (by decide) (by decide) (by decide), hneL 11 5 (by decide) (by decide) (by decide)⟩
    ⟨by simp, hneL 0 1 (by decide) (by decide) (by decide), hneL 0 5 (by decide) (by decide) (by decide)⟩
    ⟨by simp, hneL 7 1 (by decide) (by decide) (by decide), hneL 7 5 (by decide) (by decide) (by decide)⟩
    (hneL 10 0 (by decide) (by decide) (by decide)) (hneL 10 7 (by decide) (by decide) (by decide))
    (hneL 11 0 (by decide) (by decide) (by decide)) (hneL 11 7 (by decide) (by decide) (by decide))
  -- Finally swap (t1, t2) past (b0, b1) and (t0, b2) in extL via 2 calls of contract1_comm!
  have sw1 := contract1_comm hinvL
    (hPL_all _ (by simp)) (hPL_all _ (by simp)) (hPL_all _ (by simp)) (hPL_all _ (by simp))
    (show b0 ≠ b1 from hneL 10 11 (by decide) (by decide) (by decide))
    (show b0 ≠ t1 from hneL 10 1 (by decide) (by decide) (by decide))
    (show b0 ≠ t2 from hneL 10 5 (by decide) (by decide) (by decide))
    (show b1 ≠ t1 from hneL 11 1 (by decide) (by decide) (by decide))
    (show b1 ≠ t2 from hneL 11 5 (by decide) (by decide) (by decide))
    (show t1 ≠ t2 from hneL 1 5 (by decide) (by decide) (by decide))
  have p_sw1 := contract1_congr sw1.2 (a := t0) (b := b2)
    ⟨hPL_all _ (by simp), hneL 0 10 (by decide) (by decide) (by decide), hneL 0 11 (by decide) (by decide) (by decide),
      hneL 0 1 (by decide) (by decide) (by decide), hneL 0 5 (by decide) (by decide) (by decide)⟩
    ⟨hPL_all _ (by simp), hneL 7 10 (by decide) (by decide) (by decide), hneL 7 11 (by decide) (by decide) (by decide),
      hneL 7 1 (by decide) (by decide) (by decide), hneL 7 5 (by decide) (by decide) (by decide)⟩
  have hinv_b01 := contract1_preserves_inv hinvL (hPL_all _ (by simp)) (hPL_all _ (by simp))
    (show b0 ≠ b1 from hneL 10 11 (by decide) (by decide) (by decide))
  have sw2 := contract1_comm hinv_b01 (a := t0) (b := b2) (c := t1) (d := t2)
    ⟨hPL_all _ (by simp), hneL 0 10 (by decide) (by decide) (by decide), hneL 0 11 (by decide) (by decide) (by decide)⟩
    ⟨hPL_all _ (by simp), hneL 7 10 (by decide) (by decide) (by decide), hneL 7 11 (by decide) (by decide) (by decide)⟩
    ⟨hPL_all _ (by simp), hneL 1 10 (by decide) (by decide) (by decide), hneL 1 11 (by decide) (by decide) (by decide)⟩
    ⟨hPL_all _ (by simp), hneL 5 10 (by decide) (by decide) (by decide), hneL 5 11 (by decide) (by decide) (by decide)⟩
    (show t0 ≠ b2 from hneL 0 7 (by decide) (by decide) (by decide))
    (show t0 ≠ t1 from hneL 0 1 (by decide) (by decide) (by decide))
    (show t0 ≠ t2 from hneL 0 5 (by decide) (by decide) (by decide))
    (show b2 ≠ t1 from hneL 7 1 (by decide) (by decide) (by decide))
    (show b2 ≠ t2 from hneL 7 5 (by decide) (by decide) (by decide))
    (show t1 ≠ t2 from hneL 1 5 (by decide) (by decide) (by decide))
  -- Stitch the loop counts and residual involutions!
  simp only [contractList, hL_c1, Nat.add_zero] at hL_c_rest hR_c_rest hLR_2 sw1 p_sw1 sw2 ⊢
  have hk_eq : (0 + (contract1 (splice extL m0' n1') b0 b1).1) +
               ((contract1 (contract1 (splice extL m0' n1') b0 b1).2 t0 b2).1 +
                (contract1 (contract1 (contract1 (splice extL m0' n1') b0 b1).2 t0 b2).2 t1 t2).1) =
               ((contract1 extR t1 t2).1 + (contract1 (contract1 extR t1 t2).2 p1 p2).1) +
               ((contract1 (contract1 (contract1 extR t1 t2).2 p1 p2).2 b0 b1).1 +
                (contract1 (contract1 (contract1 (contract1 extR t1 t2).2 p1 p2).2 b0 b1).2 t0 b2).1) := by
    have h1 := hL_c_b0b1.1; have h2 := hL_c_rest.1; have h3 := hR_p1p2_k.1
    have h4 := hR_c_rest.1; have h5 := hLR_1.1; have h6 := hLR_2.1
    have h7 := sw1.1; have h8 := p_sw1.1; have h9 := sw2.1
    omega
  have hbg_eq : AgreesOn
      (contract1 (contract1 (contract1 (splice extL m0' n1') b0 b1).2 t0 b2).2 t1 t2).2
      (contract1 (contract1 (contract1 (contract1 extR t1 t2).2 p1 p2).2 b0 b1).2 t0 b2).2
      (fun x => x ∈ allPorts rest) := by
    intro x hx
    have n_t0 : x ≠ t0 := fun h => hdisjL t0 (by simp) (h ▸ hx)
    have n_t1 : x ≠ t1 := fun h => hdisjL t1 (by simp) (h ▸ hx)
    have n_t2 : x ≠ t2 := fun h => hdisjL t2 (by simp) (h ▸ hx)
    have n_b0 : x ≠ b0 := fun h => hdisjL b0 (by simp) (h ▸ hx)
    have n_b1 : x ≠ b1 := fun h => hdisjL b1 (by simp) (h ▸ hx)
    have n_b2 : x ≠ b2 := fun h => hdisjL b2 (by simp) (h ▸ hx)
    have hxL : x ∈ allPorts (c1 :: c2 :: c3 :: rest) := by
      simp only [allPorts, List.flatMap_cons, List.mem_append]; exact Or.inr (Or.inr (Or.inr hx))
    have s1 := hL_c_rest.2 x ⟨⟨by simp [hx], n_b0, n_b1⟩, n_t0, n_b2, n_t1, n_t2⟩
    have s2 := sw2.2 x ⟨⟨hxL, n_b0, n_b1⟩, n_t0, n_b2, n_t1, n_t2⟩
    have s3 := p_sw1.2 x ⟨⟨hxL, n_b0, n_b1, n_t1, n_t2⟩, n_t0, n_b2⟩
    have s4 := hLR_2.2 x ⟨⟨by simp [hx], n_t1, n_t2⟩, n_b0, n_b1, n_t0, n_b2⟩
    have s5 := hR_c_rest.2 x ⟨by simp [hx], n_b0, n_b1, n_t0, n_b2⟩
    exact s1.trans (s2.trans (s3.trans (s4.trans s5.symm)))
  rw [hk_eq, bracketSum_congr hnd_rest hbg_eq]

private theorem bracketSum_cons (ext : Nat → Nat) (c : Crossing) (rest : List Crossing) :
    bracketSum ext (c :: rest) =
    let rA := contractList ext (c.smoothEdges true)
    let rB := contractList ext (c.smoothEdges false)
    zAdd (zMul (zMul A13 (dPow rA.1)) (bracketSum rA.2 rest))
         (zMul (zMul Ainv13 (dPow rB.1)) (bracketSum rB.2 rest)) := rfl

private theorem bracketSum_r3
    (sg : Bool) (t0 t1 t2 b0 b1 b2 m0 m0' m1 m1' n1 n1' p1 p1' p2 p2' q1 q1' : Nat)
    (rest : List Crossing) (extL extR : Nat → Nat)
    (hndL : (allPorts (⟨sg, t0, t1, m0, m1⟩ :: ⟨sg, m1', t2, n1, b2⟩ :: ⟨sg, m0', n1', b0, b1⟩ :: rest)).Nodup)
    (hinvL : IsInvOn extL (fun x => x ∈ allPorts (⟨sg, t0, t1, m0, m1⟩ :: ⟨sg, m1', t2, n1, b2⟩ :: ⟨sg, m0', n1', b0, b1⟩ :: rest)))
    (hndR : (allPorts (⟨sg, t1, t2, p1, p2⟩ :: ⟨sg, t0, p1', b0, q1⟩ :: ⟨sg, q1', p2', b1, b2⟩ :: rest)).Nodup)
    (hinvR : IsInvOn extR (fun x => x ∈ allPorts (⟨sg, t1, t2, p1, p2⟩ :: ⟨sg, t0, p1', b0, q1⟩ :: ⟨sg, q1', p2', b1, b2⟩ :: rest)))
    (hLm0 : extL m0 = m0') (hLm1 : extL m1 = m1') (hLn1 : extL n1 = n1')
    (hRp1 : extR p1 = p1') (hRp2 : extR p2 = p2') (hRq1 : extR q1 = q1')
    (hag : AgreesOn extL extR (fun x => x ∈ [t0, t1, t2, b0, b1, b2] ++ allPorts rest)) :
    bracketSum extL (⟨sg, t0, t1, m0, m1⟩ :: ⟨sg, m1', t2, n1, b2⟩ :: ⟨sg, m0', n1', b0, b1⟩ :: rest) =
    bracketSum extR (⟨sg, t1, t2, p1, p2⟩ :: ⟨sg, t0, p1', b0, q1⟩ :: ⟨sg, q1', p2', b1, b2⟩ :: rest) := by
  let c1 : Crossing := ⟨sg, t0, t1, m0, m1⟩
  let c2 : Crossing := ⟨sg, m1', t2, n1, b2⟩
  let c3 : Crossing := ⟨sg, m0', n1', b0, b1⟩
  let d1 : Crossing := ⟨sg, t1, t2, p1, p2⟩
  let d2 : Crossing := ⟨sg, t0, p1', b0, q1⟩
  let d3 : Crossing := ⟨sg, q1', p2', b1, b2⟩
  -- Swap c3 to the front of LHS: c1 :: c2 :: c3 :: rest -> c3 :: c1 :: c2 :: rest
  have hndL_list : ([t0, t1, m0, m1, m1', t2, n1, b2, m0', n1', b0, b1] ++ allPorts rest).Nodup := by
    simpa [allPorts, List.flatMap_cons, Crossing.ports, List.append_assoc] using hndL
  have hndR_list : ([t1, t2, p1, p2, t0, p1', b0, q1, q1', p2', b1, b2] ++ allPorts rest).Nodup := by
    simpa [allPorts, List.flatMap_cons, Crossing.ports, List.append_assoc] using hndR
  have hndL12 : [t0, t1, m0, m1, m1', t2, n1, b2, m0', n1', b0, b1].Nodup := (List.nodup_append.mp hndL_list).1
  have hndR12 : [t1, t2, p1, p2, t0, p1', b0, q1, q1', p2', b1, b2].Nodup := (List.nodup_append.mp hndR_list).1
  have hnd_rest : (allPorts rest).Nodup := (List.nodup_append.mp hndL_list).2.1
  have hdisjL : ∀ x, x ∈ [t0, t1, m0, m1, m1', t2, n1, b2, m0', n1', b0, b1] → x ∉ allPorts rest :=
    fun x hx hm => (List.nodup_append.mp hndL_list).2.2 x hx x hm rfl
  have hdisjR : ∀ x, x ∈ [t1, t2, p1, p2, t0, p1', b0, q1, q1', p2', b1, b2] → x ∉ allPorts rest :=
    fun x hx hm => (List.nodup_append.mp hndR_list).2.2 x hx x hm rfl
  have hneL : ∀ (i j : Nat) (hi : i < 12) (hj : j < 12), i ≠ j →
      ([t0, t1, m0, m1, m1', t2, n1, b2, m0', n1', b0, b1][i]'(by simp [hi])) ≠
      ([t0, t1, m0, m1, m1', t2, n1, b2, m0', n1', b0, b1][j]'(by simp [hj])) :=
    fun i j hi hj hij => nodup_getElem_ne hndL12 (by simp [hi]) (by simp [hj]) hij
  have hneR : ∀ (i j : Nat) (hi : i < 12) (hj : j < 12), i ≠ j →
      ([t1, t2, p1, p2, t0, p1', b0, q1, q1', p2', b1, b2][i]'(by simp [hi])) ≠
      ([t1, t2, p1, p2, t0, p1', b0, q1, q1', p2', b1, b2][j]'(by simp [hj])) :=
    fun i j hi hj hij => nodup_getElem_ne hndR12 (by simp [hi]) (by simp [hj]) hij
  -- Helper: bring c3 to front of LHS via 2 adjacent swaps
  -- First swap (c2, c3) inside (c1 :: c2 :: c3 :: rest) -> wait: swap_head swaps 1st and 2nd!
  -- To swap 2nd and 3rd, unfold bracketSum on c1 and apply bracketSum_swap to (c2 :: c3 :: rest)!
  have hswap23 : bracketSum extL (c1 :: c2 :: c3 :: rest) = bracketSum extL (c1 :: c3 :: c2 :: rest) := by
    have hPL : ∀ x, x ∈ [t0, t1, m0, m1] → x ∈ allPorts (c1 :: c2 :: c3 :: rest) := by
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> simp [allPorts, List.flatMap_cons, Crossing.ports, c1]
    have hnd23 : (allPorts (c2 :: c3 :: rest)).Nodup := by
      have := hndL_list
      simp only [List.cons_append, List.nil_append] at this
      rw [List.nodup_cons, List.nodup_cons, List.nodup_cons, List.nodup_cons] at this
      simpa [allPorts, List.flatMap_cons, Crossing.ports, c2, c3, List.append_assoc] using this.2.2.2.2
    have hstep : ∀ b : Bool,
        bracketSum (contractList extL (c1.smoothEdges b)).2 (c2 :: c3 :: rest) =
        bracketSum (contractList extL (c1.smoothEdges b)).2 (c3 :: c2 :: rest) := by
      intro b
      apply bracketSum_swap hnd23
      unfold Crossing.smoothEdges
      split
      · have hinv' := contract2_preserves_inv hinvL
          (hPL _ (by simp)) (hPL _ (by simp)) (hPL _ (by simp)) (hPL _ (by simp))
          (show t0 ≠ m0 from hneL 0 2 (by decide) (by decide) (by decide))
          (show t0 ≠ t1 from hneL 0 1 (by decide) (by decide) (by decide))
          (show t0 ≠ m1 from hneL 0 3 (by decide) (by decide) (by decide))
          (show m0 ≠ t1 from hneL 2 1 (by decide) (by decide) (by decide))
          (show m0 ≠ m1 from hneL 2 3 (by decide) (by decide) (by decide))
          (show t1 ≠ m1 from hneL 1 3 (by decide) (by decide) (by decide))
        intro x hx
        have hnot4 : x ≠ t0 ∧ x ≠ m0 ∧ x ≠ t1 ∧ x ≠ m1 := by
          have := hndL_list
          simp only [List.cons_append, List.nil_append] at this
          rw [List.nodup_cons] at this; have ⟨u0, t⟩ := this
          rw [List.nodup_cons] at t; have ⟨u1, t⟩ := t
          rw [List.nodup_cons] at t; have ⟨u2, t⟩ := t
          rw [List.nodup_cons] at t; have ⟨u3, _⟩ := t
          have hx' : x ∈ m1' :: t2 :: n1 :: b2 :: m0' :: n1' :: b0 :: b1 :: allPorts rest := by
            simpa [allPorts, List.flatMap_cons, Crossing.ports, c2, c3, List.append_assoc] using hx
          exact ⟨fun h => u0 (by rw [← h]; simp [hx']), fun h => u2 (by rw [← h]; simp [hx']),
                 fun h => u1 (by rw [← h]; simp [hx']), fun h => u3 (by rw [← h]; simp [hx'])⟩
        have hxL : x ∈ allPorts (c1 :: c2 :: c3 :: rest) := by
          simp only [allPorts, List.flatMap_cons, List.mem_append]
          exact Or.inr (by simpa [allPorts, List.flatMap_cons] using hx)
        have ⟨i1, i2, i3, i4, i5, i6, i7⟩ := hinv' x ⟨hxL, hnot4.1, hnot4.2.1, hnot4.2.2.1, hnot4.2.2.2⟩
        refine ⟨i1, i2, ?_⟩
        simp only [allPorts, List.flatMap_cons, List.mem_append] at i3
        rcases i3 with h | h
        · simp only [Crossing.ports, List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with h | h | h | h
          · exact absurd h i4
          · exact absurd h i6
          · exact absurd h i5
          · exact absurd h i7
        · simpa [allPorts, List.flatMap_cons] using h
      · have hinv' := contract2_preserves_inv hinvL
          (hPL _ (by simp)) (hPL _ (by simp)) (hPL _ (by simp)) (hPL _ (by simp))
          (show t0 ≠ t1 from hneL 0 1 (by decide) (by decide) (by decide))
          (show t0 ≠ m0 from hneL 0 2 (by decide) (by decide) (by decide))
          (show t0 ≠ m1 from hneL 0 3 (by decide) (by decide) (by decide))
          (show t1 ≠ m0 from hneL 1 2 (by decide) (by decide) (by decide))
          (show t1 ≠ m1 from hneL 1 3 (by decide) (by decide) (by decide))
          (show m0 ≠ m1 from hneL 2 3 (by decide) (by decide) (by decide))
        intro x hx
        have hnot4 : x ≠ t0 ∧ x ≠ t1 ∧ x ≠ m0 ∧ x ≠ m1 := by
          have := hndL_list
          simp only [List.cons_append, List.nil_append] at this
          rw [List.nodup_cons] at this; have ⟨u0, t⟩ := this
          rw [List.nodup_cons] at t; have ⟨u1, t⟩ := t
          rw [List.nodup_cons] at t; have ⟨u2, t⟩ := t
          rw [List.nodup_cons] at t; have ⟨u3, _⟩ := t
          have hx' : x ∈ m1' :: t2 :: n1 :: b2 :: m0' :: n1' :: b0 :: b1 :: allPorts rest := by
            simpa [allPorts, List.flatMap_cons, Crossing.ports, c2, c3, List.append_assoc] using hx
          exact ⟨fun h => u0 (by rw [← h]; simp [hx']), fun h => u1 (by rw [← h]; simp [hx']),
                 fun h => u2 (by rw [← h]; simp [hx']), fun h => u3 (by rw [← h]; simp [hx'])⟩
        have hxL : x ∈ allPorts (c1 :: c2 :: c3 :: rest) := by
          simp only [allPorts, List.flatMap_cons, List.mem_append]
          exact Or.inr (by simpa [allPorts, List.flatMap_cons] using hx)
        have ⟨i1, i2, i3, i4, i5, i6, i7⟩ := hinv' x ⟨hxL, hnot4.1, hnot4.2.1, hnot4.2.2.1, hnot4.2.2.2⟩
        refine ⟨i1, i2, ?_⟩
        simp only [allPorts, List.flatMap_cons, List.mem_append] at i3
        rcases i3 with h | h
        · simp only [Crossing.ports, List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with h | h | h | h
          · exact absurd h i4
          · exact absurd h i5
          · exact absurd h i6
          · exact absurd h i7
        · simpa [allPorts, List.flatMap_cons] using h
    rw [bracketSum_cons extL c1 (c2 :: c3 :: rest), bracketSum_cons extL c1 (c3 :: c2 :: rest)]
    dsimp only
    rw [hstep true, hstep false]
  have hnd132 : (allPorts (c1 :: c3 :: c2 :: rest)).Nodup := by
    have h23 : (c2.ports ++ c3.ports).Nodup := by
      have := hndL12
      rw [List.nodup_cons, List.nodup_cons, List.nodup_cons, List.nodup_cons] at this
      exact this.2.2.2.2
    have hiff : ∀ x, x ∈ allPorts (c1 :: c3 :: c2 :: rest) ↔ x ∈ allPorts (c1 :: c2 :: c3 :: rest) := by
      intro x; simp only [allPorts, List.flatMap_cons, List.mem_append]; constructor <;>
        (intro h; rcases h with h | h | h | h; exact Or.inl h; exact Or.inr (Or.inr (Or.inl h));
         exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr h)))
    have hnd_a : (c1.ports ++ (c3.ports ++ c2.ports)).Nodup := by
      have hnd_23_sw : (c3.ports ++ c2.ports).Nodup := by
        rw [List.nodup_append] at h23 ⊢
        exact ⟨h23.2.1, h23.1, fun a ha b hb => (h23.2.2 b hb a ha).symm⟩
      have h123 : (c1.ports ++ (c2.ports ++ c3.ports)).Nodup := by
        simpa [Crossing.ports, c1, c2, c3, List.append_assoc] using hndL12
      rw [List.nodup_append] at h123 ⊢
      refine ⟨h123.1, hnd_23_sw, fun a ha b hb => h123.2.2 a ha b ?_⟩
      simp only [List.mem_append] at hb ⊢; exact hb.symm
    have hnd_full : ((c1.ports ++ (c3.ports ++ c2.ports)) ++ allPorts rest).Nodup := by
      rw [List.nodup_append]
      refine ⟨hnd_a, hnd_rest, fun a ha b hb heq => ?_⟩
      subst heq
      have : a ∈ [t0, t1, m0, m1, m1', t2, n1, b2, m0', n1', b0, b1] := by
        simp only [Crossing.ports, c1, c2, c3, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha ⊢
        rcases ha with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl) <;> simp
      exact hdisjL a this hb
    simpa [allPorts, List.flatMap_cons, List.append_assoc] using hnd_full
  have hinv132 : IsInvOn extL (fun x => x ∈ allPorts (c1 :: c3 :: c2 :: rest)) := by
    have hiff : ∀ x, x ∈ allPorts (c1 :: c3 :: c2 :: rest) ↔ x ∈ allPorts (c1 :: c2 :: c3 :: rest) := by
      intro x; simp only [allPorts, List.flatMap_cons, List.mem_append]; constructor <;>
        (intro h; rcases h with h | h | h | h; exact Or.inl h; exact Or.inr (Or.inr (Or.inl h));
         exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr h)))
    intro x hx; have ⟨a, b, c⟩ := hinvL x ((hiff x).mp hx); exact ⟨a, b, (hiff _).mpr c⟩
  have hL_front : bracketSum extL (c1 :: c2 :: c3 :: rest) = bracketSum extL (c3 :: c1 :: c2 :: rest) :=
    hswap23.trans (bracketSum_swap hnd132 hinv132)
  rw [hL_front]
  -- Now compare bracketSum extL (c3 :: c1 :: c2 :: rest) with bracketSum extR (d1 :: d2 :: d3 :: rest)!
  -- Both have the SAME vertical smoothing weight and the SAME cup/cap smoothing weight!
  -- Branch 1 (vertical): c3 contracts [(m0', b0), (n1', b1)] vs d1 contracts [(t1, p1), (t2, p2)]
  have hVert := bracketSum_r3_vert sg t0 t1 t2 b0 b1 b2 m0 m0' m1 m1' n1 n1' p1 p1' p2 p2' q1 q1'
    rest extL extR hndL hinvL hndR hinvR hLm0 hLm1 hLn1 hRp1 hRp2 hRq1 hag
  have hCup := bracketSum_r3_cup sg t0 t1 t2 b0 b1 b2 m0 m0' m1 m1' n1 n1' p1 p1' p2 p2' q1 q1'
    rest extL extR hndL hinvL hndR hinvR hLm0 hLm1 hLn1 hRp1 hRp2 hRq1 hag
  -- Combine Branch 1 and Branch 2!
  cases sg
  · -- Negative R3: A = cup/cap, B = vertical
    rw [bracketSum_cons extL c3 (c1 :: c2 :: rest), bracketSum_cons extR d1 (d2 :: d3 :: rest)]
    dsimp only [Crossing.smoothEdges, c3, d1]
    simp only [beq_self_eq_true, beq_iff_eq, Bool.false_eq_true, ↓reduceIte]
    rw [zMul_assoc A13, zMul_assoc A13, hCup, hVert.1, hVert.2]
  · -- Positive R3: A = vertical, B = cup/cap
    rw [bracketSum_cons extL c3 (c1 :: c2 :: rest), bracketSum_cons extR d1 (d2 :: d3 :: rest)]
    dsimp only [Crossing.smoothEdges, c3, d1]
    simp only [beq_self_eq_true, beq_iff_eq, Bool.true_eq_false, ↓reduceIte]
    rw [hVert.1, hVert.2, zMul_assoc Ainv13, zMul_assoc Ainv13, hCup]

/-- Fundamental invariance theorem: kauffman13 is an invariant of virtual links
    (invariant under all virtual link Reidemeister moves and diagram isomorphisms). -/
theorem kauffman13_invariant {D₁ D₂ : VDiagram} (h : VDiagramEquiv D₁ D₂) :
    kauffman13 D₁ = kauffman13 D₂ := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | swap c₁ c₂ rest ext fl hnd1 hinv1 hnd2 hinv2 =>
    unfold kauffman13
    dsimp only [writheFactor]
    rw [bracketSum_swap hnd1 hinv1]
    have hwf : zMul (if c₁.sign then negAinv3 else negA3)
                    (zMul (if c₂.sign then negAinv3 else negA3) (writheFactor rest)) =
               zMul (if c₂.sign then negAinv3 else negA3)
                    (zMul (if c₁.sign then negAinv3 else negA3) (writheFactor rest)) := by
      rw [← zMul_assoc, zMul_comm (if c₁.sign then negAinv3 else negA3), zMul_assoc]
    rw [hwf]
  | relab D f g hfg hgf hnd2 hinv2 =>
    unfold kauffman13
    dsimp only
    rw [writheFactor_map_relab, bracketSum_relab hfg hgf]
  | r1Right c rest ext fl hnd1 hinv1 hcurl hnd2 hinv2 =>
    unfold kauffman13
    dsimp only [writheFactor]
    have hstep : zMul (zMul (if c.sign then negAinv3 else negA3) (writheFactor rest))
                      (zMul (dPow fl) (bracketSum ext (c :: rest))) =
                 zMul (writheFactor rest)
                      (zMul (dPow (fl + (contract1 ext c.tl c.bl).1))
                            (bracketSum (contract1 ext c.tl c.bl).2 rest)) := by
      have h1 := bracketSum_r1_right hnd1 hinv1 hcurl
      dsimp only at h1
      rw [zMul_comm (if c.sign then negAinv3 else negA3) (writheFactor rest),
          zMul_assoc (writheFactor rest),
          zMul_comm (dPow fl) (bracketSum ext (c :: rest)),
          ← zMul_assoc (if c.sign then negAinv3 else negA3),
          h1, dPow_add, zMul_assoc (dPow fl),
          zMul_comm (dPow (contract1 ext c.tl c.bl).1) (bracketSum (contract1 ext c.tl c.bl).2 rest),
          zMul_comm (zMul (bracketSum (contract1 ext c.tl c.bl).2 rest) _) (dPow fl)]
    rw [hstep]
  | r1Left c rest ext fl hnd1 hinv1 hcurl hnd2 hinv2 =>
    unfold kauffman13
    dsimp only [writheFactor]
    have hstep : zMul (zMul (if c.sign then negAinv3 else negA3) (writheFactor rest))
                      (zMul (dPow fl) (bracketSum ext (c :: rest))) =
                 zMul (writheFactor rest)
                      (zMul (dPow (fl + (contract1 ext c.tr c.br).1))
                            (bracketSum (contract1 ext c.tr c.br).2 rest)) := by
      have h1 := bracketSum_r1_left hnd1 hinv1 hcurl
      dsimp only at h1
      rw [zMul_comm (if c.sign then negAinv3 else negA3) (writheFactor rest),
          zMul_assoc (writheFactor rest),
          zMul_comm (dPow fl) (bracketSum ext (c :: rest)),
          ← zMul_assoc (if c.sign then negAinv3 else negA3),
          h1, dPow_add, zMul_assoc (dPow fl),
          zMul_comm (dPow (contract1 ext c.tr c.br).1) (bracketSum (contract1 ext c.tr c.br).2 rest),
          zMul_comm (zMul (bracketSum (contract1 ext c.tr c.br).2 rest) _) (dPow fl)]
    rw [hstep]
  | r2 c₁ c₂ rest ext fl hnd1 hinv1 hopp hlink1 hlink2 hnd2 hinv2 =>
    unfold kauffman13
    dsimp only [writheFactor]
    have hwf : zMul (if c₁.sign then negAinv3 else negA3)
                    (zMul (if c₂.sign then negAinv3 else negA3) (writheFactor rest)) =
               writheFactor rest := by
      rw [← zMul_assoc]
      cases hs1 : c₁.sign <;> cases hs2 : c₂.sign
      · exact absurd (hs1.trans hs2.symm) hopp
      · have : zMul negA3 negAinv3 = 1 := by decide
        simp [this, zOne_mul]
      · have : zMul negAinv3 negA3 = 1 := by decide
        simp [this, zOne_mul]
      · exact absurd (hs1.trans hs2.symm) hopp
    rw [hwf, bracketSum_r2 hnd1 hinv1 hopp hlink1 hlink2, dPow_add, zMul_assoc (dPow fl)]
  | r3 sg t0 t1 t2 b0 b1 b2 m0 m0' m1 m1' n1 n1' p1 p1' p2 p2' q1 q1' rest extL extR fl
       hndL hinvL hndR hinvR hLm0 hLm1 hLn1 hRp1 hRp2 hRq1 hag =>
    unfold kauffman13
    dsimp only [writheFactor]
    rw [bracketSum_r3 sg t0 t1 t2 b0 b1 b2 m0 m0' m1 m1' n1 n1' p1 p1' p2 p2' q1 q1'
          rest extL extR hndL hinvL hndR hinvR hLm0 hLm1 hLn1 hRp1 hRp2 hRq1 hag]

-- ============================================================================
-- Section 4: Braid Closure of beta_v and beta_v', Evaluation, and Main Theorem
-- ============================================================================

private def genInfo : VB4Gen → Bool × Bool × Nat
  | .s1 => (true, true, 0)
  | .s2 => (true, true, 1)
  | .s3 => (true, true, 2)
  | .S1 => (true, false, 0)
  | .S2 => (true, false, 1)
  | .S3 => (true, false, 2)
  | .r1 => (false, false, 0)
  | .r2 => (false, false, 1)
  | .r3 => (false, false, 2)

/-- Extract the list of classical crossings of a 4-strand virtual braid,
    assigning ports 4*k, 4*k+1, 4*k+2, 4*k+3 to the k-th classical crossing. -/
def braidCrossings (w : List VB4Gen) : List Crossing :=
  let rec go (idx : Nat) : List VB4Gen → List Crossing
    | [] => []
    | g :: gs =>
      let (isCl, sg, _) := genInfo g
      if isCl then
        ⟨sg, 4 * idx, 4 * idx + 1, 4 * idx + 2, 4 * idx + 3⟩ :: go (idx + 1) gs
      else
        go idx gs
  go 0 w

/-- Trace the strand exiting classical crossing at layer `t` on strand `p`
    through virtual crossings (and wrapping around the braid closure) until it
    hits the incoming port of a classical crossing. -/
private def classicalIdxAt (w : List VB4Gen) (t : Nat) : Option Nat :=
  let rec go (cur idx : Nat) : List VB4Gen → Option Nat
    | [] => none
    | g :: gs =>
      let (isCl, _, _) := genInfo g
      if cur = t then if isCl then some idx else none
      else go (cur + 1) (if isCl then idx + 1 else idx) gs
  go 0 0 w

private def traceForward (w : List VB4Gen) (fuel t p : Nat) : Nat :=
  match fuel with
  | 0 => 0
  | fuel' + 1 =>
    match w[t]? with
    | none => 0
    | some g =>
      let (isCl, _, i) := genInfo g
      if isCl ∧ (p = i ∨ p = i + 1) then
        match classicalIdxAt w t with
        | some cid => 4 * cid + (if p = i then 0 else 1)
        | none => 0
      else
        let p' := if !isCl then (if p = i then i + 1 else if p = i + 1 then i else p) else p
        traceForward w fuel' ((t + 1) % w.length) p'

private def braidExtPairs (w : List VB4Gen) : List (Nat × Nat) :=
  let L := w.length
  let fuel := 4 * L + 4
  let rec go (t idx : Nat) : List VB4Gen → List (Nat × Nat)
    | [] => []
    | g :: gs =>
      let (isCl, _, i) := genInfo g
      if isCl then
        let outL := 4 * idx + 2
        let outR := 4 * idx + 3
        let inL := traceForward w fuel ((t + 1) % L) i
        let inR := traceForward w fuel ((t + 1) % L) (i + 1)
        (outL, inL) :: (inL, outL) :: (outR, inR) :: (inR, outR) :: go (t + 1) (idx + 1) gs
      else
        go (t + 1) idx gs
  go 0 0 w

def lookupPair (ps : List (Nat × Nat)) (x : Nat) : Nat :=
  match ps with
  | [] => x
  | (a, b) :: rest => if x = a then b else lookupPair rest x

def braidExt (w : List VB4Gen) : Nat → Nat :=
  lookupPair (braidExtPairs w)

/-- The virtual link diagram of the closure of beta_v (8 classical crossings, 1 component). -/
def diag_beta_v : VDiagram where
  crossings := braidCrossings beta_v
  ext := braidExt beta_v
  freeLoops := 0
  ports_nodup := by decide
  ext_inv := by
    intro x hx
    have hfin : ∀ y ∈ allPorts (braidCrossings beta_v),
        braidExt beta_v (braidExt beta_v y) = y ∧
        braidExt beta_v y ≠ y ∧
        braidExt beta_v y ∈ allPorts (braidCrossings beta_v) := by decide
    exact hfin x hx

/-- The virtual link diagram of the closure of beta_v' (8 classical crossings, 1 component). -/
def diag_beta_v' : VDiagram where
  crossings := braidCrossings beta_v'
  ext := braidExt beta_v'
  freeLoops := 0
  ports_nodup := by decide
  ext_inv := by
    intro x hx
    have hfin : ∀ y ∈ allPorts (braidCrossings beta_v'),
        braidExt beta_v' (braidExt beta_v' y) = y ∧
        braidExt beta_v' y ≠ y ∧
        braidExt beta_v' y ∈ allPorts (braidCrossings beta_v') := by decide
    exact hfin x hx

private def fastExt_beta_v : Nat → Nat
  | 0 => 30 | 1 => 26 | 2 => 5  | 3 => 9  | 4 => 31 | 5 => 2  | 6 => 8  | 7 => 13
  | 8 => 6  | 9 => 3  | 10 => 16 | 11 => 12 | 12 => 11 | 13 => 7  | 14 => 20 | 15 => 17
  | 16 => 10 | 17 => 15 | 18 => 21 | 19 => 25 | 20 => 14 | 21 => 18 | 22 => 24 | 23 => 29
  | 24 => 22 | 25 => 19 | 26 => 1  | 27 => 28 | 28 => 27 | 29 => 23 | 30 => 0  | 31 => 4
  | x => x

private def fastExt_beta_v' : Nat → Nat
  | 0 => 30 | 1 => 31 | 2 => 5  | 3 => 9  | 4 => 15 | 5 => 2  | 6 => 8  | 7 => 13
  | 8 => 6  | 9 => 3  | 10 => 16 | 11 => 12 | 12 => 11 | 13 => 7  | 14 => 20 | 15 => 4
  | 16 => 10 | 17 => 26 | 18 => 21 | 19 => 25 | 20 => 14 | 21 => 18 | 22 => 24 | 23 => 29
  | 24 => 22 | 25 => 19 | 26 => 17 | 27 => 28 | 28 => 27 | 29 => 23 | 30 => 0  | 31 => 1
  | x => x

private theorem braidExt_beta_v_agrees :
    AgreesOn (braidExt beta_v) fastExt_beta_v (fun x => x ∈ allPorts (braidCrossings beta_v)) := by
  intro x hx
  have hfin : ∀ y ∈ allPorts (braidCrossings beta_v), braidExt beta_v y = fastExt_beta_v y := by
    decide
  exact hfin x hx

private theorem braidExt_beta_v'_agrees :
    AgreesOn (braidExt beta_v') fastExt_beta_v' (fun x => x ∈ allPorts (braidCrossings beta_v')) := by
  intro x hx
  have hfin : ∀ y ∈ allPorts (braidCrossings beta_v'), braidExt beta_v' y = fastExt_beta_v' y := by
    decide
  exact hfin x hx

theorem kauffman13_beta_v : kauffman13 diag_beta_v = 1 := by
  unfold kauffman13
  dsimp only [diag_beta_v]
  rw [bracketSum_congr (by decide) braidExt_beta_v_agrees]
  decide

theorem kauffman13_beta_v' : kauffman13 diag_beta_v' = 7 := by
  unfold kauffman13
  dsimp only [diag_beta_v']
  rw [bracketSum_congr (by decide) braidExt_beta_v'_agrees]
  decide

/-- The virtual link closures of beta_v and beta_v' are NOT equivalent as virtual links. -/
theorem virtual_links_not_equivalent : ¬ VDiagramEquiv diag_beta_v diag_beta_v' := by
  intro h
  have heq := kauffman13_invariant h
  rw [kauffman13_beta_v, kauffman13_beta_v'] at heq
  exact absurd heq (by decide)

/-- Complete affirmative resolution of Question 3 from V. Bardakov (Section 8.3, Question 3
    of Fenn-Ilyutko-Kauffman-Manturov, arXiv:1409.2823):
    There exist virtual braids beta_v, beta_v' in VB_4 such that:
      (1) rho_A(beta_v) = rho_A(beta_v') in Aut(F_5),
      (2) toWB5(beta_v) = toWB5(beta_v') directly in the presented welded braid group WB_5
          (so their welded closures are equivalent as welded links), and
      (3) their virtual link closures are non-equivalent as virtual links. -/
theorem bardakov_question_3 :
    evalVB beta_v = evalVB beta_v' ∧
    WB5Eq (toWB5 beta_v) (toWB5 beta_v') ∧
    ¬ VDiagramEquiv diag_beta_v diag_beta_v' :=
  ⟨rho_beta_v_eq_rho_beta_v', toWB5_beta_v_eq_toWB5_beta_v', virtual_links_not_equivalent⟩

end BardakovQ3

#print axioms BardakovQ3.bardakov_question_3

