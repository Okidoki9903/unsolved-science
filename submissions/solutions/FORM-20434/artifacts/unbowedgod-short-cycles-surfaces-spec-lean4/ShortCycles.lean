import Mathlib

/-!
# Two-sided cycles, closed walks and the 3-path-condition

Mohar and Thomassen (Graphs on Surfaces, p. 112) ask for polynomial algorithms that find a shortest
(a) contractible, (b) surface separating, (c) two-sided cycle of an embedded graph. This file records
two facts which a formal version of the question has to respect. An embedded graph is represented,
as in the book, by a signature `σ` (`1` on the edges of negative sign); a closed walk is two-sided if
it uses an even number of negative edges.

* `ShortCycles.lift_iff` : the closed-walk version of (c) is plain breadth-first search in the
  orientation double cover, and `ShortCycles.back_and_forth` shows that it is degenerate.
* `ShortCycles.bowtie` : even for closed walks without repeated edges the answer can differ from the
  answer for cycles: in the bowtie with all signs negative there is a two-sided closed trail of
  length `6` and no two-sided cycle at all.
* `ShortCycles.onesided_three_path`, `ShortCycles.twosided_not_three_path` : the one-sided cycles
  satisfy the 3-path-condition on which Thomassen's algorithm rests, the two-sided cycles do not.
* `ShortCycles.null_homologous_not_three_path` : more generally, for every `ℤ/2`-valued class
  (signature or homology), the cycles of nonzero class satisfy the condition; the cycles of class
  zero fail it on every theta graph with exactly one odd path.
-/

namespace ShortCycles

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- The class of a walk: the number of negative edges modulo two. -/
def cls (σ : Sym2 V → ZMod 2) {u v : V} (w : G.Walk u v) : ZMod 2 := (w.edges.map σ).sum

/-- `w` is `Π`-two-sided. -/
def TwoSided (σ : Sym2 V → ZMod 2) {u v : V} (w : G.Walk u v) : Prop := cls σ w = 0

lemma cls_nil (σ : Sym2 V → ZMod 2) (u : V) : cls σ (Walk.nil : G.Walk u u) = 0 := by simp [cls]

lemma cls_cons (σ : Sym2 V → ZMod 2) {u v w : V} (h : G.Adj u v) (p : G.Walk v w) :
    cls σ (Walk.cons h p) = σ s(u, v) + cls σ p := by simp [cls]

lemma cls_append (σ : Sym2 V → ZMod 2) {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    cls σ (p.append q) = cls σ p + cls σ q := by simp [cls]

lemma cls_reverse (σ : Sym2 V → ZMod 2) {u v : V} (p : G.Walk u v) :
    cls σ p.reverse = cls σ p := by simp [cls]

/-! ### The orientation double cover -/

lemma z2_add_self (a : ZMod 2) : a + a = 0 := by revert a; decide

/-- The double cover defined by the signature. -/
def cover (G : SimpleGraph V) (σ : Sym2 V → ZMod 2) : SimpleGraph (V × ZMod 2) where
  Adj x y := G.Adj x.1 y.1 ∧ y.2 = x.2 + σ s(x.1, y.1)
  symm := ⟨fun x y h => ⟨h.1.symm, by
    rw [h.2, Sym2.eq_swap, add_assoc, z2_add_self, add_zero]⟩⟩
  loopless := ⟨fun x h => G.loopless.irrefl _ h.1⟩

/-- Walks of `G` with class `s` are exactly the walks of the cover from level `a` to level `a + s`,
with the same length. So shortest two-sided closed walks are found by breadth-first search. -/
theorem lift_iff (σ : Sym2 V → ZMod 2) (n : ℕ) (u v : V) (a s : ZMod 2) :
    (∃ w : G.Walk u v, w.length = n ∧ cls σ w = s) ↔
      ∃ w : (cover G σ).Walk (u, a) (v, a + s), w.length = n := by
  constructor
  · rintro ⟨w, rfl, rfl⟩
    induction w generalizing a with
    | nil => exact ⟨Walk.nil.copy rfl (by rw [cls_nil, add_zero]), by simp⟩
    | @cons u v w h p ih =>
      obtain ⟨q, hq⟩ := ih (a + σ s(u, v))
      have hadj : (cover G σ).Adj (u, a) (v, a + σ s(u, v)) := ⟨h, rfl⟩
      refine ⟨(Walk.cons hadj q).copy rfl (by rw [cls_cons, add_assoc]), ?_⟩
      simp [hq]
  · rintro ⟨w, rfl⟩
    have key : ∀ {x y : V × ZMod 2} (w : (cover G σ).Walk x y),
        ∃ p : G.Walk x.1 y.1, p.length = w.length ∧ y.2 = x.2 + cls σ p := by
      intro x y w
      induction w with
      | nil => exact ⟨Walk.nil, rfl, by rw [cls_nil, add_zero]⟩
      | @cons x y z h p ih =>
        obtain ⟨q, hq, hz⟩ := ih
        exact ⟨Walk.cons h.1 q, by simp [hq], by rw [cls_cons, hz, h.2, add_assoc]⟩
    obtain ⟨p, hp, hs⟩ := key w
    exact ⟨p, hp, (add_left_cancel hs).symm⟩

/-- Without a condition on repetitions the closed-walk version is degenerate: every edge, walked
back and forth, is a two-sided closed walk of length two. -/
theorem back_and_forth (σ : Sym2 V → ZMod 2) {u v : V} (h : G.Adj u v) :
    ∃ w : G.Walk u u, w.length = 2 ∧ TwoSided σ w := by
  refine ⟨Walk.cons h (Walk.cons h.symm Walk.nil), rfl, ?_⟩
  unfold TwoSided
  rw [cls_cons, cls_cons, cls_nil, add_zero, Sym2.eq_swap, z2_add_self]

/-! ### The bowtie -/

/-- Two triangles `0 1 2` and `0 3 4` with a common vertex. -/
def bow : SimpleGraph (Fin 5) :=
  SimpleGraph.fromEdgeSet {s(0, 1), s(1, 2), s(2, 0), s(0, 3), s(3, 4), s(4, 0)}

instance : DecidableRel bow.Adj := by unfold bow; infer_instance

/-- All edges negative. -/
def neg : Sym2 (Fin 5) → ZMod 2 := fun _ => 1

lemma cls_neg {u v : Fin 5} (w : bow.Walk u v) : cls neg w = (w.length : ZMod 2) := by
  induction w with
  | nil => simp [cls]
  | cons h p ih => rw [cls_cons, ih, Walk.length_cons, neg, Nat.cast_add, Nat.cast_one, add_comm]

lemma no_four_cycle : ∀ a b c d : Fin 5, bow.Adj a b → bow.Adj b c → bow.Adj c d → bow.Adj d a →
    a ≠ c → b ≠ d → False := by decide

/-- In the bowtie with all signs negative there is a two-sided closed trail of length six, but every
cycle is one-sided. -/
theorem bowtie :
    (∃ w : bow.Walk 0 0, w.IsCircuit ∧ w.length = 6 ∧ TwoSided neg w) ∧
    ∀ (u : Fin 5) (w : bow.Walk u u), w.IsCycle → ¬ TwoSided neg w := by
  constructor
  · have h01 : bow.Adj 0 1 := by decide
    have h12 : bow.Adj 1 2 := by decide
    have h20 : bow.Adj 2 0 := by decide
    have h03 : bow.Adj 0 3 := by decide
    have h34 : bow.Adj 3 4 := by decide
    have h40 : bow.Adj 4 0 := by decide
    refine ⟨.cons h01 (.cons h12 (.cons h20 (.cons h03 (.cons h34 (.cons h40 .nil))))), ?_, rfl, ?_⟩
    · refine ⟨⟨?_⟩, by simp⟩
      simp only [Walk.edges_cons, Walk.edges_nil]
      decide
    · unfold TwoSided
      rw [cls_neg]
      show ((6 : ℕ) : ZMod 2) = 0
      decide
  · intro u w hw ht
    unfold TwoSided at ht
    rw [cls_neg] at ht
    have h3 := hw.three_le_length
    have h5 : w.length ≤ 5 := by
      have h := hw.support_nodup.length_le_card
      rw [List.length_tail, Walk.length_support, Fintype.card_fin] at h
      omega
    have h4 : w.length = 4 := by
      have : w.length = 3 ∨ w.length = 4 ∨ w.length = 5 := by omega
      rcases this with e | e | e
      · rw [e] at ht; exact absurd ht (by decide)
      · exact e
      · rw [e] at ht; exact absurd ht (by decide)
    have hinj := hw.getVert_injOn
    have a0 := w.adj_getVert_succ (i := 0) (by omega)
    have a1 := w.adj_getVert_succ (i := 1) (by omega)
    have a2 := w.adj_getVert_succ (i := 2) (by omega)
    have a3 := w.adj_getVert_succ (i := 3) (by omega)
    have e0 : w.getVert 0 = w.getVert 4 := by
      rw [Walk.getVert_zero, ← h4, Walk.getVert_length]
    have n1 : w.getVert 4 ≠ w.getVert 2 := fun e => by
      have := hinj (by simp [h4]) (by simp [h4]) e
      omega
    have n2 : w.getVert 1 ≠ w.getVert 3 := fun e => by
      have := hinj (by simp [h4]) (by simp [h4]) e
      omega
    exact no_four_cycle (w.getVert 0) (w.getVert 1) (w.getVert 2) (w.getVert 3) a0 a1 a2
      (by rw [e0]; exact a3) (by rw [e0]; exact n1) n2

/-! ### The 3-path-condition -/

/-- For three walks with the same ends, if two of the three closed walks they form are two-sided then
so is the third: the one-sided (more generally, nonzero class) cycles satisfy the
3-path-condition. -/
theorem onesided_three_path (σ : Sym2 V → ZMod 2) {u v : V} (p q r : G.Walk u v)
    (h1 : TwoSided σ (p.append q.reverse)) (h2 : TwoSided σ (p.append r.reverse)) :
    TwoSided σ (q.append r.reverse) := by
  unfold TwoSided at *
  rw [cls_append, cls_reverse] at *
  generalize cls σ p = a at *
  generalize cls σ q = b at *
  generalize cls σ r = c at *
  revert h1 h2; revert a b c; decide

/-- The class-zero cycles fail the 3-path-condition as soon as one path has odd class and the two
others have even class. -/
theorem null_homologous_not_three_path (σ : Sym2 V → ZMod 2) {u v : V} (p q r : G.Walk u v)
    (hp : cls σ p = 1) (hq : cls σ q = 0) (hr : cls σ r = 0) :
    ¬ TwoSided σ (p.append q.reverse) ∧ ¬ TwoSided σ (p.append r.reverse) ∧
      TwoSided σ (q.append r.reverse) := by
  unfold TwoSided
  rw [cls_append, cls_reverse, cls_append, cls_reverse, cls_append, cls_reverse, hp, hq, hr]
  decide

/-- `K_{2,3}` with poles `0, 1`. -/
def theta : SimpleGraph (Fin 5) :=
  SimpleGraph.fromEdgeSet {s(0, 2), s(2, 1), s(0, 3), s(3, 1), s(0, 4), s(4, 1)}

instance : DecidableRel theta.Adj := by unfold theta; infer_instance

/-- Only the edge `02` is negative. -/
def sig : Sym2 (Fin 5) → ZMod 2 := fun e => if e = s(0, 2) then 1 else 0

/-- **The two-sided cycles do not satisfy the 3-path-condition**: in a theta graph formed by three
internally disjoint paths, two of the three cycles are one-sided and the third is two-sided. -/
theorem twosided_not_three_path : ∃ p q r : theta.Walk 0 1,
    p.IsPath ∧ q.IsPath ∧ r.IsPath ∧
    (p.append q.reverse).IsCycle ∧ (p.append r.reverse).IsCycle ∧ (q.append r.reverse).IsCycle ∧
    ¬ TwoSided sig (p.append q.reverse) ∧ ¬ TwoSided sig (p.append r.reverse) ∧
    TwoSided sig (q.append r.reverse) := by
  have h02 : theta.Adj 0 2 := by decide
  have h21 : theta.Adj 2 1 := by decide
  have h03 : theta.Adj 0 3 := by decide
  have h31 : theta.Adj 3 1 := by decide
  have h04 : theta.Adj 0 4 := by decide
  have h41 : theta.Adj 4 1 := by decide
  refine ⟨.cons h02 (.cons h21 .nil), .cons h03 (.cons h31 .nil), .cons h04 (.cons h41 .nil),
    by simp, by simp, by simp, ?_, ?_, ?_, ?_⟩
  · simp [Walk.cons_isCycle_iff]
  · simp [Walk.cons_isCycle_iff]
  · simp [Walk.cons_isCycle_iff]
  · exact null_homologous_not_three_path sig _ _ _
      (by simp [cls, sig]) (by simp [cls, sig]) (by simp [cls, sig])

end ShortCycles
