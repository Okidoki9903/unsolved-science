import Mathlib

/-!
# The square-root alphabet conjecture for linear network coding multicast is false

Fragouli and Soljanin ask how large the alphabet of a linear network code for a multicast network with
`N` receivers has to be. Alphabets with at least `N` elements always suffice. All known lower bounds were
of order `√N`, and the conjecture that `O(√N)` suffices for all networks was recorded as open
(Network Coding Fundamentals, Section 7.1.2; the source of FORM-20161 is the survey by the same authors).

Main results (all for scalar linear codes over finite fields, `N` = number of receivers):

* `sqrt_conjecture_false`: for no constant `C` is every feasible rate-4 multicast network solvable over
  *some* field with at most `C √N` elements;
* `sqrt_conjecture_false_all`: the same for *every* field with at least `C √N` elements;
* `hard_network`: explicit trade-off, `N ≤ 2(d+1)(12d+17) t^(3d+4) (log₂ t + 1)` receivers and no
  solution over any field with at most `t^(2d+2)` elements, at rate `2d+2`;
* `two_thirds`: alphabets of size `O(N^α)` do not suffice, for any exponent `α < 2/3`;
* `char_two_network`, `linear_threshold`: a network with `2^(k+1) + k` receivers that is not solvable over
  the field with `2^k` elements, so the bound "every field with at least `N` elements suffices" is optimal
  up to a factor 2.

Idea. Receivers of a two-layer network impose `y_j ≠ z_l + ∑ t, s_l^t x_i^t m_k^t`. These are incidences
between a grid of points and a grid of hyperplanes; a second-moment count shows that every choice of the
free coefficients violates a `1/(2q)` fraction of them, so few well-chosen receivers rule out all
choices over all small fields at once.
-/

open scoped BigOperators

namespace MulticastAlphabet

universe u

/-! ## Multicast networks and scalar linear codes -/

/-- A finite acyclic single-source multicast network. `Sym` indexes the source symbols
(its cardinality is the rate `h`), every edge has unit capacity, and distinct receivers are
distinct nodes. `level` witnesses acyclicity. -/
structure Network where
  Node : Type
  Edge : Type
  Rcv : Type
  Sym : Type
  [finNode : Finite Node]
  [finEdge : Finite Edge]
  [ftRcv : Fintype Rcv]
  [ftSym : Fintype Sym]
  [decSym : DecidableEq Sym]
  tail : Edge → Node
  head : Edge → Node
  level : Node → ℕ
  acyclic : ∀ e, level (tail e) < level (head e)
  source : Node
  recv : Rcv → Node
  recv_injective : Function.Injective recv

attribute [instance] Network.finNode Network.finEdge Network.ftRcv Network.ftSym Network.decSym

namespace Network

/-- number of source symbols `h`. -/
def rate (N : Network) : ℕ := Fintype.card N.Sym

/-- number of receivers. -/
def receivers (N : Network) : ℕ := Fintype.card N.Rcv

/-- `p` is a directed path (a nonempty list of consecutive edges) from `a` to `b`. -/
def IsPath (N : Network) (a b : N.Node) (p : List N.Edge) : Prop :=
  p.IsChain (fun d e => N.head d = N.tail e) ∧
    p.head?.map N.tail = some a ∧ p.getLast?.map N.head = some b

/-- every receiver is joined to the source by `h` edge-disjoint paths (min-cut at least `h`). -/
def Feasible (N : Network) : Prop :=
  ∀ r : N.Rcv, ∃ P : N.Sym → List N.Edge,
    (∀ i, N.IsPath N.source (N.recv r) (P i)) ∧ ∀ i j, i ≠ j → List.Disjoint (P i) (P j)

/-- `f e` is the global coding vector of `e`; outside the source it is a combination of the
coding vectors that enter the tail of `e`. -/
def IsCode (N : Network) (F : Type u) [Field F] (f : N.Edge → N.Sym → F) : Prop :=
  ∀ e, N.tail e ≠ N.source → f e ∈ Submodule.span F {v | ∃ d, N.head d = N.tail e ∧ f d = v}

/-- some scalar linear code over `F` lets every receiver recover all source symbols. -/
def Solvable (N : Network) (F : Type u) [Field F] : Prop :=
  ∃ f : N.Edge → N.Sym → F, N.IsCode F f ∧
    ∀ r, Submodule.span F {v | ∃ d, N.head d = N.recv r ∧ f d = v} = ⊤

end Network

/-! ## Two-layer networks -/

/-- Combinatorial data of a two-layer network. The source sends one symbol to each node `a i`, `i : B`.
A coding point `p` combines the symbols in `supp p`. Receiver `r` has one slot per `j : B`; in slot `j`
it sees the symbol `j` (`obs r j = none`) or a coding point whose support contains `j`. -/
structure Config where
  B : Type
  P : Type
  R : Type
  [ftB : Fintype B]
  [decB : DecidableEq B]
  [ftP : Fintype P]
  [ftR : Fintype R]
  supp : P → Finset B
  obs : R → B → Option P
  obs_supp : ∀ r j p, obs r j = some p → j ∈ supp p
  obs_inj : ∀ r j j' p, obs r j = some p → obs r j' = some p → j = j'

attribute [instance] Config.ftB Config.decB Config.ftP Config.ftR

namespace Config

inductive CNode (C : Config)
  | s
  | a (i : C.B)
  | u (p : C.P)
  | v (p : C.P)
  | t (r : C.R)

inductive CEdge (C : Config)
  | sa (i : C.B)
  | au (p : C.P) (i : {i // i ∈ C.supp p})
  | uv (p : C.P)
  | tr (r : C.R) (j : C.B)

instance (C : Config) : Finite C.CNode := by
  let g : C.CNode → Unit ⊕ C.B ⊕ C.P ⊕ C.P ⊕ C.R := fun x => match x with
    | .s => .inl ()
    | .a i => .inr (.inl i)
    | .u p => .inr (.inr (.inl p))
    | .v p => .inr (.inr (.inr (.inl p)))
    | .t r => .inr (.inr (.inr (.inr r)))
  apply Finite.of_injective g
  intro x y h
  cases x <;> cases y <;> simp_all [g]

instance (C : Config) : Finite C.CEdge := by
  let g : C.CEdge → C.B ⊕ (Σ p : C.P, {i // i ∈ C.supp p}) ⊕ C.P ⊕ (C.R × C.B) := fun x =>
    match x with
    | .sa i => .inl i
    | .au p i => .inr (.inl ⟨p, i⟩)
    | .uv p => .inr (.inr (.inl p))
    | .tr r j => .inr (.inr (.inr (r, j)))
  apply Finite.of_injective g
  intro x y h
  cases x <;> cases y <;> simp_all [g]

def tail (C : Config) : C.CEdge → C.CNode
  | .sa _ => .s
  | .au _ i => .a i.1
  | .uv p => .u p
  | .tr r j => match C.obs r j with
    | none => .a j
    | some p => .v p

def head (C : Config) : C.CEdge → C.CNode
  | .sa i => .a i
  | .au p _ => .u p
  | .uv p => .v p
  | .tr r _ => .t r

def level (C : Config) : C.CNode → ℕ
  | .s => 0
  | .a _ => 1
  | .u _ => 2
  | .v _ => 3
  | .t _ => 4

/-- The network of a configuration. -/
def net (C : Config) : Network where
  Node := C.CNode
  Edge := C.CEdge
  Rcv := C.R
  Sym := C.B
  tail := C.tail
  head := C.head
  level := C.level
  acyclic := by
    intro e
    cases e with
    | sa i => simp [tail, head, level]
    | au p i => simp [tail, head, level]
    | uv p => simp [tail, head, level]
    | tr r j =>
      rcases h : C.obs r j with _ | p <;> simp [tail, head, level, h]
  source := .s
  recv := .t
  recv_injective := fun _ _ h => by injection h

theorem rate_net (C : Config) : C.net.rate = Fintype.card C.B := rfl

theorem receivers_net (C : Config) : C.net.receivers = Fintype.card C.R := rfl

theorem feasible (C : Config) : C.net.Feasible := by
  classical
  intro r
  let P : C.B → List C.CEdge := fun j =>
    match h : C.obs r j with
    | none => [.sa j, .tr r j]
    | some p => [.sa j, .au p ⟨j, C.obs_supp r j p h⟩, .uv p, .tr r j]
  have hP : ∀ j, (C.obs r j = none ∧ P j = [.sa j, .tr r j]) ∨
      ∃ p, ∃ h : C.obs r j = some p, P j = [.sa j, .au p ⟨j, C.obs_supp r j p h⟩, .uv p, .tr r j] := by
    intro j
    simp only [P]
    split
    · next h => exact Or.inl ⟨h, rfl⟩
    · next p h => exact Or.inr ⟨p, h, rfl⟩
  refine ⟨P, ?_, ?_⟩
  · intro j
    rcases hP j with ⟨h, e⟩ | ⟨p, h, e⟩ <;> rw [e]
    · refine ⟨?_, ?_, ?_⟩
      · simp [net, head, tail, h]
      · simp [net, tail]
      · simp [net, head]
    · refine ⟨?_, ?_, ?_⟩
      · simp [net, head, tail, h]
      · simp [net, tail]
      · simp [net, head]
  · have key : ∀ i j : C.B, i ≠ j → ∀ x : C.CEdge, x ∈ P i → x ∈ P j → False := by
      intro i j hij x hi hj
      rcases hP i with ⟨h, e⟩ | ⟨p, h, e⟩ <;> rcases hP j with ⟨h', e'⟩ | ⟨p', h', e'⟩
      all_goals
        rw [e] at hi
        rw [e'] at hj
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi hj
      · rcases hi with rfl | rfl
        · rcases hj with hj | hj
          · injection hj with hj; exact hij hj
          · exact absurd hj (by simp)
        · rcases hj with hj | hj
          · exact absurd hj (by simp)
          · injection hj with _ hj; exact hij hj
      · rcases hi with rfl | rfl
        · rcases hj with hj | hj | hj | hj
          · injection hj with hj; exact hij hj
          · exact absurd hj (by simp)
          · exact absurd hj (by simp)
          · exact absurd hj (by simp)
        · rcases hj with hj | hj | hj | hj
          · exact absurd hj (by simp)
          · exact absurd hj (by simp)
          · exact absurd hj (by simp)
          · injection hj with _ hj; exact hij hj
      · rcases hj with rfl | rfl
        · rcases hi with hj | hj | hj | hj
          · injection hj with hj; exact hij hj.symm
          · exact absurd hj (by simp)
          · exact absurd hj (by simp)
          · exact absurd hj (by simp)
        · rcases hi with hj | hj | hj | hj
          · exact absurd hj (by simp)
          · exact absurd hj (by simp)
          · exact absurd hj (by simp)
          · injection hj with _ hj; exact hij hj.symm
      · rcases hi with rfl | rfl | rfl | rfl
        · rcases hj with hj | hj | hj | hj
          · injection hj with hj; exact hij hj
          · exact absurd hj (by simp)
          · exact absurd hj (by simp)
          · exact absurd hj (by simp)
        · rcases hj with hj | hj | hj | hj
          · exact absurd hj (by simp)
          · have hpp : p = p' := by injection hj
            subst hpp
            exact hij (C.obs_inj r i j p h h')
          · exact absurd hj (by simp)
          · exact absurd hj (by simp)
        · rcases hj with hj | hj | hj | hj
          · exact absurd hj (by simp)
          · exact absurd hj (by simp)
          · have hpp : p = p' := by injection hj
            subst hpp
            exact hij (C.obs_inj r i j p h h')
          · exact absurd hj (by simp)
        · rcases hj with hj | hj | hj | hj
          · exact absurd hj (by simp)
          · exact absurd hj (by simp)
          · exact absurd hj (by simp)
          · injection hj with _ hj; exact hij hj
    exact fun i j hij x hi hj => key i j hij x hi hj

/-- coefficient vector of the item observed in slot `j` of receiver `r`. -/
def row (C : Config) {F : Type u} [Field F] (c : C.P → C.B → F) (r : C.R) (j : C.B) : C.B → F :=
  match C.obs r j with
  | none => Pi.single j 1
  | some p => c p

/-- A linear solution gives coefficient vectors for the coding points such that, for every receiver,
no nonzero vector is orthogonal to all observed rows. -/
theorem exists_coeffs (C : Config) (F : Type u) [Field F] (h : C.net.Solvable F) :
    ∃ c : C.P → C.B → F, (∀ p i, i ∉ C.supp p → c p i = 0) ∧
      ∀ r (φ : C.B → F), (∀ j, C.row c r j ⬝ᵥ φ = 0) → φ = 0 := by
  classical
  obtain ⟨f, hf, hr⟩ := h
  change C.CEdge → C.B → F at f
  let b : C.B → C.B → F := fun i => f (.sa i)
  have hau : ∀ p i, f (.au p i) ∈ Submodule.span F {b i.1} := by
    intro p i
    have := hf (CEdge.au p i) (by simp [net, tail])
    refine Submodule.span_mono ?_ this
    rintro v ⟨d, hd, rfl⟩
    cases d with
    | sa i' => simp only [net, head, tail, CNode.a.injEq] at hd; subst hd; rfl
    | au p i => simp [net, head, tail] at hd
    | uv p => simp [net, head, tail] at hd
    | tr r j => simp [net, head, tail] at hd
  have huv : ∀ p, ∃ c : C.B → F, (∀ i, i ∉ C.supp p → c i = 0) ∧ f (.uv p) = ∑ i, c i • b i := by
    intro p
    have h1 := hf (CEdge.uv p) (by simp [net, tail])
    have h2 : f (.uv p) ∈ Submodule.span F (b '' (C.supp p : Set C.B)) := by
      refine (Submodule.span_le.2 ?_) h1
      rintro v ⟨d, hd, rfl⟩
      cases d with
      | sa i' => simp [net, head, tail] at hd
      | au p' i =>
        simp only [net, head, tail, CNode.u.injEq] at hd
        subst hd
        refine Submodule.span_mono ?_ (hau p' i)
        rintro _ rfl
        exact ⟨i.1, i.2, rfl⟩
      | uv p => simp [net, head, tail] at hd
      | tr r j => simp [net, head, tail] at hd
    rw [Submodule.mem_span_image_finset_iff_exists_fun'] at h2
    obtain ⟨c, hc⟩ := h2
    refine ⟨fun i => if i ∈ C.supp p then c i else 0, ?_, ?_⟩
    · intro i hi; simp [hi]
    · rw [← hc]
      simp [ite_smul, Finset.sum_ite_mem]
  choose c hc0 hc using huv
  refine ⟨c, hc0, ?_⟩
  intro r φ hφ
  -- slots
  have htr : ∀ j, f (.tr r j) ∈ Submodule.span F {∑ i, C.row c r j i • b i} := by
    intro j
    have h1 := hf (CEdge.tr r j) (by
      rcases h : C.obs r j with _ | p <;> simp [net, tail, h])
    refine Submodule.span_mono ?_ h1
    rintro v ⟨d, hd, rfl⟩
    rcases h : C.obs r j with _ | p
    · cases d with
      | sa i' =>
        simp only [net, head, tail, h, CNode.a.injEq] at hd
        subst hd
        simp [row, h, Pi.single_apply, ite_smul, b]
      | au p i => simp [net, head, tail, h] at hd
      | uv p => simp [net, head, tail, h] at hd
      | tr r j => simp [net, head, tail, h] at hd
    · cases d with
      | sa i' => simp [net, head, tail, h] at hd
      | au p i => simp [net, head, tail, h] at hd
      | uv p' =>
        simp only [net, head, tail, h, CNode.v.injEq] at hd
        subst hd
        simp [row, h, hc]
      | tr r j => simp [net, head, tail, h] at hd
  let w : C.B → C.B → F := fun j => ∑ i, C.row c r j i • b i
  have hspan : ⊤ ≤ Submodule.span F (Set.range w) := by
    have h1 : Submodule.span F {v | ∃ d, C.net.head d = C.net.recv r ∧ f d = v} = ⊤ := hr r
    rw [← h1]
    refine Submodule.span_le.2 ?_
    rintro v ⟨d, hd, rfl⟩
    cases d with
    | sa i' => simp [net, head] at hd
    | au p i => simp [net, head] at hd
    | uv p' => simp [net, head] at hd
    | tr r' j =>
      simp only [net, head, CNode.t.injEq] at hd
      subst hd
      refine Submodule.span_mono ?_ (htr j)
      rintro _ rfl
      exact ⟨j, rfl⟩
  have hli : LinearIndependent F w :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hspan (by simp)
  let M : Matrix C.B C.B F := Matrix.of fun j => C.row c r j
  let Bm : Matrix C.B C.B F := Matrix.of b
  have hw : (M * Bm).row = w := by
    funext j k
    simp [w, M, Bm, Matrix.mul_apply, Matrix.row]
  have hu : IsUnit (M * Bm) := by
    rw [← Matrix.linearIndependent_row_iff_isUnit, hw]
    exact hli
  have hM : IsUnit M.det := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_mul] at hu
    exact isUnit_of_mul_isUnit_left hu
  have hz : M.mulVec φ = 0 := by
    funext j
    exact hφ j
  exact Matrix.eq_zero_of_mulVec_eq_zero hM.ne_zero hz

end Config

/-! ## Incidences between points and non-vertical hyperplanes -/

section Incidence

variable {F : Type u} [Field F] [Fintype F] [DecidableEq F]

theorem card_fiber_le {d : ℕ} (w : Fin d → F) (hw : w ≠ 0) (e : F) :
    Fintype.card F * (Finset.univ.filter fun v : Fin d → F => w ⬝ᵥ v = e).card
      ≤ Fintype.card F ^ d := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := Function.ne_iff.1 hw
  have h1 : Fintype.card (Fin d → F) = Fintype.card F ^ d := by simp
  have h2 : Fintype.card F * (Finset.univ.filter fun v : Fin d → F => w ⬝ᵥ v = e).card
      = ((Finset.univ : Finset F) ×ˢ
          (Finset.univ.filter fun v : Fin d → F => w ⬝ᵥ v = e)).card := by
    rw [Finset.card_product, Finset.card_univ]
  rw [h2, ← h1, ← Finset.card_univ]
  refine Finset.card_le_card_of_injOn
    (fun x : F × (Fin d → F) => x.2 + x.1 • Pi.single i (w i)⁻¹) (by simp) ?_
  rintro ⟨t, v⟩ hv ⟨t', v'⟩ hv' h
  simp only [Finset.coe_product, Finset.coe_univ, Finset.coe_filter, Finset.mem_univ, true_and,
    Set.mem_prod, Set.mem_univ, Set.mem_ofPred_eq] at hv hv'
  have hd := congrArg (fun z => w ⬝ᵥ z) h
  simp only [dotProduct_add, dotProduct_smul, dotProduct_single, hv, hv', smul_eq_mul,
    mul_inv_cancel₀ hi, mul_one, add_right_inj] at hd
  subst hd
  simpa using h

def On {d : ℕ} (v : (Fin d → F) × F) (l : (Fin d → F) × F) : Prop :=
  v.2 = l.1 ⬝ᵥ v.1 + l.2

instance {d : ℕ} (v l : (Fin d → F) × F) : Decidable (On v l) := by unfold On; infer_instance

theorem card_on {d : ℕ} (l : (Fin d → F) × F) :
    (Finset.univ.filter fun v : (Fin d → F) × F => On v l).card = Fintype.card F ^ d := by
  classical
  have h1 : Fintype.card (Fin d → F) = Fintype.card F ^ d := by simp
  rw [← h1, ← Finset.card_univ]
  symm
  refine Finset.card_bij (fun a _ => (a, l.1 ⬝ᵥ a + l.2)) ?_ ?_ ?_
  · intro a _
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, rfl⟩
  · intro a _ b _ h; exact (Prod.ext_iff.1 h).1
  · rintro ⟨a, b⟩ h
    have h' : b = l.1 ⬝ᵥ a + l.2 := (Finset.mem_filter.1 h).2
    exact ⟨a, Finset.mem_univ _, by rw [h']⟩

theorem card_on_two {d : ℕ} (l l' : (Fin d → F) × F) (h : l ≠ l') :
    Fintype.card F * (Finset.univ.filter fun v : (Fin d → F) × F => On v l ∧ On v l').card
      ≤ Fintype.card F ^ d := by
  classical
  by_cases ha : l.1 = l'.1
  · have hc : l.2 ≠ l'.2 := fun hc => h (Prod.ext ha hc)
    have : (Finset.univ.filter fun v : (Fin d → F) × F => On v l ∧ On v l') = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro v - ⟨h1, h2⟩
      unfold On at h1 h2
      rw [h1, ha] at h2
      exact hc (add_left_cancel h2)
    rw [this]; simp
  · refine le_trans (Nat.mul_le_mul_left _ ?_) (card_fiber_le (l.1 - l'.1) (sub_ne_zero.2 ha) (l'.2 - l.2))
    refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
    · intro v hv
      rw [Finset.mem_coe, Finset.mem_filter] at hv ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [sub_dotProduct]
      have h1 : v.2 = l.1 ⬝ᵥ v.1 + l.2 := hv.2.1
      have h2 : v.2 = l'.1 ⬝ᵥ v.1 + l'.2 := hv.2.2
      linear_combination h2 - h1
    · rintro ⟨a, b⟩ hv ⟨a', b'⟩ hv' hh
      rw [Finset.mem_coe, Finset.mem_filter] at hv hv'
      have h1 : b = l.1 ⬝ᵥ a + l.2 := hv.2.1
      have h2 : b' = l.1 ⬝ᵥ a' + l.2 := hv'.2.1
      simp only at hh
      subst hh
      rw [h1, h2]

/-- If `|α| |β| ≥ 4 q^(d+2)`, points and hyperplanes have at least half the expected incidences. -/
theorem incidences {d : ℕ} {α β : Type} [Fintype α] [Fintype β]
    (pt : α → (Fin d → F) × F) (pl : β → (Fin d → F) × F)
    (hpt : Function.Injective pt) (hpl : Function.Injective pl)
    (hbig : 4 * Fintype.card F ^ (d + 2) ≤ Fintype.card α * Fintype.card β) :
    Fintype.card α * Fintype.card β ≤
      2 * Fintype.card F * (Finset.univ.filter fun x : α × β => On (pt x.1) (pl x.2)).card := by
  classical
  set q : ℤ := (Fintype.card F : ℤ) with hq
  set A : ℤ := (Fintype.card α : ℤ) with hA
  set B : ℤ := (Fintype.card β : ℤ) with hB
  let r : (Fin d → F) × F → ℤ := fun v => ∑ b : β, if On v (pl b) then 1 else 0
  have hV : ((Finset.univ : Finset ((Fin d → F) × F)).card : ℤ) = q ^ (d + 1) := by
    rw [Finset.card_univ, Fintype.card_prod]; simp [pow_succ, hq]
  have S1 : ∑ v, r v = B * q ^ d := by
    simp only [r]
    rw [Finset.sum_comm]
    have : ∀ b : β, (∑ v : (Fin d → F) × F, if On v (pl b) then (1 : ℤ) else 0) = q ^ d := by
      intro b
      rw [Finset.sum_boole, card_on]; simp [hq]
    simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hB]
  have S2 : q * ∑ v, r v ^ 2 ≤ q ^ (d + 1) * B + q ^ d * B ^ 2 := by
    have e1 : ∀ v, r v ^ 2 = ∑ b : β, ∑ b' : β, if On v (pl b) ∧ On v (pl b') then (1 : ℤ) else 0 := by
      intro v
      simp only [r, sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
      by_cases h1 : On v (pl b) <;> by_cases h2 : On v (pl b') <;> simp [h1, h2]
    have e2 : ∑ v, r v ^ 2 = ∑ b : β, ∑ b' : β,
        ((Finset.univ.filter fun v : (Fin d → F) × F => On v (pl b) ∧ On v (pl b')).card : ℤ) := by
      simp only [e1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b' _ => ?_
      rw [Finset.sum_boole]
    have e3 : ∀ b b' : β, q * ((Finset.univ.filter fun v : (Fin d → F) × F =>
        On v (pl b) ∧ On v (pl b')).card : ℤ) ≤ q ^ d + if b = b' then q ^ (d + 1) else 0 := by
      intro b b'
      by_cases hb : b = b'
      · subst hb
        simp only [and_self, card_on, ite_true]
        have : (0 : ℤ) ≤ q ^ d := by positivity
        push_cast
        rw [← hq, pow_succ]
        linarith [mul_comm q (q ^ d)]
      · have := card_on_two (pl b) (pl b') (fun h => hb (hpl h))
        simp only [hb, ite_false, add_zero, hq]
        exact_mod_cast this
    calc q * ∑ v, r v ^ 2 = ∑ b : β, ∑ b' : β, q * ((Finset.univ.filter fun v : (Fin d → F) × F =>
        On v (pl b) ∧ On v (pl b')).card : ℤ) := by
          rw [e2, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum]
      _ ≤ ∑ b : β, ∑ b' : β, (q ^ d + if b = b' then q ^ (d + 1) else 0) :=
          Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun b' _ => e3 b b'
      _ = q ^ (d + 1) * B + q ^ d * B ^ 2 := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← hB]
          ring
  have S3 : ∑ v, (q * r v - B) ^ 2 ≤ q ^ (d + 2) * B := by
    have : ∑ v, (q * r v - B) ^ 2 = q * (q * ∑ v, r v ^ 2) - 2 * q * B * ∑ v, r v
        + B ^ 2 * q ^ (d + 1) := by
      have hc : B ^ 2 * q ^ (d + 1) = ∑ _v : (Fin d → F) × F, B ^ 2 := by
        rw [← hV, Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [hc, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      ring
    rw [this, S1]
    have hq0 : (0 : ℤ) ≤ q := by positivity
    have := mul_le_mul_of_nonneg_left S2 hq0
    have e1 : q ^ (d + 2) = q * q * q ^ d := by ring
    have e2 : q ^ (d + 1) = q * q ^ d := by ring
    rw [e1]; rw [e2] at this ⊢
    nlinarith [this]
  have S4 : ∑ x : α, (q * r (pt x) - B) ^ 2 ≤ q ^ (d + 2) * B := by
    refine le_trans ?_ S3
    rw [← Finset.sum_image (s := Finset.univ) (g := pt) (f := fun v => (q * r v - B) ^ 2)
      (fun _ _ _ _ h => hpt h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  set I : ℤ := ((Finset.univ.filter fun x : α × β => On (pt x.1) (pl x.2)).card : ℤ) with hI
  have S5 : ∑ x : α, (q * r (pt x) - B) = q * I - A * B := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    congr 2
    simp only [r]
    rw [hI, ← Finset.sum_boole, ← Finset.univ_product_univ, Finset.sum_product]
  have S6 : (q * I - A * B) ^ 2 ≤ A * (q ^ (d + 2) * B) := by
    rw [← S5]
    calc (∑ x : α, (q * r (pt x) - B)) ^ 2
        ≤ (Finset.univ : Finset α).card * ∑ x : α, (q * r (pt x) - B) ^ 2 := sq_sum_le_card_mul_sum_sq
      _ ≤ A * (q ^ (d + 2) * B) := by
          rw [Finset.card_univ]
          exact mul_le_mul_of_nonneg_left S4 (by positivity)
  have hbig' : 4 * q ^ (d + 2) ≤ A * B := by
    rw [hq, hA, hB]; exact_mod_cast hbig
  have hAB : 0 ≤ A * B := by positivity
  have S7 : (2 * (q * I - A * B)) ^ 2 ≤ (A * B) ^ 2 := by nlinarith
  have S8 := abs_le_of_sq_le_sq' S7 hAB
  have : A * B ≤ 2 * q * I := by linarith [S8.1]
  rw [hA, hB, hq, hI] at this
  exact_mod_cast this

end Incidence

/-! ## A greedy hitting set -/

theorem greedy {Ω : Type} [Fintype Ω] [DecidableEq Ω] (Q : ℕ)
    (G : Finset (Finset Ω)) (hG : ∀ B ∈ G, Fintype.card Ω ≤ 2 * Q * B.card) (hΩ : 0 < Fintype.card Ω)
    (t : ℕ) : ∃ T : Finset Ω, T.card ≤ t ∧
      (2 * Q) ^ t * (G.filter fun B => Disjoint T B).card ≤ (2 * Q - 1) ^ t * G.card := by
  induction t with
  | zero => exact ⟨∅, by simp, by simp⟩
  | succ t ih =>
    obtain ⟨T, hT, hc⟩ := ih
    set U := G.filter fun B => Disjoint T B with hU
    -- average
    have havg : ∃ w : Ω, U.card ≤ 2 * Q * (U.filter fun B => w ∈ B).card := by
      by_contra hcon
      push Not at hcon
      have h1 : ∑ w : Ω, (2 * Q * (U.filter fun B => w ∈ B).card) < ∑ _w : Ω, U.card :=
        Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.2 (Fintype.card_pos_iff.1 hΩ))
          fun w _ => hcon w
      have h2 : ∑ w : Ω, (U.filter fun B => w ∈ B).card = ∑ B ∈ U, B.card := by
        simp only [Finset.card_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun B _ => ?_
        simp
      rw [← Finset.mul_sum, h2, Finset.sum_const, Finset.card_univ, smul_eq_mul, Finset.mul_sum] at h1
      have h3 : ∑ B ∈ U, Fintype.card Ω ≤ ∑ B ∈ U, 2 * Q * B.card :=
        Finset.sum_le_sum fun B hB => hG B (Finset.mem_filter.1 hB).1
      rw [Finset.sum_const, smul_eq_mul, mul_comm] at h3
      omega
    obtain ⟨w, hw⟩ := havg
    refine ⟨insert w T, le_trans (Finset.card_insert_le _ _) (by omega), ?_⟩
    have hsplit : (G.filter fun B => Disjoint (insert w T) B).card + (U.filter fun B => w ∈ B).card
        = U.card := by
      rw [← Finset.card_filter_add_card_filter_not (s := U) (fun B => w ∈ B), add_comm]
      congr 2
      ext B
      simp only [hU, Finset.mem_filter, Finset.disjoint_insert_left]
      tauto
    set a := (G.filter fun B => Disjoint (insert w T) B).card
    set b := (U.filter fun B => w ∈ B).card
    rcases Nat.eq_zero_or_pos Q with hQ | hQ
    · subst hQ
      have : U.card = 0 := by simpa using hw
      have : a = 0 := by omega
      simp [this]
    · have hstep : 2 * Q * a ≤ (2 * Q - 1) * U.card := by
        obtain ⟨m, hm⟩ : ∃ m, 2 * Q = m + 1 := ⟨2 * Q - 1, by omega⟩
        rw [hm] at hw ⊢
        simp only [Nat.add_sub_cancel]
        nlinarith
      calc (2 * Q) ^ (t + 1) * a = (2 * Q) ^ t * (2 * Q * a) := by ring
        _ ≤ (2 * Q) ^ t * ((2 * Q - 1) * U.card) := Nat.mul_le_mul_left _ hstep
        _ = (2 * Q - 1) * ((2 * Q) ^ t * U.card) := by ring
        _ ≤ (2 * Q - 1) * ((2 * Q - 1) ^ t * G.card) := Nat.mul_le_mul_left _ hc
        _ = (2 * Q - 1) ^ (t + 1) * G.card := by ring

theorem bernoulli_nat (m n : ℕ) : m ^ (n + 1) + (n + 1) * m ^ n ≤ (m + 1) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : (m + 1) * (m ^ (n + 1) + (n + 1) * m ^ n) ≤ (m + 1) * (m + 1) ^ (n + 1) :=
      Nat.mul_le_mul_left _ ih
    have e1 : (m + 1) ^ (n + 1 + 1) = (m + 1) * (m + 1) ^ (n + 1) := by ring
    rw [e1]
    refine le_trans ?_ h
    have e2 : (m + 1) * (m ^ (n + 1) + (n + 1) * m ^ n)
        = m ^ (n + 1 + 1) + (n + 1 + 1) * m ^ (n + 1) + (n + 1) * m ^ n := by ring
    rw [e2]
    exact Nat.le_add_right _ _

theorem two_mul_pow_le (Q : ℕ) (hQ : 0 < Q) : 2 * (2 * Q - 1) ^ (2 * Q) ≤ (2 * Q) ^ (2 * Q) := by
  obtain ⟨m, hm⟩ : ∃ m, 2 * Q = m + 1 := ⟨2 * Q - 1, by omega⟩
  rw [hm]
  simp only [Nat.add_sub_cancel]
  have hm1 : 1 ≤ m := by omega
  have hb := bernoulli_nat m m
  have : m ^ (m + 1) = m * m ^ m := by ring
  nlinarith [pow_pos (show 0 < m by omega) m]

theorem exists_hitting {Ω : Type} [Fintype Ω] [DecidableEq Ω] (Q L : ℕ) (hQ : 0 < Q)
    (G : Finset (Finset Ω)) (hG : ∀ B ∈ G, Fintype.card Ω ≤ 2 * Q * B.card) (hΩ : 0 < Fintype.card Ω)
    (hL : G.card < 2 ^ L) :
    ∃ T : Finset Ω, T.card ≤ 2 * Q * L ∧ ∀ B ∈ G, ∃ w ∈ T, w ∈ B := by
  obtain ⟨T, hT, hc⟩ := greedy Q G hG hΩ (2 * Q * L)
  refine ⟨T, hT, ?_⟩
  have h1 : 2 ^ L * ((2 * Q - 1) ^ (2 * Q)) ^ L ≤ ((2 * Q) ^ (2 * Q)) ^ L := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left (two_mul_pow_le Q hQ) L
  rw [pow_mul (2 * Q) (2 * Q) L, pow_mul (2 * Q - 1) (2 * Q) L] at hc
  set X := ((2 * Q - 1) ^ (2 * Q)) ^ L
  set Y := ((2 * Q) ^ (2 * Q)) ^ L
  have hX : 0 < X := by
    have : 0 < 2 * Q - 1 := by omega
    positivity
  have hz : (G.filter fun B => Disjoint T B).card = 0 := by
    by_contra hne
    have hpos : 1 ≤ (G.filter fun B => Disjoint T B).card := Nat.one_le_iff_ne_zero.2 hne
    have : Y ≤ X * G.card := le_trans (Nat.le_mul_of_pos_right _ hpos) hc
    have : 2 ^ L * X ≤ G.card * X := by linarith [mul_comm X G.card]
    have := Nat.le_of_mul_le_mul_right this hX
    omega
  intro B hB
  by_contra hcon
  push Not at hcon
  have : B ∈ G.filter fun B => Disjoint T B :=
    Finset.mem_filter.2 ⟨hB, Finset.disjoint_left.2 fun w hw => hcon w hw⟩
  rw [Finset.card_eq_zero] at hz
  rw [hz] at this
  simp at this

namespace Config

/-- receiver that sees one coding point `p` in slot `b`. -/
theorem coeff_ne_zero (C : Config) {F : Type u} [Field F] (c : C.P → C.B → F)
    (h : ∀ r (φ : C.B → F), (∀ j, C.row c r j ⬝ᵥ φ = 0) → φ = 0)
    (r : C.R) (b : C.B) (p : C.P) (hr : C.obs r = fun x => if x = b then some p else none) :
    c p b ≠ 0 := by
  intro h0
  have := h r (Pi.single b 1) (by
    intro j
    by_cases hj : j = b
    · simp [row, hr, hj, h0]
    · simp [row, hr, hj])
  have h1 := congrFun this b
  simp at h1

/-- receiver that sees two coding points `p, p'` in slots `b, b'`. -/
theorem coeff_cross_ne (C : Config) {F : Type u} [Field F] (c : C.P → C.B → F)
    (h : ∀ r (φ : C.B → F), (∀ j, C.row c r j ⬝ᵥ φ = 0) → φ = 0)
    (r : C.R) (b b' : C.B) (p p' : C.P) (hbb : b ≠ b') (hp : c p b ≠ 0)
    (hr : C.obs r = fun x => if x = b then some p else if x = b' then some p' else none) :
    c p b * c p' b' ≠ c p b' * c p' b := by
  intro h0
  have := h r (Pi.single b (c p b') - Pi.single b' (c p b)) (by
    intro j
    by_cases hj : j = b
    · simp [row, hr, hj, mul_comm]
    · by_cases hj' : j = b'
      · simp only [row, hr, hj', hbb.symm, ite_false, ite_true, dotProduct_sub, dotProduct_single]
        linear_combination -h0
      · simp [row, hr, hj, hj'])
  have h1 := congrFun this b'
  simp [hbb.symm] at h1
  exact hp h1

end Config

/-! ## The hard networks -/

section Hard

variable (d n : ℕ)

abbrev Bs := Fin 2 ⊕ (Fin d ⊕ Fin d)
abbrev Pairs := {p : Fin n × Fin n // p.1 < p.2}
abbrev Dn := Fin d × Fin n

/-- coding points: `X t i`, `M t k`, `Y j`, `W l`. -/
abbrev Pt := Dn d n ⊕ (Dn d n ⊕ (Fin n ⊕ Fin n))

/-- `X t i`, `M t k`, `Y j`, `W l`, and `W l` once more for every `t`. -/
abbrev NZ := Dn d n ⊕ (Dn d n ⊕ (Fin n ⊕ (Fin n ⊕ Dn d n)))

abbrev DS := (Fin d × Pairs n) ⊕ ((Fin d × Pairs n) ⊕ (Pairs n ⊕ Pairs n))

/-- index of a test: the point `(i, j)` and the hyperplane `(k, l)`. -/
abbrev Om := ((Fin d → Fin n) × Fin n) × ((Fin d → Fin n) × Fin n)

variable {d n}

abbrev e1 : Bs d := .inl 0
abbrev e0 : Bs d := .inl 1
abbrev e3 (t : Fin d) : Bs d := .inr (.inl t)
abbrev ef (t : Fin d) : Bs d := .inr (.inr t)

abbrev pX (t : Fin d) (i : Fin n) : Pt d n := .inl (t, i)
abbrev pM (t : Fin d) (i : Fin n) : Pt d n := .inr (.inl (t, i))
abbrev pY (i : Fin n) : Pt d n := .inr (.inr (.inl i))
abbrev pW (i : Fin n) : Pt d n := .inr (.inr (.inr i))

def suppH : Pt d n → Finset (Bs d)
  | .inl (t, _) => {e3 t, ef t}
  | .inr (.inl (t, _)) => {ef t, e0}
  | .inr (.inr (.inl _)) => {e1, e0}
  | .inr (.inr (.inr _)) => Finset.univ.filter fun b => ∀ t, b ≠ ef t

def obsMain (w : Om d n) : Bs d → Option (Pt d n)
  | .inl 0 => some (pW w.2.2)
  | .inl 1 => some (pY w.1.2)
  | .inr (.inl t) => some (pX t (w.1.1 t))
  | .inr (.inr t) => some (pM t (w.2.1 t))

def nzB : NZ d n → Bs d
  | .inl (t, _) => e3 t
  | .inr (.inl (t, _)) => ef t
  | .inr (.inr (.inl _)) => e1
  | .inr (.inr (.inr (.inl _))) => e1
  | .inr (.inr (.inr (.inr (t, _)))) => e3 t

def nzP : NZ d n → Pt d n
  | .inl (t, i) => pX t i
  | .inr (.inl (t, i)) => pM t i
  | .inr (.inr (.inl i)) => pY i
  | .inr (.inr (.inr (.inl i))) => pW i
  | .inr (.inr (.inr (.inr (_, i)))) => pW i

def dsB : DS d n → Bs d
  | .inl (t, _) => e3 t
  | .inr (.inl (t, _)) => ef t
  | .inr (.inr (.inl _)) => e1
  | .inr (.inr (.inr _)) => e1

def dsB' : DS d n → Bs d
  | .inl (t, _) => ef t
  | .inr (.inl _) => e0
  | .inr (.inr (.inl _)) => e0
  | .inr (.inr (.inr _)) => e0

def dsP : DS d n → Pt d n
  | .inl (t, p) => pX t p.1.1
  | .inr (.inl (t, p)) => pM t p.1.1
  | .inr (.inr (.inl p)) => pY p.1.1
  | .inr (.inr (.inr p)) => pW p.1.1

def dsP' : DS d n → Pt d n
  | .inl (t, p) => pX t p.1.2
  | .inr (.inl (t, p)) => pM t p.1.2
  | .inr (.inr (.inl p)) => pY p.1.2
  | .inr (.inr (.inr p)) => pW p.1.2

theorem dsB_ne (x : DS d n) : dsB x ≠ dsB' x := by
  rcases x with ⟨t, p⟩ | ⟨t, p⟩ | p | p <;> simp [dsB, dsB']

theorem dsP_ne (x : DS d n) : dsP x ≠ dsP' x := by
  rcases x with ⟨t, p⟩ | ⟨t, p⟩ | p | p <;> simp [dsP, dsP', p.2.ne]

theorem nz_supp (x : NZ d n) : nzB x ∈ suppH (nzP x) := by
  rcases x with ⟨t, i⟩ | ⟨t, i⟩ | i | i | ⟨t, i⟩ <;> simp [nzB, nzP, suppH]

theorem ds_supp (x : DS d n) : dsB x ∈ suppH (dsP x) := by
  rcases x with ⟨t, p⟩ | ⟨t, p⟩ | p | p <;> simp [dsB, dsP, suppH]

theorem ds_supp' (x : DS d n) : dsB' x ∈ suppH (dsP' x) := by
  rcases x with ⟨t, p⟩ | ⟨t, p⟩ | p | p <;> simp [dsB', dsP', suppH]

def obsH (T : Finset (Om d n)) : ({w // w ∈ T} ⊕ (NZ d n ⊕ DS d n)) → Bs d → Option (Pt d n)
  | .inl w => obsMain w.1
  | .inr (.inl x) => fun b => if b = nzB x then some (nzP x) else none
  | .inr (.inr x) => fun b => if b = dsB x then some (dsP x) else
      if b = dsB' x then some (dsP' x) else none

/-- The network `H(d, n, T)`. -/
def hard (T : Finset (Om d n)) : Config where
  B := Bs d
  P := Pt d n
  R := {w // w ∈ T} ⊕ (NZ d n ⊕ DS d n)
  supp := suppH
  obs := obsH T
  obs_supp := by
    rintro (w | x | x) j p h
    · rcases j with j | t | t
      · fin_cases j <;> simp [obsH, obsMain] at h <;> subst h <;> simp [suppH]
      · simp [obsH, obsMain] at h; subst h; simp [suppH]
      · simp [obsH, obsMain] at h; subst h; simp [suppH]
    · simp only [obsH] at h
      split_ifs at h with h1
      · injection h with h; subst h; subst h1; exact nz_supp x
    · simp only [obsH] at h
      split_ifs at h with h1 h2
      · injection h with h; subst h; subst h1; exact ds_supp x
      · injection h with h; subst h; subst h2; exact ds_supp' x
  obs_inj := by
    rintro (w | x | x) j j' p h h'
    · rcases j with j | t | t <;> rcases j' with j' | t' | t'
      all_goals try fin_cases j
      all_goals try fin_cases j'
      all_goals simp [obsH, obsMain] at h h'
      all_goals subst h
      all_goals simp at h'
      all_goals simp [*]
    · simp only [obsH] at h h'
      split_ifs at h h' with h1 h2
      rw [h1, h2]
    · simp only [obsH] at h h'
      have hne := dsP_ne x
      split_ifs at h h' with h1 h2 h3 h4 h5
      all_goals simp_all

theorem card_Bs : Fintype.card (Bs d) = 2 * d + 2 := by simp; omega

theorem card_NZ : Fintype.card (NZ d n) = (3 * d + 2) * n := by
  simp; ring

theorem card_DS_le : Fintype.card (DS d n) ≤ (2 * d + 2) * n ^ 2 := by
  have h : Fintype.card (Pairs n) ≤ n ^ 2 := by
    refine le_trans (Fintype.card_subtype_le _) ?_
    simp [sq]
  have : Fintype.card (DS d n) = (2 * d + 2) * Fintype.card (Pairs n) := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring
  rw [this]
  exact Nat.mul_le_mul_left _ h

variable {F : Type u} [Field F]

/-- the point with index `(i, j)`. -/
def ptOf (g : NZ d n → F) (a : (Fin d → Fin n) × Fin n) : (Fin d → F) × F :=
  (fun t => g (.inl (t, a.1 t)), g (.inr (.inr (.inl a.2))))

/-- the hyperplane with index `(k, l)`. -/
def plOf (g : NZ d n → F) (a : (Fin d → Fin n) × Fin n) : (Fin d → F) × F :=
  (fun t => g (.inr (.inr (.inr (.inr (t, a.2))))) * g (.inr (.inl (t, a.1 t))),
    g (.inr (.inr (.inr (.inl a.2)))))

structure Good (g : NZ d n → F) : Prop where
  x : ∀ t, Function.Injective fun i => g (.inl (t, i))
  m : ∀ t, Function.Injective fun i => g (.inr (.inl (t, i)))
  y : Function.Injective fun i => g (.inr (.inr (.inl i)))
  z : Function.Injective fun i => g (.inr (.inr (.inr (.inl i))))
  s : ∀ t i, g (.inr (.inr (.inr (.inr (t, i))))) ≠ 0

theorem Good.pt_inj {g : NZ d n → F} (h : Good g) : Function.Injective (ptOf g) := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ he
  simp only [ptOf, Prod.mk.injEq] at he
  have h1 : i = i' := by
    funext t
    exact h.x t (congrFun he.1 t)
  have h2 : j = j' := h.y he.2
  rw [h1, h2]

theorem Good.pl_inj {g : NZ d n → F} (h : Good g) : Function.Injective (plOf g) := by
  rintro ⟨k, l⟩ ⟨k', l'⟩ he
  simp only [plOf, Prod.mk.injEq] at he
  have h2 : l = l' := h.z he.2
  subst h2
  have h1 : k = k' := by
    funext t
    exact h.m t (mul_left_cancel₀ (h.s t l) (congrFun he.1 t))
  rw [h1]

/-- A linear solution of `H(d, n, T)` yields parameters that avoid every test of `T`. -/
theorem params_of_solvable (T : Finset (Om d n)) (h : (hard T).net.Solvable F) :
    ∃ g : NZ d n → F, Good g ∧ ∀ w ∈ T, ¬ On (ptOf g w.1) (plOf g w.2) := by
  obtain ⟨c, h0, hr⟩ := (hard T).exists_coeffs F h
  change Pt d n → Bs d → F at c
  replace h0 : ∀ (p : Pt d n) (b : Bs d), b ∉ suppH p → c p b = 0 := h0
  have hnz : ∀ x : NZ d n, c (nzP x) (nzB x) ≠ 0 := fun x =>
    (hard T).coeff_ne_zero c hr (.inr (.inl x)) (nzB x) (nzP x) rfl
  have hds : ∀ x : DS d n, c (dsP x) (dsB x) ≠ 0 →
      c (dsP x) (dsB x) * c (dsP' x) (dsB' x) ≠ c (dsP x) (dsB' x) * c (dsP' x) (dsB x) :=
    fun x hx => (hard T).coeff_cross_ne c hr (.inr (.inr x)) _ _ _ _ (dsB_ne x) hx rfl
  have nX : ∀ t i, c (pX t i) (e3 t) ≠ 0 := fun t i => hnz (.inl (t, i))
  have nM : ∀ t i, c (pM t i) (ef t) ≠ 0 := fun t i => hnz (.inr (.inl (t, i)))
  have nY : ∀ i, c (pY i) e1 ≠ 0 := fun i => hnz (.inr (.inr (.inl i)))
  have nW : ∀ i, c (pW i) e1 ≠ 0 := fun i => hnz (.inr (.inr (.inr (.inl i))))
  have nS : ∀ t i, c (pW i) (e3 t) ≠ 0 := fun t i => hnz (.inr (.inr (.inr (.inr (t, i)))))
  let g : NZ d n → F := fun x => match x with
    | .inl (t, i) => c (pX t i) (ef t) / c (pX t i) (e3 t)
    | .inr (.inl (t, i)) => c (pM t i) e0 / c (pM t i) (ef t)
    | .inr (.inr (.inl i)) => c (pY i) e0 / c (pY i) e1
    | .inr (.inr (.inr (.inl i))) => c (pW i) e0 / c (pW i) e1
    | .inr (.inr (.inr (.inr (t, i)))) => c (pW i) (e3 t) / c (pW i) e1
  have inj : ∀ {f : Fin n → F}, (∀ p : Pairs n, f p.1.1 ≠ f p.1.2) → Function.Injective f := by
    intro f hf i j hij
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact absurd hij (hf ⟨(i, j), hlt⟩)
    · exact heq
    · exact absurd hij.symm (hf ⟨(j, i), hgt⟩)
  refine ⟨g, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro t
    refine inj fun p he => hds (.inl (t, p)) (nX _ _) ?_
    have := (div_eq_div_iff (nX t p.1.1) (nX t p.1.2)).1 he
    simp only [dsP, dsP', dsB, dsB']
    linear_combination -this
  · intro t
    refine inj fun p he => hds (.inr (.inl (t, p))) (nM _ _) ?_
    have := (div_eq_div_iff (nM t p.1.1) (nM t p.1.2)).1 he
    simp only [dsP, dsP', dsB, dsB']
    linear_combination -this
  · refine inj fun p he => hds (.inr (.inr (.inl p))) (nY _) ?_
    have := (div_eq_div_iff (nY p.1.1) (nY p.1.2)).1 he
    simp only [dsP, dsP', dsB, dsB']
    linear_combination -this
  · refine inj fun p he => hds (.inr (.inr (.inr p))) (nW _) ?_
    have := (div_eq_div_iff (nW p.1.1) (nW p.1.2)).1 he
    simp only [dsP, dsP', dsB, dsB']
    linear_combination -this
  · intro t i
    exact div_ne_zero (nS t i) (nW i)
  · rintro ⟨⟨i, j⟩, ⟨k, l⟩⟩ hw hon
    let φ : Bs d → F := fun b => match b with
      | .inl 0 => -(c (pY j) e0 / c (pY j) e1)
      | .inl 1 => 1
      | .inr (.inl t) => (c (pX t (i t)) (ef t) / c (pX t (i t)) (e3 t)) *
          (c (pM t (k t)) e0 / c (pM t (k t)) (ef t))
      | .inr (.inr t) => -(c (pM t (k t)) e0 / c (pM t (k t)) (ef t))
    have hφ : φ = 0 := by
      refine hr (.inl ⟨((i, j), (k, l)), hw⟩) φ ?_
      rintro (b | t | t)
      · fin_cases b
        · -- W
          change c (pW l) ⬝ᵥ φ = 0
          have hz : ∀ t, c (pW l) (ef t) = 0 := fun t => h0 (pW l) (ef t) (by simp [suppH])
          have hon' : c (pY j) e0 / c (pY j) e1 =
              (∑ t, c (pW l) (e3 t) / c (pW l) e1 * (c (pM t (k t)) e0 / c (pM t (k t)) (ef t)) *
                (c (pX t (i t)) (ef t) / c (pX t (i t)) (e3 t))) + c (pW l) e0 / c (pW l) e1 := hon
          have hsum : ∑ t, c (pW l) (e3 t) * ((c (pX t (i t)) (ef t) / c (pX t (i t)) (e3 t)) *
              (c (pM t (k t)) e0 / c (pM t (k t)) (ef t))) = c (pW l) e1 *
              ∑ t, c (pW l) (e3 t) / c (pW l) e1 * (c (pM t (k t)) e0 / c (pM t (k t)) (ef t)) *
                (c (pX t (i t)) (ef t) / c (pX t (i t)) (e3 t)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ => ?_
            have e : c (pW l) e1 * (c (pW l) (e3 t) / c (pW l) e1) = c (pW l) (e3 t) :=
              mul_div_cancel₀ _ (nW l)
            linear_combination (-(c (pX t (i t)) (ef t) / c (pX t (i t)) (e3 t)) *
              (c (pM t (k t)) e0 / c (pM t (k t)) (ef t))) * e
          have hw0 : c (pW l) e1 * (c (pW l) e0 / c (pW l) e1) = c (pW l) e0 :=
            mul_div_cancel₀ _ (nW l)
          simp only [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, φ, hz, zero_mul,
            Finset.sum_const_zero, add_zero]
          rw [hsum]
          linear_combination (-c (pW l) e1) * hon' - hw0
        · change c (pY j) ⬝ᵥ φ = 0
          have hz : ∀ t, c (pY j) (ef t) = 0 := fun t => h0 (pY j) (ef t) (by simp [suppH])
          have hz' : ∀ t, c (pY j) (e3 t) = 0 := fun t => h0 (pY j) (e3 t) (by simp [suppH])
          have := mul_div_cancel₀ (c (pY j) e0) (nY j)
          simp only [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, φ, hz, hz', zero_mul,
            Finset.sum_const_zero, add_zero]
          linear_combination -this
      · change c (pX t (i t)) ⬝ᵥ φ = 0
        have hz : ∀ t', t' ≠ t → c (pX t (i t)) (ef t') = 0 := fun t' ht =>
          h0 (pX t (i t)) (ef t') (by simp [suppH, ht])
        have hz' : ∀ t', t' ≠ t → c (pX t (i t)) (e3 t') = 0 := fun t' ht =>
          h0 (pX t (i t)) (e3 t') (by simp [suppH, ht])
        have h1 : c (pX t (i t)) e1 = 0 := h0 (pX t (i t)) e1 (by simp [suppH])
        have h2 : c (pX t (i t)) e0 = 0 := h0 (pX t (i t)) e0 (by simp [suppH])
        have := mul_div_cancel₀ (c (pX t (i t)) (ef t)) (nX t (i t))
        simp only [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, φ, h1, h2, zero_mul, zero_add]
        rw [Finset.sum_eq_single t (fun t' _ ht => by rw [hz' t' ht, zero_mul]) (by simp),
          Finset.sum_eq_single t (fun t' _ ht => by rw [hz t' ht, zero_mul]) (by simp)]
        linear_combination (c (pM t (k t)) e0 / c (pM t (k t)) (ef t)) * this
      · change c (pM t (k t)) ⬝ᵥ φ = 0
        have hz : ∀ t', t' ≠ t → c (pM t (k t)) (ef t') = 0 := fun t' ht =>
          h0 (pM t (k t)) (ef t') (by simp [suppH, ht])
        have hz' : ∀ t', c (pM t (k t)) (e3 t') = 0 := fun t' =>
          h0 (pM t (k t)) (e3 t') (by simp [suppH])
        have h1 : c (pM t (k t)) e1 = 0 := h0 (pM t (k t)) e1 (by simp [suppH])
        have := mul_div_cancel₀ (c (pM t (k t)) e0) (nM t (k t))
        simp only [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, φ, h1, hz', zero_mul, zero_add,
          Finset.sum_const_zero]
        rw [Finset.sum_eq_single t (fun t' _ ht => by rw [hz t' ht, zero_mul]) (by simp)]
        linear_combination -this
    have := congrFun hφ e0
    simp [φ] at this

end Hard

section Final

variable {d n : ℕ}

/-- the tests that a parameter vector fails. -/
noncomputable def badset {F : Type u} [Field F] (g : NZ d n → F) : Finset (Om d n) := by
  classical exact Finset.univ.filter fun w => On (ptOf g w.1) (plOf g w.2)

theorem mem_badset {F : Type u} [Field F] (g : NZ d n → F) (w : Om d n) :
    w ∈ badset g ↔ On (ptOf g w.1) (plOf g w.2) := by
  classical simp [badset]

theorem card_Om : Fintype.card (Om d n) = n ^ (2 * d + 2) := by
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]; ring

theorem badset_large {F : Type u} [Field F] [Fintype F] (Q : ℕ) (hF : Fintype.card F ≤ Q)
    (hQ : 4 * Q ^ (d + 2) ≤ n ^ (2 * d + 2)) (g : NZ d n → F) (hg : Good g) :
    Fintype.card (Om d n) ≤ 2 * Q * (badset g).card := by
  classical
  have h1 : 4 * Fintype.card F ^ (d + 2) ≤
      Fintype.card ((Fin d → Fin n) × Fin n) * Fintype.card ((Fin d → Fin n) × Fin n) := by
    rw [← Fintype.card_prod, card_Om]
    exact le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hF _)) hQ
  have h2 := incidences (ptOf g) (plOf g) hg.pt_inj hg.pl_inj h1
  rw [← Fintype.card_prod] at h2
  have h3 : badset g = Finset.univ.filter
      fun x : Om d n => On (ptOf g x.1) (plOf g x.2) := by
    ext w; simp [mem_badset]
  rw [h3]
  exact le_trans h2 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hF))

/-- a field with `q` elements. -/
structure FF (q : ℕ) where
  K : Type
  [fld : Field K]
  [ft : Fintype K]
  card : Fintype.card K = q

attribute [instance] FF.fld FF.ft

theorem exists_FF (F : Type u) [Field F] [Fintype F] : Nonempty (FF (Fintype.card F)) := by
  obtain ⟨p, hp⟩ := CharP.exists F
  obtain ⟨m, hm, hc⟩ := FiniteField.card F p
  have : Fact p.Prime := ⟨hm⟩
  have : Fintype (GaloisField p m) := Fintype.ofFinite _
  refine ⟨⟨GaloisField p m, ?_⟩⟩
  rw [hc, ← Nat.card_eq_fintype_card, GaloisField.card p m m.ne_zero]

/-- all bad sets over a field with `q` elements. -/
noncomputable def famOf (d n q : ℕ) : Finset (Finset (Om d n)) := by
  classical exact
    if h : Nonempty (FF q) then
      (Finset.univ.filter fun g : NZ d n → h.some.K => Good g).image badset
    else ∅

theorem card_famOf (q : ℕ) : (famOf d n q).card ≤ q ^ ((3 * d + 2) * n) := by
  classical
  unfold famOf
  split_ifs with h
  · refine le_trans Finset.card_image_le (le_trans (Finset.card_le_univ _) ?_)
    rw [Fintype.card_fun, card_NZ, h.some.card]
  · simp

theorem badset_mem_famOf {F : Type u} [Field F] [Fintype F] (g : NZ d n → F) (hg : Good g) :
    badset g ∈ famOf d n (Fintype.card F) := by
  classical
  have h : Nonempty (FF (Fintype.card F)) := exists_FF F
  unfold famOf
  rw [dite_eq_left h, Finset.mem_image]
  let e : F ≃+* h.some.K := FiniteField.ringEquivOfCardEq h.some.card.symm
  refine ⟨fun x => e (g x), ?_, ?_⟩
  · rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
    · exact fun t => e.injective.comp (hg.x t)
    · exact fun t => e.injective.comp (hg.m t)
    · exact e.injective.comp hg.y
    · exact e.injective.comp hg.z
    · exact fun t i => (map_ne_zero_iff e e.injective).2 (hg.s t i)
  · ext w
    rw [mem_badset, mem_badset]
    unfold On ptOf plOf dotProduct
    simp only
    rw [← e.injective.eq_iff, map_add, map_sum]
    simp only [map_mul]

theorem famOf_large (Q q : ℕ) (hq : q ≤ Q) (hQ : 4 * Q ^ (d + 2) ≤ n ^ (2 * d + 2))
    (B : Finset (Om d n)) (hB : B ∈ famOf d n q) : Fintype.card (Om d n) ≤ 2 * Q * B.card := by
  classical
  unfold famOf at hB
  split_ifs at hB with h
  · rw [Finset.mem_image] at hB
    obtain ⟨g, hg, rfl⟩ := hB
    refine badset_large Q ?_ hQ g (Finset.mem_filter.1 hg).2
    rw [h.some.card]; exact hq
  · simp at hB

/-- Main construction, with free parameters. -/
theorem hard_exists (d n Q L : ℕ) (hQ0 : 0 < Q) (hn : 0 < n)
    (hQ : 4 * Q ^ (d + 2) ≤ n ^ (2 * d + 2))
    (hL : (Q + 1) * Q ^ ((3 * d + 2) * n) < 2 ^ L) :
    ∃ N : Network, N.Feasible ∧ N.rate = 2 * d + 2 ∧ 0 < N.receivers ∧
      N.receivers ≤ 2 * Q * L + (3 * d + 2) * n + (2 * d + 2) * n ^ 2 ∧
      ∀ (F : Type u) [Field F] [Fintype F], Fintype.card F ≤ Q → ¬ N.Solvable F := by
  classical
  let G : Finset (Finset (Om d n)) := (Finset.range (Q + 1)).biUnion fun q => famOf d n q
  have hG : ∀ B ∈ G, Fintype.card (Om d n) ≤ 2 * Q * B.card := by
    intro B hB
    obtain ⟨q, hq, hB⟩ := Finset.mem_biUnion.1 hB
    exact famOf_large Q q (by have := Finset.mem_range.1 hq; omega) hQ B hB
  have hGc : G.card < 2 ^ L := by
    refine lt_of_le_of_lt ?_ hL
    refine le_trans Finset.card_biUnion_le ?_
    calc ∑ q ∈ Finset.range (Q + 1), (famOf d n q).card
        ≤ ∑ _q ∈ Finset.range (Q + 1), Q ^ ((3 * d + 2) * n) := by
          refine Finset.sum_le_sum fun q hq => le_trans (card_famOf q) ?_
          exact Nat.pow_le_pow_left (by have := Finset.mem_range.1 hq; omega) _
      _ = (Q + 1) * Q ^ ((3 * d + 2) * n) := by simp
  have hΩ : 0 < Fintype.card (Om d n) := by rw [card_Om]; positivity
  obtain ⟨T, hT, hhit⟩ := exists_hitting Q L hQ0 G hG hΩ hGc
  refine ⟨(hard T).net, (hard T).feasible, ?_, ?_, ?_, ?_⟩
  · exact card_Bs
  · rw [Config.receivers_net]
    have : Nonempty (hard T).R := ⟨.inr (.inl (.inr (.inr (.inl ⟨0, hn⟩))))⟩
    exact Fintype.card_pos
  · rw [Config.receivers_net]
    have h1 : Fintype.card (hard T).R = T.card + (Fintype.card (NZ d n) + Fintype.card (DS d n)) := by
      change Fintype.card ({w // w ∈ T} ⊕ (NZ d n ⊕ DS d n)) = _
      rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_coe]
    rw [h1, card_NZ]
    have := card_DS_le (d := d) (n := n)
    omega
  · intro F _ _ hF hsol
    obtain ⟨g, hg, hav⟩ := params_of_solvable T hsol
    have hmem : badset g ∈ G := Finset.mem_biUnion.2
      ⟨Fintype.card F, Finset.mem_range.2 (by omega), badset_mem_famOf g hg⟩
    obtain ⟨w, hwT, hwB⟩ := hhit _ hmem
    exact hav w hwT ((mem_badset g w).1 hwB)

/-- **Theorem 1.** For all `d ≥ 0` and `t ≥ 1` there is a feasible multicast network with
`2d+2` source symbols and at most `2(d+1)(12d+17) t^(3d+4) (log₂ t + 1)` receivers that has no
scalar linear solution over any field with at most `t^(2d+2)` elements. -/
theorem hard_network (d t : ℕ) (ht : 0 < t) :
    ∃ N : Network, N.Feasible ∧ N.rate = 2 * d + 2 ∧ 0 < N.receivers ∧
      N.receivers ≤ 2 * (d + 1) * (12 * d + 17) * t ^ (3 * d + 4) * (Nat.log 2 t + 1) ∧
      ∀ (F : Type u) [Field F] [Fintype F], Fintype.card F ≤ t ^ (2 * d + 2) → ¬ N.Solvable F := by
  set l := Nat.log 2 t + 1 with hl
  have htl : t < 2 ^ l := Nat.lt_pow_succ_log_self (by norm_num) t
  set Q := t ^ (2 * d + 2) with hQ
  set n := 2 * t ^ (d + 2) with hn
  have hQ0 : 0 < Q := by positivity
  have hQl : Q + 1 ≤ 2 ^ (l * (2 * d + 2)) := by
    rw [pow_mul]
    exact Nat.pow_lt_pow_left htl (by omega)
  set L := l * (2 * d + 2) * ((3 * d + 2) * n + 1) + 1 with hL
  obtain ⟨N, h1, h2, h3, h4, h5⟩ := hard_exists.{u} d n Q L hQ0 (by positivity) (by
      have : n ^ (2 * d + 2) = 4 ^ (d + 1) * Q ^ (d + 2) := by
        rw [hn, hQ, mul_pow, ← pow_mul, ← pow_mul, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
        congr 1
        ring
      rw [this]
      exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) 4)) (by
      calc (Q + 1) * Q ^ ((3 * d + 2) * n)
          ≤ 2 ^ (l * (2 * d + 2)) * (2 ^ (l * (2 * d + 2))) ^ ((3 * d + 2) * n) :=
            Nat.mul_le_mul hQl (Nat.pow_le_pow_left (by omega) _)
        _ = 2 ^ (l * (2 * d + 2) * ((3 * d + 2) * n + 1)) := by
            rw [← pow_mul, ← pow_add]; congr 1; ring
        _ < 2 ^ L := Nat.pow_lt_pow_right (by norm_num) (by omega))
  refine ⟨N, h1, h2, h3, le_trans h4 ?_, h5⟩
  -- arithmetic
  have hl1 : 1 ≤ l := by omega
  set X := t ^ (d + 2) with hX
  set Y := t ^ (3 * d + 4) * l with hY
  have e1 : Q * X * l = Y := by rw [hQ, hX, hY, ← pow_add]; congr 2; ring
  have hX1 : 1 ≤ X := Nat.one_le_pow _ _ ht
  have e2 : X ≤ Y := by
    calc X ≤ t ^ (3 * d + 4) := Nat.pow_le_pow_right ht (by omega)
      _ ≤ Y := Nat.le_mul_of_pos_right _ hl1
  have e3 : X ^ 2 ≤ Y := by
    calc X ^ 2 = t ^ ((d + 2) * 2) := by rw [hX, ← pow_mul]
      _ ≤ t ^ (3 * d + 4) := Nat.pow_le_pow_right ht (by omega)
      _ ≤ Y := Nat.le_mul_of_pos_right _ hl1
  have e4 : Q * l ≤ Y := by rw [← e1]; nlinarith [Nat.mul_le_mul_left (Q * l) hX1]
  have e5 : Q ≤ Y := le_trans (Nat.le_mul_of_pos_right _ hl1) e4
  have e6 : 2 * Q * L = (2 * (2 * d + 2) * (3 * d + 2) * 2) * (Q * X * l)
      + (2 * (2 * d + 2)) * (Q * l) + 2 * Q := by
    rw [hL, hn]; ring
  rw [e6, e1, hn]
  have e7 : 2 * (d + 1) * (12 * d + 17) * t ^ (3 * d + 4) * l = 2 * (d + 1) * (12 * d + 17) * Y := by
    rw [hY]; ring
  rw [e7]
  have g1 := Nat.mul_le_mul_left (2 * (2 * d + 2)) e4
  have g2 := Nat.mul_le_mul_left ((3 * d + 2) * 2) e2
  have g3 := Nat.mul_le_mul_left ((2 * d + 2) * 4) e3
  have e8 : (3 * d + 2) * (2 * X) = (3 * d + 2) * 2 * X := by ring
  have e9 : (2 * d + 2) * (2 * X) ^ 2 = (2 * d + 2) * 4 * X ^ 2 := by ring
  rw [e8, e9]
  have e10 : 2 * (d + 1) * (12 * d + 17) * Y = (2 * (2 * d + 2) * (3 * d + 2) * 2) * Y
      + (2 * (2 * d + 2)) * Y + 2 * Y + (3 * d + 2) * 2 * Y + (2 * d + 2) * 4 * Y
      := by ring
  linarith

end Final

/-! ## Characteristic 2: the threshold is linear in the number of receivers -/

section CharTwo

abbrev BB (D : ℕ) := Unit ⊕ Fin D
abbrev NE (D : ℕ) := {S : Finset (Fin D) // S ≠ ∅}

def suppT (D : ℕ) : BB D → Finset (BB D)
  | .inl _ => Finset.univ.filter fun b => b ≠ .inl ()
  | .inr j => {.inl (), .inr j}

noncomputable def pick {D : ℕ} (S : NE D) : Fin D := S.1.min' (Finset.nonempty_iff_ne_empty.2 S.2)

theorem pick_mem {D : ℕ} (S : NE D) : pick S ∈ S.1 := Finset.min'_mem _ _

noncomputable def obsT (D : ℕ) : (NE D ⊕ Fin D) → BB D → Option (BB D)
  | .inl S => fun b => match b with
    | .inl _ => some (.inr (pick S))
    | .inr j => if j = pick S then some (.inl ()) else if j ∈ S.1 then some (.inr j) else none
  | .inr j => fun b => if b = .inr j then some (.inr j) else none

/-- All subset sums of `D` elements have to be nonzero. -/
noncomputable def subsetSum (D : ℕ) : Config where
  B := BB D
  P := BB D
  R := NE D ⊕ Fin D
  supp := suppT D
  obs := obsT D
  obs_supp := by
    rintro (S | j) b p h
    · rcases b with b | b
      · simp only [obsT, Option.some.injEq] at h
        subst h; simp [suppT]
      · simp only [obsT] at h
        split_ifs at h with h1 h2
        · injection h with h; subst h; simp [suppT]
        · injection h with h; subst h; simp [suppT]
    · simp only [obsT] at h
      split_ifs at h with h1
      · injection h with h; subst h; subst h1; simp [suppT]
  obs_inj := by
    rintro (S | j) b b' p h h'
    · rcases b with b | b <;> rcases b' with b' | b'
      · rfl
      · simp only [obsT, Option.some.injEq] at h h'
        subst h
        split_ifs at h' with h1 h2
        · simp at h'
        · injection h' with h'; injection h' with h'; exact absurd h' h1
      · simp only [obsT, Option.some.injEq] at h h'
        subst h'
        split_ifs at h with h1 h2
        · simp at h
        · injection h with h; injection h with h; exact absurd h h1
      · simp only [obsT] at h h'
        split_ifs at h h' with h1 h2 h3 h4 h5
        all_goals first
          | rw [h1, h2]
          | (rw [← h] at h'; simp at h'; done)
          | (rw [← h] at h'; simp at h'; rw [h'])
    · simp only [obsT] at h h'
      split_ifs at h h' with h1 h2
      rw [h1, h2]

theorem card_NE (D : ℕ) : Fintype.card (NE D) = 2 ^ D - 1 := by
  simp

theorem subset_sum_zero {F : Type u} [Field F] [Fintype F] [CharP F 2] (k : ℕ)
    (hF : Fintype.card F ≤ 2 ^ k) (y : Fin (k + 1) → F) :
    ∃ S : Finset (Fin (k + 1)), S ≠ ∅ ∧ ∑ j ∈ S, y j = 0 := by
  classical
  obtain ⟨S, S', hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun S : Finset (Fin (k + 1)) => ∑ j ∈ S, y j) (by
      rw [Fintype.card_finset, Fintype.card_fin, pow_succ]
      have : 0 < 2 ^ k := by positivity
      omega)
  refine ⟨symmDiff S S', fun h => hne (symmDiff_eq_bot.1 h), ?_⟩
  have h1 : symmDiff S S' = (S \ S') ∪ (S' \ S) := rfl
  rw [h1, Finset.sum_union disjoint_sdiff_sdiff]
  have h2 : ∑ j ∈ S \ S', y j - ∑ j ∈ S' \ S, y j = ∑ j ∈ S, y j - ∑ j ∈ S', y j :=
    Finset.sum_sdiff_sub_sum_sdiff
  have h3 : ∑ j ∈ S, y j = ∑ j ∈ S', y j := heq
  rw [h3, sub_self] at h2
  rw [← h2, sub_eq_add_neg, CharTwo.neg_eq]

/-- **Theorem 2.** For every `k` there is a feasible multicast network with `k+2` source symbols and
exactly `2^(k+1) + k` receivers that has no scalar linear solution over any field of
characteristic 2 with at most `2^k` elements. -/
theorem char_two_network (k : ℕ) :
    ∃ N : Network, N.Feasible ∧ N.rate = k + 2 ∧ N.receivers = 2 ^ (k + 1) + k ∧
      ∀ (F : Type u) [Field F] [Fintype F] [CharP F 2], Fintype.card F ≤ 2 ^ k → ¬ N.Solvable F := by
  classical
  refine ⟨(subsetSum (k + 1)).net, (subsetSum (k + 1)).feasible, ?_, ?_, ?_⟩
  · rw [Config.rate_net]
    change Fintype.card (BB (k + 1)) = _
    simp; omega
  · rw [Config.receivers_net]
    change Fintype.card (NE (k + 1) ⊕ Fin (k + 1)) = _
    rw [Fintype.card_sum, card_NE, Fintype.card_fin]
    have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
    omega
  · intro F _ _ _ hF hsol
    obtain ⟨c, h0, hr⟩ := (subsetSum (k + 1)).exists_coeffs F hsol
    change BB (k + 1) → BB (k + 1) → F at c
    replace h0 : ∀ p b : BB (k + 1), b ∉ suppT (k + 1) p → c p b = 0 := h0
    have hb : ∀ j, c (.inr j) (.inr j) ≠ 0 := fun j =>
      (subsetSum (k + 1)).coeff_ne_zero c hr (.inr j) (.inr j) (.inr j) rfl
    obtain ⟨S, hS, hsum⟩ := subset_sum_zero k hF fun j =>
      c (.inl ()) (.inr j) * (c (.inr j) (.inl ()) / c (.inr j) (.inr j))
    let φ : BB (k + 1) → F := fun b => match b with
      | .inl _ => 1
      | .inr j => if j ∈ S then -(c (.inr j) (.inl ()) / c (.inr j) (.inr j)) else 0
    have hp : ∀ j ∈ S, c (.inr j) ⬝ᵥ φ = 0 := by
      intro j hj
      have hz : ∀ j', j' ≠ j → c (.inr j) (.inr j') = 0 := fun j' hne =>
        h0 (.inr j) (.inr j') (by simp [suppT, hne])
      simp only [dotProduct, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, φ]
      rw [Finset.sum_eq_single j (fun j' _ hne => by rw [hz j' hne, zero_mul]) (by simp), ite_eq_left hj,
        mul_neg, mul_div_cancel₀ _ (hb j)]
      simp
    have hw : c (.inl ()) ⬝ᵥ φ = 0 := by
      have hz : c (.inl ()) (.inl ()) = 0 := h0 (.inl ()) (.inl ()) (by simp [suppT])
      simp only [dotProduct, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, φ]
      rw [show c (.inl ()) (.inl default) = 0 from hz, zero_mul, zero_add]
      simp only [mul_ite, mul_zero, mul_neg]
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_neg_distrib, hsum, neg_zero]
    have hφ : φ = 0 := by
      refine hr (.inl ⟨S, hS⟩) φ ?_
      rintro (b | j)
      · exact hp _ (pick_mem ⟨S, hS⟩)
      · have hrow : (subsetSum (k + 1)).row c (.inl ⟨S, hS⟩) (.inr j) =
            if j = pick ⟨S, hS⟩ then c (.inl ()) else if j ∈ S then c (.inr j)
              else (Pi.single (.inr j) 1 : BB (k + 1) → F) := by
          simp only [Config.row, subsetSum, obsT]
          split_ifs <;> rfl
        rw [hrow]
        split_ifs with h1 h2
        · exact hw
        · exact hp j h2
        · change (Pi.single (.inr j) 1 : BB (k + 1) → F) ⬝ᵥ φ = 0
          rw [single_dotProduct]
          simp [φ, h2]
    have := congrFun hφ (.inl ())
    simp [φ] at this

end CharTwo

/-! ## The conjecture -/

/-- "Alphabets of size `O(N^α)` suffice", weak reading: every feasible multicast network with `N ≥ 1`
receivers and rate `h` is solvable over some finite field with at most `C N^α` elements. -/
def SufficesSome (h : ℕ) (α : ℝ) : Prop :=
  ∃ C : ℝ, ∀ N : Network, N.Feasible → N.rate = h → 0 < N.receivers →
    ∃ (F : Type) (_ : Field F) (_ : Fintype F),
      (Fintype.card F : ℝ) ≤ C * (N.receivers : ℝ) ^ α ∧ N.Solvable F

/-- Strong reading: it is solvable over every finite field with at least `C N^α` elements. -/
def SufficesAll (h : ℕ) (α : ℝ) : Prop :=
  ∃ C : ℝ, ∀ N : Network, N.Feasible → N.rate = h → 0 < N.receivers →
    ∀ (F : Type) [Field F] [Fintype F],
      C * (N.receivers : ℝ) ^ α ≤ (Fintype.card F : ℝ) → N.Solvable F

theorem exists_bad (d : ℕ) (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) (h : α * (3 * d + 4) < 2 * d + 2)
    (C : ℝ) : ∃ (N : Network) (s : ℕ), 1 ≤ s ∧ N.Feasible ∧ N.rate = 2 * d + 2 ∧ 0 < N.receivers ∧
      C * (N.receivers : ℝ) ^ α < ((2 ^ (s * (2 * d + 2)) : ℕ) : ℝ) ∧
      ∀ (F : Type u) [Field F] [Fintype F], Fintype.card F ≤ 2 ^ (s * (2 * d + 2)) →
        ¬ N.Solvable F := by
  set δ : ℝ := (2 * d + 2) - α * (3 * d + 4) with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  set c : ℝ := 2 * (d + 1) * (12 * d + 17) with hc
  have hc1 : 1 ≤ c := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    rw [hc]; nlinarith
  set ρ : ℝ := (2 : ℝ) ^ (-δ) with hρ
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos (by norm_num) _
  have hρ1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hlim : Filter.Tendsto (fun s : ℕ => |C| * c * ((s : ℝ) * ρ ^ s + ρ ^ s)) Filter.atTop
      (nhds (|C| * c * (0 + 0))) :=
    ((tendsto_self_mul_const_pow_of_lt_one hρ0.le hρ1).add
      (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1)).const_mul _
  rw [add_zero, mul_zero] at hlim
  obtain ⟨s, hs, hs1⟩ := ((hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))).and
    (Filter.eventually_ge_atTop 1)).exists
  obtain ⟨N, f1, f2, f3, f4, f5⟩ := hard_network.{u} d (2 ^ s) (by positivity)
  rw [Nat.log_pow (by norm_num), ← pow_mul] at f4
  rw [← pow_mul] at f5
  refine ⟨N, s, hs1, f1, f2, f3, ?_, f5⟩
  have hN : (N.receivers : ℝ) ≤ c * (s + 1) * (2 : ℝ) ^ (s * (3 * d + 4)) := by
    have : (N.receivers : ℝ) ≤
        ((2 * (d + 1) * (12 * d + 17) * 2 ^ (s * (3 * d + 4)) * (s + 1) : ℕ) : ℝ) := by
      exact_mod_cast f4
    refine le_trans this (le_of_eq ?_)
    push_cast
    rw [hc]; ring
  have hcs : 1 ≤ c * (s + 1) := by
    have : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    nlinarith
  have hpow : (N.receivers : ℝ) ^ α ≤ c * (s + 1) * (2 : ℝ) ^ ((s : ℝ) * (α * (3 * d + 4))) := by
    calc (N.receivers : ℝ) ^ α ≤ (c * (s + 1) * (2 : ℝ) ^ (s * (3 * d + 4))) ^ α :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hN h0
      _ = (c * (s + 1)) ^ α * ((2 : ℝ) ^ (s * (3 * d + 4))) ^ α :=
          Real.mul_rpow (by linarith) (by positivity)
      _ ≤ c * (s + 1) * (2 : ℝ) ^ ((s : ℝ) * (α * (3 * d + 4))) := by
          have g1 : (c * ((s : ℝ) + 1)) ^ α ≤ c * (s + 1) := by
            calc (c * ((s : ℝ) + 1)) ^ α ≤ (c * ((s : ℝ) + 1)) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le hcs h1
              _ = _ := Real.rpow_one _
          have g2 : ((2 : ℝ) ^ (s * (3 * d + 4))) ^ α = (2 : ℝ) ^ ((s : ℝ) * (α * (3 * d + 4))) := by
            rw [← Real.rpow_natCast 2 (s * (3 * d + 4)), ← Real.rpow_mul (by norm_num)]
            congr 1
            push_cast; ring
          rw [g2]
          exact mul_le_mul_of_nonneg_right g1 (Real.rpow_nonneg (by norm_num) _)
  have hρs : (2 : ℝ) ^ ((s : ℝ) * (α * (3 * d + 4))) = ρ ^ s * (2 : ℝ) ^ (s * (2 * d + 2)) := by
    rw [hρ, ← Real.rpow_natCast ((2 : ℝ) ^ (-δ)) s, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast 2 (s * (2 * d + 2)), ← Real.rpow_add (by norm_num)]
    congr 1
    rw [hδ]; push_cast; ring
  have hP : (0 : ℝ) < (2 : ℝ) ^ (s * (2 * d + 2)) := by positivity
  have hNn : (0 : ℝ) ≤ (N.receivers : ℝ) ^ α := Real.rpow_nonneg (Nat.cast_nonneg _) _
  calc C * (N.receivers : ℝ) ^ α ≤ |C| * (N.receivers : ℝ) ^ α :=
        mul_le_mul_of_nonneg_right (le_abs_self C) hNn
    _ ≤ |C| * (c * (s + 1) * (2 : ℝ) ^ ((s : ℝ) * (α * (3 * d + 4)))) :=
        mul_le_mul_of_nonneg_left hpow (abs_nonneg C)
    _ = (|C| * c * ((s : ℝ) * ρ ^ s + ρ ^ s)) * (2 : ℝ) ^ (s * (2 * d + 2)) := by rw [hρs]; ring
    _ < 1 * (2 : ℝ) ^ (s * (2 * d + 2)) := mul_lt_mul_of_pos_right hs hP
    _ = ((2 ^ (s * (2 * d + 2)) : ℕ) : ℝ) := by push_cast; ring

theorem not_sufficesSome (d : ℕ) (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1)
    (h : α * (3 * d + 4) < 2 * d + 2) : ¬ SufficesSome (2 * d + 2) α := by
  rintro ⟨C, hC⟩
  obtain ⟨N, s, _, f1, f2, f3, f4, f5⟩ := exists_bad.{0} d α h0 h1 h C
  obtain ⟨F, _, _, hF, hsol⟩ := hC N f1 f2 f3
  exact f5 F (by exact_mod_cast (lt_of_le_of_lt hF f4).le) hsol

theorem not_sufficesAll (d : ℕ) (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1)
    (h : α * (3 * d + 4) < 2 * d + 2) : ¬ SufficesAll (2 * d + 2) α := by
  rintro ⟨C, hC⟩
  obtain ⟨N, s, hs, f1, f2, f3, f4, f5⟩ := exists_bad.{0} d α h0 h1 h C
  have : Fintype (GaloisField 2 (s * (2 * d + 2))) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField 2 (s * (2 * d + 2))) = 2 ^ (s * (2 * d + 2)) := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 _ (by positivity)]
  refine f5 (GaloisField 2 (s * (2 * d + 2))) hcard.le (hC N f1 f2 f3 _ ?_)
  rw [hcard]; exact f4.le

/-- **The square-root conjecture is false**, already for four source symbols and in the weak reading:
no constant `C` makes every feasible rate-4 multicast network with `N` receivers linearly solvable
over some finite field with at most `C √N` elements. -/
theorem sqrt_conjecture_false : ¬ ∃ C : ℝ, ∀ N : Network, N.Feasible → N.rate = 4 → 0 < N.receivers →
    ∃ (F : Type) (_ : Field F) (_ : Fintype F),
      (Fintype.card F : ℝ) ≤ C * Real.sqrt N.receivers ∧ N.Solvable F := by
  have := not_sufficesSome 1 (1 / 2) (by norm_num) (by norm_num) (by norm_num)
  simpa only [SufficesSome, Real.sqrt_eq_rpow] using this

/-- The same for the reading "every field with at least `C √N` elements". -/
theorem sqrt_conjecture_false_all : ¬ ∃ C : ℝ, ∀ N : Network, N.Feasible → N.rate = 4 →
    0 < N.receivers → ∀ (F : Type) [Field F] [Fintype F],
      C * Real.sqrt N.receivers ≤ (Fintype.card F : ℝ) → N.Solvable F := by
  have := not_sufficesAll 1 (1 / 2) (by norm_num) (by norm_num) (by norm_num)
  simpa only [SufficesAll, Real.sqrt_eq_rpow] using this

/-- **Theorem 3.** For every exponent `α < 2/3` there is a rate `h` for which alphabets of size
`O(N^α)` do not suffice. -/
theorem two_thirds (α : ℝ) (h0 : 0 ≤ α) (h1 : α < 2 / 3) : ∃ h : ℕ, ¬ SufficesSome h α := by
  obtain ⟨d, hd⟩ := exists_nat_gt ((4 * α - 2) / (2 - 3 * α))
  have hpos : 0 < 2 - 3 * α := by linarith
  rw [div_lt_iff₀ hpos] at hd
  exact ⟨2 * d + 2, not_sufficesSome d α h0 (by linarith) (by linarith)⟩

/-- **Theorem 4.** Any threshold `A` such that every feasible network with `N` receivers is solvable
over every field with at least `A N` elements satisfies `A (2^(k+1) + k) > 2^k` for `k ≥ 1`. -/
theorem linear_threshold (A : ℕ → ℕ)
    (hA : ∀ N : Network, N.Feasible → ∀ (F : Type) [Field F] [Fintype F],
      A N.receivers ≤ Fintype.card F → N.Solvable F) (k : ℕ) (hk : k ≠ 0) :
    2 ^ k < A (2 ^ (k + 1) + k) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨N, h1, -, h3, h4⟩ := char_two_network.{0} k
  have : Fintype (GaloisField 2 k) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField 2 k) = 2 ^ k := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 k hk]
  refine h4 (GaloisField 2 k) hcard.le (hA N h1 _ ?_)
  rw [h3, hcard]
  exact hcon

end MulticastAlphabet
