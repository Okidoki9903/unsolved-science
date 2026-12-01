import Mathlib

/-!
# FORM-20960: `K̄₂ + (K₂ ∪ K₂)` settles four open problems on graceful labelings

This file formalizes Section 3 of

> Brian D'Souza and Jessica Pereira, *Additively graceful signed graphs on complete graphs and some
> open problems resolved*, Ars Combinatoria 167 (2026) 29–43, https://doi.org/10.61091/ars167-02.

The example and the answers are the authors' published result. This file is a formalization of it;
no novelty is claimed.

## Definitions (numbered as in the paper)

* `IsGracefulLabeling`, `IsGraceful`: Definition 1.2.
* `IsAddGracefulLabeling`, `IsAddGraceful`: Definition 1.9. A signed graph is given by two
  edge-disjoint simple graphs on the same vertex set: `Gpos` (the positive edges `E⁺`) and `Gneg`
  (the negative edges `E⁻`). The all-positive signed graph on `G` is `(G, ⊥)`.
* `grac`: Definition 1.15 (gracefulness).
* `rOf`, `ecg`: Definition 1.16 (edge consecutive gracefulness).

The induced edge label `|f(u) - f(v)|` is `absDiff (f u) (f v)`. Labels are natural numbers, as in
the paper (`{0, 1, …, q}`, `ℕ ∪ {0}`).

## Main results

* `theorem_3_2`: the graph `G = K̄₂ + (K₂ ∪ K₂)` is not graceful, but as an all-positive signed
  graph it is additively graceful (with the labeling `f₀` of Figure 3(a)).
* `corollary_3_3`: `grac G = 11`.
* `ecg_G`: `ecg G = 10`, which is the number of edges `q` (`G_card_edges`).
* `problem_1_17`, `problem_1_18`, `problem_1_19`, `problem_1_21`: the negative answers, each stated as
  the negation of the universal claim over finite connected graphs, with `G` as the witness.

## How non-gracefulness is proved

Not by the paper's argument (Lemma 3.1 and the case analysis on pp. 39–42). Instead, `search` is a
Boolean function that runs an exhaustive search, pruned by partial checks, over all labelings of the
six vertices with labels `0, 1, …, 10`. `search_eq : search = true` is proved by `decide +kernel`:
Lean's kernel itself evaluates `search`, so no compiled code is trusted.
`search_sound` and `G_not_graceful` then derive non-gracefulness from it.
-/

namespace FORM20960

open SimpleGraph

/-! ## Induced edge labels -/

/-- `absDiff x y = |x - y|` for natural numbers (with truncated subtraction, one summand is `0`).
The paper's induced edge label `f*(uv) = |f(u) - f(v)|` is `absDiff (f u) (f v)`. -/
def absDiff (x y : ℕ) : ℕ := x - y + (y - x)

/-- `absDiff x y` is the absolute value of the integer `x - y`. -/
theorem absDiff_eq_natAbs (x y : ℕ) : absDiff x y = Int.natAbs ((x : ℤ) - (y : ℤ)) := by
  unfold absDiff; omega

theorem absDiff_comm (x y : ℕ) : absDiff x y = absDiff y x := by
  unfold absDiff; omega

variable {V : Type*}

/-- Distinct edges receive distinct induced labels `|f(u) - f(v)|`. An edge is the unordered pair
`s(u, v)` of two adjacent vertices `u, v`. -/
def EdgeLabelsDistinct (G : SimpleGraph V) (f : V → ℕ) : Prop :=
  ∀ u v u' v', G.Adj u v → G.Adj u' v' → absDiff (f u) (f v) = absDiff (f u') (f v') →
    s(u, v) = s(u', v')

/-- An injective labeling `f : V → {0, 1, …, k}` under which distinct edges get distinct labels.
For `k = q` this is a graceful labeling (Definition 1.2). Definition 1.15 takes the least positive
`k` for which one exists. -/
def IsDistinctLabeling (G : SimpleGraph V) (k : ℕ) (f : V → ℕ) : Prop :=
  Function.Injective f ∧ (∀ v, f v ≤ k) ∧ EdgeLabelsDistinct G f

section Finite

variable [Fintype V] [DecidableEq V]

/-- **Definition 1.2.** A graceful labeling of a graph `G` with `q = |E(G)|` edges: an injection
`f : V → {0, 1, …, q}` such that the edge labels `|f(u) - f(v)|` are all distinct. -/
def IsGracefulLabeling (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℕ) : Prop :=
  IsDistinctLabeling G G.edgeFinset.card f

/-- **Definition 1.2.** A graceful graph is a graph that has a graceful labeling. -/
def IsGraceful (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ f, IsGracefulLabeling G f

/-- `ceilHalf n = (n + 2) / 2`, which is `⌈(n + 1) / 2⌉` (see `ceilHalf_le_iff`). -/
def ceilHalf (n : ℕ) : ℕ := (n + 2) / 2

/-- `ceilHalf n ≤ k ↔ (n + 1) / 2 ≤ k` (in `ℚ`), so `ceilHalf n = ⌈(n + 1) / 2⌉`. -/
theorem ceilHalf_le_iff (n k : ℕ) : ceilHalf n ≤ k ↔ n + 1 ≤ 2 * k := by
  unfold ceilHalf; omega

/-- **Definition 1.9.** An additively graceful labeling of the signed graph whose positive edges
`E⁺` are the edges of `Gpos` and whose negative edges `E⁻` are the edges of `Gneg`, with
`m = |E⁺|` and `n = |E⁻|`. It is an injection `f : V → {0, 1, …, m + ⌈(n + 1)/2⌉}` such that
`{f(u) + f(v) : uv ∈ E⁻} = {1, …, n}` and `{|f(u) - f(v)| : uv ∈ E⁺} = {1, …, m}`. -/
def IsAddGracefulLabeling (Gpos Gneg : SimpleGraph V) [DecidableRel Gpos.Adj]
    [DecidableRel Gneg.Adj] (f : V → ℕ) : Prop :=
  Function.Injective f ∧
  (∀ v, f v ≤ Gpos.edgeFinset.card + ceilHalf Gneg.edgeFinset.card) ∧
  {x | ∃ u v, Gneg.Adj u v ∧ f u + f v = x} = Set.Icc 1 Gneg.edgeFinset.card ∧
  {x | ∃ u v, Gpos.Adj u v ∧ absDiff (f u) (f v) = x} = Set.Icc 1 Gpos.edgeFinset.card

/-- **Definition 1.9.** An additively graceful signed graph is one that has an additively
graceful labeling. The signed graph here has positive edges `Gpos` and negative edges `Gneg`.
The all-positive signed graph on `G` is `(G, ⊥)` (see `allPositive_spec`). -/
def IsAddGraceful (Gpos Gneg : SimpleGraph V) [DecidableRel Gpos.Adj]
    [DecidableRel Gneg.Adj] : Prop :=
  ∃ f, IsAddGracefulLabeling Gpos Gneg f

end Finite

/-- `(G, ⊥)` is a signed graph (positive and negative edge sets are disjoint) whose underlying graph
is `G` and which has no negative edge: it is the all-positive signed graph on `G`. -/
theorem allPositive_spec (G : SimpleGraph V) : Disjoint G ⊥ ∧ G ⊔ ⊥ = G := by
  constructor <;> simp

/-- **Definition 1.15.** The gracefulness `grac G`: the smallest positive integer `k` such that
the vertices can be labeled with distinct elements of `{0, 1, …, k}` so that distinct edges
receive distinct labels. The paper defines it for graphs without isolated vertices; the graph `G`
below has none (`G_no_isolated`). -/
noncomputable def grac (G : SimpleGraph V) : ℕ :=
  sInf {k | 0 < k ∧ ∃ f, IsDistinctLabeling G k f}

/-- `{1, 2, …, r} ⊆ f*(E)`: each `i` with `1 ≤ i ≤ r` is the label `|f(u) - f(v)|` of an edge. -/
def CoversUpTo (G : SimpleGraph V) (f : V → ℕ) (r : ℕ) : Prop :=
  ∀ i, 1 ≤ i → i ≤ r → ∃ u v, G.Adj u v ∧ absDiff (f u) (f v) = i

/-- **Definition 1.16.** `r(f)`: the largest integer `r` with `{1, 2, …, r} ⊆ f*(E)`. -/
noncomputable def rOf (G : SimpleGraph V) (f : V → ℕ) : ℕ :=
  sSup {r | CoversUpTo G f r}

/-- **Definition 1.16.** `ecg G = m(G) = max_f r(f)`. Here `f : V → ℕ ∪ {0}` ranges over vertex
labelings (injective, as in the paper's convention on p. 30) whose induced edge labeling `f*` is
injective. -/
noncomputable def ecg (G : SimpleGraph V) : ℕ :=
  sSup {x | ∃ f : V → ℕ, (Function.Injective f ∧ EdgeLabelsDistinct G f) ∧ rOf G f = x}

/-! ## General facts -/

/-- The induced label `|f(u) - f(v)|` of an edge given as an unordered pair. -/
def symLabel (f : V → ℕ) : Sym2 V → ℕ :=
  Sym2.lift ⟨fun u v => absDiff (f u) (f v), fun u v => absDiff_comm (f u) (f v)⟩

theorem symLabel_mk (f : V → ℕ) (u v : V) : symLabel f s(u, v) = absDiff (f u) (f v) :=
  Sym2.lift_mk _ u v

/-- If `{1, …, r} ⊆ f*(E)` then `r ≤ q`: at most `q` distinct labels occur on `q` edges. This is
the bound `r(f) ≤ q` that Definition 1.16 relies on. -/
theorem coversUpTo_le_card [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {f : V → ℕ} {r : ℕ} (h : CoversUpTo G f r) : r ≤ G.edgeFinset.card := by
  have hsub : Finset.Icc 1 r ⊆ G.edgeFinset.image (symLabel f) := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    obtain ⟨u, v, huv, hlab⟩ := h i hi.1 hi.2
    rw [Finset.mem_image]
    exact ⟨s(u, v), by simpa using huv, (symLabel_mk f u v).trans hlab⟩
  have h1 := Finset.card_le_card hsub
  have h2 : (G.edgeFinset.image (symLabel f)).card ≤ G.edgeFinset.card := Finset.card_image_le
  rw [Nat.card_Icc] at h1
  omega

/-- `r(f) ≤ q` for every labeling `f`. -/
theorem rOf_le_card [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (f : V → ℕ) : rOf G f ≤ G.edgeFinset.card :=
  csSup_le ⟨0, fun i h1 h2 => by omega⟩ (fun _ hr => coversUpTo_le_card hr)

/-- A set of edge labels equals `{1, …, n}` when all labels lie in `[1, n]` and every value in
`[1, n]` occurs. -/
theorem setOf_eq_Icc {R : V → V → Prop} {g : V → V → ℕ} {n : ℕ}
    (h1 : ∀ u v, R u v → 1 ≤ g u v ∧ g u v ≤ n)
    (h2 : ∀ x ≤ n, 1 ≤ x → ∃ u v, R u v ∧ g u v = x) :
    {x | ∃ u v, R u v ∧ g u v = x} = Set.Icc 1 n := by
  ext x
  constructor
  · rintro ⟨u, v, h, rfl⟩
    exact h1 u v h
  · rintro ⟨hx1, hx2⟩
    exact h2 x hx2 hx1

/-! ## The graph `G = K̄₂ + (K₂ ∪ K₂)` -/

/-- Generating relation of `G`: the `8` pairs from `{0, 1}` to `{2, 3, 4, 5}`, and the pairs
`(2, 3)` and `(4, 5)`. `SimpleGraph.fromRel` makes it symmetric. -/
abbrev joinRel (u v : Fin 6) : Prop :=
  (u.val < 2 ∧ 2 ≤ v.val) ∨ (u.val = 2 ∧ v.val = 3) ∨ (u.val = 4 ∧ v.val = 5)

/-- The graph `G = K̄₂ + (K₂ ∪ K₂)` of Theorem 3.2, on the vertex set `Fin 6`. Here `G₁ = K̄₂`
(two vertices, no edge) is `{0, 1}`, and `G₂ = K₂ ∪ K₂` is `{2, 3, 4, 5}` with the two edges `23`
and `45`. The join `G₁ + G₂` keeps these and adds every edge between `{0, 1}` and `{2, 3, 4, 5}`.
`G_adj_iff` states the adjacency relation in this form. -/
def G : SimpleGraph (Fin 6) := SimpleGraph.fromRel joinRel

instance : DecidableRel G.Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.fromRel joinRel).Adj)

/-- Adjacency in `G = K̄₂ + (K₂ ∪ K₂)`: exactly one endpoint lies in `G₁ = {0, 1}` (an edge of the
join), or the edge is `{2, 3}` or `{4, 5}` (an edge of `G₂ = K₂ ∪ K₂`). `G₁ = K̄₂` has no edge. -/
theorem G_adj_iff (u v : Fin 6) : G.Adj u v ↔
    (u.val < 2 ∧ 2 ≤ v.val) ∨ (2 ≤ u.val ∧ v.val < 2) ∨ s(u, v) = s(2, 3) ∨ s(u, v) = s(4, 5) := by
  revert u v; decide

/-- `G` has `q = 10` edges. -/
theorem G_card_edges : G.edgeFinset.card = 10 := by decide

/-- `G` has no isolated vertex. -/
theorem G_no_isolated : ∀ v, ∃ w, G.Adj v w := by decide

/-- `G` is connected. -/
theorem G_connected : G.Connected := by
  have h2 : G.Reachable 0 2 := Adj.reachable (by decide)
  have h3 : G.Reachable 0 3 := Adj.reachable (by decide)
  have h4 : G.Reachable 0 4 := Adj.reachable (by decide)
  have h5 : G.Reachable 0 5 := Adj.reachable (by decide)
  have h1 : G.Reachable 0 1 := h2.trans (Adj.reachable (by decide))
  have h : ∀ w, G.Reachable 0 w := by
    intro w
    fin_cases w
    exacts [Reachable.refl _, h1, h2, h3, h4, h5]
  first
    | exact connected_iff_exists_forall_reachable.2 ⟨0, h⟩
    | exact ⟨fun u v => (h u).symm.trans (h v)⟩

/-! ## The labeling of Figure 3(a) -/

/-- The labeling `f₀` of Figure 3(a): `11` and `0` on the two vertices of `K̄₂`, `2` and `6` on
one copy of `K₂`, and `1` and `8` on the other. -/
def f₀ : Fin 6 → ℕ := ![11, 0, 2, 6, 1, 8]

theorem f₀_injective : Function.Injective f₀ := by decide

theorem f₀_le : ∀ v, f₀ v ≤ 11 := by decide

theorem f₀_distinct : EdgeLabelsDistinct G f₀ := by
  unfold EdgeLabelsDistinct; decide

/-- Every edge label of `f₀` lies in `[1, 10]`. -/
theorem f₀_labels : ∀ u v, G.Adj u v → 1 ≤ absDiff (f₀ u) (f₀ v) ∧ absDiff (f₀ u) (f₀ v) ≤ 10 := by
  decide

/-- Every value in `[1, 10]` is an edge label of `f₀`. -/
theorem f₀_surj : ∀ x ≤ 10, 1 ≤ x → ∃ u v, G.Adj u v ∧ absDiff (f₀ u) (f₀ v) = x := by
  decide

/-- No edge gets the label `11` under `f₀`. -/
theorem f₀_no11 : ∀ u v, G.Adj u v → absDiff (f₀ u) (f₀ v) ≠ 11 := by decide

theorem f₀_covers : CoversUpTo G f₀ 10 := fun i h1 h2 => f₀_surj i h2 h1

/-- `(⊥ : SimpleGraph (Fin 6))` has no edge, so the all-positive signed graph `(G, ⊥)` has
`n = 0` and `m = q = 10`. -/
theorem bot_card_edges : (⊥ : SimpleGraph (Fin 6)).edgeFinset.card = 0 := by simp

/-- **Theorem 3.2, second part.** As an all-positive signed graph, `G` is additively graceful.
The labeling is `f₀` (Figure 3(a)), which uses the label `11 = m + ⌈(0 + 1)/2⌉`. -/
theorem G_addGraceful : IsAddGraceful G ⊥ := by
  refine ⟨f₀, f₀_injective, ?_, ?_, ?_⟩
  · rw [G_card_edges]
    decide
  · exact setOf_eq_Icc (by decide) (by decide)
  · rw [G_card_edges]
    exact setOf_eq_Icc f₀_labels f₀_surj

/-! ## Exhaustive search: `G` has no graceful labeling -/

/-- `fresh x l = true` iff `x` does not occur in the list `l`. -/
def fresh (x : ℕ) : List ℕ → Bool
  | [] => true
  | y :: l => if x = y then false else fresh x l

theorem fresh_cons {x y : ℕ} {l : List ℕ} (h : x ≠ y) (hl : fresh x l = true) :
    fresh x (y :: l) = true := by
  show (if x = y then false else fresh x l) = true
  rw [if_neg h]
  exact hl

/-- `forallBelow n p = true` iff `p k = true` for all `k < n` (see `forallBelow_spec`). -/
def forallBelow : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, p => p n && forallBelow n p

theorem band_elim {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  revert h; cases a <;> cases b <;> decide

theorem band_intro {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  subst ha; subst hb; rfl

theorem bor_elim {a b : Bool} (h : (!a || b) = true) (ha : a = true) : b = true := by
  subst ha; exact h

theorem bnot_elim {a : Bool} (h : (!a) = true) (ha : a = true) : False := by
  subst ha; exact absurd h (by decide)

theorem forallBelow_spec (p : ℕ → Bool) : ∀ n, forallBelow n p = true → ∀ k < n, p k = true
  | 0, _, k, hk => absurd hk (by omega)
  | n + 1, h, k, hk => by
    obtain ⟨hpn, hrest⟩ := band_elim (show (p n && forallBelow n p) = true from h)
    by_cases hkn : k = n
    · rw [hkn]; exact hpn
    · exact forallBelow_spec p n hrest k (by omega)

/-! The search assigns labels `x₀, x₂, x₃, x₁, x₄, x₅` (labels of the vertices `0, 2, 3, 1, 4, 5`)
in this order. After each assignment it checks that the new vertex label is new and that the
labels of the new edges are new: `ok2`, `ok3`, `ok1`, `ok4`, `ok5`. Together these cover the
`15` vertex pairs and the `45` pairs of distinct edges among the `10` edges
`02, 03, 23, 12, 13, 04, 14, 05, 15, 45`. -/

/-- Vertex `2` gets a label different from vertex `0`. -/
def ok2 (x₀ x₂ : ℕ) : Bool := fresh x₂ [x₀]

/-- Vertex `3`: new label; edges `03`, `23` get new labels. -/
def ok3 (x₀ x₂ x₃ : ℕ) : Bool :=
  fresh x₃ [x₀, x₂] && fresh (absDiff x₀ x₃) [absDiff x₀ x₂] &&
    fresh (absDiff x₂ x₃) [absDiff x₀ x₃, absDiff x₀ x₂]

/-- Vertex `1`: new label; edges `12`, `13` get new labels. -/
def ok1 (x₀ x₂ x₃ x₁ : ℕ) : Bool :=
  fresh x₁ [x₀, x₂, x₃] &&
    fresh (absDiff x₁ x₂) [absDiff x₂ x₃, absDiff x₀ x₃, absDiff x₀ x₂] &&
    fresh (absDiff x₁ x₃) [absDiff x₁ x₂, absDiff x₂ x₃, absDiff x₀ x₃, absDiff x₀ x₂]

/-- Vertex `4`: new label; edges `04`, `14` get new labels. -/
def ok4 (x₀ x₂ x₃ x₁ x₄ : ℕ) : Bool :=
  fresh x₄ [x₀, x₂, x₃, x₁] &&
    fresh (absDiff x₀ x₄) [absDiff x₁ x₃, absDiff x₁ x₂, absDiff x₂ x₃, absDiff x₀ x₃,
      absDiff x₀ x₂] &&
    fresh (absDiff x₁ x₄) [absDiff x₀ x₄, absDiff x₁ x₃, absDiff x₁ x₂, absDiff x₂ x₃,
      absDiff x₀ x₃, absDiff x₀ x₂]

/-- Vertex `5`: new label; edges `05`, `15`, `45` get new labels. -/
def ok5 (x₀ x₂ x₃ x₁ x₄ x₅ : ℕ) : Bool :=
  fresh x₅ [x₀, x₂, x₃, x₁, x₄] &&
    fresh (absDiff x₀ x₅) [absDiff x₁ x₄, absDiff x₀ x₄, absDiff x₁ x₃, absDiff x₁ x₂,
      absDiff x₂ x₃, absDiff x₀ x₃, absDiff x₀ x₂] &&
    fresh (absDiff x₁ x₅) [absDiff x₀ x₅, absDiff x₁ x₄, absDiff x₀ x₄, absDiff x₁ x₃,
      absDiff x₁ x₂, absDiff x₂ x₃, absDiff x₀ x₃, absDiff x₀ x₂] &&
    fresh (absDiff x₄ x₅) [absDiff x₁ x₅, absDiff x₀ x₅, absDiff x₁ x₄, absDiff x₀ x₄,
      absDiff x₁ x₃, absDiff x₁ x₂, absDiff x₂ x₃, absDiff x₀ x₃, absDiff x₀ x₂]

/-- `search = true` iff no choice of labels in `{0, …, 10}` passes all the checks. -/
def search : Bool :=
  forallBelow 11 fun x₀ =>
  forallBelow 11 fun x₂ => !(ok2 x₀ x₂) ||
  forallBelow 11 fun x₃ => !(ok3 x₀ x₂ x₃) ||
  forallBelow 11 fun x₁ => !(ok1 x₀ x₂ x₃ x₁) ||
  forallBelow 11 fun x₄ => !(ok4 x₀ x₂ x₃ x₁ x₄) ||
  forallBelow 11 fun x₅ => !(ok5 x₀ x₂ x₃ x₁ x₄ x₅)

/-- The search finds no labeling. Checked by evaluation in Lean's kernel (`decide +kernel`). -/
theorem search_eq : search = true := by decide +kernel

/-- Soundness of `search`: labels below `11` that pass all checks would contradict
`search = true`. -/
theorem search_sound (x₀ x₁ x₂ x₃ x₄ x₅ : ℕ) (h₀ : x₀ < 11) (h₁ : x₁ < 11) (h₂ : x₂ < 11)
    (h₃ : x₃ < 11) (h₄ : x₄ < 11) (h₅ : x₅ < 11) (k2 : ok2 x₀ x₂ = true)
    (k3 : ok3 x₀ x₂ x₃ = true) (k1 : ok1 x₀ x₂ x₃ x₁ = true) (k4 : ok4 x₀ x₂ x₃ x₁ x₄ = true)
    (k5 : ok5 x₀ x₂ x₃ x₁ x₄ x₅ = true) (hs : search = true) : False := by
  have s0 := forallBelow_spec _ 11 hs x₀ h₀
  have s2 := bor_elim (forallBelow_spec _ 11 s0 x₂ h₂) k2
  have s3 := bor_elim (forallBelow_spec _ 11 s2 x₃ h₃) k3
  have s1 := bor_elim (forallBelow_spec _ 11 s3 x₁ h₁) k1
  have s4 := bor_elim (forallBelow_spec _ 11 s1 x₄ h₄) k4
  exact bnot_elim (forallBelow_spec _ 11 s4 x₅ h₅) k5

/-- **Theorem 3.2, first part.** `G = K̄₂ + (K₂ ∪ K₂)` is not graceful. -/
theorem G_not_graceful : ¬ IsGraceful G := by
  rintro ⟨f, hinj, hle, hdist⟩
  have hq : G.edgeFinset.card = 10 := G_card_edges
  have hlt : ∀ i, f i < 11 := fun i => by have := hle i; omega
  have hv : ∀ i j : Fin 6, i ≠ j → f i ≠ f j := fun i j h => hinj.ne h
  have hE : ∀ i j k l : Fin 6, G.Adj i j → G.Adj k l → s(i, j) ≠ s(k, l) →
      absDiff (f i) (f j) ≠ absDiff (f k) (f l) :=
    fun i j k l h1 h2 h3 h4 => h3 (hdist i j k l h1 h2 h4)
  apply search_sound (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (hlt 0) (hlt 1) (hlt 2) (hlt 3)
    (hlt 4) (hlt 5) ?_ ?_ ?_ ?_ ?_ search_eq
  all_goals first | unfold ok2 | unfold ok3 | unfold ok1 | unfold ok4 | unfold ok5
  all_goals repeat' (first | rfl | apply band_intro | apply fresh_cons)
  all_goals first
    | exact hv _ _ (by decide)
    | exact hE _ _ _ _ (by decide) (by decide) (by decide)

/-- **Theorem 3.2.** `K̄₂ + (K₂ ∪ K₂)` is not graceful, but as an all-positive signed graph it is
additively graceful. -/
theorem theorem_3_2 : ¬ IsGraceful G ∧ IsAddGraceful G ⊥ :=
  ⟨G_not_graceful, G_addGraceful⟩

/-! ## Gracefulness and edge consecutive gracefulness of `G` -/

/-- **Corollary 3.3.** The gracefulness of `K̄₂ + (K₂ ∪ K₂)` is `11`. -/
theorem corollary_3_3 : grac G = 11 := by
  have h11 : 11 ∈ {k | 0 < k ∧ ∃ f, IsDistinctLabeling G k f} :=
    ⟨by norm_num, f₀, f₀_injective, f₀_le, f₀_distinct⟩
  unfold grac
  apply le_antisymm (csInf_le (OrderBot.bddBelow _) h11)
  apply le_csInf ⟨11, h11⟩
  rintro k ⟨-, f, hf⟩
  by_contra hk
  apply G_not_graceful
  refine ⟨f, hf.1, fun v => ?_, hf.2.2⟩
  have := hf.2.1 v
  rw [G_card_edges]
  omega

/-- `r(f₀) = 10`. -/
theorem rOf_f₀ : rOf G f₀ = 10 := by
  apply le_antisymm
  · exact (rOf_le_card f₀).trans G_card_edges.le
  · exact le_csSup ⟨G.edgeFinset.card, fun r hr => coversUpTo_le_card hr⟩ f₀_covers

/-- `ecg G = 10 = q`: the labeling `f₀` reaches `r(f₀) = 10`, and `r(f) ≤ q = 10` for all `f`. -/
theorem ecg_G : ecg G = 10 := by
  have hb : ∀ x ∈ {x | ∃ f : Fin 6 → ℕ, (Function.Injective f ∧ EdgeLabelsDistinct G f) ∧
      rOf G f = x}, x ≤ 10 := by
    rintro x ⟨f, -, rfl⟩
    exact (rOf_le_card f).trans G_card_edges.le
  have hm : 10 ∈ {x | ∃ f : Fin 6 → ℕ, (Function.Injective f ∧ EdgeLabelsDistinct G f) ∧
      rOf G f = x} := ⟨f₀, ⟨f₀_injective, f₀_distinct⟩, rOf_f₀⟩
  unfold ecg
  exact le_antisymm (csSup_le ⟨10, hm⟩ hb) (le_csSup ⟨10, hb⟩ hm)

/-! ## The four open problems -/

/-- Problem 1.17 for `G`: `f₀` realizes `grac G` (it is injective into `{0, …, grac G}` with
distinct edge labels) and takes the value `grac G`, but no edge is labeled `grac G`. -/
theorem problem_1_17_G : IsDistinctLabeling G (grac G) f₀ ∧ (∃ v, f₀ v = grac G) ∧
    ¬ ∃ u v, G.Adj u v ∧ absDiff (f₀ u) (f₀ v) = grac G := by
  rw [corollary_3_3]
  exact ⟨⟨f₀_injective, f₀_le, f₀_distinct⟩, ⟨0, rfl⟩, fun ⟨u, v, h, hl⟩ => f₀_no11 u v h hl⟩

/-- **Problem 1.17, answered no.** It is not true that in every labeling realizing `grac H`
some edge is labeled `grac H`, not even for finite connected graphs without isolated vertices. -/
theorem problem_1_17 : ¬ ∀ (V : Type) [Fintype V] (H : SimpleGraph V), H.Connected →
    (∀ v, ∃ w, H.Adj v w) → ∀ f : V → ℕ, IsDistinctLabeling H (grac H) f →
    ∃ u v, H.Adj u v ∧ absDiff (f u) (f v) = grac H := by
  intro h
  exact problem_1_17_G.2.2 (h (Fin 6) G G_connected G_no_isolated f₀ problem_1_17_G.1)

/-- **Problem 1.18, answered no.** `ecg H = q` does not imply that `H` is graceful, not even for
finite connected graphs. -/
theorem problem_1_18 : ¬ ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj], H.Connected → ecg H = H.edgeFinset.card → IsGraceful H := by
  intro h
  exact G_not_graceful (h (Fin 6) G G_connected (by rw [ecg_G, G_card_edges]))

/-- For `G`: `grac(G) - q = 1` while `q - ecg(G) = 0`. -/
theorem problem_1_19_G : (grac G : ℤ) - G.edgeFinset.card = 1 ∧
    (G.edgeFinset.card : ℤ) - ecg G = 0 := by
  rw [corollary_3_3, ecg_G, G_card_edges]
  norm_num

/-- **Problem 1.19, answered no.** `grac(H) - q = q - ecg(H)` fails for some finite connected
graph without isolated vertices. -/
theorem problem_1_19 : ¬ ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj], H.Connected → (∀ v, ∃ w, H.Adj v w) →
    (grac H : ℤ) - H.edgeFinset.card = (H.edgeFinset.card : ℤ) - ecg H := by
  intro h
  have := h (Fin 6) G G_connected G_no_isolated
  rw [problem_1_19_G.1, problem_1_19_G.2] at this
  norm_num at this

/-- **Problem 1.21, answered no.** An additively graceful all-positive signed graph `(H, ⊥)`
need not be graceful as a graph, not even when `H` is finite and connected. -/
theorem problem_1_21 : ¬ ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj], H.Connected → IsAddGraceful H ⊥ → IsGraceful H := by
  intro h
  exact G_not_graceful (h (Fin 6) G G_connected G_addGraceful)

end FORM20960
