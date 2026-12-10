/-
  Block Stanley Decompositions II (Murdock & Murdock, Bull. Iranian Math. Soc. 45, 2019):
  Complete Formal Resolution of the Section 11 Subprimeness Open Problems (p. 44).

  Main Results (standalone Lean 4, Init-only, zero external imports):
  1. Theorem 1 (`pi_pi_organized_always_subprime_reorderable`):
     For every dimension n >= 1, every monomial ideal I = <x^{m^1}, ..., x^{m^r}>
     (lower set L = N^n \ <G>), and every permutation pi of {1, ..., n},
     the (pi, pi)-organized block decomposition D of L always has an acyclic
     intersection graph Gamma(D) and always admits a subprime re-ordering
     (satisfying all three equivalent Soleyman-Jahan conditions of Theorem 11.1).
     Proved via the Master Lemma: for distinct blocks B^u, B^v in D,
       a^u <= b^v  ==>  Phi_pi(B^u) >_lex Phi_pi(B^v),
     where Phi_pi(B) = (b_{pi_1}, a_{pi_1}, ..., b_{pi_n}, a_{pi_n}).

  2. Theorem 2 (`dim3_pi_sigma_organized_always_subprime_reorderable`):
     For n = 3, every monomial ideal I in K[x_1, x_2, x_3], and every pair of
     permutations pi, sigma of {1, 2, 3} (even with pi != sigma),
     the (pi, sigma)-organized block decomposition D of L always has an acyclic
     intersection graph Gamma(D) and always admits a subprime re-ordering.
     Proved via the Zero First Coordinate Lemma (for all n and all pi, sigma)
     combined with an elementary 2D disjoint-block acyclicity theorem.
-/

namespace BlockStanley

/-- Bijectivity defined in Init-only Lean 4. -/
def Bijective {α β : Type} (f : α -> β) : Prop :=
  (∀ {x y : α}, f x = f y -> x = y) ∧ (∀ y : β, ∃ x : α, f x = y)

/-! ### 1. Extended Natural Numbers N* = N U {inf} -/

inductive NatExt where
  | fin (k : Nat)
  | inf
  deriving DecidableEq, Repr

namespace NatExt

def le : NatExt -> NatExt -> Prop
  | fin a, fin b => a <= b
  | _, inf => True
  | inf, fin _ => False

def lt : NatExt -> NatExt -> Prop
  | fin a, fin b => a < b
  | fin _, inf => True
  | inf, _ => False

instance : LE NatExt := ⟨NatExt.le⟩
instance : LT NatExt := ⟨NatExt.lt⟩

theorem le_refl (x : NatExt) : x <= x := by
  cases x with
  | fin k => exact Nat.le_refl k
  | inf => trivial

theorem le_trans {x y z : NatExt} (h1 : x <= y) (h2 : y <= z) : x <= z := by
  match x, y, z with
  | fin _, fin _, fin _ => exact Nat.le_trans h1 h2
  | fin _, _, inf => trivial
  | inf, _, inf => trivial
  | fin _, inf, fin _ => exact False.elim h2
  | inf, fin _, fin _ => exact False.elim h1
  | inf, inf, fin _ => exact False.elim h2

theorem le_antisymm {x y : NatExt} (h1 : x <= y) (h2 : y <= x) : x = y := by
  match x, y with
  | fin _, fin _ => exact congrArg fin (Nat.le_antisymm h1 h2)
  | fin _, inf => exact False.elim h2
  | inf, fin _ => exact False.elim h1
  | inf, inf => rfl

theorem lt_irrefl (x : NatExt) : ¬ (x < x) := by
  cases x with
  | fin k => exact Nat.lt_irrefl k
  | inf => intro h; exact h

theorem lt_trans {x y z : NatExt} (h1 : x < y) (h2 : y < z) : x < z := by
  match x, y, z with
  | fin _, fin _, fin _ => exact Nat.lt_trans h1 h2
  | fin _, fin _, inf => trivial
  | fin _, inf, _ => exact False.elim h2
  | inf, _, _ => exact False.elim h1

theorem lt_of_lt_of_le {x y z : NatExt} (h1 : x < y) (h2 : y <= z) : x < z := by
  match x, y, z with
  | fin _, fin _, fin _ => exact Nat.lt_of_lt_of_le h1 h2
  | fin _, fin _, inf => trivial
  | fin _, inf, fin _ => exact False.elim h2
  | fin _, inf, inf => trivial
  | inf, _, _ => exact False.elim h1

theorem lt_of_le_of_lt {x y z : NatExt} (h1 : x <= y) (h2 : y < z) : x < z := by
  match x, y, z with
  | fin _, fin _, fin _ => exact Nat.lt_of_le_of_lt h1 h2
  | fin _, fin _, inf => trivial
  | fin _, inf, _ => exact False.elim h2
  | inf, fin _, _ => exact False.elim h1
  | inf, inf, _ => exact False.elim h2

theorem le_of_lt {x y : NatExt} (h : x < y) : x <= y := by
  cases x <;> cases y
  · exact Nat.le_of_lt h
  · trivial
  · exact False.elim h
  · exact False.elim h

theorem lt_or_gt_of_ne {x y : NatExt} (h : x ≠ y) : x < y ∨ y < x := by
  cases x with
  | fin a =>
    cases y with
    | fin b =>
      have hab : a ≠ b := fun heq => h (congrArg fin heq)
      rcases Nat.lt_or_gt_of_ne hab with hlt | hgt
      · exact Or.inl hlt
      · exact Or.inr hgt
    | inf => exact Or.inl trivial
  | inf =>
    cases y with
    | fin b => exact Or.inr trivial
    | inf => exact False.elim (h rfl)

theorem not_le_iff_gt {x y : NatExt} : ¬ (x <= y) ↔ y < x := by
  cases x <;> cases y
  · exact Nat.not_le
  · constructor
    · intro h; exact False.elim (h trivial)
    · intro h; exact False.elim h
  · constructor
    · intro _; trivial
    · intro _ h; exact h
  · constructor
    · intro h; exact False.elim (h trivial)
    · intro h; exact False.elim h

theorem succ_le_of_lt {a : Nat} {y : NatExt} (h : fin a < y) : fin (a + 1) <= y := by
  cases y with
  | fin b => exact h
  | inf => trivial

theorem fin_of_lt {x y : NatExt} (h : x < y) : ∃ t : Nat, x = fin t := by
  cases x with
  | fin t => exact ⟨t, rfl⟩
  | inf => exact False.elim (by cases y <;> exact h)

theorem max_le {a b : Nat} {y : NatExt} (h1 : fin a <= y) (h2 : fin b <= y) :
    fin (max a b) <= y := by
  cases y with
  | fin k => exact Nat.max_le.mpr ⟨h1, h2⟩
  | inf => trivial

end NatExt

/-! ### 2. Points, Blocks, Upper/Lower Sets, OAF, Gamma, and Subprimeness -/

abbrev Point (n : Nat) := Fin n -> Nat

def divides {n : Nat} (a b : Point n) : Prop :=
  ∀ i : Fin n, a i <= b i

def strictDivides {n : Nat} (a b : Point n) : Prop :=
  divides a b ∧ a ≠ b

def dividesExt {n : Nat} (a : Point n) (b : Fin n -> NatExt) : Prop :=
  ∀ i : Fin n, NatExt.fin (a i) <= b i

structure Block (n : Nat) where
  a : Point n
  b : Fin n -> NatExt
  valid : ∀ i : Fin n, NatExt.fin (a i) <= b i

def Block.mem {n : Nat} (B : Block n) (p : Point n) : Prop :=
  ∀ i : Fin n, B.a i <= p i ∧ NatExt.fin (p i) <= B.b i

theorem Block.inner_mem {n : Nat} (B : Block n) : B.mem B.a :=
  fun i => ⟨Nat.le_refl _, B.valid i⟩

def inUpper {n : Nat} (G : List (Point n)) (p : Point n) : Prop :=
  ∃ m, m ∈ G ∧ divides m p

def inLower {n : Nat} (G : List (Point n)) (p : Point n) : Prop :=
  ¬ inUpper G p

theorem inUpper_mono {n : Nat} {G : List (Point n)} {p q : Point n}
    (hp : inUpper G p) (hd : divides p q) : inUpper G q := by
  rcases hp with ⟨m, hm, hmp⟩
  exact ⟨m, hm, fun i => Nat.le_trans (hmp i) (hd i)⟩

theorem inLower_anti {n : Nat} {G : List (Point n)} {p q : Point n}
    (hq : inLower G q) (hd : divides p q) : inLower G p :=
  fun hp => hq (inUpper_mono hp hd)

/-- Lemma 3.2 of Murdock & Murdock (2019): a nonempty block B intersects U = <G>
    if and only if some generator m in G divides its outer corner b. -/
theorem lemma_3_2 {n : Nat} (G : List (Point n)) (B : Block n) :
    (∃ p, B.mem p ∧ inUpper G p) ↔ (∃ m, m ∈ G ∧ dividesExt m B.b) := by
  constructor
  · rintro ⟨p, hp, m, hm, hmp⟩
    exact ⟨m, hm, fun i => NatExt.le_trans (show NatExt.fin (m i) <= NatExt.fin (p i) from hmp i) (hp i).2⟩
  · rintro ⟨m, hm, hmb⟩
    refine ⟨fun i => max (B.a i) (m i), ?_, m, hm, fun i => Nat.le_max_right _ _⟩
    intro i
    exact ⟨Nat.le_max_left _ _, NatExt.max_le (B.valid i) (hmb i)⟩

/-- Outer adjacent face OAF^i(B), equation (3.9). -/
def OAF {n : Nat} (B : Block n) (i : Fin n) (p : Point n) : Prop :=
  ∃ t : Nat, B.b i = NatExt.fin t ∧ p i = t + 1 ∧
    ∀ j : Fin n, j ≠ i -> B.a j <= p j ∧ NatExt.fin (p j) <= B.b j

/-- Outer adjacent set OAS(B), equation (11.1). -/
def OAS {n : Nat} (B : Block n) (p : Point n) : Prop :=
  ∃ i : Fin n, OAF B i p

/-- Directed graph Gamma(D) of Theorem 11.2: arrow u -> v iff OAS(B^u) intersects B^v. -/
def GammaEdge {n s : Nat} (blocks : Fin s -> Block n) (u v : Fin s) : Prop :=
  u ≠ v ∧ ∃ p : Point n, OAS (blocks u) p ∧ (blocks v).mem p

/-- If p in OAF^i(B^u) and p in B^v, then a^u <= b^v. -/
theorem gammaEdge_implies_dividesExt {n s : Nat} {blocks : Fin s -> Block n} {u v : Fin s}
    (h : GammaEdge blocks u v) : dividesExt (blocks u).a (blocks v).b := by
  rcases h with ⟨_, p, ⟨i, t, hbi, hpi, hrest⟩, hpv⟩
  intro j
  by_cases hji : j = i
  · subst hji
    have ha_le_t : (blocks u).a j <= t := by
      have hv := (blocks u).valid j
      rw [hbi] at hv
      exact hv
    have ha_le_p : (blocks u).a j <= p j := by
      rw [hpi]
      exact Nat.le_trans ha_le_t (Nat.le_succ t)
    exact NatExt.le_trans (show NatExt.fin ((blocks u).a j) <= NatExt.fin (p j) from ha_le_p) (hpv j).2
  · have ha_le_p : (blocks u).a j <= p j := (hrest j hji).1
    exact NatExt.le_trans (show NatExt.fin ((blocks u).a j) <= NatExt.fin (p j) from ha_le_p) (hpv j).2

/-- A directed cycle in a relation R on Fin s. -/
def HasCycle {s : Nat} (R : Fin s -> Fin s -> Prop) : Prop :=
  ∃ (m : Nat) (hm : 0 < m) (c : Fin m -> Fin s),
    ∀ k : Fin m, R (c k) (c ⟨(k.val + 1) % m, Nat.mod_lt _ hm⟩)

/-- All three equivalent Soleyman-Jahan conditions (Theorem 11.1) for an ordered
    block decomposition to be subprime. -/
structure IsSubprimeOrder {n s : Nat} (G : List (Point n)) (blocks : Fin s -> Block n) : Prop where
  /-- Condition 3: every prefix P^k = B^0 U ... U B^{k-1} is a lower set. -/
  prefix_lower : ∀ (k : Nat) (p q : Point n),
    (∃ j : Fin s, j.val < k ∧ (blocks j).mem q) ->
    divides p q ->
    (∃ j : Fin s, j.val < k ∧ (blocks j).mem p)
  /-- Condition 1: every suffix U^k = (B^k U ... U B^{s-1}) U U is an upper set. -/
  suffix_upper : ∀ (k : Nat) (p q : Point n),
    ((∃ j : Fin s, k <= j.val ∧ (blocks j).mem p) ∨ inUpper G p) ->
    divides p q ->
    ((∃ j : Fin s, k <= j.val ∧ (blocks j).mem q) ∨ inUpper G q)
  /-- Condition 2: for every k, OAS(B^k) is contained in U^{k+1}. -/
  oas_in_suffix : ∀ (k : Fin s) (p : Point n),
    OAS (blocks k) p ->
    ((∃ j : Fin s, k.val + 1 <= j.val ∧ (blocks j).mem p) ∨ inUpper G p)

/-- A block decomposition can be re-ordered to be subprime iff there exists a
    bijection perm : Fin s -> Fin s such that the permuted decomposition is subprime. -/
def CanBeReorderedSubprime {n s : Nat} (G : List (Point n)) (blocks : Fin s -> Block n) : Prop :=
  ∃ perm : Fin s -> Fin s,
    Bijective perm ∧ IsSubprimeOrder G (fun k => blocks (perm k))

/-- Helper: for any partition of L = N^n \ <G> into pairwise disjoint blocks,
    Condition 3 (every prefix is a lower set) implies all three Soleyman-Jahan conditions. -/
theorem isSubprimeOrder_of_prefix_lower {n s : Nat} {G : List (Point n)}
    {blocks : Fin s -> Block n}
    (hcovers : ∀ p, inLower G p -> ∃ k, (blocks k).mem p)
    (hsubset : ∀ k p, (blocks k).mem p -> inLower G p)
    (hdisj : ∀ j k p, (blocks j).mem p -> (blocks k).mem p -> j = k)
    (hpref : ∀ (k : Nat) (p q : Point n),
      (∃ j : Fin s, j.val < k ∧ (blocks j).mem q) ->
      divides p q ->
      (∃ j : Fin s, j.val < k ∧ (blocks j).mem p)) :
    IsSubprimeOrder G blocks where
  prefix_lower := hpref
  suffix_upper := by
    intro k p q hp hd
    by_cases hqU : inUpper G q
    · exact Or.inr hqU
    · obtain ⟨j, hj⟩ := hcovers q hqU
      refine Or.inl ⟨j, ?_, hj⟩
      by_cases hjk : k <= j.val
      · exact hjk
      · have hlt : j.val < k := Nat.lt_of_not_ge hjk
        obtain ⟨i, hi_lt, hi_mem⟩ := hpref k p q ⟨j, hlt, hj⟩ hd
        rcases hp with ⟨j', hj'_ge, hj'_mem⟩ | hpU
        · have heq : i = j' := hdisj i j' p hi_mem hj'_mem
          subst heq
          exact False.elim (Nat.not_lt_of_ge hj'_ge hi_lt)
        · exact False.elim (hsubset i p hi_mem hpU)
  oas_in_suffix := by
    intro k p hoas
    by_cases hpU : inUpper G p
    · exact Or.inr hpU
    · obtain ⟨j, hj⟩ := hcovers p hpU
      refine Or.inl ⟨j, ?_, hj⟩
      rcases hoas with ⟨i, t, hbi, hpi, hrest⟩
      -- Construct q = p - e_i in blocks k
      let q : Point n := fun r => if r = i then t else p r
      have hq_mem : (blocks k).mem q := by
        intro r
        by_cases hri : r = i
        · subst hri
          simp only [q, ↓reduceIte]
          have hv := (blocks k).valid r
          rw [hbi] at hv
          exact ⟨hv, by rw [hbi]; exact Nat.le_refl t⟩
        · simp only [q, hri, ↓reduceIte]
          exact hrest r hri
      have hq_div_p : divides q p := by
        intro r
        by_cases hri : r = i
        · subst hri
          simp only [q, ↓reduceIte, hpi]
          exact Nat.le_succ t
        · simp only [q, hri, ↓reduceIte]
          exact Nat.le_refl _
      by_cases hjk : k.val + 1 <= j.val
      · exact hjk
      · have hj_le : j.val <= k.val := Nat.le_of_lt_succ (Nat.lt_of_not_ge hjk)
        by_cases hjeq : j = k
        · subst hjeq
          have hpi_le : NatExt.fin (p i) <= (blocks j).b i := (hj i).2
          rw [hbi, hpi] at hpi_le
          exact False.elim (Nat.not_succ_le_self t hpi_le)
        · have hj_lt : j.val < k.val := Nat.lt_of_le_of_ne hj_le (fun h => hjeq (Fin.ext h))
          obtain ⟨w, hw_lt, hw_mem⟩ := hpref k.val q p ⟨j, hj_lt, hj⟩ hq_div_p
          have hwk : w = k := hdisj w k q hw_mem hq_mem
          subst hwk
          exact False.elim (Nat.lt_irrefl _ hw_lt)

/-! ### 3. Lexicographic Order and (pi, sigma)-Organized Decompositions -/

/-- Lexicographic order <_{sigma} on N^n (Section 8). -/
def lexLt {n : Nat} (sigma : Fin n -> Fin n) (a b : Point n) : Prop :=
  ∃ r : Fin n,
    (∀ q : Fin n, q.val < r.val -> a (sigma q) = b (sigma q)) ∧
    a (sigma r) < b (sigma r)

theorem lexLt_irrefl {n : Nat} (sigma : Fin n -> Fin n) (a : Point n) :
    ¬ lexLt sigma a a := by
  rintro ⟨r, _, hlt⟩
  exact Nat.lt_irrefl _ hlt

theorem lexLt_asymm {n : Nat} (sigma : Fin n -> Fin n) {a b : Point n}
    (h1 : lexLt sigma a b) (h2 : lexLt sigma b a) : False := by
  rcases h1 with ⟨r1, heq1, hlt1⟩
  rcases h2 with ⟨r2, heq2, hlt2⟩
  by_cases hlt : r1.val < r2.val
  · have h := heq2 r1 hlt
    rw [h] at hlt1
    exact Nat.lt_irrefl _ hlt1
  · by_cases hgt : r2.val < r1.val
    · have h := heq1 r2 hgt
      rw [h] at hlt2
      exact Nat.lt_irrefl _ hlt2
    · have heq : r1 = r2 := Fin.ext (Nat.le_antisymm (Nat.le_of_not_lt hgt) (Nat.le_of_not_lt hlt))
      subst heq
      exact Nat.lt_asymm hlt1 hlt2

/-- Specification of a (pi, sigma)-organized block decomposition of L = N^n \ <G>
    produced by Algorithm 10.2 (combining Sections 3, 6, 8, 9, 10). -/
structure PiSigmaOrganized (n s : Nat) (G : List (Point n))
    (pi sigma : Fin n -> Fin n) where
  pi_bij : Bijective pi
  sigma_bij : Bijective sigma
  blocks : Fin s -> Block n
  covers : ∀ p, inLower G p -> ∃ k, (blocks k).mem p
  subset_L : ∀ k p, (blocks k).mem p -> inLower G p
  disjoint : ∀ j k p, (blocks j).mem p -> (blocks k).mem p -> j = k
  /-- Section 8 & Algorithm 10.2 step 5a: a^k is the <_{sigma}-minimum of L \ P^{k-1}. -/
  lex_min : ∀ (k : Fin s) (p : Point n),
    inLower G p ->
    (∀ j : Fin s, j.val < k.val -> ¬ (blocks j).mem p) ->
    p = (blocks k).a ∨ lexLt sigma (blocks k).a p
  /-- Section 9, Algorithm 9.3 & Remark 9.5: directional pi-extension stopping condition. -/
  pi_ext : ∀ (k : Fin s) (r : Fin n) (t : Nat),
    (blocks k).b (pi r) = NatExt.fin t ->
    (∃ m, m ∈ G ∧
      (∀ q : Fin n, q.val < r.val -> NatExt.fin (m (pi q)) <= (blocks k).b (pi q)) ∧
      m (pi r) = t + 1 ∧
      (∀ q : Fin n, r.val < q.val -> m (pi q) <= (blocks k).a (pi q))) ∨
    (∃ l : Fin s, l.val < k.val ∧
      dividesExt (fun i => max ((blocks l).a i) ((blocks k).a i)) (blocks l).b ∧
      (∀ q : Fin n, q.val < r.val ->
        NatExt.fin (max ((blocks l).a (pi q)) ((blocks k).a (pi q))) <= (blocks k).b (pi q)) ∧
      max ((blocks l).a (pi r)) ((blocks k).a (pi r)) = t + 1 ∧
      (∀ q : Fin n, r.val < q.val ->
        max ((blocks l).a (pi q)) ((blocks k).a (pi q)) <= (blocks k).a (pi q)))

theorem PiSigmaOrganized.inner_lt_of_idx_lt {n s : Nat} {G : List (Point n)}
    {pi sigma : Fin n -> Fin n} (D : PiSigmaOrganized n s G pi sigma)
    {j k : Fin s} (hjk : j.val < k.val) :
    lexLt sigma (D.blocks j).a (D.blocks k).a := by
  have hmem : (D.blocks k).mem (D.blocks k).a := Block.inner_mem _
  have hL : inLower G (D.blocks k).a := D.subset_L k _ hmem
  have hnot : ∀ i : Fin s, i.val < j.val -> ¬ (D.blocks i).mem (D.blocks k).a := by
    intro i hij hi
    have hik : i = k := D.disjoint i k _ hi hmem
    subst hik
    exact Nat.lt_asymm hij hjk
  rcases D.lex_min j _ hL hnot with heq | hlt
  · have hkj : k = j := D.disjoint k j _ hmem (heq ▸ Block.inner_mem _)
    subst hkj
    exact False.elim (Nat.lt_irrefl _ hjk)
  · exact hlt

theorem PiSigmaOrganized.idx_lt_of_mem_lex_lt {n s : Nat} {G : List (Point n)}
    {pi sigma : Fin n -> Fin n} (D : PiSigmaOrganized n s G pi sigma)
    {w v : Fin s} {q : Point n}
    (hqw : (D.blocks w).mem q) (hqlt : lexLt sigma q (D.blocks v).a) :
    w.val < v.val := by
  by_cases hwv : w.val < v.val
  · exact hwv
  · have hnot : ∀ j : Fin s, j.val < v.val -> ¬ (D.blocks j).mem q := by
      intro j hjv hjq
      have hjw : j = w := D.disjoint j w q hjq hqw
      subst hjw
      exact hwv hjv
    have hqL : inLower G q := D.subset_L w q hqw
    rcases D.lex_min v q hqL hnot with heq | hlt
    · rw [heq] at hqlt
      exact False.elim (lexLt_irrefl sigma _ hqlt)
    · exact False.elim (lexLt_asymm sigma hqlt hlt)

/-! ### 4. General Finite DAG Topological Sort (Init-only) -/

/-- Pigeonhole principle on Fin s: any map f : Nat -> Fin s repeats within s steps. -/
private theorem fin_pigeonhole {s : Nat} (f : Nat -> Fin s) :
    ∃ i j : Nat, i < j ∧ f i = f j := by
  induction s with
  | zero => exact Fin.elim0 (f 0)
  | succ m ih =>
    by_cases hhit : ∃ a b : Nat, a < b ∧ f a = ⟨m, Nat.lt_succ_self m⟩ ∧ f b = ⟨m, Nat.lt_succ_self m⟩
    · rcases hhit with ⟨a, b, hab, ha, hb⟩
      exact ⟨a, b, hab, ha.trans hb.symm⟩
    · -- At most one index maps to m; find a starting offset K after it
      have hexK : ∃ K : Nat, ∀ t : Nat, (f (K + t)).val < m := by
        by_cases h1 : ∃ a : Nat, f a = ⟨m, Nat.lt_succ_self m⟩
        · rcases h1 with ⟨a, ha⟩
          refine ⟨a + 1, fun t => ?_⟩
          have hne : f (a + 1 + t) ≠ ⟨m, Nat.lt_succ_self m⟩ := by
            intro h
            exact hhit ⟨a, a + 1 + t, Nat.lt_of_lt_of_le (Nat.lt_succ_self a) (Nat.le_add_right _ _), ha, h⟩
          exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (f (a + 1 + t)).isLt) (fun h => hne (Fin.ext h))
        · refine ⟨0, fun t => ?_⟩
          have hne : f (0 + t) ≠ ⟨m, Nat.lt_succ_self m⟩ := fun h => h1 ⟨0 + t, h⟩
          exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (f (0 + t)).isLt) (fun h => hne (Fin.ext h))
      rcases hexK with ⟨K, hK⟩
      let g : Nat -> Fin m := fun t => ⟨(f (K + t)).val, hK t⟩
      rcases ih g with ⟨i, j, hij, hge⟩
      refine ⟨K + i, K + j, Nat.add_lt_add_left hij K, ?_⟩
      have hval : (g i).val = (g j).val := congrArg Fin.val hge
      exact Fin.ext hval

private def iterPred {s : Nat} (pred : Fin s -> Fin s) (start : Fin s) : Nat -> Fin s
  | 0 => start
  | k + 1 => pred (iterPred pred start k)

/-- Every acyclic relation on Fin (m + 1) has a source (no incoming edge). -/
private theorem acyclic_has_source {m : Nat} {R : Fin (m + 1) -> Fin (m + 1) -> Prop}
    (hacyc : ¬ HasCycle R) :
    ∃ v0 : Fin (m + 1), ∀ u : Fin (m + 1), ¬ R u v0 := by
  apply Classical.byContradiction
  intro hno
  have hpred : ∀ v : Fin (m + 1), ∃ u : Fin (m + 1), R u v := by
    intro v
    apply Classical.byContradiction
    intro h
    exact hno ⟨v, fun u huv => h ⟨u, huv⟩⟩
  let pred : Fin (m + 1) -> Fin (m + 1) := fun v => Classical.choose (hpred v)
  have hpred_spec : ∀ v, R (pred v) v := fun v => Classical.choose_spec (hpred v)
  let seq : Nat -> Fin (m + 1) := iterPred pred ⟨0, Nat.zero_lt_succ m⟩
  have hseq_step : ∀ k, R (seq (k + 1)) (seq k) := fun k => hpred_spec (seq k)
  rcases fin_pigeonhole seq with ⟨i, j, hij, hfeq⟩
  let len := j - i
  have hlen_pos : 0 < len := Nat.sub_pos_of_lt hij
  -- Cycle: c(k) = seq (j - k) for k = 0, ..., len - 1
  -- Edge c(k) -> c((k+1) % len): seq(j - k) -> seq(j - k - 1)
  refine hacyc ⟨len, hlen_pos, fun k => seq (j - k.val), ?_⟩
  intro k
  by_cases hlast : k.val + 1 < len
  · have hmod : (k.val + 1) % len = k.val + 1 := Nat.mod_eq_of_lt hlast
    simp only [hmod]
    have hsub : j - k.val = (j - (k.val + 1)) + 1 := by omega
    rw [hsub]
    exact hseq_step (j - (k.val + 1))
  · have hkeq : k.val + 1 = len := Nat.le_antisymm k.isLt (Nat.le_of_not_lt hlast)
    have hmod : (k.val + 1) % len = 0 := by rw [hkeq]; exact Nat.mod_self len
    simp only [hmod, Nat.sub_zero]
    have hjk : j - k.val = i + 1 := by omega
    rw [hjk, ← hfeq]
    exact hseq_step i

/-- Helper: embedding Fin m -> Fin (m + 1) skipping v0 (Init-only replacement for Fin.succAbove). -/
private def finSkip {m : Nat} (v0 : Fin (m + 1)) (i : Fin m) : Fin (m + 1) :=
  if i.val < v0.val then ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self m)⟩
  else ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

private theorem finSkip_ne {m : Nat} (v0 : Fin (m + 1)) (i : Fin m) : finSkip v0 i ≠ v0 := by
  intro heq
  have hv := congrArg Fin.val heq
  unfold finSkip at hv
  split at hv <;> simp at hv <;> omega

private theorem finSkip_inj {m : Nat} (v0 : Fin (m + 1)) {a b : Fin m}
    (h : finSkip v0 a = finSkip v0 b) : a = b := by
  have hv := congrArg Fin.val h
  unfold finSkip at hv
  split at hv <;> split at hv <;> simp at hv <;> apply Fin.ext <;> omega

private theorem finSkip_exists {m : Nat} (v0 : Fin (m + 1)) {y : Fin (m + 1)} (hy : y ≠ v0) :
    ∃ x : Fin m, finSkip v0 x = y := by
  by_cases hlt : y.val < v0.val
  · have hym : y.val < m := by omega
    refine ⟨⟨y.val, hym⟩, ?_⟩
    apply Fin.ext
    simp only [finSkip, hlt, ↓reduceIte]
  · have hygt : v0.val < y.val := by
      have hne : y.val ≠ v0.val := fun h => hy (Fin.ext h)
      omega
    have hym : y.val - 1 < m := by omega
    refine ⟨⟨y.val - 1, hym⟩, ?_⟩
    apply Fin.ext
    have hnot : ¬ (y.val - 1 < v0.val) := by omega
    simp only [finSkip, hnot, ↓reduceIte]
    omega

/-- Topological sort of any acyclic relation on Fin s: produces a bijection
    perm : Fin s -> Fin s such that R (perm i) (perm j) -> i.val < j.val. -/
theorem dag_toposort {s : Nat} {R : Fin s -> Fin s -> Prop} (hacyc : ¬ HasCycle R) :
    ∃ perm : Fin s -> Fin s,
      Bijective perm ∧ ∀ i j : Fin s, R (perm i) (perm j) -> i.val < j.val := by
  induction s with
  | zero =>
    exact ⟨id, ⟨fun h => h, fun x => ⟨x, rfl⟩⟩, fun i => Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨v0, hv0⟩ := acyclic_has_source hacyc
    let R' : Fin m -> Fin m -> Prop := fun x y => R (finSkip v0 x) (finSkip v0 y)
    have hacyc' : ¬ HasCycle R' := by
      rintro ⟨len, hlen, c, hc⟩
      exact hacyc ⟨len, hlen, fun k => finSkip v0 (c k), hc⟩
    obtain ⟨perm', ⟨hinj', hsurj'⟩, hord'⟩ := ih hacyc'
    let perm : Fin (m + 1) -> Fin (m + 1) :=
      Fin.cases v0 (fun i => finSkip v0 (perm' i))
    refine ⟨perm, ⟨?_, ?_⟩, ?_⟩
    · -- Injectivity of perm
      intro a b
      refine Fin.cases ?_ (fun a' => ?_) a
      · refine Fin.cases ?_ (fun b' => ?_) b
        · intro _; rfl
        · intro hab
          simp only [perm, Fin.cases_zero, Fin.cases_succ] at hab
          exact False.elim (finSkip_ne v0 (perm' b') hab.symm)
      · refine Fin.cases ?_ (fun b' => ?_) b
        · intro hab
          simp only [perm, Fin.cases_zero, Fin.cases_succ] at hab
          exact False.elim (finSkip_ne v0 (perm' a') hab)
        · intro hab
          simp only [perm, Fin.cases_succ] at hab
          exact congrArg Fin.succ (hinj' (finSkip_inj v0 hab))
    · -- Surjectivity of perm
      intro y
      by_cases hy : y = v0
      · exact ⟨0, by simp [perm, hy]⟩
      · obtain ⟨x, hx⟩ := finSkip_exists v0 hy
        obtain ⟨i, hi⟩ := hsurj' x
        exact ⟨i.succ, by simp [perm, hi, hx]⟩
    · -- Order preservation
      intro i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases ?_ (fun j' => ?_) j
        · intro hij
          simp only [perm, Fin.cases_zero] at hij
          exact False.elim (hv0 v0 hij)
        · intro _
          exact Nat.zero_lt_succ j'.val
      · refine Fin.cases ?_ (fun j' => ?_) j
        · intro hij
          simp only [perm, Fin.cases_zero, Fin.cases_succ] at hij
          exact False.elim (hv0 _ hij)
        · intro hij
          simp only [perm, Fin.cases_succ] at hij
          have hlt := hord' i' j' hij
          exact Nat.succ_lt_succ hlt

/-! ### 5. Theorem 1: Every (pi, pi)-Organized Decomposition Is Subprime-Reorderable -/

/-- Interleaved corner comparison Phi_pi(B1) >_lex Phi_pi(B2), where
    Phi_pi(B) = (b_{pi_0}, a_{pi_0}, ..., b_{pi_{n-1}}, a_{pi_{n-1}}). -/
def coordGt {n : Nat} (B1 B2 : Block n) (i : Fin n) : Prop :=
  B2.b i < B1.b i ∨ (B1.b i = B2.b i ∧ B2.a i < B1.a i)

def phiGt {n : Nat} (pi : Fin n -> Fin n) (B1 B2 : Block n) : Prop :=
  ∃ h : Fin n,
    (∀ r : Fin n, r.val < h.val -> B1.b (pi r) = B2.b (pi r) ∧ B1.a (pi r) = B2.a (pi r)) ∧
    coordGt B1 B2 (pi h)

theorem coordGt_irrefl {n : Nat} (B : Block n) (i : Fin n) : ¬ coordGt B B i := by
  rintro (h | ⟨_, h⟩)
  · exact NatExt.lt_irrefl _ h
  · exact Nat.lt_irrefl _ h

theorem coordGt_asymm {n : Nat} {B1 B2 : Block n} {i : Fin n}
    (h1 : coordGt B1 B2 i) (h2 : coordGt B2 B1 i) : False := by
  rcases h1 with hb1 | ⟨heq1, ha1⟩
  · rcases h2 with hb2 | ⟨heq2, _⟩
    · exact NatExt.lt_irrefl _ (NatExt.lt_trans hb1 hb2)
    · rw [heq2] at hb1; exact NatExt.lt_irrefl _ hb1
  · rcases h2 with hb2 | ⟨_, ha2⟩
    · rw [heq1] at hb2; exact NatExt.lt_irrefl _ hb2
    · exact Nat.lt_asymm ha1 ha2

theorem phiGt_irrefl {n : Nat} (pi : Fin n -> Fin n) (B : Block n) : ¬ phiGt pi B B := by
  rintro ⟨h, _, hc⟩
  exact coordGt_irrefl B (pi h) hc

theorem phiGt_trans {n : Nat} (pi : Fin n -> Fin n) {B1 B2 B3 : Block n}
    (h12 : phiGt pi B1 B2) (h23 : phiGt pi B2 B3) : phiGt pi B1 B3 := by
  rcases h12 with ⟨h1, heq1, hc1⟩
  rcases h23 with ⟨h2, heq2, hc2⟩
  by_cases hlt : h1.val < h2.val
  · refine ⟨h1, fun r hr => ?_, ?_⟩
    · have e1 := heq1 r hr
      have e2 := heq2 r (Nat.lt_trans hr hlt)
      exact ⟨e1.1.trans e2.1, e1.2.trans e2.2⟩
    · have e2 := heq2 h1 hlt
      rcases hc1 with hb | ⟨hb, ha⟩
      · exact Or.inl (by rw [← e2.1]; exact hb)
      · exact Or.inr ⟨hb.trans e2.1, by rw [← e2.2]; exact ha⟩
  · by_cases hgt : h2.val < h1.val
    · refine ⟨h2, fun r hr => ?_, ?_⟩
      · have e1 := heq1 r (Nat.lt_trans hr hgt)
        have e2 := heq2 r hr
        exact ⟨e1.1.trans e2.1, e1.2.trans e2.2⟩
      · have e1 := heq1 h2 hgt
        rcases hc2 with hb | ⟨hb, ha⟩
        · exact Or.inl (by rw [e1.1]; exact hb)
        · exact Or.inr ⟨e1.1.trans hb, by rw [e1.2]; exact ha⟩
    · have heqh : h1 = h2 := Fin.ext (Nat.le_antisymm (Nat.le_of_not_lt hgt) (Nat.le_of_not_lt hlt))
      subst heqh
      refine ⟨h1, fun r hr => ⟨(heq1 r hr).1.trans (heq2 r hr).1, (heq1 r hr).2.trans (heq2 r hr).2⟩, ?_⟩
      rcases hc1 with hb1 | ⟨heq1', ha1⟩
      · rcases hc2 with hb2 | ⟨heq2', _⟩
        · exact Or.inl (NatExt.lt_trans hb2 hb1)
        · exact Or.inl (by rw [← heq2']; exact hb1)
      · rcases hc2 with hb2 | ⟨heq2', ha2⟩
        · exact Or.inl (by rw [heq1']; exact hb2)
        · exact Or.inr ⟨heq1'.trans heq2', Nat.lt_trans ha2 ha1⟩

/-- Every distinct pair of blocks in D has a first coordinate h (under pi)
    where (b_{pi h}, a_{pi h}) differs. -/
private theorem exists_first_diff {n : Nat} (pi : Fin n -> Fin n)
    (hbij : Bijective pi) {B1 B2 : Block n} (hne : B1.a ≠ B2.a) :
    ∃ h : Fin n,
      (∀ r : Fin n, r.val < h.val -> B1.b (pi r) = B2.b (pi r) ∧ B1.a (pi r) = B2.a (pi r)) ∧
      (B1.b (pi h) ≠ B2.b (pi h) ∨ B1.a (pi h) ≠ B2.a (pi h)) := by
  have hex : ∃ k : Nat, ∃ hk : k < n,
      B1.b (pi ⟨k, hk⟩) ≠ B2.b (pi ⟨k, hk⟩) ∨ B1.a (pi ⟨k, hk⟩) ≠ B2.a (pi ⟨k, hk⟩) := by
    apply Classical.byContradiction
    intro hall
    apply hne
    funext i
    obtain ⟨r, hr⟩ := hbij.2 i
    subst hr
    apply Classical.byContradiction
    intro hne_r
    exact hall ⟨r.val, r.isLt, Or.inr hne_r⟩
  let P : Nat -> Prop := fun k =>
    ∃ hk : k < n, B1.b (pi ⟨k, hk⟩) ≠ B2.b (pi ⟨k, hk⟩) ∨ B1.a (pi ⟨k, hk⟩) ≠ B2.a (pi ⟨k, hk⟩)
  have hleast : ∀ k, P k -> ∃ h, P h ∧ ∀ r, r < h -> ¬ P r := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk
      by_cases hsmall : ∃ r, r < k ∧ P r
      · rcases hsmall with ⟨r, hrk, hPr⟩
        exact ih r hrk hPr
      · exact ⟨k, hk, fun r hrk hPr => hsmall ⟨r, hrk, hPr⟩⟩
  rcases hex with ⟨k, hk, hPk⟩
  rcases hleast k ⟨hk, hPk⟩ with ⟨h, ⟨hhn, hdiff⟩, hmin⟩
  refine ⟨⟨h, hhn⟩, ?_, hdiff⟩
  intro r hrh
  have hnotP : ¬ P r.val := hmin r.val hrh
  constructor
  · apply Classical.byContradiction
    intro hbne
    exact hnotP ⟨r.isLt, Or.inl hbne⟩
  · apply Classical.byContradiction
    intro hane
    exact hnotP ⟨r.isLt, Or.inr hane⟩

/-- Helper: if two blocks differ at some coordinate <= t, there is a first differing
    coordinate q <= t. -/
private theorem exists_first_diff_le {n : Nat} (pi : Fin n -> Fin n)
    {B1 B2 : Block n} (t : Fin n)
    (hdiff_t : B1.b (pi t) ≠ B2.b (pi t) ∨ B1.a (pi t) ≠ B2.a (pi t)) :
    ∃ q : Fin n, q.val <= t.val ∧
      (∀ r : Fin n, r.val < q.val -> B1.b (pi r) = B2.b (pi r) ∧ B1.a (pi r) = B2.a (pi r)) ∧
      (B1.b (pi q) ≠ B2.b (pi q) ∨ B1.a (pi q) ≠ B2.a (pi q)) := by
  let P : Nat -> Prop := fun k =>
    ∃ hk : k < n, B1.b (pi ⟨k, hk⟩) ≠ B2.b (pi ⟨k, hk⟩) ∨ B1.a (pi ⟨k, hk⟩) ≠ B2.a (pi ⟨k, hk⟩)
  have hleast : ∀ k, P k -> ∃ q, q <= k ∧ P q ∧ ∀ r, r < q -> ¬ P r := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk
      by_cases hsmall : ∃ r, r < k ∧ P r
      · rcases hsmall with ⟨r, hrk, hPr⟩
        rcases ih r hrk hPr with ⟨q, hqr, hPq, hmin⟩
        exact ⟨q, Nat.le_trans hqr (Nat.le_of_lt hrk), hPq, hmin⟩
      · exact ⟨k, Nat.le_refl k, hk, fun r hrk hPr => hsmall ⟨r, hrk, hPr⟩⟩
  rcases hleast t.val ⟨t.isLt, hdiff_t⟩ with ⟨q, hqt, ⟨hqn, hqdiff⟩, hmin⟩
  refine ⟨⟨q, hqn⟩, hqt, ?_, hqdiff⟩
  intro r hrq
  have hnotP : ¬ P r.val := hmin r.val hrq
  constructor
  · apply Classical.byContradiction; intro hb; exact hnotP ⟨r.isLt, Or.inl hb⟩
  · apply Classical.byContradiction; intro ha; exact hnotP ⟨r.isLt, Or.inr ha⟩

/-- Core inductive proposition for the Master Lemma:
    for all distinct u, v with a^u <= b^v and first differing coordinate h (under pi),
    we have coordGt (B^u) (B^v) (pi h). -/
private theorem master_lemma_aux {n s : Nat} {G : List (Point n)}
    {pi : Fin n -> Fin n} (D : PiSigmaOrganized n s G pi pi) :
    ∀ (hval : Nat) (hhn : hval < n) (u v : Fin s),
      u ≠ v ->
      dividesExt (D.blocks u).a (D.blocks v).b ->
      (∀ r : Fin n, r.val < hval ->
        (D.blocks u).b (pi r) = (D.blocks v).b (pi r) ∧
        (D.blocks u).a (pi r) = (D.blocks v).a (pi r)) ->
      ((D.blocks u).b (pi ⟨hval, hhn⟩) ≠ (D.blocks v).b (pi ⟨hval, hhn⟩) ∨
       (D.blocks u).a (pi ⟨hval, hhn⟩) ≠ (D.blocks v).a (pi ⟨hval, hhn⟩)) ->
      coordGt (D.blocks u) (D.blocks v) (pi ⟨hval, hhn⟩) := by
  intro hval
  induction hval using Nat.strongRecOn with
  | ind hval ih =>
    intro hhn
    let h : Fin n := ⟨hval, hhn⟩
    -- Step 1: Prove Case 1 at h (b^u_{pi h} < b^v_{pi h} is impossible)
    have hCase1 : ∀ (u v : Fin s),
        u ≠ v ->
        dividesExt (D.blocks u).a (D.blocks v).b ->
        (∀ r : Fin n, r.val < hval ->
          (D.blocks u).b (pi r) = (D.blocks v).b (pi r) ∧
          (D.blocks u).a (pi r) = (D.blocks v).a (pi r)) ->
        ¬ ((D.blocks u).b (pi h) < (D.blocks v).b (pi h)) := by
      intro u v huv hau_bv hagree hbu_lt_bv
      obtain ⟨t0, hbu_eq⟩ := NatExt.fin_of_lt hbu_lt_bv
      rcases D.pi_ext u h t0 hbu_eq with hperm | htemp
      · -- Subcase 1a: permanent generator m in G
        rcases hperm with ⟨m, hmG, hm_lt, hm_eq, hm_gt⟩
        have hm_div_bv : dividesExt m (D.blocks v).b := by
          intro i
          obtain ⟨q, hqi⟩ := D.pi_bij.2 i
          subst hqi
          by_cases hqh : q.val < hval
          · rw [← (hagree q hqh).1]
            exact hm_lt q hqh
          · by_cases hhq : hval < q.val
            · exact NatExt.le_trans (show NatExt.fin (m (pi q)) <= NatExt.fin ((D.blocks u).a (pi q)) from hm_gt q hhq) (hau_bv (pi q))
            · have hq_eq : q = h := Fin.ext (Nat.le_antisymm (Nat.le_of_not_lt hhq) (Nat.le_of_not_lt hqh))
              subst hq_eq
              rw [hm_eq]
              rw [hbu_eq] at hbu_lt_bv
              exact NatExt.succ_le_of_lt hbu_lt_bv
        have hU : ∃ p, (D.blocks v).mem p ∧ inUpper G p :=
          (lemma_3_2 G (D.blocks v)).mpr ⟨m, hmG, hm_div_bv⟩
        rcases hU with ⟨p, hpmem, hpU⟩
        exact D.subset_L v p hpmem hpU
      · -- Subcase 1b: temporary generator p^{lu} = max(a^l, a^u) in H^u
        rcases htemp with ⟨l, hlu, hplu_bl, hplu_lt, hplu_eq, hplu_gt⟩
        -- Show a^l <= b^v
        have hal_bv : dividesExt (D.blocks l).a (D.blocks v).b := by
          intro i
          obtain ⟨q, hqi⟩ := D.pi_bij.2 i
          subst hqi
          have hle_max : NatExt.fin ((D.blocks l).a (pi q)) <=
              NatExt.fin (max ((D.blocks l).a (pi q)) ((D.blocks u).a (pi q))) :=
            Nat.le_max_left _ _
          by_cases hqh : q.val < hval
          · rw [← (hagree q hqh).1]
            exact NatExt.le_trans hle_max (hplu_lt q hqh)
          · by_cases hhq : hval < q.val
            · exact NatExt.le_trans hle_max
                (NatExt.le_trans (show NatExt.fin (max ((D.blocks l).a (pi q)) ((D.blocks u).a (pi q))) <=
                  NatExt.fin ((D.blocks u).a (pi q)) from hplu_gt q hhq) (hau_bv (pi q)))
            · have hq_eq : q = h := Fin.ext (Nat.le_antisymm (Nat.le_of_not_lt hhq) (Nat.le_of_not_lt hqh))
              subst hq_eq
              rw [hbu_eq] at hbu_lt_bv
              have hle_succ : NatExt.fin (t0 + 1) <= (D.blocks v).b (pi h) :=
                NatExt.succ_le_of_lt hbu_lt_bv
              rw [← hplu_eq] at hle_succ
              exact NatExt.le_trans hle_max hle_succ
        -- Show a^u <= b^l
        have hau_bl : dividesExt (D.blocks u).a (D.blocks l).b := by
          intro i
          exact NatExt.le_trans (show NatExt.fin ((D.blocks u).a i) <=
            NatExt.fin (max ((D.blocks l).a i) ((D.blocks u).a i)) from Nat.le_max_right _ _) (hplu_bl i)
        -- Since l < u, a^l <_{pi} a^u
        obtain ⟨t, ht_eq, ht_lt⟩ := D.inner_lt_of_idx_lt hlu
        -- Show a^l_{pi h} = t0 + 1 > a^u_{pi h}
        have hau_h_le : (D.blocks u).a (pi h) <= t0 := by
          have hv := (D.blocks u).valid (pi h)
          rw [hbu_eq] at hv
          exact hv
        have hal_h_gt : (D.blocks u).a (pi h) < (D.blocks l).a (pi h) := by
          have h1 : (D.blocks u).a (pi h) < t0 + 1 := Nat.lt_succ_of_le hau_h_le
          rw [← hplu_eq] at h1
          by_cases hle : (D.blocks l).a (pi h) <= (D.blocks u).a (pi h)
          · rw [Nat.max_eq_right hle] at h1
            exact False.elim (Nat.lt_irrefl _ h1)
          · exact Nat.lt_of_not_ge hle
        -- Therefore t.val < hval
        have ht_lt_h : t.val < hval := by
          by_cases hth : t.val < hval
          · exact hth
          · by_cases hht : hval < t.val
            · have heq := ht_eq h hht
              rw [heq] at hal_h_gt
              exact False.elim (Nat.lt_irrefl _ hal_h_gt)
            · have heqt : t = h := Fin.ext (Nat.le_antisymm (Nat.le_of_not_lt hht) (Nat.le_of_not_lt hth))
              subst heqt
              exact False.elim (Nat.lt_asymm ht_lt hal_h_gt)
        -- Thus a^l_{pi t} < a^u_{pi t} = a^v_{pi t}, so l != v
        have hal_t_lt_av : (D.blocks l).a (pi t) < (D.blocks v).a (pi t) := by
          rw [← (hagree t ht_lt_h).2]
          exact ht_lt
        have hlv : l ≠ v := by
          intro heq
          subst heq
          exact Nat.lt_irrefl _ hal_t_lt_av
        -- Find first differing coordinate q <= t < hval between B^l and B^v
        obtain ⟨q, hqt, hq_agree, hq_diff⟩ :=
          exists_first_diff_le pi t (Or.inr (Nat.ne_of_lt hal_t_lt_av))
        have hq_lt_h : q.val < hval := Nat.lt_of_le_of_lt hqt ht_lt_h
        -- By IH at q < hval on (l, v): coordGt (B^l) (B^v) (pi q)
        have hc_lv : coordGt (D.blocks l) (D.blocks v) (pi q) :=
          ih q.val hq_lt_h q.isLt l v hlv hal_bv hq_agree hq_diff
        -- Note a^l_{pi q} <= a^v_{pi q} (since q <= t < hval)
        have hal_q_le_av : (D.blocks l).a (pi q) <= (D.blocks v).a (pi q) := by
          rw [← (hagree q hq_lt_h).2]
          by_cases hqlt : q.val < t.val
          · exact Nat.le_of_eq (ht_eq q hqlt)
          · have hqeq : q = t := Fin.ext (Nat.le_antisymm hqt (Nat.le_of_not_lt hqlt))
            subst hqeq
            exact Nat.le_of_lt ht_lt
        -- Hence b^v_{pi q} < b^l_{pi q}
        have hbv_lt_bl : (D.blocks v).b (pi q) < (D.blocks l).b (pi q) := by
          rcases hc_lv with hb | ⟨_, ha⟩
          · exact hb
          · exact False.elim (Nat.not_lt_of_ge hal_q_le_av ha)
        -- Since q < hval, b^u_{pi q} = b^v_{pi q} < b^l_{pi q}, contradicting IH at q on (u, l)
        have hbu_lt_bl : (D.blocks u).b (pi q) < (D.blocks l).b (pi q) := by
          rw [(hagree q hq_lt_h).1]
          exact hbv_lt_bl
        have hul : u ≠ l := fun heq => Nat.lt_irrefl _ (heq ▸ hlu)
        have hul_agree : ∀ r : Fin n, r.val < q.val ->
            (D.blocks u).b (pi r) = (D.blocks l).b (pi r) ∧
            (D.blocks u).a (pi r) = (D.blocks l).a (pi r) := by
          intro r hrq
          have h1 := hagree r (Nat.lt_trans hrq hq_lt_h)
          have h2 := hq_agree r hrq
          exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩
        have hc_ul : coordGt (D.blocks u) (D.blocks l) (pi q) :=
          ih q.val hq_lt_h q.isLt u l hul hau_bl hul_agree
            (Or.inl (fun heq => NatExt.lt_irrefl _ (heq ▸ hbu_lt_bl)))
        exact coordGt_asymm hc_ul (Or.inl hbu_lt_bl)
    -- Step 2: Now prove coordGt (B^u) (B^v) (pi h) (Case 1 + Case 2)
    intro u v huv hau_bv hagree hdiff
    by_cases hbne : (D.blocks u).b (pi h) ≠ (D.blocks v).b (pi h)
    · rcases NatExt.lt_or_gt_of_ne hbne with hlt | hgt
      · exact False.elim (hCase1 u v huv hau_bv hagree hlt)
      · exact Or.inl hgt
    · have hbeq : (D.blocks u).b (pi h) = (D.blocks v).b (pi h) :=
        Classical.byContradiction (fun hne => hbne hne)
      have hane : (D.blocks u).a (pi h) ≠ (D.blocks v).a (pi h) := by
        rcases hdiff with hb | ha
        · exact False.elim (hb hbeq)
        · exact ha
      rcases Nat.lt_or_gt_of_ne hane with halt | hagt
      · -- Case 2: b^u_{pi h} = b^v_{pi h} and a^u_{pi h} < a^v_{pi h} -> contradiction!
        exfalso
        -- Define y = max(a^u, a^v) in B^v, and q = y with coord (pi h) replaced by a^u_{pi h}
        let y : Point n := fun i => max ((D.blocks u).a i) ((D.blocks v).a i)
        let q : Point n := fun i => if i = pi h then (D.blocks u).a (pi h) else y i
        have hy_mem_v : (D.blocks v).mem y := by
          intro i
          exact ⟨Nat.le_max_right _ _, NatExt.max_le (hau_bv i) ((D.blocks v).valid i)⟩
        have hq_div_y : divides q y := by
          intro i
          by_cases hi : i = pi h
          · subst hi
            simp only [q, ↓reduceIte, y]
            exact Nat.le_max_left _ _
          · simp only [q, hi, ↓reduceIte]
            exact Nat.le_refl _
        have hq_L : inLower G q := inLower_anti (D.subset_L v y hy_mem_v) hq_div_y
        obtain ⟨w, hq_mem_w⟩ := D.covers q hq_L
        -- Show q <_{pi} a^v
        have hq_lex_av : lexLt pi q (D.blocks v).a := by
          refine ⟨h, ?_, ?_⟩
          · intro r hrh
            have hne_pi : pi r ≠ pi h := fun heq => Nat.ne_of_lt hrh (congrArg Fin.val (D.pi_bij.1 heq))
            simp only [q, hne_pi, ↓reduceIte, y, (hagree r hrh).2, Nat.max_self]
          · simp only [q, ↓reduceIte]
            exact halt
        -- Therefore w < v, so w != v
        have hwv_lt : w.val < v.val := D.idx_lt_of_mem_lex_lt hq_mem_w hq_lex_av
        have hwv : w ≠ v := fun heq => Nat.lt_irrefl _ (heq ▸ hwv_lt)
        -- Show a^w <= b^v
        have haw_bv : dividesExt (D.blocks w).a (D.blocks v).b := by
          intro i
          exact NatExt.le_trans
            (show NatExt.fin ((D.blocks w).a i) <= NatExt.fin (y i) from
              Nat.le_trans (hq_mem_w i).1 (hq_div_y i))
            (hy_mem_v i).2
        -- Show a^u <= b^w
        have hau_bw : dividesExt (D.blocks u).a (D.blocks w).b := by
          intro i
          have hau_le_q : (D.blocks u).a i <= q i := by
            by_cases hi : i = pi h
            · subst hi; simp only [q, ↓reduceIte]; exact Nat.le_refl _
            · simp only [q, hi, ↓reduceIte, y]; exact Nat.le_max_left _ _
          exact NatExt.le_trans (show NatExt.fin ((D.blocks u).a i) <= NatExt.fin (q i) from hau_le_q) (hq_mem_w i).2
        -- Show a^w_{pi r} <= a^v_{pi r} for r < hval, and a^w_{pi h} < a^v_{pi h}
        have haw_r_le_av : ∀ r : Fin n, r.val < hval -> (D.blocks w).a (pi r) <= (D.blocks v).a (pi r) := by
          intro r hrh
          have hne_pi : pi r ≠ pi h := fun heq => Nat.ne_of_lt hrh (congrArg Fin.val (D.pi_bij.1 heq))
          have h1 := (hq_mem_w (pi r)).1
          simp only [q, hne_pi, ↓reduceIte, y, (hagree r hrh).2, Nat.max_self] at h1
          exact h1
        have haw_h_le_au : (D.blocks w).a (pi h) <= (D.blocks u).a (pi h) := by
          have h1 := (hq_mem_w (pi h)).1
          simp only [q, ↓reduceIte] at h1
          exact h1
        have haw_h_lt_av : (D.blocks w).a (pi h) < (D.blocks v).a (pi h) :=
          Nat.lt_of_le_of_lt haw_h_le_au halt
        -- First differing coordinate q* <= h between B^w and B^v
        obtain ⟨qstar, hqs_le, hqs_agree, hqs_diff⟩ :=
          exists_first_diff_le pi h (Or.inr (Nat.ne_of_lt haw_h_lt_av))
        by_cases hqs_lt : qstar.val < hval
        · -- Subcase 2a: q* < hval
          have hc_wv : coordGt (D.blocks w) (D.blocks v) (pi qstar) :=
            ih qstar.val hqs_lt qstar.isLt w v hwv haw_bv hqs_agree hqs_diff
          have hbv_lt_bw : (D.blocks v).b (pi qstar) < (D.blocks w).b (pi qstar) := by
            rcases hc_wv with hb | ⟨_, ha⟩
            · exact hb
            · exact False.elim (Nat.not_lt_of_ge (haw_r_le_av qstar hqs_lt) ha)
          have hbu_lt_bw : (D.blocks u).b (pi qstar) < (D.blocks w).b (pi qstar) := by
            rw [(hagree qstar hqs_lt).1]
            exact hbv_lt_bw
          have huw : u ≠ w := fun heq => NatExt.lt_irrefl _ (heq ▸ hbu_lt_bw)
          have huw_agree : ∀ r : Fin n, r.val < qstar.val ->
              (D.blocks u).b (pi r) = (D.blocks w).b (pi r) ∧
              (D.blocks u).a (pi r) = (D.blocks w).a (pi r) := by
            intro r hr
            have h1 := hagree r (Nat.lt_trans hr hqs_lt)
            have h2 := hqs_agree r hr
            exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩
          have hc_uw : coordGt (D.blocks u) (D.blocks w) (pi qstar) :=
            ih qstar.val hqs_lt qstar.isLt u w huw hau_bw huw_agree
              (Or.inl (fun heq => NatExt.lt_irrefl _ (heq ▸ hbu_lt_bw)))
          exact coordGt_asymm hc_uw (Or.inl hbu_lt_bw)
        · -- Subcase 2b: q* = h
          have hqs_eq : qstar = h := Fin.ext (Nat.le_antisymm hqs_le (Nat.le_of_not_lt hqs_lt))
          subst hqs_eq
          -- Show b^w_{pi h} = b^v_{pi h} using Case 1 at h
          have hbw_eq_bv : (D.blocks w).b (pi h) = (D.blocks v).b (pi h) := by
            apply Classical.byContradiction
            intro hne_b
            rcases NatExt.lt_or_gt_of_ne hne_b with hlt_b | hgt_b
            · exact hCase1 w v hwv haw_bv hqs_agree hlt_b
            · have hbu_lt_bw : (D.blocks u).b (pi h) < (D.blocks w).b (pi h) := by
                rw [hbeq]; exact hgt_b
              have huw : u ≠ w := fun heq => NatExt.lt_irrefl _ (heq ▸ hbu_lt_bw)
              have huw_agree : ∀ r : Fin n, r.val < hval ->
                  (D.blocks u).b (pi r) = (D.blocks w).b (pi r) ∧
                  (D.blocks u).a (pi r) = (D.blocks w).a (pi r) := by
                intro r hr
                exact ⟨(hagree r hr).1.trans (hqs_agree r hr).1.symm,
                       (hagree r hr).2.trans (hqs_agree r hr).2.symm⟩
              exact hCase1 u w huw hau_bw huw_agree hbu_lt_bw
          -- Now y in B^w intersect B^v -> contradiction with disjointness!
          have hy_mem_w : (D.blocks w).mem y := by
            intro i
            by_cases hi : i = pi h
            · subst hi
              have hy_eq : y (pi h) = (D.blocks v).a (pi h) := Nat.max_eq_right (Nat.le_of_lt halt)
              rw [hy_eq, hbw_eq_bv]
              exact ⟨Nat.le_of_lt haw_h_lt_av, (D.blocks v).valid (pi h)⟩
            · have hqy : q i = y i := by simp only [q, hi, ↓reduceIte]
              rw [← hqy]
              exact hq_mem_w i
          exact hwv (D.disjoint w v y hy_mem_w hy_mem_v)
      · exact Or.inr ⟨hbeq, hagt⟩

/-- Master Lemma: For any (pi, pi)-organized decomposition D of L = N^n \ <G>,
    distinct blocks B^u, B^v with a^u <= b^v satisfy Phi_pi(B^u) >_lex Phi_pi(B^v). -/
theorem master_lemma {n s : Nat} {G : List (Point n)}
    {pi : Fin n -> Fin n} (D : PiSigmaOrganized n s G pi pi)
    {u v : Fin s} (huv : u ≠ v) (hdiv : dividesExt (D.blocks u).a (D.blocks v).b) :
    phiGt pi (D.blocks u) (D.blocks v) := by
  have hane : (D.blocks u).a ≠ (D.blocks v).a := by
    intro heq
    exact huv (D.disjoint u v _ (Block.inner_mem _) (heq ▸ Block.inner_mem _))
  obtain ⟨h, hagree, hdiff⟩ := exists_first_diff pi D.pi_bij hane
  exact ⟨h, hagree, master_lemma_aux D h.val h.isLt u v huv hdiv hagree hdiff⟩

/-- Corollary: In any (pi, pi)-organized decomposition, the relation
    (u != v /\ a^u <= b^v) is acyclic. -/
theorem pi_pi_dividesExt_acyclic {n s : Nat} {G : List (Point n)}
    {pi : Fin n -> Fin n} (D : PiSigmaOrganized n s G pi pi) :
    ¬ HasCycle (fun u v : Fin s => u ≠ v ∧ dividesExt (D.blocks u).a (D.blocks v).b) := by
  rintro ⟨m, hm, c, hc⟩
  have hchain : ∀ k : Nat, (hk : k < m) ->
      phiGt pi (D.blocks (c ⟨0, hm⟩)) (D.blocks (c ⟨k, hk⟩)) ∨ k = 0 := by
    intro k
    induction k with
    | zero => intro _; exact Or.inr rfl
    | succ k ih =>
      intro hkm
      have hkm' : k < m := Nat.lt_of_succ_lt hkm
      have hstep := hc ⟨k, hkm'⟩
      have hmod : (k + 1) % m = k + 1 := Nat.mod_eq_of_lt hkm
      simp only [hmod] at hstep
      have hphi_step := master_lemma D hstep.1 hstep.2
      rcases ih hkm' with hprev | hk0
      · exact Or.inl (phiGt_trans pi hprev hphi_step)
      · subst hk0
        exact Or.inl hphi_step
  -- Last step from c(m - 1) back to c(0)
  have hm1_lt : m - 1 < m := Nat.sub_lt hm Nat.one_pos
  have hlast := hc ⟨m - 1, hm1_lt⟩
  have hmod_last : (m - 1 + 1) % m = 0 := by
    rw [Nat.sub_add_cancel hm]; exact Nat.mod_self m
  have hphi_last : phiGt pi (D.blocks (c ⟨m - 1, hm1_lt⟩)) (D.blocks (c ⟨0, hm⟩)) := by
    have h := master_lemma D hlast.1 hlast.2
    have hidx0 : (⟨(m - 1 + 1) % m, Nat.mod_lt _ hm⟩ : Fin m) = ⟨0, hm⟩ := Fin.ext hmod_last
    rw [hidx0] at h
    exact h
  rcases hchain (m - 1) hm1_lt with hprev | hm1_0
  · exact phiGt_irrefl pi _ (phiGt_trans pi hprev hphi_last)
  · have hceq : c ⟨m - 1, hm1_lt⟩ = c ⟨0, hm⟩ := congrArg c (Fin.ext hm1_0)
    rw [hceq] at hphi_last
    exact phiGt_irrefl pi _ hphi_last

/-- Theorem 1a: For every n >= 1, every monomial ideal (generator set G), and every
    permutation pi, the intersection graph Gamma(D) of the (pi, pi)-organized block
    decomposition D has NO directed cycles. -/
theorem pi_pi_gamma_acyclic {n s : Nat} {G : List (Point n)}
    {pi : Fin n -> Fin n} (D : PiSigmaOrganized n s G pi pi) :
    ¬ HasCycle (GammaEdge D.blocks) := by
  rintro ⟨m, hm, c, hc⟩
  exact pi_pi_dividesExt_acyclic D ⟨m, hm, c, fun k =>
    ⟨(hc k).1, gammaEdge_implies_dividesExt (hc k)⟩⟩

/-- Theorem 1 (Main Result): For every n >= 1, every monomial ideal (generator set G),
    and every permutation pi, the (pi, pi)-organized block decomposition D can ALWAYS
    be re-ordered to be subprime (satisfying all three equivalent Soleyman-Jahan
    conditions of Theorem 11.1). -/
theorem pi_pi_organized_always_subprime_reorderable {n s : Nat} {G : List (Point n)}
    {pi : Fin n -> Fin n} (D : PiSigmaOrganized n s G pi pi) :
    CanBeReorderedSubprime G D.blocks := by
  let R : Fin s -> Fin s -> Prop :=
    fun u v => u ≠ v ∧ dividesExt (D.blocks u).a (D.blocks v).b
  obtain ⟨perm, hbij, hord⟩ := dag_toposort (pi_pi_dividesExt_acyclic D)
  refine ⟨perm, hbij, ?_⟩
  apply isSubprimeOrder_of_prefix_lower
  · intro p hpL
    obtain ⟨k, hk⟩ := D.covers p hpL
    obtain ⟨i, hi⟩ := hbij.2 k
    exact ⟨i, by rw [hi]; exact hk⟩
  · intro i p hp
    exact D.subset_L (perm i) p hp
  · intro i j p hi hj
    exact hbij.1 (D.disjoint (perm i) (perm j) p hi hj)
  · intro k p q ⟨j, hjk, hqj⟩ hpq
    have hpL : inLower G p := inLower_anti (D.subset_L (perm j) q hqj) hpq
    obtain ⟨u, hpu⟩ := D.covers p hpL
    obtain ⟨i, hi⟩ := hbij.2 u
    rw [← hi] at hpu
    by_cases hij : i = j
    · subst hij
      exact ⟨i, hjk, hpu⟩
    · have hne : perm i ≠ perm j := fun heq => hij (hbij.1 heq)
      have hdiv : dividesExt (D.blocks (perm i)).a (D.blocks (perm j)).b := by
        intro r
        have h1 : (D.blocks (perm i)).a r <= q r := Nat.le_trans (hpu r).1 (hpq r)
        exact NatExt.le_trans (show NatExt.fin ((D.blocks (perm i)).a r) <= NatExt.fin (q r) from h1) (hqj r).2
      have hilt : i.val < j.val := hord i j ⟨hne, hdiv⟩
      exact ⟨i, Nat.lt_trans hilt hjk, hpu⟩

/-! ### 6. Theorem 2: Every 3D (pi, sigma)-Organized Decomposition Is Subprime-Reorderable -/

/-- Zero First Coordinate Lemma (for ALL dimensions n >= 1 and ALL permutations pi, sigma):
    In every (pi, sigma)-organized decomposition D, every block B^k satisfies
    a^k_{pi 0} = 0. -/
theorem zero_first_coord_lemma {n s : Nat} (hn : 0 < n) {G : List (Point n)}
    {pi sigma : Fin n -> Fin n} (D : PiSigmaOrganized n s G pi sigma) :
    ∀ k : Fin s, (D.blocks k).a (pi ⟨0, hn⟩) = 0 := by
  let i0 : Fin n := ⟨0, hn⟩
  intro k
  -- Strong induction on k.val
  suffices hall : ∀ (kv : Nat) (hks : kv < s), (D.blocks ⟨kv, hks⟩).a (pi i0) = 0 from
    hall k.val k.isLt
  intro kv
  induction kv using Nat.strongRecOn with
  | ind kv ih =>
    intro hks
    let k : Fin s := ⟨kv, hks⟩
    by_cases h0 : (D.blocks k).a (pi i0) = 0
    · exact h0
    · exfalso
      have hpos : 0 < (D.blocks k).a (pi i0) := Nat.pos_of_ne_zero h0
      -- Define q = a^k with coordinate (pi i0) set to 0
      let q : Point n := fun i => if i = pi i0 then 0 else (D.blocks k).a i
      have hq_div_ak : divides q (D.blocks k).a := by
        intro i
        by_cases hi : i = pi i0
        · subst hi; simp only [q, ↓reduceIte]; exact Nat.zero_le _
        · simp only [q, hi, ↓reduceIte]; exact Nat.le_refl _
      have hq_L : inLower G q :=
        inLower_anti (D.subset_L k _ (Block.inner_mem _)) hq_div_ak
      obtain ⟨j, hq_mem_j⟩ := D.covers q hq_L
      -- q <_{sigma} a^k because q <= a^k and q (pi i0) = 0 < a^k (pi i0)
      have hq_lex_ak : lexLt sigma q (D.blocks k).a := by
        obtain ⟨r0, hr0⟩ := D.sigma_bij.2 (pi i0)
        have hdiff_r0 : q (sigma r0) < (D.blocks k).a (sigma r0) := by
          rw [hr0]; simp only [q, ↓reduceIte]; exact hpos
        -- Find first coordinate r <= r0 where q (sigma r) != a^k (sigma r)
        let P : Nat -> Prop := fun c => ∃ hc : c < n, q (sigma ⟨c, hc⟩) ≠ (D.blocks k).a (sigma ⟨c, hc⟩)
        have hleast : ∀ c, P c -> ∃ r, P r ∧ ∀ r', r' < r -> ¬ P r' := by
          intro c
          induction c using Nat.strongRecOn with
          | ind c ihc =>
            intro hc
            by_cases hs : ∃ r', r' < c ∧ P r'
            · rcases hs with ⟨r', hr'c, hPr'⟩; exact ihc r' hr'c hPr'
            · exact ⟨c, hc, fun r' hr'c hPr' => hs ⟨r', hr'c, hPr'⟩⟩
        rcases hleast r0.val ⟨r0.isLt, Nat.ne_of_lt hdiff_r0⟩ with ⟨r, ⟨hrn, hrne⟩, hrmin⟩
        refine ⟨⟨r, hrn⟩, ?_, ?_⟩
        · intro c hcr
          apply Classical.byContradiction
          intro hne
          exact hrmin c.val hcr ⟨c.isLt, hne⟩
        · exact Nat.lt_of_le_of_ne (hq_div_ak (sigma ⟨r, hrn⟩)) hrne
      -- Therefore j < k
      have hjk : j.val < kv := D.idx_lt_of_mem_lex_lt hq_mem_j hq_lex_ak
      -- Since q in B^j and a^k not in B^j (as j < k), we must have b^j_{pi i0} < a^k_{pi i0}
      have hbj_lt : (D.blocks j).b (pi i0) < NatExt.fin ((D.blocks k).a (pi i0)) := by
        rw [← NatExt.not_le_iff_gt]
        intro hle
        have hak_mem_j : (D.blocks j).mem (D.blocks k).a := by
          intro i
          by_cases hi : i = pi i0
          · subst hi
            have haj0 : (D.blocks j).a (pi i0) = 0 := ih j.val hjk j.isLt
            rw [haj0]
            exact ⟨Nat.zero_le _, hle⟩
          · have hqi : q i = (D.blocks k).a i := by simp only [q, hi, ↓reduceIte]
            rw [← hqi]
            exact hq_mem_j i
        have hjk_eq : j = k := D.disjoint j k _ hak_mem_j (Block.inner_mem _)
        exact Nat.lt_irrefl _ (hjk_eq ▸ hjk)
      -- Apply pi_ext to B^j at r = i0 (first direction!)
      obtain ⟨t0, hbj_eq⟩ := NatExt.fin_of_lt hbj_lt
      rcases D.pi_ext j i0 t0 hbj_eq with hperm | htemp
      · -- Permanent generator m in G divides a^k -> contradiction with a^k in L!
        rcases hperm with ⟨m, hmG, _, hm_eq, hm_gt⟩
        have hm_div_ak : divides m (D.blocks k).a := by
          intro i
          obtain ⟨r, hr⟩ := D.pi_bij.2 i
          subst hr
          by_cases hr0 : r.val = 0
          · have hreq : r = i0 := Fin.ext hr0
            subst hreq
            rw [hm_eq]
            rw [hbj_eq] at hbj_lt
            exact hbj_lt
          · have hrpos : 0 < r.val := Nat.pos_of_ne_zero hr0
            have h1 : m (pi r) <= (D.blocks j).a (pi r) := hm_gt r hrpos
            have hne_pi : pi r ≠ pi i0 := fun heq => hr0 (congrArg Fin.val (D.pi_bij.1 heq))
            have h2 : (D.blocks j).a (pi r) <= (D.blocks k).a (pi r) := by
              have hq := (hq_mem_j (pi r)).1
              simp only [q, hne_pi, ↓reduceIte] at hq
              exact hq
            exact Nat.le_trans h1 h2
        exact D.subset_L k _ (Block.inner_mem _) ⟨m, hmG, hm_div_ak⟩
      · -- Temporary generator p^{lj} with l < j < k: both a^l_{pi i0} = 0 and a^j_{pi i0} = 0!
        rcases htemp with ⟨l, hlj, _, _, hmax_eq, _⟩
        have hal0 : (D.blocks l).a (pi i0) = 0 := ih l.val (Nat.lt_trans hlj hjk) l.isLt
        have haj0 : (D.blocks j).a (pi i0) = 0 := ih j.val hjk j.isLt
        rw [hal0, haj0] at hmax_eq
        exact Nat.noConfusion hmax_eq

/-- Elementary 2D Disjoint-Block Acyclicity Theorem (pure Nat minimum-cycle proof):
    For any finite family of pairwise disjoint blocks in N^2, the relation
    (u != v /\ a^u <= b^v) has NO directed cycles. -/
theorem dim2_disjoint_blocks_acyclic {s : Nat} (B : Fin s -> Block 2)
    (hdisj : ∀ u v : Fin s, ∀ p : Point 2, (B u).mem p -> (B v).mem p -> u = v) :
    ¬ HasCycle (fun u v : Fin s => u ≠ v ∧ dividesExt (B u).a (B v).b) := by
  let R : Fin s -> Fin s -> Prop := fun u v => u ≠ v ∧ dividesExt (B u).a (B v).b
  -- No 2-cycle (follows immediately from disjointness)
  have hno2 : ∀ u v : Fin s, R u v -> R v u -> False := by
    intro u v ⟨huv, huv_d⟩ ⟨_, hvu_d⟩
    let p : Point 2 := fun i => max ((B u).a i) ((B v).a i)
    have hpu : (B u).mem p := fun i => ⟨Nat.le_max_left _ _, NatExt.max_le ((B u).valid i) (hvu_d i)⟩
    have hpv : (B v).mem p := fun i => ⟨Nat.le_max_right _ _, NatExt.max_le (huv_d i) ((B v).valid i)⟩
    exact huv (hdisj u v p hpu hpv)
  -- No cycle of any length m >= 1, by strong induction on m
  suffices hnom : ∀ (m : Nat) (hm : 0 < m),
      ¬ ∃ c : Fin m -> Fin s, ∀ k : Fin m, R (c k) (c ⟨(k.val + 1) % m, Nat.mod_lt _ hm⟩) by
    rintro ⟨m, hm, c, hc⟩
    exact hnom m hm ⟨c, hc⟩
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    rintro ⟨c, hc⟩
    -- m = 1 impossible (R is irreflexive)
    by_cases hm1 : m = 1
    · subst hm1
      have h0 := hc ⟨0, Nat.zero_lt_one⟩
      exact h0.1 rfl
    -- m = 2 impossible by hno2
    by_cases hm2 : m = 2
    · subst hm2
      have h0 := hc ⟨0, by omega⟩
      have h1 := hc ⟨1, by omega⟩
      exact hno2 _ _ h0 h1
    -- Therefore m >= 3
    have hm3 : 3 <= m := by omega
    -- Find index k* in Fin m maximizing (B (c k*)).a 0
    have hexmax : ∃ kmax : Fin m, ∀ k : Fin m, (B (c k)).a 0 <= (B (c kmax)).a 0 := by
      suffices haux : ∀ (t : Nat) (ht : t < m), ∃ km : Fin m, ∀ k : Fin m, k.val <= t -> (B (c k)).a 0 <= (B (c km)).a 0 by
        obtain ⟨km, hkm⟩ := haux (m - 1) (by omega)
        exact ⟨km, fun k => hkm k (by omega)⟩
      intro t
      induction t with
      | zero =>
        intro ht
        refine ⟨⟨0, ht⟩, fun k hk => ?_⟩
        have hk0 : k = ⟨0, ht⟩ := Fin.ext (Nat.eq_zero_of_le_zero hk)
        rw [hk0]; exact Nat.le_refl _
      | succ t iht =>
        intro ht
        obtain ⟨km, hkm⟩ := iht (Nat.lt_of_succ_lt ht)
        let cur : Fin m := ⟨t + 1, ht⟩
        by_cases hle : (B (c km)).a 0 <= (B (c cur)).a 0
        · refine ⟨cur, fun k hk => ?_⟩
          by_cases hkt : k.val <= t
          · exact Nat.le_trans (hkm k hkt) hle
          · have hkeq : k = cur := Fin.ext (by simp [cur]; omega)
            rw [hkeq]; exact Nat.le_refl _
        · refine ⟨km, fun k hk => ?_⟩
          by_cases hkt : k.val <= t
          · exact hkm k hkt
          · have hkeq : k = cur := Fin.ext (by simp [cur]; omega)
            rw [hkeq]; exact Nat.le_of_lt (Nat.lt_of_not_ge hle)
    obtain ⟨k2, hk2_max⟩ := hexmax
    -- Define k1 = (k2 + m - 1) % m (predecessor of k2) and k3 = (k2 + 1) % m (successor of k2)
    let k1 : Fin m := ⟨(k2.val + m - 1) % m, Nat.mod_lt _ hm⟩
    let k3 : Fin m := ⟨(k2.val + 1) % m, Nat.mod_lt _ hm⟩
    have hk1_next : (⟨(k1.val + 1) % m, Nat.mod_lt _ hm⟩ : Fin m) = k2 := by
      apply Fin.ext
      simp only [k1]
      have h1 : ((k2.val + m - 1) % m + 1) % m = (k2.val + m) % m := by
        rw [Nat.mod_add_mod]
        have : k2.val + m - 1 + 1 = k2.val + m := by omega
        rw [this]
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt k2.isLt]
    have h12 : R (c k1) (c k2) := by
      have h := hc k1
      rw [hk1_next] at h
      exact h
    have h23 : R (c k2) (c k3) := hc k2
    -- Prove (B (c k2)).b 1 < fin ((B (c k3)).a 1)
    have hb2_lt_a3 : (B (c k2)).b 1 < NatExt.fin ((B (c k3)).a 1) := by
      rw [← NatExt.not_le_iff_gt]
      intro hle
      -- Build intersection point p = ((B (c k2)).a 0, max ((B (c k2)).a 1) ((B (c k3)).a 1))
      let p : Point 2 := fun i =>
        if i = 0 then (B (c k2)).a 0
        else max ((B (c k2)).a 1) ((B (c k3)).a 1)
      have hp2 : (B (c k2)).mem p := by
        intro i
        have fin_cases_2 : i = 0 ∨ i = 1 := by
          rcases i with ⟨iv, hiv⟩
          by_cases h0 : iv = 0
          · exact Or.inl (Fin.ext h0)
          · exact Or.inr (Fin.ext (by show iv = 1; omega))
        rcases fin_cases_2 with rfl | rfl
        · simp only [p, ↓reduceIte]; exact ⟨Nat.le_refl _, (B (c k2)).valid 0⟩
        · have hne : (1 : Fin 2) ≠ (0 : Fin 2) := by decide
          simp only [p, hne, ↓reduceIte]
          exact ⟨Nat.le_max_left _ _, NatExt.max_le ((B (c k2)).valid 1) hle⟩
      have hp3 : (B (c k3)).mem p := by
        intro i
        have hcases : i = 0 ∨ i = 1 := by
          rcases i with ⟨iv, hiv⟩
          by_cases h0 : iv = 0
          · exact Or.inl (Fin.ext h0)
          · exact Or.inr (Fin.ext (by show iv = 1; omega))
        rcases hcases with rfl | rfl
        · simp only [p, ↓reduceIte]
          exact ⟨hk2_max k3, h23.2 0⟩
        · have hne : (1 : Fin 2) ≠ (0 : Fin 2) := by decide
          simp only [p, hne, ↓reduceIte]
          exact ⟨Nat.le_max_right _ _, NatExt.max_le (h23.2 1) ((B (c k3)).valid 1)⟩
      exact h23.1 (hdisj (c k2) (c k3) p hp2 hp3)
    -- Therefore a^{k1} <= b^{k3} (shortcut!)
    have hdiv13 : dividesExt (B (c k1)).a (B (c k3)).b := by
      intro i
      have hcases : i = 0 ∨ i = 1 := by
        rcases i with ⟨iv, hiv⟩
        by_cases h0 : iv = 0
        · exact Or.inl (Fin.ext h0)
        · exact Or.inr (Fin.ext (by show iv = 1; omega))
      rcases hcases with rfl | rfl
      · exact NatExt.le_trans (show NatExt.fin ((B (c k1)).a 0) <= NatExt.fin ((B (c k2)).a 0) from hk2_max k1) (h23.2 0)
      · have h1 : NatExt.fin ((B (c k1)).a 1) <= (B (c k2)).b 1 := h12.2 1
        have h2 : NatExt.fin ((B (c k1)).a 1) < NatExt.fin ((B (c k3)).a 1) :=
          NatExt.lt_of_le_of_lt h1 hb2_lt_a3
        exact NatExt.le_trans (NatExt.le_of_lt h2) ((B (c k3)).valid 1)
    -- If c k1 = c k3, then c k1 -> c k2 -> c k1 is a 2-cycle!
    by_cases heq13 : c k1 = c k3
    · rw [← heq13] at h23
      exact hno2 (c k1) (c k2) h12 h23
    -- Otherwise delete k2 to get a cycle of length m - 1 < m!
    · have h13 : R (c k1) (c k3) := ⟨heq13, hdiv13⟩
      let m' := m - 1
      have hm'_pos : 0 < m' := by omega
      have hm'_lt : m' < m := by omega
      -- New cycle c'(t) = c ((k3 + t) % m) for t = 0, ..., m' - 1
      -- Notice c'(0) = c(k3), ..., c'(m' - 1) = c(k1)
      let c' : Fin m' -> Fin s := fun t => c ⟨(k2.val + 1 + t.val) % m, Nat.mod_lt _ hm⟩
      refine ih m' hm'_lt hm'_pos ⟨c', ?_⟩
      intro t
      by_cases hlast : t.val + 1 < m'
      · have hmod : (t.val + 1) % m' = t.val + 1 := Nat.mod_eq_of_lt hlast
        simp only [c', hmod]
        have hstep := hc ⟨(k2.val + 1 + t.val) % m, Nat.mod_lt _ hm⟩
        have heq_next : ((k2.val + 1 + t.val) % m + 1) % m = (k2.val + 1 + (t.val + 1)) % m := by
          rw [Nat.mod_add_mod]
          have : k2.val + 1 + t.val + 1 = k2.val + 1 + (t.val + 1) := by omega
          rw [this]
        simp only [heq_next] at hstep
        exact hstep
      · have hteq : t.val + 1 = m' := Nat.le_antisymm t.isLt (Nat.le_of_not_lt hlast)
        have hmod : (t.val + 1) % m' = 0 := by rw [hteq]; exact Nat.mod_self m'
        simp only [c', hmod, Nat.add_zero]
        have heq_k1 : (k2.val + 1 + t.val) % m = k1.val := by
          simp only [k1]
          have : k2.val + 1 + t.val = k2.val + m - 1 := by omega
          rw [this]
        have hidx1 : (⟨(k2.val + 1 + t.val) % m, Nat.mod_lt _ hm⟩ : Fin m) = k1 := Fin.ext heq_k1
        rw [hidx1]
        exact h13

/-- Project a 3D block to 2D by dropping coordinate (pi 0), keeping (pi 1) and (pi 2). -/
private def proj2D (pi : Fin 3 -> Fin 3) (B : Block 3) : Block 2 where
  a := fun i => if i = 0 then B.a (pi 1) else B.a (pi 2)
  b := fun i => if i = 0 then B.b (pi 1) else B.b (pi 2)
  valid := fun i => by
    by_cases hi : i = 0
    · simp only [hi, ↓reduceIte]; exact B.valid (pi 1)
    · simp only [hi, ↓reduceIte]; exact B.valid (pi 2)

/-- Lift a 2D point into 3D with coordinate (pi 0) set to 0. -/
private noncomputable def lift3D (pi : Fin 3 -> Fin 3) (hbij : Bijective pi) (p : Point 2) : Point 3 :=
  fun i =>
    let r := Classical.choose (hbij.2 i)
    if r = 0 then 0 else if r = 1 then p 0 else p 1

private theorem lift3D_pi (pi : Fin 3 -> Fin 3) (hbij : Bijective pi) (p : Point 2) :
    lift3D pi hbij p (pi 0) = 0 ∧
    lift3D pi hbij p (pi 1) = p 0 ∧
    lift3D pi hbij p (pi 2) = p 1 := by
  have hcho : ∀ r : Fin 3, Classical.choose (hbij.2 (pi r)) = r := fun r =>
    hbij.1 (Classical.choose_spec (hbij.2 (pi r)))
  refine ⟨?_, ?_, ?_⟩
  · simp only [lift3D, hcho 0, ↓reduceIte]
  · simp only [lift3D, hcho 1, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte]
  · simp only [lift3D, hcho 2, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte]

/-- Theorem 2a: For n = 3, every monomial ideal (generator set G), and EVERY pair
    of permutations pi, sigma of {0, 1, 2} (even with pi != sigma), the 2D-projected
    dividesExt relation on the (pi, sigma)-organized decomposition D is acyclic. -/
theorem dim3_pi_sigma_proj_acyclic {s : Nat} {G : List (Point 3)}
    {pi sigma : Fin 3 -> Fin 3} (D : PiSigmaOrganized 3 s G pi sigma) :
    ¬ HasCycle (fun u v : Fin s =>
      u ≠ v ∧ dividesExt (proj2D pi (D.blocks u)).a (proj2D pi (D.blocks v)).b) := by
  apply dim2_disjoint_blocks_acyclic (fun k => proj2D pi (D.blocks k))
  intro u v p hpu hpv
  let q := lift3D pi D.pi_bij p
  obtain ⟨hq0, hq1, hq2⟩ := lift3D_pi pi D.pi_bij p
  have hqu : (D.blocks u).mem q := by
    intro i
    obtain ⟨r, hr⟩ := D.pi_bij.2 i
    subst hr
    have hcases : r = 0 ∨ r = 1 ∨ r = 2 := by
      rcases r with ⟨rv, hrv⟩
      by_cases h0 : rv = 0
      · exact Or.inl (Fin.ext h0)
      · by_cases h1 : rv = 1
        · exact Or.inr (Or.inl (Fin.ext h1))
        · exact Or.inr (Or.inr (Fin.ext (by show rv = 2; omega)))
    rcases hcases with rfl | rfl | rfl
    · dsimp only [q]; rw [hq0]
      have ha0 : (D.blocks u).a (pi 0) = 0 := zero_first_coord_lemma (by omega) D u
      rw [← ha0]
      exact ⟨Nat.le_refl _, (D.blocks u).valid (pi 0)⟩
    · dsimp only [q]; rw [hq1]
      have h := hpu 0
      simp only [proj2D, ↓reduceIte] at h
      exact h
    · dsimp only [q]; rw [hq2]
      have h := hpu 1
      have hne : (1 : Fin 2) ≠ 0 := by decide
      simp only [proj2D, hne, ↓reduceIte] at h
      exact h
  have hqv : (D.blocks v).mem q := by
    intro i
    obtain ⟨r, hr⟩ := D.pi_bij.2 i
    subst hr
    have hcases : r = 0 ∨ r = 1 ∨ r = 2 := by
      rcases r with ⟨rv, hrv⟩
      by_cases h0 : rv = 0
      · exact Or.inl (Fin.ext h0)
      · by_cases h1 : rv = 1
        · exact Or.inr (Or.inl (Fin.ext h1))
        · exact Or.inr (Or.inr (Fin.ext (by show rv = 2; omega)))
    rcases hcases with rfl | rfl | rfl
    · dsimp only [q]; rw [hq0]
      have ha0 : (D.blocks v).a (pi 0) = 0 := zero_first_coord_lemma (by omega) D v
      rw [← ha0]
      exact ⟨Nat.le_refl _, (D.blocks v).valid (pi 0)⟩
    · dsimp only [q]; rw [hq1]
      have h := hpv 0
      simp only [proj2D, ↓reduceIte] at h
      exact h
    · dsimp only [q]; rw [hq2]
      have h := hpv 1
      have hne : (1 : Fin 2) ≠ 0 := by decide
      simp only [proj2D, hne, ↓reduceIte] at h
      exact h
  exact D.disjoint u v q hqu hqv

/-- Theorem 2b: In 3 dimensions, the intersection graph Gamma(D) of ANY
    (pi, sigma)-organized decomposition D has NO directed cycles. -/
theorem dim3_pi_sigma_gamma_acyclic {s : Nat} {G : List (Point 3)}
    {pi sigma : Fin 3 -> Fin 3} (D : PiSigmaOrganized 3 s G pi sigma) :
    ¬ HasCycle (GammaEdge D.blocks) := by
  rintro ⟨m, hm, c, hc⟩
  refine dim3_pi_sigma_proj_acyclic D ⟨m, hm, c, fun k => ⟨(hc k).1, ?_⟩⟩
  have hdiv := gammaEdge_implies_dividesExt (hc k)
  intro i
  by_cases hi : i = 0
  · simp only [proj2D, hi, ↓reduceIte]; exact hdiv (pi 1)
  · simp only [proj2D, hi, ↓reduceIte]; exact hdiv (pi 2)

/-- Theorem 2 (Main Result): For n = 3, every monomial ideal (generator set G),
    and EVERY pair of permutations pi, sigma of {0, 1, 2} (even with pi != sigma),
    the (pi, sigma)-organized block decomposition D can ALWAYS be re-ordered
    to be subprime (satisfying all three equivalent Soleyman-Jahan conditions
    of Theorem 11.1). -/
theorem dim3_pi_sigma_organized_always_subprime_reorderable {s : Nat} {G : List (Point 3)}
    {pi sigma : Fin 3 -> Fin 3} (D : PiSigmaOrganized 3 s G pi sigma) :
    CanBeReorderedSubprime G D.blocks := by
  obtain ⟨perm, hbij, hord⟩ := dag_toposort (dim3_pi_sigma_proj_acyclic D)
  refine ⟨perm, hbij, ?_⟩
  apply isSubprimeOrder_of_prefix_lower
  · intro p hpL
    obtain ⟨k, hk⟩ := D.covers p hpL
    obtain ⟨i, hi⟩ := hbij.2 k
    exact ⟨i, by rw [hi]; exact hk⟩
  · intro i p hp
    exact D.subset_L (perm i) p hp
  · intro i j p hi hj
    exact hbij.1 (D.disjoint (perm i) (perm j) p hi hj)
  · intro k p q ⟨j, hjk, hqj⟩ hpq
    have hpL : inLower G p := inLower_anti (D.subset_L (perm j) q hqj) hpq
    obtain ⟨u, hpu⟩ := D.covers p hpL
    obtain ⟨i, hi⟩ := hbij.2 u
    rw [← hi] at hpu
    by_cases hij : i = j
    · subst hij
      exact ⟨i, hjk, hpu⟩
    · have hne : perm i ≠ perm j := fun heq => hij (hbij.1 heq)
      have hdiv2 : dividesExt (proj2D pi (D.blocks (perm i))).a (proj2D pi (D.blocks (perm j))).b := by
        intro r
        by_cases hr : r = 0
        · simp only [proj2D, hr, ↓reduceIte]
          have h1 : (D.blocks (perm i)).a (pi 1) <= q (pi 1) := Nat.le_trans (hpu (pi 1)).1 (hpq (pi 1))
          exact NatExt.le_trans (show NatExt.fin ((D.blocks (perm i)).a (pi 1)) <= NatExt.fin (q (pi 1)) from h1) (hqj (pi 1)).2
        · simp only [proj2D, hr, ↓reduceIte]
          have h1 : (D.blocks (perm i)).a (pi 2) <= q (pi 2) := Nat.le_trans (hpu (pi 2)).1 (hpq (pi 2))
          exact NatExt.le_trans (show NatExt.fin ((D.blocks (perm i)).a (pi 2)) <= NatExt.fin (q (pi 2)) from h1) (hqj (pi 2)).2
      have hilt : i.val < j.val := hord i j ⟨hne, hdiv2⟩
      exact ⟨i, Nat.lt_trans hilt hjk, hpu⟩

end BlockStanley

#print axioms BlockStanley.master_lemma
#print axioms BlockStanley.pi_pi_gamma_acyclic
#print axioms BlockStanley.pi_pi_organized_always_subprime_reorderable
#print axioms BlockStanley.zero_first_coord_lemma
#print axioms BlockStanley.dim2_disjoint_blocks_acyclic
#print axioms BlockStanley.dim3_pi_sigma_gamma_acyclic
#print axioms BlockStanley.dim3_pi_sigma_organized_always_subprime_reorderable
