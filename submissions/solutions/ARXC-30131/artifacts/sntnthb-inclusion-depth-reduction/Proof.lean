/-!
# ARXC-30131: Inclusion Depth of Non-Erasing Pattern Languages

Formalization in core Lean 4 (no external imports, no `sorry`, zero `native_decide`,
standard axioms `[propext, Classical.choice, Quot.sound]` only) of:
1. Exact formalization of non-erasing pattern languages `L_α(p)`, strict inclusion chains
   `StrictChain p k`, Wei Luo's combinatorial measure `φ(p) = 2|p| - #var(p)`, Question 2,
   and Conjecture 1 from Wei Luo (COLT 2005 / arXiv:2605.30389v1).
2. Unconditional lower bound: every non-empty pattern `p` over an alphabet with `≥ 2` symbols
   admits a strict inclusion chain of length `φ(p) - 1`.
3. Full equivalence `Question2 α ↔ Conjecture1 α` (strengthening Luo's one-way implication).
4. Complete proofs of Conjecture 1 for:
   - equal-length pairs `|p| = |q|` (with `#var(p) < #var(q)`),
   - pattern substitution pairs `p = h(q)`,
   - regular (read-once) `q`, plus constant-count monotonicity `constCount c q ≤ constCount c p`,
   - large length ratio `2|q| ≤ |p|`,
   - large-alphabet pairs (when enough fresh terminals exist to separate variables of `p`),
   - all pairs with `#var(p) ≤ 5` (unrestricted lengths & alphabets `≥ 2`),
   - **all pairs with `#var(q) ≤ 3`** (`conjecture1_of_numVars_q_le_three`, unbounded `#var(p)`,
     unbounded lengths & alphabets `≥ 2`), plus `#var(p) ≤ 7` when `|q| + 2 ≤ |p|`,
   - **all `|p| = |q| + 1` pairs with `≤ 2` single-occurrence variables in `q`**
     (`conjecture1_of_singleVars_le_two_diff_one`, unbounded `#var(p)` and `#var(q)`),
   - **all pairs with `4 · #var(q) ≤ |p| - |q|`** (`conjecture1_of_diff_ge_four_numVars_q`,
     via the universal weighted-composition counting bound `boolWords_card_le_qCompBound`
     and `two_mul_binChoose_lt_pow`, unbounded `#var(p)` and `#var(q)`),
   - **all `|p| = |q| + 1` pairs where `p` is constant-free and all-distinct**
     (`conjecture1_of_all_distinct_p_diff_one`, unbounded `#var(p)` over any `|α| ≥ 2`),
   - **small single-var count classes over `|α| ≥ 2`**:
     - `singleVars q = []` with `#var(q) ≤ 7` (`conjecture1_of_no_singleVars_numVars_q_le_seven`),
     - `#singleVars(q) ≤ 1` with `#var(q) ≤ 6` (`conjecture1_of_singleVars_le_one_numVars_q_le_six`),
     - `#singleVars(q) ≤ 1` with `2 · #var(q) ≤ |p| - |q|` (`conjecture1_of_singleVars_le_one_two_numVars_q_le_diff`,
       unbounded `#var(p)` and `#var(q)`),
   - **arbitrary finite alphabets `alpha` of size `|α| ≥ 3` and `|α| ≥ 4`**:
     - `#singleVars(q) ≤ |α|` at `|p| - |q| = 1` (`conjecture1_of_singleVars_le_alpha_diff_one`),
     - `#singleBlockHeads(q) ≤ |α|` at `|p| - |q| = 1` (**T1**: `conjecture1_of_singleBlocks_le_alpha_diff_one`,
       compressing adjacent single-occurrence variables into blocks while remaining exact via `singleBlockHeads`),
     - `|α| ≥ 3` with `#var(q) ≤ 4` (`conjecture1_of_numVars_q_le_four_of_alpha_ge_three`)
       and `2 · #var(q) ≤ |p| - |q|` (`conjecture1_of_diff_ge_two_numVars_q_of_alpha_ge_three`),
     - `|α| ≥ 4` with `#var(q) ≤ 5` (`conjecture1_of_numVars_q_le_five_of_alpha_ge_four`)
       and `|α| ≥ 4` with `#var(q) ≤ |p| - |q|` (`conjecture1_of_diff_ge_numVars_q_of_alpha_ge_four`),
   - **v4.0.0 block-compression, Negative Binomial two-block, and constant-free 2-coloring theorems (Sections 18–20)**:
     - Over `|α| ≥ 2`: `conjecture1_of_no_singleVars_repVars_le_diff` (**T2**, `singleVars q = []` with `#var(q) ≤ |p| - |q|`),
       `conjecture1_of_singleBlocks_le_one_repVars_le_diff` (**T3a**, `#singleBlockHeads(q) ≤ 1 ∧ #repVars(q) ≤ |p| - |q|`),
       `conjecture1_of_singleBlocks_le_one_repVars_le_five` (**T3b**, `#singleBlockHeads(q) ≤ 1 ∧ #repVars(q) ≤ 5` for all `(p, q)`),
       `conjecture1_of_singleBlocks_le_two_one_repVar` (**T4**, `#singleBlockHeads(q) ≤ 2 ∧ #repVars(q) ≤ 1` for all `(p, q)`),
       and `conjecture1_of_diff_ge_four_blocks_two_repVars` (**T5**, `4·(#singleBlockHeads(q)-1) + 2·#repVars(q) ≤ |p| - |q|` for `2 ≤ |p| - |q|`).
     - Over `|α| ≥ 3`: `conjecture1_of_diff_ge_two_blocks_add_repVars_of_alpha_ge_three` (**T6a**,
       `2·(#singleBlockHeads(q)-1) + #repVars(q) ≤ |p| - |q|` for `2 ≤ |p| - |q|`) and
       `conjecture1_of_singleBlocks_le_three_repVars_le_eight_of_alpha_ge_three` (**T6b**,
       `#singleBlockHeads(q) ≤ 3 ∧ #repVars(q) ≤ 8` for all `(p, q)`).
     - Over `|α| ≥ 4`: `conjecture1_of_two_blocks_add_repVars_le_two_diff_of_alpha_ge_four` (**T7a**,
       `2·(#singleBlockHeads(q)-1) + #repVars(q) ≤ 2·(|p| - |q|)` for `2 ≤ |p| - |q|`),
       `conjecture1_of_singleBlocks_le_four_repVars_le_23_of_alpha_ge_four` (**T7b**,
       `#singleBlockHeads(q) ≤ 4 ∧ #repVars(q) ≤ 23` for all `(p, q)`), and
       `conjecture1_of_blocks_add_repVars_le_six_diff_ge_two_of_alpha_ge_four` (**T7c**,
       `#singleBlockHeads(q) + #repVars(q) ≤ 6` for `2 ≤ |p| - |q|`).
     - Constant-free `q` structural 2-coloring (`|p| = |q| + 1`, `totalConsts q = 0`, arbitrary `|α| ≥ 2`):
       `conjecture1_of_one_repVar_constFree_diff_one` (**T8**, `#repVars(q) = 1`, unbounded `#var(p)` and `#singleVars(q)`),
       and `conjecture1_of_blocks_add_repVars_le_six_constFree_of_alpha_ge_four` (**T8b**,
       over `|α| ≥ 4`, `totalConsts q = 0` with `#singleBlockHeads(q) + #repVars(q) ≤ 6` unconditionally for all `(p, q)`).
5. Concrete binary witnesses:
   - `non_subst_binary_inclusion`: `p = x₀ x₁ x₂ x₃ x₄ x₅`, `q = x₀ x₁ x₁ x₂` over `Bool`
     satisfies `L(p) ⊂ L(q)` with no non-erasing substitution `h(q) = p` and `φ(q) = 5 < 6 = φ(p)`.
   - `dead_end_bug_witness`: `p = x₀ x₀` has `StrictChain p 2`, refuting the prior graveyard
     claim that every constant-free pattern of length `n` has inclusion depth `n - 1`.

Open boundary explicitly recorded: Conjecture 1 for non-regular `q` outside the proved block-compressed,
Negative Binomial, and constant-free 2-coloring regimes — e.g. over `|α| = 2` with `#singleBlockHeads(q) = 1, #repVars(q) ≥ 6`
(and `#repVars(q) > |p| - |q|`), `#singleBlockHeads(q) = 2, #repVars(q) ≥ 2` or `#singleBlockHeads(q) ≥ 3, #repVars(q) ≥ 1`
when `4·(#singleBlockHeads(q) - 1) + 2·#repVars(q) > |p| - |q|` (outside `d = 1` with `T1`/`T8`),
over `|α| = 3` for `#singleBlockHeads(q) ≥ 4` or `#repVars(q) ≥ 9` with `2·(#singleBlockHeads(q) - 1) + #repVars(q) > |p| - |q|` (outside `T1`/`T8`),
and over `|α| ≥ 4` outside `b ≤ 4 ∧ r ≤ 23`, `b + r ≤ 6 ∧ d ≥ 2`, `b + r ≤ 6 ∧ totalConsts q = 0`, `2·(b - 1) + r ≤ 2·d`, and `d = 1 ∧ (b ≤ |α| ∨ (r = 1 ∧ totalConsts q = 0))` —
remains open.
-/

namespace PatternDepth

/-- A token in a pattern is either a terminal symbol (`const`) or a variable (`var`). -/
inductive Token (α : Type) where
  | const : α → Token α
  | var : Nat → Token α
  deriving DecidableEq, Repr

/-- A pattern over terminal alphabet `α` is a list of tokens. -/
abbrev Pattern (α : Type) := List (Token α)

/-- A ground substitution assigns a list of terminals to each variable index. -/
abbrev GroundSubst (α : Type) := Nat → List α

/-- A ground substitution is non-erasing if every variable maps to a non-empty string. -/
def NonErasing {α : Type} (σ : GroundSubst α) : Prop :=
  ∀ x, σ x ≠ []

/-- Apply a ground substitution to a pattern. -/
def applyGround {α : Type} (σ : GroundSubst α) : Pattern α → List α
  | [] => []
  | Token.const c :: ps => c :: applyGround σ ps
  | Token.var v :: ps => σ v ++ applyGround σ ps

/-- The non-erasing pattern language `L_α(p)` generated by `p`. -/
def Lang {α : Type} (p : Pattern α) (w : List α) : Prop :=
  ∃ σ : GroundSubst α, NonErasing σ ∧ applyGround σ p = w

/-- Language inclusion `L_α(p) ⊆ L_α(q)`. -/
def LangSub {α : Type} (p q : Pattern α) : Prop :=
  ∀ w, Lang p w → Lang q w

/-- Strict language inclusion `L_α(p) ⊂ L_α(q)`. -/
def LangStrict {α : Type} (p q : Pattern α) : Prop :=
  LangSub p q ∧ ¬ LangSub q p

/-- Language equivalence `L_α(p) = L_α(q)`. -/
def LangEq {α : Type} (p q : Pattern α) : Prop :=
  LangSub p q ∧ LangSub q p

/-- A pattern substitution maps each variable index to a pattern. -/
abbrev PatSubst (α : Type) := Nat → Pattern α

/-- A pattern substitution is non-erasing if every variable maps to a non-empty pattern. -/
def PatNonErasing {α : Type} (h : PatSubst α) : Prop :=
  ∀ x, h x ≠ []

/-- Apply a pattern substitution to a pattern. -/
def applyPat {α : Type} (h : PatSubst α) : Pattern α → Pattern α
  | [] => []
  | Token.const c :: ps => Token.const c :: applyPat h ps
  | Token.var v :: ps => h v ++ applyPat h ps

/-- Extract the deduplicated list of variable indices occurring in `p`. -/
def vars {α : Type} : Pattern α → List Nat
  | [] => []
  | Token.const _ :: ps => vars ps
  | Token.var v :: ps =>
      let rest := vars ps
      if v ∈ rest then rest else v :: rest

/-- Number of distinct variables occurring in `p`. -/
def numVars {α : Type} (p : Pattern α) : Nat :=
  (vars p).length

/-- Wei Luo's combinatorial measure `φ(p) = 2|p| - #var(p)`. -/
def phi {α : Type} (p : Pattern α) : Nat :=
  2 * p.length - numVars p

/-- Count of occurrences of terminal `c` in `p`. -/
def constCount {α : Type} [DecidableEq α] (c : α) : Pattern α → Nat
  | [] => 0
  | Token.const d :: ps => (if d = c then 1 else 0) + constCount c ps
  | Token.var _ :: ps => constCount c ps

/-- Total number of constant tokens in `p`. -/
def totalConsts {α : Type} : Pattern α → Nat
  | [] => 0
  | Token.const _ :: ps => 1 + totalConsts ps
  | Token.var _ :: ps => totalConsts ps

/-- Number of occurrences of variable `v` in `p`. -/
def varOcc {α : Type} (v : Nat) : Pattern α → Nat
  | [] => 0
  | Token.const _ :: ps => varOcc v ps
  | Token.var u :: ps => (if u = v then 1 else 0) + varOcc v ps

/-- A pattern is regular (read-once) if every variable appears at most once. -/
def IsRegular {α : Type} (p : Pattern α) : Prop :=
  ∀ v, varOcc v p ≤ 1

/-- Strict inclusion chain of length `k` from a universal pattern (`L(u) = L(x₀)`) down to `p`. -/
inductive StrictChain {α : Type} : Pattern α → Nat → Prop where
  | base (u : Pattern α) : LangEq u [Token.var 0] → StrictChain u 0
  | step {p q : Pattern α} {k : Nat} : StrictChain q k → LangStrict p q → StrictChain p (k + 1)

/-- Question 2 of Wei Luo (2005): for every non-empty pattern `p`, `ID_α(p) = φ(p) - 1`. -/
def Question2 (α : Type) : Prop :=
  ∀ p : Pattern α, p ≠ [] → StrictChain p (phi p - 1) ∧ ∀ k, StrictChain p k → k ≤ phi p - 1

/-- Conjecture 1 of Wei Luo (2005): strict inclusion strictly increases `φ`. -/
def Conjecture1 (α : Type) : Prop :=
  ∀ p q : Pattern α, p ≠ [] → q ≠ [] → LangStrict p q → phi q < phi p

/-! ## Elementary List, Arithmetic, and Counting Helpers -/

theorem strong_nat_ind (P : Nat → Prop) (step : ∀ n, (∀ m, m < n → P m) → P n) :
    ∀ n, P n := by
  have hle : ∀ k m, m < k → P m := by
    intro k
    induction k with
    | zero => intro m hm; cases hm
    | succ k ih =>
        intro m hm
        by_cases hmk : m < k
        · exact ih m hmk
        · have heq : m = k := by omega
          subst heq
          exact step m ih
  intro n
  exact hle (n + 1) n (Nat.lt_succ_self n)

theorem len_pos_of_ne_nil {β : Type} {l : List β} (h : l ≠ []) : 1 ≤ l.length := by
  cases l with
  | nil => exact absurd rfl h
  | cons _ _ => simp

theorem take_exact_len {β : Type} {l₁ l₂ : List β} :
    List.take l₁.length (l₁ ++ l₂) = l₁ := by
  induction l₁ with
  | nil => simp
  | cons x xs ih => simp [ih]

theorem drop_exact_len {β : Type} {l₁ l₂ : List β} :
    List.drop l₁.length (l₁ ++ l₂) = l₂ := by
  induction l₁ with
  | nil => simp
  | cons x xs ih => simp [ih]

theorem eq_singleton_of_len_one {β : Type} {l : List β} (h : l.length = 1) :
    ∃ x : β, l = [x] := by
  match l with
  | [x] => exact ⟨x, rfl⟩
  | [] => simp at h
  | _ :: _ :: _ => simp at h

theorem erase_length_of_mem {β : Type} [DecidableEq β] {x : β} {l : List β} (hx : x ∈ l) :
    (l.erase x).length + 1 = l.length := by
  induction l with
  | nil => cases hx
  | cons a as ih =>
      simp only [List.erase_cons]
      by_cases hax : a = x
      · subst hax; simp
      · have hbeq : (a == x) = false := beq_false_of_ne hax
        rw [hbeq]
        change (a :: as.erase x).length + 1 = (a :: as).length
        cases List.mem_cons.mp hx with
        | inl heq => exact absurd heq.symm hax
        | inr hmem =>
            have := ih hmem
            simp only [List.length_cons]
            omega

theorem nodup_erase_of_nodup {β : Type} [DecidableEq β] {x : β} {l : List β}
    (hnd : l.Nodup) : (l.erase x).Nodup := by
  induction l with
  | nil => simp
  | cons a as ih =>
      have hnd' := List.nodup_cons.mp hnd
      simp only [List.erase_cons]
      by_cases hax : a = x
      · subst hax; simp [hnd'.2]
      · have hbeq : (a == x) = false := beq_false_of_ne hax
        rw [hbeq]
        change (a :: as.erase x).Nodup
        exact List.nodup_cons.mpr ⟨fun hm => hnd'.1 (List.mem_of_mem_erase hm), ih hnd'.2⟩

theorem nodup_of_erase_nodup {β : Type} [DecidableEq β] {x : β} {l : List β}
    (hx : x ∈ l) (hnd_er : (l.erase x).Nodup) (hx_not : x ∉ l.erase x) : l.Nodup := by
  induction l with
  | nil => cases hx
  | cons a as ih =>
      simp only [List.erase_cons] at hnd_er hx_not
      by_cases hax : a = x
      · subst hax; simp at hnd_er hx_not
        exact List.nodup_cons.mpr ⟨hx_not, hnd_er⟩
      · have hbeq : (a == x) = false := beq_false_of_ne hax
        rw [hbeq] at hnd_er hx_not
        change (a :: as.erase x).Nodup at hnd_er
        change x ∉ (a :: as.erase x) at hx_not
        have hnd' := List.nodup_cons.mp hnd_er
        have hxas : x ∈ as := by
          cases List.mem_cons.mp hx with
          | inl heq => exact absurd heq.symm hax
          | inr hm => exact hm
        have hna : a ∉ as := fun ha => hnd'.1 ((List.mem_erase_of_ne hax).mpr ha)
        exact List.nodup_cons.mpr ⟨hna, ih hxas hnd'.2 (fun h => hx_not (List.mem_cons_of_mem _ h))⟩

theorem nodup_length_le_of_subset {β : Type} [DecidableEq β] {l₁ l₂ : List β}
    (hn : l₁.Nodup) (hsub : ∀ x, x ∈ l₁ → x ∈ l₂) : l₁.length ≤ l₂.length := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons x xs ih =>
      have hx : x ∈ l₂ := hsub x (List.mem_cons_self ..)
      have hnd := List.nodup_cons.mp hn
      have hxs : ∀ y, y ∈ xs → y ∈ l₂.erase x := fun y hy =>
        (List.mem_erase_of_ne (fun heq => hnd.1 (by rw [← heq]; exact hy))).mpr
          (hsub y (List.mem_cons_of_mem _ hy))
      have hle := ih hnd.2 hxs
      have hlen := erase_length_of_mem hx
      simp only [List.length_cons]
      omega

theorem nodup_pigeonhole {β : Type} [DecidableEq β] (l₁ l₂ : List β)
    (hn1 : l₁.Nodup) (hlen : l₁.length = l₂.length) (hsub : ∀ x, x ∈ l₁ → x ∈ l₂) :
    (∀ y, y ∈ l₂ → y ∈ l₁) ∧ l₂.Nodup := by
  induction l₁ generalizing l₂ with
  | nil =>
      cases l₂ with
      | nil => exact ⟨(fun _ h => by cases h), List.nodup_nil⟩
      | cons _ _ => simp at hlen
  | cons x xs ih =>
      have hnd := List.nodup_cons.mp hn1
      have hx : x ∈ l₂ := hsub x (List.mem_cons_self ..)
      have hxs : ∀ y, y ∈ xs → y ∈ l₂.erase x := fun y hy =>
        (List.mem_erase_of_ne (fun h => hnd.1 (by rw [← h]; exact hy))).mpr
          (hsub y (List.mem_cons_of_mem _ hy))
      have hler := erase_length_of_mem hx
      have hlen_er : xs.length = (l₂.erase x).length := by simp at hlen; omega
      obtain ⟨hsurj, hnd_er⟩ := ih (l₂.erase x) hnd.2 hlen_er hxs
      have hx_not : x ∉ l₂.erase x := fun h => hnd.1 (hsurj x h)
      refine ⟨?_, nodup_of_erase_nodup hx hnd_er hx_not⟩
      intro y hy
      by_cases hyx : y = x
      · subst hyx; exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (hsurj y ((List.mem_erase_of_ne hyx).mpr hy))

theorem nodup_of_surj_le {β : Type} [DecidableEq β] (nd l : List β)
    (hnd : nd.Nodup) (hle : l.length ≤ nd.length) (hsurj : ∀ x, x ∈ nd → x ∈ l) : l.Nodup := by
  have hle2 := nodup_length_le_of_subset hnd hsurj
  have heq : nd.length = l.length := by omega
  exact (nodup_pigeonhole nd l hnd heq hsurj).2

theorem nodup_map_of_inj {β γ δ : Type} (l : List β) (f : β → γ) (g : β → δ)
    (hnd : (l.map f).Nodup) (hinj : ∀ a ∈ l, ∀ b ∈ l, g a = g b → f a = f b) :
    (l.map g).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      have hnd' := List.nodup_cons.mp hnd
      simp only [List.map_cons, List.nodup_cons, List.mem_map]
      refine ⟨?_, ih hnd'.2 (fun a ha b hb => hinj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))⟩
      rintro ⟨y, hy, hgy⟩
      have hfy := hinj y (List.mem_cons_of_mem _ hy) x (List.mem_cons_self ..) hgy
      exact hnd'.1 (List.mem_map.mpr ⟨y, hy, hfy⟩)

theorem sum_map_add {β : Type} (f g : β → Nat) (l : List β) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp [ih]; omega

theorem sum_map_le {β : Type} (f g : β → Nat) (l : List β) (hle : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
      have ha := hle a (List.mem_cons_self ..)
      have has := ih (fun x hx => hle x (List.mem_cons_of_mem _ hx))
      simp only [List.map_cons, List.sum_cons]
      omega

theorem zip_mem_of_idx {β γ : Type} {l₁ : List β} {l₂ : List γ} {k : Nat}
    (hk1 : k < l₁.length) (hk2 : k < l₂.length) :
    (l₁[k], l₂[k]) ∈ List.zip l₁ l₂ := by
  induction k generalizing l₁ l₂ with
  | zero =>
      cases l₁ with
      | nil => simp at hk1
      | cons a as =>
          cases l₂ with
          | nil => simp at hk2
          | cons b bs => simp [List.zip]
  | succ k ih =>
      cases l₁ with
      | nil => simp at hk1
      | cons a as =>
          cases l₂ with
          | nil => simp at hk2
          | cons b bs =>
              simp only [List.zip, List.zipWith_cons_cons, List.mem_cons]
              exact Or.inr (ih (by simp at hk1; omega) (by simp at hk2; omega))

theorem idx_of_mem_zip {β γ : Type} {l₁ : List β} {l₂ : List γ} (hl : l₁.length = l₂.length)
    {x : β × γ} (hx : x ∈ List.zip l₁ l₂) :
    ∃ (j : Nat) (hj : j < l₂.length), x = (l₁[j]'(hl ▸ hj), l₂[j]) := by
  induction l₁ generalizing l₂ with
  | nil =>
      cases l₂ with
      | nil => simp [List.zip] at hx
      | cons _ _ => simp at hl
  | cons a as ih =>
      cases l₂ with
      | nil => simp at hl
      | cons b bs =>
          simp only [List.zip, List.zipWith_cons_cons, List.mem_cons] at hx
          cases hx with
          | inl hxa => subst hxa; exact ⟨0, by simp, rfl⟩
          | inr hxs =>
              simp only [List.length_cons, Nat.succ.injEq] at hl
              obtain ⟨j, hj, rfl⟩ := ih hl hxs
              exact ⟨j + 1, by simp; omega, rfl⟩

theorem find?_isSome_of_mem {β : Type} {p : β → Bool} {l : List β}
    (hex : ∃ x ∈ l, p x = true) : (l.find? p).isSome = true := by
  obtain ⟨x, hx, hpx⟩ := hex
  induction l with
  | nil => cases hx
  | cons a as ih =>
      simp only [List.find?]
      cases hx with
      | head => simp [hpx]
      | tail _ hm =>
          cases hpa : p a with
          | true => simp
          | false => simp [ih hm]

theorem find?_eq_none_of_forall {β : Type} {p : β → Bool} {l : List β}
    (hall : ∀ x ∈ l, p x = false) : l.find? p = none := by
  induction l with
  | nil => rfl
  | cons a as ih =>
      simp only [List.find?, hall a (List.mem_cons_self ..)]
      exact ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))

/-! ## Boolean Substitution Enumeration -/

def allBoolSubsts (vs : List Nat) {α : Type} (a₀ a₁ : α) : List (GroundSubst α) :=
  match vs with
  | [] => [fun _ => [a₀]]
  | v :: rest =>
      let prev := allBoolSubsts rest a₀ a₁
      prev.map (fun σ u => if u = v then [a₀] else σ u) ++
      prev.map (fun σ u => if u = v then [a₁] else σ u)

theorem allBoolSubsts_length {α : Type} (vs : List Nat) (a₀ a₁ : α) :
    (allBoolSubsts vs a₀ a₁).length = 2 ^ vs.length := by
  induction vs with
  | nil => simp [allBoolSubsts]
  | cons v rest ih =>
      simp only [allBoolSubsts, List.length_append, List.length_map, List.length_cons, ih,
        Nat.pow_succ]
      omega

theorem allBoolSubsts_nonErasing {α : Type} (vs : List Nat) (a₀ a₁ : α) :
    ∀ σ ∈ allBoolSubsts vs a₀ a₁, NonErasing σ := by
  induction vs with
  | nil =>
      intro σ hσ x
      simp only [allBoolSubsts, List.mem_singleton] at hσ
      subst hσ
      intro h; cases h
  | cons v rest ih =>
      intro σ hσ x
      simp only [allBoolSubsts, List.mem_append, List.mem_map] at hσ
      rcases hσ with ⟨τ, hτ, rfl⟩ | ⟨τ, hτ, rfl⟩
      · dsimp; split
        · intro h; cases h
        · exact ih τ hτ x
      · dsimp; split
        · intro h; cases h
        · exact ih τ hτ x

theorem allBoolSubsts_unit {α : Type} (vs : List Nat) (a₀ a₁ : α) :
    ∀ σ ∈ allBoolSubsts vs a₀ a₁, ∀ x, (σ x).length = 1 := by
  induction vs with
  | nil =>
      intro σ hσ x
      simp only [allBoolSubsts, List.mem_singleton] at hσ
      subst hσ; rfl
  | cons v rest ih =>
      intro σ hσ x
      simp only [allBoolSubsts, List.mem_append, List.mem_map] at hσ
      rcases hσ with ⟨τ, hτ, rfl⟩ | ⟨τ, hτ, rfl⟩
      · dsimp; split
        · rfl
        · exact ih τ hτ x
      · dsimp; split
        · rfl
        · exact ih τ hτ x

theorem allBoolSubsts_only_vals {α : Type} (vs : List Nat) (a₀ a₁ : α) :
    ∀ σ ∈ allBoolSubsts vs a₀ a₁, ∀ x, σ x = [a₀] ∨ σ x = [a₁] := by
  induction vs with
  | nil =>
      intro σ hσ x
      simp only [allBoolSubsts, List.mem_singleton] at hσ
      subst hσ; exact Or.inl rfl
  | cons v rest ih =>
      intro σ hσ x
      simp only [allBoolSubsts, List.mem_append, List.mem_map] at hσ
      rcases hσ with ⟨τ, hτ, rfl⟩ | ⟨τ, hτ, rfl⟩
      · dsimp; split
        · exact Or.inl rfl
        · exact ih τ hτ x
      · dsimp; split
        · exact Or.inr rfl
        · exact ih τ hτ x

theorem allBoolSubsts_const_outside {α : Type} (vs : List Nat) (a₀ a₁ : α) :
    ∀ σ ∈ allBoolSubsts vs a₀ a₁, ∀ x, x ∉ vs → σ x = [a₀] := by
  induction vs with
  | nil =>
      intro σ hσ x _
      simp only [allBoolSubsts, List.mem_singleton] at hσ
      subst hσ; rfl
  | cons v rest ih =>
      intro σ hσ x hx
      have hx1 : x ≠ v := fun h => hx (h ▸ List.mem_cons_self ..)
      have hx2 : x ∉ rest := fun h => hx (List.mem_cons_of_mem _ h)
      simp only [allBoolSubsts, List.mem_append, List.mem_map] at hσ
      rcases hσ with ⟨τ, hτ, rfl⟩ | ⟨τ, hτ, rfl⟩
      · dsimp; simp [hx1, ih τ hτ x hx2]
      · dsimp; simp [hx1, ih τ hτ x hx2]

theorem allBoolSubsts_eval_nodup {α : Type} (a₀ a₁ : α) (h01 : a₀ ≠ a₁)
    (vs : List Nat) (hnd : vs.Nodup) :
    ((allBoolSubsts vs a₀ a₁).map (fun σ => vs.map σ)).Nodup := by
  induction vs with
  | nil => simp [allBoolSubsts]
  | cons v rest ih =>
      have hnd' := List.nodup_cons.mp hnd
      have ih_rest := ih hnd'.2
      simp only [allBoolSubsts, List.map_append, List.map_map]
      have hmap_branch : ∀ c : α, ∀ τ : GroundSubst α,
          (v :: rest).map (fun u => if u = v then [c] else τ u) = [c] :: rest.map τ := by
        intro c τ
        simp only [List.map_cons, ite_true, List.cons.injEq, true_and]
        have hnot_in : v ∉ rest := hnd'.1
        clear ih_rest ih hnd hnd'
        induction rest with
        | nil => rfl
        | cons r rs ihr =>
            have hrv : r ≠ v := fun h => hnot_in (by rw [h]; exact List.mem_cons_self ..)
            simp only [List.map_cons, hrv, ite_false]
            congr 1
            exact ihr (fun h => hnot_in (List.mem_cons_of_mem _ h))
      have hnd0 : ((allBoolSubsts rest a₀ a₁).map (fun τ => (v :: rest).map (fun u => if u = v then [a₀] else τ u))).Nodup := by
        apply nodup_map_of_inj _ (fun τ => rest.map τ) _ ih_rest
        intro σ _ τ _ heq
        rw [hmap_branch a₀ σ, hmap_branch a₀ τ] at heq
        exact (List.cons.inj heq).2
      have hnd1 : ((allBoolSubsts rest a₀ a₁).map (fun τ => (v :: rest).map (fun u => if u = v then [a₁] else τ u))).Nodup := by
        apply nodup_map_of_inj _ (fun τ => rest.map τ) _ ih_rest
        intro σ _ τ _ heq
        rw [hmap_branch a₁ σ, hmap_branch a₁ τ] at heq
        exact (List.cons.inj heq).2
      have hdisj : ∀ a ∈ (allBoolSubsts rest a₀ a₁).map (fun σ => (v :: rest).map (fun u => if u = v then [a₀] else σ u)),
          ∀ b ∈ (allBoolSubsts rest a₀ a₁).map (fun σ => (v :: rest).map (fun u => if u = v then [a₁] else σ u)),
          a ≠ b := by
        intro a ha b hb heq
        obtain ⟨σ₀, _, rfl⟩ := List.mem_map.mp ha
        obtain ⟨σ₁, _, rfl⟩ := List.mem_map.mp hb
        rw [hmap_branch a₀ σ₀, hmap_branch a₁ σ₁] at heq
        have hhead := (List.cons.inj heq).1
        exact h01 (List.cons.inj hhead).1
      exact List.nodup_append.mpr ⟨hnd0, hnd1, hdisj⟩

theorem const_subst_mem_allBoolSubsts {α : Type} (vs : List Nat) (a₀ a₁ : α) :
    ∃ σ₀ ∈ allBoolSubsts vs a₀ a₁, ∀ x, σ₀ x = [a₀] := by
  induction vs with
  | nil => exact ⟨fun _ => [a₀], List.mem_singleton.mpr rfl, fun _ => rfl⟩
  | cons v rest ih =>
      obtain ⟨τ, hτ, hτ0⟩ := ih
      refine ⟨fun u => if u = v then [a₀] else τ u, ?_, ?_⟩
      · simp only [allBoolSubsts, List.mem_append, List.mem_map]
        exact Or.inl ⟨τ, hτ, rfl⟩
      · intro x; dsimp; split
        · rfl
        · exact hτ0 x

/-! ## Basic Structural Lemmas on `vars`, `numVars`, `phi`, `totalConsts` -/

theorem vars_nodup {α : Type} (p : Pattern α) : (vars p).Nodup := by
  induction p with
  | nil => simp [vars]
  | cons t ps ih =>
      cases t with
      | const _ => simpa [vars] using ih
      | var v =>
          dsimp [vars]
          split
          · exact ih
          · exact List.nodup_cons.mpr ⟨by assumption, ih⟩

theorem mem_vars_iff {α : Type} {p : Pattern α} {v : Nat} :
    v ∈ vars p ↔ Token.var v ∈ p := by
  induction p with
  | nil => simp [vars]
  | cons t ps ih =>
      cases t with
      | const _ => simp [vars, ih]
      | var u =>
          dsimp [vars]
          split
          · rename_i hu
            simp only [List.mem_cons, Token.var.injEq, ih]
            constructor
            · intro h; exact Or.inr h
            · intro h; cases h with
              | inl heq => subst heq; exact ih.mp hu
              | inr hmem => exact hmem
          · simp [List.mem_cons, ih]

theorem numVars_le_length {α : Type} (p : Pattern α) : numVars p ≤ p.length := by
  induction p with
  | nil => simp [numVars, vars]
  | cons t ps ih =>
      cases t with
      | const _ =>
          simp only [numVars, vars, List.length_cons]
          exact Nat.le_succ_of_le ih
      | var v =>
          simp only [numVars, vars, List.length_cons]
          split
          · exact Nat.le_succ_of_le ih
          · simp only [List.length_cons]
            exact Nat.succ_le_succ ih

theorem phi_pos {α : Type} {p : Pattern α} (hp : p ≠ []) : 1 ≤ phi p := by
  have hle := numVars_le_length p
  have hlen := len_pos_of_ne_nil hp
  unfold phi
  omega

theorem totalConsts_append {α : Type} (p₁ p₂ : Pattern α) :
    totalConsts (p₁ ++ p₂) = totalConsts p₁ + totalConsts p₂ := by
  induction p₁ with
  | nil => simp [totalConsts]
  | cons t ps ih =>
      cases t with
      | const _ => simp [totalConsts, ih]; omega
      | var _ => simp [totalConsts, ih]

theorem totalConsts_add_numVars_le {α : Type} (p : Pattern α) :
    totalConsts p + numVars p ≤ p.length := by
  induction p with
  | nil => simp [totalConsts, numVars, vars]
  | cons t ps ih =>
      cases t with
      | const _ =>
          simp only [totalConsts, numVars, vars, List.length_cons] at ih ⊢
          omega
      | var v =>
          simp only [totalConsts, numVars, vars, List.length_cons] at ih ⊢
          split
          · omega
          · simp only [List.length_cons]; omega

theorem varOcc_pos_iff {α : Type} {v : Nat} {p : Pattern α} :
    1 ≤ varOcc v p ↔ Token.var v ∈ p := by
  induction p with
  | nil => simp [varOcc]
  | cons t ps ih =>
      cases t with
      | const _ => simp [varOcc, ih]
      | var u =>
          simp only [varOcc, List.mem_cons, Token.var.injEq]
          split
          · rename_i heq; subst heq
            constructor
            · intro _; exact Or.inl rfl
            · intro _; omega
          · rename_i hne
            constructor
            · intro h; exact Or.inr (ih.mp (by omega))
            · intro h; cases h with
              | inl heq => exact absurd heq.symm hne
              | inr hmem => have := ih.mpr hmem; omega

theorem varOcc_zero_of_not_mem {α : Type} {v : Nat} {p : Pattern α} (h : Token.var v ∉ p) :
    varOcc v p = 0 := by
  have hnot : ¬ (1 ≤ varOcc v p) := fun h1 => h (varOcc_pos_iff.mp h1)
  omega

theorem sum_map_zero_of_forall {β : Type} (l : List β) (f : β → Nat) (hf : ∀ x ∈ l, f x = 0) :
    (l.map f).sum = 0 := by
  induction l with
  | nil => rfl
  | cons a as ih =>
      simp [hf a (List.mem_cons_self ..), ih (fun x hx => hf x (List.mem_cons_of_mem _ hx))]

theorem sum_map_indicator_of_nodup {β : Type} [DecidableEq β] (l : List β) (hnd : l.Nodup)
    (u : β) (hu : u ∈ l) (w : Nat) :
    (l.map (fun v => if u = v then w else 0)).sum = w := by
  induction l with
  | nil => cases hu
  | cons a as ih =>
      have hnd' := List.nodup_cons.mp hnd
      simp only [List.map_cons, List.sum_cons]
      cases List.mem_cons.mp hu with
      | inl hua =>
          subst hua
          have h0 : (as.map (fun v => if u = v then w else 0)).sum = 0 :=
            sum_map_zero_of_forall as _ (fun v hv => by
              have hne : u ≠ v := fun heq => hnd'.1 (heq ▸ hv)
              simp [hne])
          simp [h0]
      | inr huas =>
          have hau : u ≠ a := fun heq => hnd'.1 (heq ▸ huas)
          simp [hau, ih hnd'.2 huas]

theorem sum_map_indicator_le_of_nodup {β : Type} [DecidableEq β] (l : List β) (hnd : l.Nodup)
    (u : β) (w : Nat) :
    (l.map (fun v => if u = v then w else 0)).sum ≤ w := by
  by_cases hu : u ∈ l
  · rw [sum_map_indicator_of_nodup l hnd u hu w]
    omega
  · rw [sum_map_zero_of_forall l _ (fun v hv => by
      have hne : u ≠ v := fun heq => hu (heq ▸ hv)
      simp [hne])]
    omega

theorem sum_varOcc_eq {α : Type} {p : Pattern α} :
    ∀ vs : List Nat, vs.Nodup → (∀ v, Token.var v ∈ p → v ∈ vs) →
      (vs.map (fun v => varOcc v p)).sum + totalConsts p = p.length := by
  induction p with
  | nil =>
      intro vs _ _
      have h0 : (vs.map (fun _ => 0)).sum = 0 := sum_map_zero_of_forall vs _ (fun _ _ => rfl)
      simp [varOcc, totalConsts, h0]
  | cons t ps ih =>
      intro vs hnd hsub
      cases t with
      | const c =>
          have hih := ih vs hnd (fun v hv => hsub v (List.mem_cons_of_mem _ hv))
          simp only [varOcc, totalConsts, List.length_cons] at hih ⊢
          omega
      | var u =>
          have hih := ih vs hnd (fun v hv => hsub v (List.mem_cons_of_mem _ hv))
          have hu : u ∈ vs := hsub u (List.mem_cons_self ..)
          have hind_sum := sum_map_indicator_of_nodup vs hnd u hu 1
          have hmap_eq : vs.map (fun v => varOcc v (Token.var u :: ps)) =
              vs.map (fun v => (if u = v then 1 else 0) + varOcc v ps) := rfl
          rw [hmap_eq, sum_map_add, hind_sum]
          simp only [totalConsts, List.length_cons]
          omega

theorem regular_length_eq {α : Type} {p : Pattern α} (hreg : IsRegular p) :
    numVars p + totalConsts p = p.length := by
  have hsum := sum_varOcc_eq (vars p) (vars_nodup p) (fun v hv => mem_vars_iff.mpr hv)
  have hle : ((vars p).map (fun v => varOcc v p)).sum ≤ (vars p).length := by
    have hgen : ∀ l : List Nat, (∀ v ∈ l, varOcc v p ≤ 1) → (l.map (fun v => varOcc v p)).sum ≤ l.length := by
      intro l hl
      induction l with
      | nil => simp
      | cons a as ihl =>
          have ha := hl a (List.mem_cons_self ..)
          have has := ihl (fun v hv => hl v (List.mem_cons_of_mem _ hv))
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          omega
    exact hgen (vars p) (fun v _ => hreg v)
  have hge : (vars p).length ≤ ((vars p).map (fun v => varOcc v p)).sum := by
    have hgen : ∀ l : List Nat, (∀ v ∈ l, 1 ≤ varOcc v p) → l.length ≤ (l.map (fun v => varOcc v p)).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons a as ihl =>
          have ha := hl a (List.mem_cons_self ..)
          have has := ihl (fun v hv => hl v (List.mem_cons_of_mem _ hv))
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          omega
    exact hgen (vars p) (fun v hv => varOcc_pos_iff.mpr (mem_vars_iff.mp hv))
  unfold numVars
  omega

/-! ## Substitution and Length Lemmas -/

theorem applyGround_append {α : Type} (σ : GroundSubst α) (p₁ p₂ : Pattern α) :
    applyGround σ (p₁ ++ p₂) = applyGround σ p₁ ++ applyGround σ p₂ := by
  induction p₁ with
  | nil => simp [applyGround]
  | cons t ps ih =>
      cases t <;> simp [applyGround, ih, List.append_assoc]

theorem applyPat_append {α : Type} (h : PatSubst α) (p₁ p₂ : Pattern α) :
    applyPat h (p₁ ++ p₂) = applyPat h p₁ ++ applyPat h p₂ := by
  induction p₁ with
  | nil => simp [applyPat]
  | cons t ps ih =>
      cases t <;> simp [applyPat, ih, List.append_assoc]

theorem applyGround_applyPat {α : Type} (σ : GroundSubst α) (h : PatSubst α) (q : Pattern α) :
    applyGround σ (applyPat h q) = applyGround (fun v => applyGround σ (h v)) q := by
  induction q with
  | nil => simp [applyPat, applyGround]
  | cons t qs ih =>
      cases t with
      | const c => simp [applyPat, applyGround, ih]
      | var v => simp [applyPat, applyGround, applyGround_append, ih]

theorem applyGround_nonempty {α : Type} {σ : GroundSubst α} (hσ : NonErasing σ)
    {p : Pattern α} (hp : p ≠ []) : applyGround σ p ≠ [] := by
  cases p with
  | nil => exact absurd rfl hp
  | cons t ps =>
      cases t with
      | const _ => simp [applyGround]
      | var v =>
          simp only [applyGround, ne_eq, List.append_eq_nil_iff]
          intro ⟨h1, _⟩
          exact hσ v h1

theorem patSubst_langSub {α : Type} {q : Pattern α} {h : PatSubst α}
    (hh : PatNonErasing h) : LangSub (applyPat h q) q := by
  intro w ⟨σ, hσ, hw⟩
  refine ⟨fun v => applyGround σ (h v), ?_, ?_⟩
  · intro x
    exact applyGround_nonempty hσ (hh x)
  · rw [← applyGround_applyPat, hw]

theorem applyGround_congr {α : Type} {σ τ : GroundSubst α} {p : Pattern α}
    (h : ∀ v, Token.var v ∈ p → σ v = τ v) :
    applyGround σ p = applyGround τ p := by
  induction p with
  | nil => rfl
  | cons t ps ih =>
      cases t with
      | const _ =>
          simp only [applyGround]
          congr 1
          exact ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
      | var v =>
          simp only [applyGround]
          rw [h v (List.mem_cons_self ..), ih (fun u hu => h u (List.mem_cons_of_mem _ hu))]

theorem length_le_applyGround {α : Type} {σ : GroundSubst α} (hσ : NonErasing σ)
    (p : Pattern α) : p.length ≤ (applyGround σ p).length := by
  induction p with
  | nil => simp [applyGround]
  | cons t ps ih =>
      cases t with
      | const _ =>
          simp only [applyGround, List.length_cons]
          exact Nat.succ_le_succ ih
      | var v =>
          simp only [applyGround, List.length_append, List.length_cons]
          have hv := len_pos_of_ne_nil (hσ v)
          omega

theorem length_applyGround_const {α : Type} (a : α) (p : Pattern α) :
    (applyGround (fun _ => [a]) p).length = p.length := by
  induction p with
  | nil => simp [applyGround]
  | cons t ps ih =>
      cases t with
      | const _ => simp [applyGround, ih]
      | var _ => simp [applyGround, ih]

theorem length_applyGround_unit {α : Type} {σ : GroundSubst α}
    (h1 : ∀ v, (σ v).length = 1) (p : Pattern α) :
    (applyGround σ p).length = p.length := by
  induction p with
  | nil => simp [applyGround]
  | cons t ps ih =>
      cases t with
      | const _ => simp [applyGround, ih]
      | var v =>
          simp only [applyGround, List.length_append, List.length_cons]
          have := h1 v
          omega

theorem length_le_of_langSub {α : Type} (a : α) {p q : Pattern α} (hsub : LangSub p q) :
    q.length ≤ p.length := by
  have hw : Lang p (applyGround (fun _ => [a]) p) :=
    ⟨fun _ => [a], (fun _ h => by cases h), rfl⟩
  obtain ⟨σ, hσ, hq⟩ := hsub _ hw
  have h1 := length_le_applyGround hσ q
  rw [hq, length_applyGround_const] at h1
  exact h1

theorem applyGround_len_eq_iff {α : Type} {σ : GroundSubst α} (hσ : NonErasing σ)
    {p : Pattern α} :
    (applyGround σ p).length = p.length ↔ ∀ v, Token.var v ∈ p → (σ v).length = 1 := by
  induction p with
  | nil => simp [applyGround]
  | cons t ps ih =>
      cases t with
      | const _ =>
          simp only [applyGround, List.length_cons, Nat.succ.injEq, List.mem_cons,
            reduceCtorEq, false_or]
          exact ih
      | var v =>
          simp only [applyGround, List.length_append, List.length_cons, List.mem_cons,
            Token.var.injEq]
          have hv := len_pos_of_ne_nil (hσ v)
          have hps := length_le_applyGround hσ ps
          constructor
          · intro hlen u hu
            have hv1 : (σ v).length = 1 := by omega
            have hps1 : (applyGround σ ps).length = ps.length := by omega
            cases hu with
            | inl heq => subst heq; exact hv1
            | inr hmem => exact (ih.mp hps1) u hmem
          · intro hall
            have hv1 := hall v (Or.inl rfl)
            have hps1 := ih.mpr (fun u hu => hall u (Or.inr hu))
            omega

theorem var_eq_of_applyGround_eq {α : Type} {σ τ : GroundSubst α} (hσ : NonErasing σ) (hτ : NonErasing τ)
    {pat : Pattern α} (heq : applyGround σ pat = applyGround τ pat)
    (hσlen : (applyGround σ pat).length = pat.length)
    (hτlen : (applyGround τ pat).length = pat.length)
    {v : Nat} (hv : Token.var v ∈ pat) : σ v = τ v := by
  induction pat with
  | nil => cases hv
  | cons t ts ih =>
      cases t with
      | const _ =>
          simp only [List.mem_cons, reduceCtorEq, false_or] at hv
          simp only [applyGround, List.cons.injEq] at heq
          simp only [applyGround, List.length_cons, Nat.succ.injEq] at hσlen hτlen
          exact ih heq.2 hσlen hτlen hv
      | var u =>
          simp only [applyGround] at heq
          simp only [applyGround, List.length_append, List.length_cons] at hσlen hτlen
          have hσts := length_le_applyGround hσ ts
          have hτts := length_le_applyGround hτ ts
          have hσu1 := len_pos_of_ne_nil (hσ u)
          have hτu1 := len_pos_of_ne_nil (hτ u)
          have hu_σ : (σ u).length = 1 := by omega
          have hu_τ : (τ u).length = 1 := by omega
          have hhead : σ u = τ u := by
            have htk := congrArg (List.take 1) heq
            rw [← hu_σ, take_exact_len, hu_σ, ← hu_τ, take_exact_len] at htk
            exact htk
          have htail : applyGround σ ts = applyGround τ ts := by
            have hdr := congrArg (List.drop 1) heq
            rw [← hu_σ, drop_exact_len, hu_σ, ← hu_τ, drop_exact_len] at hdr
            exact hdr
          have hσts' : (applyGround σ ts).length = ts.length := by omega
          have hτts' : (applyGround τ ts).length = ts.length := by omega
          cases List.mem_cons.mp hv with
          | inl huv => cases huv; exact hhead
          | inr hmem => exact ih htail hσts' hτts' hmem

theorem getElem_applyGround_unit {α : Type} {σ : GroundSubst α}
    (h1 : ∀ x, (σ x).length = 1) (r : Pattern α) (k : Nat)
    (hk : k < r.length) (hw : k < (applyGround σ r).length) :
    (applyGround σ r)[k]'hw = match r[k]'hk with
      | Token.const c => c
      | Token.var x => (σ x)[0]'(by rw [h1 x]; omega) := by
  induction k generalizing r with
  | zero =>
      cases r with
      | nil => simp at hk
      | cons t ts =>
          cases t with
          | const _ => simp [applyGround]
          | var x =>
              obtain ⟨c, hc⟩ := eq_singleton_of_len_one (h1 x)
              simp [applyGround, hc]
  | succ k ih =>
      cases r with
      | nil => simp at hk
      | cons t ts =>
          cases t with
          | const _ =>
              simp only [applyGround, List.getElem_cons_succ]
              exact ih ts (by simp at hk; omega) (by simp [applyGround] at hw; omega)
          | var x =>
              obtain ⟨c, hc⟩ := eq_singleton_of_len_one (h1 x)
              simp only [applyGround, hc, List.singleton_append, List.getElem_cons_succ]
              exact ih ts (by simp at hk; omega) (by simp [applyGround, hc] at hw; omega)

theorem applyGround_inj_on_boolSubsts {α : Type} (a₀ a₁ : α)
    (p : Pattern α) :
    ∀ σ ∈ allBoolSubsts (vars p) a₀ a₁, ∀ τ ∈ allBoolSubsts (vars p) a₀ a₁,
      applyGround σ p = applyGround τ p → σ = τ := by
  intro σ hσ τ hτ heq
  funext x
  by_cases hx : x ∈ vars p
  · have hmem : Token.var x ∈ p := mem_vars_iff.mp hx
    have hσne := allBoolSubsts_nonErasing (vars p) a₀ a₁ σ hσ
    have hτne := allBoolSubsts_nonErasing (vars p) a₀ a₁ τ hτ
    have hσlen := length_applyGround_unit (allBoolSubsts_unit (vars p) a₀ a₁ σ hσ) p
    have hτlen := length_applyGround_unit (allBoolSubsts_unit (vars p) a₀ a₁ τ hτ) p
    exact var_eq_of_applyGround_eq hσne hτne heq hσlen hτlen hmem
  · rw [allBoolSubsts_const_outside (vars p) a₀ a₁ σ hσ x hx,
        allBoolSubsts_const_outside (vars p) a₀ a₁ τ hτ x hx]

theorem allBoolWords_nodup {α : Type} (a₀ a₁ : α) (h01 : a₀ ≠ a₁) (p : Pattern α) :
    ((allBoolSubsts (vars p) a₀ a₁).map (fun σ => applyGround σ p)).Nodup := by
  have heval := allBoolSubsts_eval_nodup a₀ a₁ h01 (vars p) (vars_nodup p)
  apply nodup_map_of_inj _ _ _ heval
  intro σ hσ τ hτ heq
  have hfeq := applyGround_inj_on_boolSubsts a₀ a₁ p σ hσ τ hτ heq
  rw [hfeq]

theorem nonempty_of_langEq_univ {α : Type} (a₀ : α) {u : Pattern α} (hu : LangEq u [Token.var 0]) :
    u ≠ [] := by
  intro heq
  subst heq
  have hmem : Lang [Token.var 0] [a₀] := ⟨fun _ => [a₀], (fun _ h => by cases h), rfl⟩
  obtain ⟨_, _, hw⟩ := hu.2 [a₀] hmem
  simp [applyGround] at hw

theorem nonempty_of_strictChain {α : Type} (a₀ : α) {p : Pattern α} {k : Nat}
    (hc : StrictChain p k) : p ≠ [] := by
  induction hc with
  | base u hu => exact nonempty_of_langEq_univ a₀ hu
  | step hq hstrict ih =>
      intro heq
      subst heq
      have hmem : Lang ([] : Pattern α) [] := ⟨fun _ => [a₀], (fun _ h => by cases h), rfl⟩
      obtain ⟨σ, hσ, hw⟩ := hstrict.1 [] hmem
      exact applyGround_nonempty hσ ih hw

theorem strictChain_numVars_eq_one_of_zero {α : Type} [DecidableEq α] (a₀ a₁ : α) (h01 : a₀ ≠ a₁)
    {u : Pattern α} (hu : LangEq u [Token.var 0]) : phi u = 1 := by
  have hne := nonempty_of_langEq_univ a₀ hu
  have hle : u.length ≤ 1 := by
    have := length_le_of_langSub a₀ hu.2
    simpa using this
  have hpos := len_pos_of_ne_nil hne
  have hlen1 : u.length = 1 := by omega
  obtain ⟨t, rfl⟩ := eq_singleton_of_len_one hlen1
  cases t with
  | const c =>
      let d : α := if c = a₀ then a₁ else a₀
      have hdc : d ≠ c := by
        dsimp [d]; split
        · rename_i h; subst h; exact h01.symm
        · exact Ne.symm (by assumption)
      have hw : Lang [Token.var 0] [d] := ⟨fun _ => [d], (fun _ h => by cases h), rfl⟩
      obtain ⟨_, _, heq⟩ := hu.2 [d] hw
      simp [applyGround] at heq
      exact absurd heq hdc.symm
  | var _ =>
      simp [phi, numVars, vars]

/-! ## Unconditional Lower Bound and Equivalence `Question2 α ↔ Conjecture1 α` -/

def maxVar {α : Type} : Pattern α → Nat
  | [] => 0
  | Token.const _ :: ps => maxVar ps
  | Token.var v :: ps => max (v + 1) (maxVar ps)

theorem maxVar_not_mem {α : Type} {p : Pattern α} {z : Nat} (hz : maxVar p ≤ z) :
    Token.var z ∉ p := by
  induction p with
  | nil => simp
  | cons t ps ih =>
      cases t with
      | const _ =>
          simp only [List.mem_cons, reduceCtorEq, false_or]
          exact ih hz
      | var u =>
          simp only [maxVar, Nat.max_le] at hz
          simp only [List.mem_cons, Token.var.injEq]
          intro h
          cases h with
          | inl heq => omega
          | inr hmem => exact ih hz.2 hmem

theorem numVars_replace_fresh {α : Type} (pre suf : Pattern α) (t : Token α) (z : Nat)
    (hz_pre : Token.var z ∉ pre) (hz_suf : Token.var z ∉ suf)
    (ht : ∀ v, t = Token.var v → Token.var v ∈ pre ∨ Token.var v ∈ suf) :
    numVars (pre ++ Token.var z :: suf) = numVars (pre ++ t :: suf) + 1 := by
  have hz_not : z ∉ vars (pre ++ t :: suf) := by
    rw [mem_vars_iff, List.mem_append, List.mem_cons]
    rintro (hp | hteq | hs)
    · exact hz_pre hp
    · cases t with
      | const _ => cases hteq
      | var u =>
          have huv := Token.var.inj hteq
          have hmem := ht u rfl
          rw [← huv] at hmem
          cases hmem with
          | inl h1 => exact hz_pre h1
          | inr h2 => exact hz_suf h2
    · exact hz_suf hs
  have hsub1 : ∀ x, x ∈ z :: vars (pre ++ t :: suf) → x ∈ vars (pre ++ Token.var z :: suf) := by
    intro x hx
    rw [mem_vars_iff]
    cases List.mem_cons.mp hx with
    | inl hxz => subst hxz; simp
    | inr hxm =>
        rw [mem_vars_iff] at hxm
        simp only [List.mem_append, List.mem_cons] at hxm ⊢
        rcases hxm with hp | hxt | hs
        · exact Or.inl hp
        · cases t with
          | const _ => cases hxt
          | var u =>
              have huv := Token.var.inj hxt
              have hmem := ht u rfl
              rw [← huv] at hmem
              cases hmem with
              | inl h1 => exact Or.inl h1
              | inr h2 => exact Or.inr (Or.inr h2)
        · exact Or.inr (Or.inr hs)
  have hsub2 : ∀ x, x ∈ vars (pre ++ Token.var z :: suf) → x ∈ z :: vars (pre ++ t :: suf) := by
    intro x hx
    rw [mem_vars_iff] at hx
    simp only [List.mem_append, List.mem_cons] at hx
    rcases hx with hp | hxz | hs
    · apply List.mem_cons_of_mem; rw [mem_vars_iff]; simp [hp]
    · cases Token.var.inj hxz; exact List.mem_cons_self ..
    · apply List.mem_cons_of_mem; rw [mem_vars_iff]; simp [hs]
  have hnd1 : (z :: vars (pre ++ t :: suf)).Nodup :=
    List.nodup_cons.mpr ⟨hz_not, vars_nodup _⟩
  have hle1 := nodup_length_le_of_subset hnd1 hsub1
  have hle2 := nodup_length_le_of_subset (vars_nodup _) hsub2
  simp only [numVars, List.length_cons] at hle1 hle2 ⊢
  omega

theorem replace_const_strict {α : Type} [DecidableEq α] (a₀ a₁ : α) (h01 : a₀ ≠ a₁)
    (pre suf : Pattern α) (c : α) (z : Nat)
    (hz_pre : Token.var z ∉ pre) (hz_suf : Token.var z ∉ suf) :
    LangStrict (pre ++ Token.const c :: suf) (pre ++ Token.var z :: suf) := by
  constructor
  · intro w ⟨σ, hσ, hw⟩
    refine ⟨fun u => if u = z then [c] else σ u, ?_, ?_⟩
    · intro u; dsimp; split
      · intro h; cases h
      · exact hσ u
    · rw [applyGround_append] at hw ⊢
      have hpre : applyGround (fun u => if u = z then [c] else σ u) pre = applyGround σ pre := by
        apply applyGround_congr
        intro v hv
        have hvz : v ≠ z := fun heq => hz_pre (heq ▸ hv)
        simp [hvz]
      have hsuf : applyGround (fun u => if u = z then [c] else σ u) suf = applyGround σ suf := by
        apply applyGround_congr
        intro v hv
        have hvz : v ≠ z := fun heq => hz_suf (heq ▸ hv)
        simp [hvz]
      simp only [applyGround, ite_true] at hw ⊢
      rw [hpre, hsuf]
      exact hw
  · intro hsub
    let d : α := if c = a₀ then a₁ else a₀
    have hdc : d ≠ c := by
      dsimp [d]; split
      · rename_i h; subst h; exact h01.symm
      · exact Ne.symm (by assumption)
    let τ : GroundSubst α := fun u => if u = z then [d] else [c]
    have hτ : NonErasing τ := by intro u; dsimp [τ]; split <;> intro h <;> cases h
    have hτ1 : ∀ u, (τ u).length = 1 := fun u => by dsimp [τ]; split <;> rfl
    have hw : Lang (pre ++ Token.var z :: suf) (applyGround τ (pre ++ Token.var z :: suf)) :=
      ⟨τ, hτ, rfl⟩
    obtain ⟨σ, hσ, hmatch⟩ := hsub _ hw
    have hlen_τ := length_applyGround_unit hτ1 (pre ++ Token.var z :: suf)
    have hlen_σ : (applyGround σ (pre ++ Token.const c :: suf)).length =
        (pre ++ Token.const c :: suf).length := by
      rw [hmatch, hlen_τ]; simp
    have hlen_pre_τ := length_applyGround_unit hτ1 pre
    have hlen_pre_σ : (applyGround σ pre).length = pre.length := by
      have hge1 := length_le_applyGround hσ pre
      have hge2 := length_le_applyGround hσ suf
      rw [applyGround_append] at hlen_σ
      simp only [applyGround, List.length_append, List.length_cons] at hlen_σ
      omega
    rw [applyGround_append, applyGround_append] at hmatch
    simp only [applyGround] at hmatch
    have hsuf_eq : c :: applyGround σ suf = τ z ++ applyGround τ suf := by
      have hdrop := congrArg (List.drop pre.length) hmatch
      rw [← hlen_pre_σ, drop_exact_len, hlen_pre_σ, ← hlen_pre_τ, drop_exact_len] at hdrop
      exact hdrop
    have htz : τ z = [d] := by simp [τ]
    rw [htz, List.singleton_append] at hsuf_eq
    exact hdc (List.cons.inj hsuf_eq).1.symm

theorem split_var_strict {α : Type} (a₀ a₁ : α) (h01 : a₀ ≠ a₁)
    (pre suf : Pattern α) (v z : Nat)
    (hv_in : Token.var v ∈ pre ∨ Token.var v ∈ suf)
    (hz_pre : Token.var z ∉ pre) (hz_suf : Token.var z ∉ suf) (hzv : z ≠ v) :
    LangStrict (pre ++ Token.var v :: suf) (pre ++ Token.var z :: suf) := by
  constructor
  · intro w ⟨σ, hσ, hw⟩
    refine ⟨fun u => if u = z then σ v else σ u, ?_, ?_⟩
    · intro u; dsimp; split
      · exact hσ v
      · exact hσ u
    · rw [applyGround_append] at hw ⊢
      have hpre : applyGround (fun u => if u = z then σ v else σ u) pre = applyGround σ pre := by
        apply applyGround_congr
        intro u hu
        have huz : u ≠ z := fun heq => hz_pre (heq ▸ hu)
        simp [huz]
      have hsuf : applyGround (fun u => if u = z then σ v else σ u) suf = applyGround σ suf := by
        apply applyGround_congr
        intro u hu
        have huz : u ≠ z := fun heq => hz_suf (heq ▸ hu)
        simp [huz]
      simp only [applyGround, ite_true] at hw ⊢
      rw [hpre, hsuf]
      exact hw
  · intro hsub
    let τ : GroundSubst α := fun u => if u = z then [a₁] else [a₀]
    have hτ : NonErasing τ := by intro u; dsimp [τ]; split <;> intro h <;> cases h
    have hτ1 : ∀ u, (τ u).length = 1 := fun u => by dsimp [τ]; split <;> rfl
    have hw : Lang (pre ++ Token.var z :: suf) (applyGround τ (pre ++ Token.var z :: suf)) :=
      ⟨τ, hτ, rfl⟩
    obtain ⟨σ, hσ, hmatch⟩ := hsub _ hw
    have hlen_τ := length_applyGround_unit hτ1 (pre ++ Token.var z :: suf)
    have hlen_σ : (applyGround σ (pre ++ Token.var v :: suf)).length =
        (pre ++ Token.var v :: suf).length := by
      rw [hmatch, hlen_τ]; simp
    have hlen_pre_τ := length_applyGround_unit hτ1 pre
    have hlen_pre_σ : (applyGround σ pre).length = pre.length := by
      have hge1 := length_le_applyGround hσ pre
      have hge2 := length_le_applyGround hσ suf
      have hsv1 := len_pos_of_ne_nil (hσ v)
      rw [applyGround_append] at hlen_σ
      simp only [applyGround, List.length_append, List.length_cons] at hlen_σ
      omega
    have hmatch' := hmatch
    rw [applyGround_append, applyGround_append] at hmatch'
    simp only [applyGround] at hmatch'
    have hsuf_eq : σ v ++ applyGround σ suf = τ z ++ applyGround τ suf := by
      have hdrop := congrArg (List.drop pre.length) hmatch'
      rw [← hlen_pre_σ, drop_exact_len, hlen_pre_σ, ← hlen_pre_τ, drop_exact_len] at hdrop
      exact hdrop
    have hsv_len1 : (σ v).length = 1 :=
      (applyGround_len_eq_iff hσ).mp hlen_σ v (by simp)
    have htz : τ z = [a₁] := by simp [τ]
    rw [htz] at hsuf_eq
    have hsv_eq : σ v = [a₁] := by
      have htake := congrArg (List.take 1) hsuf_eq
      have ht1 : List.take 1 ([a₁] ++ applyGround τ suf) = [a₁] := rfl
      rw [ht1] at htake
      have htake_l : List.take 1 (σ v ++ applyGround σ suf) = σ v := by
        rw [← hsv_len1, take_exact_len]
      rw [htake_l] at htake
      exact htake
    have htv : τ v = [a₀] := by
      have hne : v ≠ z := hzv.symm
      simp [τ, hne]
    cases hv_in with
    | inl hvp =>
        have hpre_eq : applyGround σ pre = applyGround τ pre := by
          have htk := congrArg (List.take pre.length) hmatch'
          rw [← hlen_pre_σ, take_exact_len, hlen_pre_σ, ← hlen_pre_τ, take_exact_len] at htk
          exact htk
        have hsv_eq0 := var_eq_of_applyGround_eq hσ hτ hpre_eq hlen_pre_σ hlen_pre_τ hvp
        rw [htv, hsv_eq] at hsv_eq0
        exact h01 (List.cons.inj hsv_eq0).1.symm
    | inr hvs =>
        have hsuf_eq2 : applyGround σ suf = applyGround τ suf := by
          have hdr := congrArg (List.drop 1) hsuf_eq
          have hd1 : List.drop 1 ([a₁] ++ applyGround τ suf) = applyGround τ suf := rfl
          rw [hd1] at hdr
          have hdr_l : List.drop 1 (σ v ++ applyGround σ suf) = applyGround σ suf := by
            rw [← hsv_len1, drop_exact_len]
          rw [hdr_l] at hdr
          exact hdr
        have hlen_suf_σ : (applyGround σ suf).length = suf.length := by
          have hge := length_le_applyGround hσ suf
          rw [applyGround_append] at hlen_σ
          simp only [applyGround, List.length_append, List.length_cons] at hlen_σ
          omega
        have hlen_suf_τ := length_applyGround_unit hτ1 suf
        have hsv_eq0 := var_eq_of_applyGround_eq hσ hτ hsuf_eq2 hlen_suf_σ hlen_suf_τ hvs
        rw [htv, hsv_eq] at hsv_eq0
        exact h01 (List.cons.inj hsv_eq0).1.symm

theorem split_first_const {α : Type} {p : Pattern α} (hc : 0 < totalConsts p) :
    ∃ pre c suf, p = pre ++ Token.const c :: suf := by
  induction p with
  | nil => simp [totalConsts] at hc
  | cons t ps ih =>
      cases t with
      | const c => exact ⟨[], c, ps, rfl⟩
      | var v =>
          simp only [totalConsts] at hc
          obtain ⟨pre, c, suf, rfl⟩ := ih hc
          exact ⟨Token.var v :: pre, c, suf, rfl⟩

theorem split_repeated_var {α : Type} {p : Pattern α} (hconst : totalConsts p = 0)
    (hrep : numVars p < p.length) :
    ∃ pre v suf, p = pre ++ Token.var v :: suf ∧ (Token.var v ∈ pre ∨ Token.var v ∈ suf) := by
  induction p with
  | nil => simp [numVars, vars] at hrep
  | cons t ps ih =>
      cases t with
      | const _ => simp [totalConsts] at hconst
      | var v =>
          simp only [totalConsts] at hconst
          by_cases hv : Token.var v ∈ ps
          · exact ⟨[], v, ps, rfl, Or.inr hv⟩
          · have hv_vars : v ∉ vars ps := fun h => hv (mem_vars_iff.mp h)
            have hnum : numVars (Token.var v :: ps) = numVars ps + 1 := by
              simp [numVars, vars, hv_vars]
            have hrep' : numVars ps < ps.length := by
              simp only [List.length_cons] at hrep
              omega
            obtain ⟨pre, u, suf, rfl, hu⟩ := ih hconst hrep'
            refine ⟨Token.var v :: pre, u, suf, rfl, ?_⟩
            cases hu with
            | inl h1 => exact Or.inl (List.mem_cons_of_mem _ h1)
            | inr h2 => exact Or.inr h2

theorem drop_last_distinct_strict {α : Type} (a₀ : α)
    (init : Pattern α) (v u : Nat) (_hvu : v ≠ u)
    (hv : Token.var v ∉ init) :
    LangStrict (init ++ [Token.var v, Token.var u]) (init ++ [Token.var v]) := by
  constructor
  · intro w ⟨σ, hσ, hw⟩
    refine ⟨fun x => if x = v then σ v ++ σ u else σ x, ?_, ?_⟩
    · intro x; dsimp; split
      · intro h; exact hσ v (List.append_eq_nil_iff.mp h).1
      · exact hσ x
    · rw [applyGround_append] at hw ⊢
      have hinit : applyGround (fun x => if x = v then σ v ++ σ u else σ x) init = applyGround σ init := by
        apply applyGround_congr
        intro x hx
        have hxv : x ≠ v := fun heq => hv (heq ▸ hx)
        simp [hxv]
      simp only [applyGround, ite_true, List.append_nil] at hw ⊢
      rw [hinit]
      exact hw
  · intro hsub
    have hlen := length_le_of_langSub a₀ hsub
    simp at hlen

/-- Unconditional lower bound: every non-empty pattern `p` over an alphabet with `a₀ ≠ a₁`
    admits a strict inclusion chain from `[var 0]` down to `p` of length `φ(p) - 1`. -/
theorem unconditional_lower_bound {α : Type} [DecidableEq α] (a₀ a₁ : α) (h01 : a₀ ≠ a₁)
    (p : Pattern α) (hp : p ≠ []) : StrictChain p (phi p - 1) := by
  have aux : ∀ n : Nat, ∀ p : Pattern α, p ≠ [] → phi p - 1 = n → StrictChain p n := by
    intro n
    apply strong_nat_ind (fun k => ∀ p : Pattern α, p ≠ [] → phi p - 1 = k → StrictChain p k)
    intro k ih p hp hphi
    by_cases hc : 0 < totalConsts p
    · obtain ⟨pre, c, suf, rfl⟩ := split_first_const hc
      let z := maxVar (pre ++ Token.const c :: suf)
      have hz_not : Token.var z ∉ pre ++ Token.const c :: suf := maxVar_not_mem (Nat.le_refl _)
      have hz_pre : Token.var z ∉ pre := fun h => hz_not (List.mem_append_left _ h)
      have hz_suf : Token.var z ∉ suf := fun h => hz_not (List.mem_append_right _ (List.mem_cons_of_mem _ h))
      let q := pre ++ Token.var z :: suf
      have hqne : q ≠ [] := by simp [q]
      have hqlen : q.length = (pre ++ Token.const c :: suf).length := by simp [q]
      have hqvars := numVars_replace_fresh pre suf (Token.const c) z hz_pre hz_suf (fun _ h => by cases h)
      have hstrict := replace_const_strict a₀ a₁ h01 pre suf c z hz_pre hz_suf
      have hphipos := phi_pos hqne
      have hphiq : phi q = phi (pre ++ Token.const c :: suf) - 1 := by
        unfold phi; rw [hqlen, hqvars]; have := numVars_le_length q; omega
      have hphi_lt : phi q - 1 < k := by have := phi_pos hp; omega
      have hcq := ih (phi q - 1) hphi_lt q hqne rfl
      have heq_k : (phi q - 1) + 1 = k := by omega
      rw [← heq_k]
      exact StrictChain.step hcq hstrict
    · have hconst0 : totalConsts p = 0 := by omega
      by_cases hrep : numVars p < p.length
      · obtain ⟨pre, v, suf, rfl, hv_in⟩ := split_repeated_var hconst0 hrep
        let z := maxVar (pre ++ Token.var v :: suf)
        have hz_not : Token.var z ∉ pre ++ Token.var v :: suf := maxVar_not_mem (Nat.le_refl _)
        have hz_pre : Token.var z ∉ pre := fun h => hz_not (List.mem_append_left _ h)
        have hz_suf : Token.var z ∉ suf := fun h => hz_not (List.mem_append_right _ (List.mem_cons_of_mem _ h))
        have hzv : z ≠ v := by
          intro h; rw [h] at hz_pre hz_suf
          cases hv_in with | inl h1 => exact hz_pre h1 | inr h2 => exact hz_suf h2
        let q := pre ++ Token.var z :: suf
        have hqne : q ≠ [] := by simp [q]
        have hqlen : q.length = (pre ++ Token.var v :: suf).length := by simp [q]
        have hqvars := numVars_replace_fresh pre suf (Token.var v) z hz_pre hz_suf
          (fun w hw => by cases Token.var.inj hw; exact hv_in)
        have hstrict := split_var_strict a₀ a₁ h01 pre suf v z hv_in hz_pre hz_suf hzv
        have hphipos := phi_pos hqne
        have hphiq : phi q = phi (pre ++ Token.var v :: suf) - 1 := by
          unfold phi; rw [hqlen, hqvars]; have := numVars_le_length q; omega
        have hphi_lt : phi q - 1 < k := by have := phi_pos hp; omega
        have hcq := ih (phi q - 1) hphi_lt q hqne rfl
        have heq_k : (phi q - 1) + 1 = k := by omega
        rw [← heq_k]
        exact StrictChain.step hcq hstrict
      · have hnum_eq : numVars p = p.length := by have := numVars_le_length p; omega
        have hlen_pos := len_pos_of_ne_nil hp
        by_cases hlen1 : p.length = 1
        · obtain ⟨t, rfl⟩ := eq_singleton_of_len_one hlen1
          cases t with
          | const _ => simp [totalConsts] at hconst0
          | var v =>
              have hk0 : k = 0 := by simp [phi, numVars, vars] at hphi; omega
              subst hk0
              refine StrictChain.base [Token.var v] ?_
              constructor
              · intro w ⟨σ, hσ, hw⟩
                exact ⟨fun _ => σ v, (fun _ => hσ v), by simpa [applyGround] using hw⟩
              · intro w ⟨σ, hσ, hw⟩
                exact ⟨fun _ => σ 0, (fun _ => hσ 0), by simpa [applyGround] using hw⟩
        · have hlen2 : 2 ≤ p.length := by omega
          have hdecomp : ∃ init v u, p = init ++ [Token.var v, Token.var u] := by
            have hrev : ∃ a b rev_rest, p.reverse = b :: a :: rev_rest := by
              match hr : p.reverse with
              | [] =>
                  exfalso
                  have hlr : p.length = 0 := by rw [← List.length_reverse, hr]; rfl
                  omega
              | [_] =>
                  exfalso
                  have hlr : p.length = 1 := by rw [← List.length_reverse, hr]; rfl
                  omega
              | b :: a :: rs => exact ⟨a, b, rs, rfl⟩
            obtain ⟨a, b, rs, hrs⟩ := hrev
            have hp_eq : p = rs.reverse ++ [a, b] := by
              have h1 := congrArg List.reverse hrs
              simpa using h1
            have ha_var : ∃ v, a = Token.var v := by
              cases a with
              | const c =>
                  exfalso
                  have htc : totalConsts p = totalConsts rs.reverse + totalConsts [Token.const c, b] := by
                    rw [hp_eq, totalConsts_append]
                  simp [totalConsts] at htc
                  omega
              | var v => exact ⟨v, rfl⟩
            have hb_var : ∃ u, b = Token.var u := by
              cases b with
              | const c =>
                  exfalso
                  have htc : totalConsts p = totalConsts rs.reverse + totalConsts [a, Token.const c] := by
                    rw [hp_eq, totalConsts_append]
                  have htc2 : 1 ≤ totalConsts [a, Token.const c] := by cases a <;> simp [totalConsts]
                  omega
              | var u => exact ⟨u, rfl⟩
            obtain ⟨v, rfl⟩ := ha_var
            obtain ⟨u, rfl⟩ := hb_var
            exact ⟨rs.reverse, v, u, hp_eq⟩
          obtain ⟨init, v, u, rfl⟩ := hdecomp
          have hvu : v ≠ u ∧ Token.var v ∉ init := by
            constructor
            · intro hab; subst hab
              have hsub : ∀ x, x ∈ vars (init ++ [Token.var v, Token.var v]) → x ∈ v :: vars init := by
                intro x hx; rw [mem_vars_iff] at hx
                simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
                rcases hx with hp' | heq | heq
                · exact List.mem_cons_of_mem _ (mem_vars_iff.mpr hp')
                · have h := Token.var.inj heq; subst h; exact List.mem_cons_self ..
                · have h := Token.var.inj heq; subst h; exact List.mem_cons_self ..
              have hle := nodup_length_le_of_subset (vars_nodup _) hsub
              have hvp := numVars_le_length init
              simp [numVars] at hle hnum_eq hvp; omega
            · intro hmem
              have hsub : ∀ x, x ∈ vars (init ++ [Token.var v, Token.var u]) → x ∈ u :: vars init := by
                intro x hx; rw [mem_vars_iff] at hx
                simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
                rcases hx with hp' | heq | heq
                · exact List.mem_cons_of_mem _ (mem_vars_iff.mpr hp')
                · have h := Token.var.inj heq; subst h; exact List.mem_cons_of_mem _ (mem_vars_iff.mpr hmem)
                · have h := Token.var.inj heq; subst h; exact List.mem_cons_self ..
              have hle := nodup_length_le_of_subset (vars_nodup _) hsub
              have hvp := numVars_le_length init
              simp [numVars] at hle hnum_eq hvp; omega
          let q := init ++ [Token.var v]
          have hqne : q ≠ [] := by simp [q]
          have hstrict := drop_last_distinct_strict a₀ init v u hvu.1 hvu.2
          have hlenq : q.length + 1 = (init ++ [Token.var v, Token.var u]).length := by simp [q]
          have hqnum : numVars q = q.length := by
            have hqle := numVars_le_length q
            have hsub : ∀ x, x ∈ vars (init ++ [Token.var v, Token.var u]) → x ∈ u :: vars q := by
              intro x hx; rw [mem_vars_iff] at hx
              simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with hp' | heq | heq
              · exact List.mem_cons_of_mem _ (mem_vars_iff.mpr (by simp [q, hp']))
              · have h := Token.var.inj heq; subst h; exact List.mem_cons_of_mem _ (mem_vars_iff.mpr (by simp [q]))
              · have h := Token.var.inj heq; subst h; exact List.mem_cons_self ..
            have hle := nodup_length_le_of_subset (vars_nodup _) hsub
            change (vars (init ++ [Token.var v, Token.var u])).length ≤ (u :: vars q).length at hle
            have hnv_p : numVars (init ++ [Token.var v, Token.var u]) = (vars (init ++ [Token.var v, Token.var u])).length := rfl
            have hnv_q : numVars q = (vars q).length := rfl
            simp only [List.length_cons] at hle
            omega
          have hphiq : phi q = q.length := by unfold phi; rw [hqnum]; omega
          have hphip : phi (init ++ [Token.var v, Token.var u]) =
              (init ++ [Token.var v, Token.var u]).length := by unfold phi; rw [hnum_eq]; omega
          have hphi_lt : phi q - 1 < k := by omega
          have hcq := ih (phi q - 1) hphi_lt q hqne rfl
          have heq_k : (phi q - 1) + 1 = k := by omega
          rw [← heq_k]
          exact StrictChain.step hcq hstrict
  exact aux (phi p - 1) p hp rfl

/-- Full equivalence between Question 2 and Conjecture 1 of Wei Luo (2005). -/
theorem question2_iff_conjecture1 {α : Type} [DecidableEq α] (a₀ a₁ : α) (h01 : a₀ ≠ a₁) :
    Question2 α ↔ Conjecture1 α := by
  constructor
  · intro hq2 p q hp hq hstrict
    have hcq := (hq2 q hq).1
    have hcp : StrictChain p ((phi q - 1) + 1) := StrictChain.step hcq hstrict
    have hle := (hq2 p hp).2 ((phi q - 1) + 1) hcp
    have hp_pos := phi_pos hp
    have hq_pos := phi_pos hq
    omega
  · intro hc1 p hp
    refine ⟨unconditional_lower_bound a₀ a₁ h01 p hp, ?_⟩
    have haux : ∀ (p' : Pattern α) (k' : Nat), StrictChain p' k' → k' ≤ phi p' - 1 := by
      intro p' k' hk'
      induction hk' with
      | base u hu =>
          have h1 := strictChain_numVars_eq_one_of_zero a₀ a₁ h01 hu
          omega
      | @step p'' q'' k'' hq'' hstrict ih =>
          have hqne := nonempty_of_strictChain a₀ hq''
          have hpne := nonempty_of_strictChain a₀ (StrictChain.step hq'' hstrict)
          have hlt := hc1 p'' q'' hpne hqne hstrict
          have hqpos := phi_pos hqne
          have hppos := phi_pos hpne
          omega
    intro k hk
    exact haux p k hk

/-! ## Unconditional Decidable Classes for Conjecture 1 -/

theorem index_of_mem {β : Type} {x : β} {l : List β} (hx : x ∈ l) :
    ∃ (i : Nat) (hi : i < l.length), l[i]'hi = x := by
  induction l with
  | nil => cases hx
  | cons a as ih =>
      cases List.mem_cons.mp hx with
      | inl ha => exact ⟨0, by simp, ha.symm⟩
      | inr has =>
          obtain ⟨i, hi, heq⟩ := ih has
          exact ⟨i + 1, by simp; omega, heq⟩

/-- Theorem 5: Conjecture 1 holds whenever `|p| = |q|`. Moreover `#var(p) < #var(q)`. -/
theorem conjecture1_of_equal_length {α : Type} [DecidableEq α] (a₀ a₁ : α) (h01 : a₀ ≠ a₁)
    {p q : Pattern α} (hlen : p.length = q.length) (hstrict : LangStrict p q) :
    numVars p < numVars q ∧ phi q < phi p := by
  have hsub := hstrict.1
  have match_unit : ∀ (σ : GroundSubst α), (∀ x, (σ x).length = 1) →
      ∃ τ : GroundSubst α, NonErasing τ ∧ (∀ y, Token.var y ∈ q → (τ y).length = 1) ∧
        applyGround τ q = applyGround σ p := by
    intro σ hσ1
    have hσne : NonErasing σ := fun x h => by have := hσ1 x; rw [h] at this; cases this
    obtain ⟨τ, hτ, heq⟩ := hsub (applyGround σ p) ⟨σ, hσne, rfl⟩
    have hlen_τ : (applyGround τ q).length = q.length := by
      rw [heq, length_applyGround_unit hσ1 p, hlen]
    exact ⟨τ, hτ, (applyGround_len_eq_iff hτ).mp hlen_τ, heq⟩
  have hconst_pos : ∀ (i : Nat) (hi : i < p.length) (c : α),
      q[i]'(hlen ▸ hi) = Token.const c → p[i] = Token.const c := by
    have aux : ∀ (p q : Pattern α), p.length = q.length →
        (∀ σ : GroundSubst α, (∀ x, (σ x).length = 1) →
          ∃ τ : GroundSubst α, NonErasing τ ∧ (∀ y, Token.var y ∈ q → (τ y).length = 1) ∧
            applyGround τ q = applyGround σ p) →
        ∀ i (hp : i < p.length) (hq : i < q.length) (c : α),
          q[i] = Token.const c → p[i] = Token.const c := by
      intro p' q' hlen' hm i
      induction i generalizing p' q' with
      | zero =>
          intro hp' hq' c hqc
          cases p' with
          | nil => simp at hp'
          | cons tp ps =>
              cases q' with
              | nil => simp at hq'
              | cons tq qs =>
                  simp only [List.getElem_cons_zero] at hqc ⊢
                  subst hqc
                  cases tp with
                  | const cp =>
                      obtain ⟨τ, _, _, heq⟩ := hm (fun _ => [a₀]) (fun _ => rfl)
                      simp only [applyGround, List.cons.injEq] at heq
                      rw [heq.1]
                  | var vp =>
                      obtain ⟨τ₀, _, _, heq0⟩ := hm (fun _ => [a₀]) (fun _ => rfl)
                      obtain ⟨τ₁, _, _, heq1⟩ := hm (fun _ => [a₁]) (fun _ => rfl)
                      simp only [applyGround, List.singleton_append, List.cons.injEq] at heq0 heq1
                      exact absurd (heq0.1.symm.trans heq1.1) h01
      | succ i ih =>
          intro hp' hq' c hqc
          cases p' with
          | nil => simp at hp'
          | cons tp ps =>
              cases q' with
              | nil => simp at hq'
              | cons tq qs =>
                  simp only [List.length_cons, Nat.succ.injEq] at hlen'
                  have hm_tail : ∀ σ : GroundSubst α, (∀ x, (σ x).length = 1) →
                      ∃ τ : GroundSubst α, NonErasing τ ∧ (∀ y, Token.var y ∈ qs → (τ y).length = 1) ∧
                        applyGround τ qs = applyGround σ ps := by
                    intro σ hσ1
                    obtain ⟨τ, hτ, hτ1, heq⟩ := hm σ hσ1
                    refine ⟨τ, hτ, fun y hy => hτ1 y (List.mem_cons_of_mem _ hy), ?_⟩
                    have hlq1 : (applyGround τ [tq]).length = 1 := by
                      cases tq with
                      | const _ => rfl
                      | var y =>
                          have := hτ1 y (List.mem_cons_self ..)
                          simpa [applyGround] using this
                    have hlp1 : (applyGround σ [tp]).length = 1 := by
                      cases tp with
                      | const _ => rfl
                      | var x => simpa [applyGround] using hσ1 x
                    have heq' : applyGround τ [tq] ++ applyGround τ qs =
                        applyGround σ [tp] ++ applyGround σ ps := by
                      cases tq <;> cases tp <;> simpa [applyGround] using heq
                    have hdr := congrArg (List.drop 1) heq'
                    rw [← hlq1, drop_exact_len, hlq1, ← hlp1, drop_exact_len] at hdr
                    exact hdr
                  exact ih ps qs hlen' hm_tail (by simp at hp'; omega) (by simp at hq'; omega) c hqc
    exact fun i hi c hqc => aux p q hlen match_unit i hi (hlen ▸ hi) c hqc
  have hsame_pos : ∀ (i j : Nat) (hi : i < p.length) (hj : j < p.length),
      q[i]'(hlen ▸ hi) = q[j]'(hlen ▸ hj) → p[i] = p[j] := by
    intro i j hi hj hqij
    apply Classical.byContradiction
    intro hne
    have hdiff_sub : ∃ σ : GroundSubst α, (∀ x, (σ x).length = 1) ∧
        (∃ (h1 : ∀ x, (σ x).length = 1),
          (applyGround σ p)[i]'(by rw [length_applyGround_unit h1 p]; exact hi) ≠
          (applyGround σ p)[j]'(by rw [length_applyGround_unit h1 p]; exact hj)) := by
      cases hpi : p[i] with
      | const ci =>
          cases hpj : p[j] with
          | const cj =>
              have hcicj : ci ≠ cj := fun h => hne (by rw [hpi, hpj, h])
              refine ⟨fun _ => [a₀], fun _ => rfl, fun _ => rfl, ?_⟩
              rw [getElem_applyGround_unit (fun _ => rfl) p i hi _,
                  getElem_applyGround_unit (fun _ => rfl) p j hj _, hpi, hpj]
              exact hcicj
          | var vj =>
              let d : α := if ci = a₀ then a₁ else a₀
              have hdc : ci ≠ d := by
                dsimp [d]; split
                · rename_i h; subst h; exact h01
                · exact Ne.symm (Ne.symm (by assumption))
              refine ⟨fun _ => [d], fun _ => rfl, fun _ => rfl, ?_⟩
              rw [getElem_applyGround_unit (fun _ => rfl) p i hi _,
                  getElem_applyGround_unit (fun _ => rfl) p j hj _, hpi, hpj]
              exact hdc
      | var vi =>
          cases hpj : p[j] with
          | const cj =>
              let d : α := if cj = a₀ then a₁ else a₀
              have hdc : d ≠ cj := by
                dsimp [d]; split
                · rename_i h; subst h; exact h01.symm
                · exact Ne.symm (by assumption)
              refine ⟨fun _ => [d], fun _ => rfl, fun _ => rfl, ?_⟩
              rw [getElem_applyGround_unit (fun _ => rfl) p i hi _,
                  getElem_applyGround_unit (fun _ => rfl) p j hj _, hpi, hpj]
              exact hdc
          | var vj =>
              have hvij : vi ≠ vj := fun h => hne (by rw [hpi, hpj, h])
              let σ : GroundSubst α := fun x => if x = vi then [a₀] else [a₁]
              have h1 : ∀ x, (σ x).length = 1 := fun x => by dsimp [σ]; split <;> rfl
              refine ⟨σ, h1, h1, ?_⟩
              rw [getElem_applyGround_unit h1 p i hi _, getElem_applyGround_unit h1 p j hj _, hpi, hpj]
              dsimp [σ]
              simp [hvij.symm, h01]
    obtain ⟨σ, hσ1, _, hneq⟩ := hdiff_sub
    obtain ⟨τ, hτ, hτ1, heq⟩ := match_unit σ hσ1
    have hτ1_all : ∃ τ' : GroundSubst α, (∀ y, (τ' y).length = 1) ∧ applyGround τ' q = applyGround τ q := by
      refine ⟨fun y => if Token.var y ∈ q then τ y else [a₀], ?_, ?_⟩
      · intro y; dsimp; split
        · exact hτ1 y (by assumption)
        · rfl
      · apply applyGround_congr; intro y hy; simp [hy]
    obtain ⟨τ', hτ'1, hτ'eq⟩ := hτ1_all
    have heq' : applyGround τ' q = applyGround σ p := hτ'eq.trans heq
    have hlen_q := length_applyGround_unit hτ'1 q
    have hlen_p := length_applyGround_unit hσ1 p
    have hwi : (applyGround σ p)[i]'(by rw [hlen_p]; exact hi) =
        (applyGround τ' q)[i]'(by rw [hlen_q, ← hlen]; exact hi) := by
      congr 1; exact heq'.symm
    have hwj : (applyGround σ p)[j]'(by rw [hlen_p]; exact hj) =
        (applyGround τ' q)[j]'(by rw [hlen_q, ← hlen]; exact hj) := by
      congr 1; exact heq'.symm
    have hqi_val := getElem_applyGround_unit hτ'1 q i (hlen ▸ hi) (by rw [hlen_q, ← hlen]; exact hi)
    have hqj_val := getElem_applyGround_unit hτ'1 q j (hlen ▸ hj) (by rw [hlen_q, ← hlen]; exact hj)
    have hqeq_val : (applyGround τ' q)[i]'(by rw [hlen_q, ← hlen]; exact hi) =
        (applyGround τ' q)[j]'(by rw [hlen_q, ← hlen]; exact hj) := by
      rw [hqi_val, hqj_val]
      generalize q[i]'(hlen ▸ hi) = ti at hqij ⊢
      generalize q[j]'(hlen ▸ hj) = tj at hqij ⊢
      subst hqij
      cases ti <;> rfl
    exact hneq (hwi.trans (hqeq_val.trans hwj.symm))
  have hmap_exists : ∃ f : Nat → Token α, ∀ (i : Nat) (hi : i < p.length),
      match q[i]'(hlen ▸ hi) with
      | Token.const c => p[i] = Token.const c
      | Token.var u => p[i] = f u := by
    let pairs := List.zip q p
    let f : Nat → Token α := fun u =>
      match pairs.find? (fun pr => pr.1 == Token.var u) with
      | some pr => pr.2
      | none => Token.var 0
    refine ⟨f, ?_⟩
    intro i hi
    cases hqi : q[i]'(hlen ▸ hi) with
    | const c => exact hconst_pos i hi c hqi
    | var u =>
        have hmem : (q[i]'(hlen ▸ hi), p[i]) ∈ pairs := by
          dsimp [pairs]; exact zip_mem_of_idx (hlen ▸ hi) hi
        have hex_pair : ∃ pr ∈ pairs, (pr.1 == Token.var u) = true :=
          ⟨(q[i]'(hlen ▸ hi), p[i]), hmem, by simp [hqi]⟩
        have hsome := find?_isSome_of_mem hex_pair
        cases hf : pairs.find? (fun pr => pr.1 == Token.var u) with
        | none => simp [hf] at hsome
        | some pr =>
            have hpr1 : pr.1 = Token.var u := beq_iff_eq.mp (List.find?_some (p := fun pr : Token α × Token α => pr.1 == Token.var u) hf)
            have hprmem : pr ∈ pairs := List.mem_of_find?_eq_some hf
            obtain ⟨j, hj, rfl⟩ := idx_of_mem_zip hlen.symm hprmem
            have hqij : q[i]'(hlen ▸ hi) = q[j]'(hlen ▸ hj) := by dsimp at hpr1; rw [hqi, hpr1]
            have hpij := hsame_pos i j hi hj hqij
            dsimp [f]; rw [hf]; exact hpij
  obtain ⟨f, hf⟩ := hmap_exists
  have hsub_tokens : ∀ t, t ∈ (vars p).map Token.var → t ∈ (vars q).map f := by
    intro t ht
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht
    have hvmem := mem_vars_iff.mp hv
    obtain ⟨i, hi, hpi⟩ := index_of_mem hvmem
    have hfi := hf i hi
    cases hqi : q[i]'(hlen ▸ hi) with
    | const c => rw [hqi, hpi] at hfi; cases hfi
    | var u =>
        rw [hqi, hpi] at hfi
        refine List.mem_map.mpr ⟨u, mem_vars_iff.mpr ?_, hfi.symm⟩
        rw [← hqi]
        exact List.getElem_mem (hlen ▸ hi)
  have hmap_nd : ((vars p).map (Token.var : Nat → Token α)).Nodup :=
    nodup_map_of_inj (vars p) (fun x => x) (Token.var : Nat → Token α) (by simpa using vars_nodup p)
      (fun _ _ _ _ h => Token.var.inj h)
  have hle_vars : numVars p ≤ numVars q := by
    have hle := nodup_length_le_of_subset hmap_nd hsub_tokens
    simpa [numVars, List.length_map] using hle
  have hne_vars : numVars p ≠ numVars q := by
    intro heq_num
    have hlen_maps : ((vars p).map (Token.var : Nat → Token α)).length = ((vars q).map f).length := by
      simp only [List.length_map]; exact heq_num
    obtain ⟨hsurj, hnd_qf⟩ := nodup_pigeonhole ((vars p).map (Token.var : Nat → Token α)) ((vars q).map f) hmap_nd hlen_maps hsub_tokens
    have hlang_qp : LangSub q p := by
      intro w ⟨τ, hτ, hw⟩
      let inv : Nat → Nat := fun v =>
        match (vars q).find? (fun u => f u == Token.var v) with
        | some u => u
        | none => 0
      let σ : GroundSubst α := fun v =>
        if (vars q).any (fun u => f u == Token.var v) then τ (inv v) else [a₀]
      refine ⟨σ, ?_, ?_⟩
      · intro v; dsimp [σ]; split
        · exact hτ (inv v)
        · intro h; cases h
      · rw [← hw]
        have h_eq_pq : ∀ (l₁ l₂ : Pattern α) (hl : l₁.length = l₂.length),
            (∀ i (hi : i < l₁.length), match l₂[i]'(hl ▸ hi) with
              | Token.const c => l₁[i] = Token.const c
              | Token.var u => l₁[i] = f u) →
            (∀ i (hi : i < l₁.length) u, l₂[i]'(hl ▸ hi) = Token.var u → u ∈ vars q) →
            applyGround σ l₁ = applyGround τ l₂ := by
          intro l₁ l₂ hl hmatch_toks hmem_u
          induction l₁ generalizing l₂ with
          | nil =>
              cases l₂ with
              | nil => rfl
              | cons _ _ => simp at hl
          | cons a as ih =>
              cases l₂ with
              | nil => simp at hl
              | cons b bs =>
                  simp only [List.length_cons, Nat.succ.injEq] at hl
                  have h0 := hmatch_toks 0 (by simp)
                  have htail := ih bs hl
                    (fun i hi => hmatch_toks (i + 1) (by simp; omega))
                    (fun i hi u hu => hmem_u (i + 1) (by simp; omega) u hu)
                  cases b with
                  | const c =>
                      simp only [List.getElem_cons_zero] at h0
                      rw [h0]
                      simp [applyGround, htail]
                  | var u =>
                      simp only [List.getElem_cons_zero] at h0
                      have huq : u ∈ vars q := hmem_u 0 (by simp) u rfl
                      have hfu_mem : f u ∈ (vars p).map Token.var := hsurj (f u) (List.mem_map.mpr ⟨u, huq, rfl⟩)
                      obtain ⟨v, _, hfu_v⟩ := List.mem_map.mp hfu_mem
                      rw [← hfu_v] at h0
                      rw [h0]
                      have hσv : σ v = τ u := by
                        have hany : (vars q).any (fun w => f w == Token.var v) = true := by
                          rw [List.any_eq_true]
                          exact ⟨u, huq, beq_iff_eq.mpr hfu_v.symm⟩
                        have hfind_u : (vars q).find? (fun w => f w == Token.var v) = some u := by
                          have hnd_q := vars_nodup q
                          have hnd_f := hnd_qf
                          have hu_vs := huq
                          generalize vars q = vs at hnd_q hnd_f hu_vs
                          induction vs with
                          | nil => cases hu_vs
                          | cons w ws ihw =>
                              have hnd' := List.nodup_cons.mp hnd_q
                              have hnd_f' := List.nodup_cons.mp hnd_f
                              simp only [List.find?]
                              cases List.mem_cons.mp hu_vs with
                              | inl huw => subst huw; simp [hfu_v.symm]
                              | inr huws =>
                                  by_cases hfw : f w = Token.var v
                                  · exfalso
                                    have hmem_fw : f u ∈ List.map f ws := List.mem_map.mpr ⟨u, huws, rfl⟩
                                    rw [← hfu_v, ← hfw] at hmem_fw
                                    exact hnd_f'.1 hmem_fw
                                  · have hbeq : (f w == Token.var v) = false := beq_false_of_ne hfw
                                    simp only [hbeq]
                                    exact ihw hnd'.2 hnd_f'.2 huws
                        have hinv : inv v = u := by dsimp [inv]; rw [hfind_u]
                        dsimp [σ]
                        rw [hany]; simp only [ite_true]; rw [hinv]
                      simp only [applyGround, hσv, htail]
        exact h_eq_pq p q hlen hf (fun i hi u hu => mem_vars_iff.mpr (by rw [← hu]; exact List.getElem_mem (hlen ▸ hi)))
    exact hstrict.2 hlang_qp
  have hlt_vars : numVars p < numVars q := by omega
  refine ⟨hlt_vars, ?_⟩
  unfold phi
  have hvp := numVars_le_length p
  have hvq := numVars_le_length q
  omega

theorem nat_two_mul_ge (a b : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    2 * a - 1 + b ≤ 2 * (a * b) := by
  cases a with
  | zero => omega
  | succ a' =>
      cases b with
      | zero => omega
      | succ b' =>
          have : (a' + 1) * (b' + 1) = a' * b' + a' + b' + 1 := by
            rw [Nat.succ_mul, Nat.mul_succ]; omega
          omega

theorem nat_two_mul_lt (a b : Nat) (ha : 1 ≤ a) (hb : 2 ≤ b) :
    2 * a - 1 + b < 2 * (a * b) := by
  cases a with
  | zero => omega
  | succ a' =>
      cases b with
      | zero => omega
      | succ b1 =>
          cases b1 with
          | zero => omega
          | succ b' =>
              simp only [Nat.succ_mul, Nat.mul_succ]
              omega

theorem exists_var_of_mem_applyPat {α : Type} {h : PatSubst α} {x : Nat} :
    ∀ r : Pattern α, Token.var x ∈ applyPat h r → ∃ v, Token.var v ∈ r ∧ Token.var x ∈ h v := by
  intro r hx
  induction r with
  | nil => simp [applyPat] at hx
  | cons t rs ih =>
      cases t with
      | const _ =>
          simp only [applyPat, List.mem_cons, reduceCtorEq, false_or] at hx
          obtain ⟨v, hv, hxv⟩ := ih hx
          exact ⟨v, List.mem_cons_of_mem _ hv, hxv⟩
      | var u =>
          simp only [applyPat, List.mem_append] at hx
          cases hx with
          | inl hxu => exact ⟨u, List.mem_cons_self .., hxu⟩
          | inr hxr =>
              obtain ⟨v, hv, hxv⟩ := ih hxr
              exact ⟨v, List.mem_cons_of_mem _ hv, hxv⟩

theorem patSubst_sum_le {α : Type} (q : Pattern α) (h : PatSubst α) (hh : PatNonErasing h)
    (l : List Nat) (hl : ∀ v ∈ l, 1 ≤ varOcc v q) :
    (l.map (fun v => 2 * varOcc v q - 1)).sum + (l.map (fun v => numVars (h v))).sum ≤
      2 * (l.map (fun v => varOcc v q * (h v).length)).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
      have ha1 := hl a (List.mem_cons_self ..)
      have hha1 : 1 ≤ (h a).length := len_pos_of_ne_nil (hh a)
      have hnv := numVars_le_length (h a)
      have hlin := nat_two_mul_ge (varOcc a q) (h a).length ha1 hha1
      have has := ih (fun v hv => hl v (List.mem_cons_of_mem _ hv))
      simp only [List.map_cons, List.sum_cons]
      omega

theorem patSubst_nv_sum_le {α : Type} (h : PatSubst α) (l : List Nat)
    (hle : ∀ v ∈ l, numVars (h v) ≤ 1) :
    (l.map (fun v => numVars (h v))).sum ≤ l.length := by
  induction l with
  | nil => simp
  | cons a as ih =>
      have ha := hle a (List.mem_cons_self ..)
      have has := ih (fun u hu => hle u (List.mem_cons_of_mem _ hu))
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega

/-- Theorem 6: Conjecture 1 holds whenever `p` is obtained from `q` by a non-erasing pattern
    substitution `h`. -/
theorem conjecture1_of_patSubst {α : Type} {p q : Pattern α} {h : PatSubst α}
    (hpq : p = applyPat h q) (hh : PatNonErasing h) (hstrict : LangStrict p q) :
    phi q < phi p := by
  subst hpq
  have hlen_pat : (applyPat h q).length =
      totalConsts q + ((vars q).map (fun v => varOcc v q * (h v).length)).sum := by
    have gen : ∀ (r : Pattern α) (vs : List Nat), vs.Nodup → (∀ v, Token.var v ∈ r → v ∈ vs) →
        (applyPat h r).length = totalConsts r + (vs.map (fun v => varOcc v r * (h v).length)).sum := by
      intro r
      induction r with
      | nil =>
          intro vs _ _
          have h0 : (vs.map (fun v => varOcc (α := α) v [] * (h v).length)).sum = 0 :=
            sum_map_zero_of_forall vs _ (fun _ _ => by simp [varOcc])
          simp [applyPat, totalConsts, h0]
      | cons t rs ih =>
          intro vs hnd hsub
          cases t with
          | const _ =>
              have hih := ih vs hnd (fun v hv => hsub v (List.mem_cons_of_mem _ hv))
              simp only [applyPat, List.length_cons, totalConsts, varOcc] at hih ⊢
              omega
          | var u =>
              have hih := ih vs hnd (fun v hv => hsub v (List.mem_cons_of_mem _ hv))
              have hu : u ∈ vs := hsub u (List.mem_cons_self ..)
              have hind0 := sum_map_indicator_of_nodup vs hnd u hu ((h u).length)
              have hind : (vs.map (fun v => (if u = v then 1 else 0) * (h v).length)).sum = (h u).length := by
                have heq : vs.map (fun v => (if u = v then 1 else 0) * (h v).length) =
                    vs.map (fun v => if u = v then (h u).length else 0) := by
                  congr 1; funext v
                  by_cases huv : u = v
                  · subst huv; simp
                  · simp [huv]
                rw [heq]; exact hind0
              have hmap_eq : vs.map (fun v => varOcc v (Token.var u :: rs) * (h v).length) =
                  vs.map (fun v => (if u = v then 1 else 0) * (h v).length + varOcc v rs * (h v).length) := by
                congr 1; funext v; simp [varOcc, Nat.add_mul]
              simp only [applyPat, List.length_append]
              rw [hmap_eq, sum_map_add, hind, hih]
              simp only [totalConsts]; omega
    exact gen q (vars q) (vars_nodup q) (fun _ hv => mem_vars_iff.mpr hv)
  have hvars_pat : numVars (applyPat h q) ≤ ((vars q).map (fun v => numVars (h v))).sum := by
    let allV := (vars q).flatMap (fun v => vars (h v))
    have hsub : ∀ x, x ∈ vars (applyPat h q) → x ∈ allV := by
      intro x hx
      obtain ⟨v, hvq, hxv⟩ := exists_var_of_mem_applyPat q (mem_vars_iff.mp hx)
      exact List.mem_flatMap.mpr ⟨v, mem_vars_iff.mpr hvq, mem_vars_iff.mpr hxv⟩
    have hle1 := nodup_length_le_of_subset (vars_nodup (applyPat h q)) hsub
    have hlen_flat : allV.length = ((vars q).map (fun v => numVars (h v))).sum := by
      dsimp [allV, numVars]
      induction (vars q) with
      | nil => simp
      | cons a as ih => simp [ih]
    rw [hlen_flat] at hle1
    exact hle1
  have hge1_vars : ((vars q).map (fun v => 2 * varOcc v q - 1)).sum + (vars q).length =
      2 * ((vars q).map (fun v => varOcc v q)).sum := by
    have hge1 : ∀ l : List Nat, (∀ v ∈ l, 1 ≤ varOcc v q) →
        (l.map (fun v => 2 * varOcc v q - 1)).sum + l.length = 2 * (l.map (fun v => varOcc v q)).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons a as ih =>
          have ha := hl a (List.mem_cons_self ..)
          have has := ih (fun v hv => hl v (List.mem_cons_of_mem _ hv))
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          omega
    exact hge1 (vars q) (fun v hv => varOcc_pos_iff.mpr (mem_vars_iff.mp hv))
  have hphi_q : phi q = 2 * totalConsts q + ((vars q).map (fun v => 2 * varOcc v q - 1)).sum := by
    have hsum := sum_varOcc_eq (vars q) (vars_nodup q) (fun _ hv => mem_vars_iff.mpr hv)
    have hnv_q : numVars q = (vars q).length := rfl
    have hnq := numVars_le_length q
    unfold phi
    omega
  have hsum_le := patSubst_sum_le q h hh (vars q) (fun v hv => varOcc_pos_iff.mpr (mem_vars_iff.mp hv))
  have hnv_p : numVars (applyPat h q) ≤ (applyPat h q).length := numVars_le_length (applyPat h q)
  have hnq : numVars q ≤ q.length := numVars_le_length q
  have hphi_le : phi q ≤ phi (applyPat h q) := by
    unfold phi
    calc 2 * q.length - numVars q
        = 2 * totalConsts q + ((vars q).map (fun v => 2 * varOcc v q - 1)).sum := by
          have := hphi_q; unfold phi at this; exact this
      _ ≤ 2 * totalConsts q + (2 * ((vars q).map (fun v => varOcc v q * (h v).length)).sum -
            ((vars q).map (fun v => numVars (h v))).sum) := by omega
      _ ≤ 2 * (applyPat h q).length - numVars (applyPat h q) := by omega
  by_cases hlt : phi q < phi (applyPat h q)
  · exact hlt
  · exfalso
    have heq_phi : phi q = phi (applyPat h q) := by omega
    have hsum_eq' : ((vars q).map (fun v => 2 * varOcc v q - 1)).sum + ((vars q).map (fun v => numVars (h v))).sum =
        2 * ((vars q).map (fun v => varOcc v q * (h v).length)).sum := by
      have h1 : 2 * totalConsts q + ((vars q).map (fun v => 2 * varOcc v q - 1)).sum =
          2 * (applyPat h q).length - numVars (applyPat h q) := by
        rw [← hphi_q]; exact heq_phi
      omega
    have hhv_len1 : ∀ v ∈ vars q, (h v).length = 1 := by
      have gen : ∀ l : List Nat, (∀ v ∈ l, 1 ≤ varOcc v q) →
          (l.map (fun v => 2 * varOcc v q - 1)).sum + (l.map (fun v => numVars (h v))).sum =
            2 * (l.map (fun v => varOcc v q * (h v).length)).sum →
          ∀ v ∈ l, (h v).length = 1 := by
        intro l hl hsum_eq
        induction l with
        | nil => intro v hv; cases hv
        | cons a as ih =>
            have ha1 := hl a (List.mem_cons_self ..)
            have hha1 : 1 ≤ (h a).length := len_pos_of_ne_nil (hh a)
            have hnv := numVars_le_length (h a)
            have hlin := nat_two_mul_ge (varOcc a q) (h a).length ha1 hha1
            have has_le := patSubst_sum_le q h hh as (fun v hv => hl v (List.mem_cons_of_mem _ hv))
            simp only [List.map_cons, List.sum_cons] at hsum_eq
            have heq_a : 2 * varOcc a q - 1 + numVars (h a) = 2 * (varOcc a q * (h a).length) := by omega
            have heq_as : (as.map (fun v => 2 * varOcc v q - 1)).sum + (as.map (fun v => numVars (h v))).sum =
                2 * (as.map (fun v => varOcc v q * (h v).length)).sum := by omega
            have hha_eq1 : (h a).length = 1 := by
              apply Classical.byContradiction
              intro hne1
              have hge2 : 2 ≤ (h a).length := by omega
              have hlt2 := nat_two_mul_lt (varOcc a q) (h a).length ha1 hge2
              omega
            intro v hv
            cases List.mem_cons.mp hv with
            | inl hva => subst hva; exact hha_eq1
            | inr hvas => exact ih (fun u hu => hl u (List.mem_cons_of_mem _ hu)) heq_as v hvas
      exact gen (vars q) (fun v hv => varOcc_pos_iff.mpr (mem_vars_iff.mp hv)) hsum_eq'
    have hsum_occ : ((vars q).map (fun v => varOcc v q * (h v).length)).sum =
        ((vars q).map (fun v => varOcc v q)).sum := by
      have gen : ∀ l : List Nat, (∀ v ∈ l, (h v).length = 1) →
          (l.map (fun v => varOcc v q * (h v).length)).sum = (l.map (fun v => varOcc v q)).sum := by
        intro l hl
        induction l with
        | nil => simp
        | cons a as ih =>
            simp only [List.map_cons, List.sum_cons, hl a (List.mem_cons_self ..), Nat.mul_one,
              ih (fun v hv => hl v (List.mem_cons_of_mem _ hv))]
      exact gen (vars q) hhv_len1
    have hlen_eq : (applyPat h q).length = q.length := by
      have hsum_q := sum_varOcc_eq (vars q) (vars_nodup q) (fun _ hv => mem_vars_iff.mpr hv)
      omega
    have hhv_nv1 : ∀ v ∈ vars q, numVars (h v) = 1 := by
      have hsum_nv : ((vars q).map (fun v => numVars (h v))).sum = (vars q).length := by
        omega
      have gen : ∀ l : List Nat, (∀ v ∈ l, numVars (h v) ≤ 1) →
          (l.map (fun v => numVars (h v))).sum = l.length → ∀ v ∈ l, numVars (h v) = 1 := by
        intro l hle hsum v hv
        induction l with
        | nil => cases hv
        | cons a as ih =>
            have ha := hle a (List.mem_cons_self ..)
            have has := patSubst_nv_sum_le h as (fun u hu => hle u (List.mem_cons_of_mem _ hu))
            simp only [List.map_cons, List.sum_cons, List.length_cons] at hsum
            cases List.mem_cons.mp hv with
            | inl hva => subst hva; omega
            | inr hvas => exact ih (fun u hu => hle u (List.mem_cons_of_mem _ hu)) (by omega) hvas
      exact gen (vars q) (fun v hv => by have := numVars_le_length (h v); rw [hhv_len1 v hv] at this; exact this) hsum_nv
    have hhv_var : ∀ v ∈ vars q, ∃ y, h v = [Token.var y] := by
      intro v hv
      obtain ⟨t, ht⟩ := eq_singleton_of_len_one (hhv_len1 v hv)
      have hnv := hhv_nv1 v hv
      rw [ht] at hnv
      cases t with
      | const _ => simp [numVars, vars] at hnv
      | var y => exact ⟨y, ht⟩
    let yOf : Nat → Nat := fun v => match h v with | [Token.var y] => y | _ => 0
    have hyOf_eq : ∀ v ∈ vars q, h v = [Token.var (yOf v)] := by
      intro v hv
      obtain ⟨y, hy⟩ := hhv_var v hv
      dsimp [yOf]; rw [hy]
    have hsurj_rev : ∀ x, x ∈ vars (applyPat h q) → x ∈ (vars q).map yOf := by
      intro x hx
      obtain ⟨v, hvq, hxv⟩ := exists_var_of_mem_applyPat q (mem_vars_iff.mp hx)
      have hv := mem_vars_iff.mpr hvq
      rw [hyOf_eq v hv] at hxv
      simp only [List.mem_singleton, Token.var.injEq] at hxv
      exact List.mem_map.mpr ⟨v, hv, hxv.symm⟩
    have hlen_le : ((vars q).map yOf).length ≤ (vars (applyPat h q)).length := by
      have hnv : numVars (applyPat h q) = numVars q := by
        unfold phi at heq_phi
        omega
      simp only [List.length_map]; unfold numVars at hnv; omega
    have hyOf_nd : ((vars q).map yOf).Nodup :=
      nodup_of_surj_le (vars (applyPat h q)) ((vars q).map yOf) (vars_nodup _) hlen_le hsurj_rev
    have hlang_back : LangSub q (applyPat h q) := by
      intro w ⟨τ, hτ, hw⟩
      let inv : Nat → Nat := fun y =>
        match (vars q).find? (fun v => yOf v == y) with
        | some v => v
        | none => 0
      let σ : GroundSubst α := fun y =>
        if (vars q).any (fun v => yOf v == y) then τ (inv y) else τ 0
      refine ⟨σ, ?_, ?_⟩
      · intro y; dsimp [σ]; split <;> exact hτ _
      · rw [← hw]
        have hcongr : ∀ r : Pattern α, (∀ v, Token.var v ∈ r → v ∈ vars q) →
            applyGround σ (applyPat h r) = applyGround τ r := by
          intro r hr
          induction r with
          | nil => rfl
          | cons t rs ih =>
              cases t with
              | const c =>
                  simp only [applyPat, applyGround]
                  congr 1
                  exact ih (fun v hv => hr v (List.mem_cons_of_mem _ hv))
              | var u =>
                  have hu := hr u (List.mem_cons_self ..)
                  rw [applyPat, hyOf_eq u hu]
                  simp only [applyGround]
                  have hany : (vars q).any (fun v => yOf v == yOf u) = true := by
                    rw [List.any_eq_true]
                    exact ⟨u, hu, beq_iff_eq.mpr rfl⟩
                  have hfind : (vars q).find? (fun v => yOf v == yOf u) = some u := by
                    have hnd_q := vars_nodup q
                    have hnd_y := hyOf_nd
                    have hu_vs := hu
                    generalize vars q = vs at hnd_q hnd_y hu_vs
                    clear ih hr
                    induction vs with
                    | nil => cases hu_vs
                    | cons w ws ihw =>
                        have hnd' := List.nodup_cons.mp hnd_q
                        have hnd_y' := List.nodup_cons.mp hnd_y
                        simp only [List.find?]
                        cases List.mem_cons.mp hu_vs with
                        | inl huw => subst huw; simp
                        | inr huws =>
                            by_cases hyw : yOf w = yOf u
                            · exfalso
                              have hmem : yOf u ∈ List.map yOf ws := List.mem_map.mpr ⟨u, huws, rfl⟩
                              rw [← hyw] at hmem
                              exact hnd_y'.1 hmem
                            · have hbeq : (yOf w == yOf u) = false := beq_false_of_ne hyw
                              simp only [hbeq]
                              exact ihw hnd'.2 hnd_y'.2 huws
                  have hσu : σ (yOf u) = τ u := by
                    change (if (vars q).any (fun v => yOf v == yOf u) then τ (inv (yOf u)) else τ 0) = τ u
                    rw [hany]
                    simp only [ite_true]
                    dsimp [inv]
                    rw [hfind]
                  simp only [List.singleton_append, applyGround, hσu, ih (fun v hv => hr v (List.mem_cons_of_mem _ hv))]
        exact hcongr q (fun v hv => mem_vars_iff.mpr hv)
    exact hstrict.2 hlang_back

theorem count_cons_eq {β : Type} [DecidableEq β] (a b : β) (l : List β) :
    (a :: l).count b = l.count b + (if a = b then 1 else 0) := by
  simp only [List.count_cons]
  by_cases hab : a = b
  · subst hab; simp
  · have hne : (a == b) = false := beq_false_of_ne hab
    simp [hab, hne]

/-- Theorem 7a: Constant count monotonicity: `L(p) ⊆ L(q) → constCount c q ≤ constCount c p`. -/
theorem constCount_le_of_langSub {α : Type} [DecidableEq α] (a₀ a₁ : α) (h01 : a₀ ≠ a₁)
    {p q : Pattern α} (hsub : LangSub p q) (c : α) :
    constCount c q ≤ constCount c p := by
  let d : α := if c = a₀ then a₁ else a₀
  have hdc : d ≠ c := by
    dsimp [d]; split
    · rename_i h; subst h; exact h01.symm
    · exact Ne.symm (by assumption)
  let σ : GroundSubst α := fun _ => [d]
  have hσ : NonErasing σ := fun _ h => by cases h
  obtain ⟨τ, _, heq⟩ := hsub (applyGround σ p) ⟨σ, hσ, rfl⟩
  have hcp_gen : ∀ r : Pattern α, (applyGround σ r).count c = constCount c r := by
    intro r
    induction r with
    | nil => simp [applyGround, constCount]
    | cons t ps ih =>
        cases t with
        | const e =>
            simp only [applyGround, constCount]
            rw [count_cons_eq, ih]
            omega
        | var _ =>
            have hc_d : ([d].count c) = 0 := by rw [count_cons_eq]; simp [hdc]
            rw [applyGround, List.count_append, hc_d, Nat.zero_add]
            exact ih
  have hcq_gen : ∀ r : Pattern α, constCount c r ≤ (applyGround τ r).count c := by
    intro r
    induction r with
    | nil => simp [constCount]
    | cons t qs ih =>
        cases t with
        | const e =>
            simp only [applyGround, constCount]
            rw [count_cons_eq]
            omega
        | var _ =>
            rw [applyGround, List.count_append]
            simp only [constCount]
            omega
  have hcp := hcp_gen p
  have hcq := hcq_gen q
  rw [← heq] at hcp
  omega

def consts {α : Type} [DecidableEq α] : Pattern α → List α
  | [] => []
  | Token.const c :: ps =>
      let rest := consts ps
      if c ∈ rest then rest else c :: rest
  | Token.var _ :: ps => consts ps

theorem consts_nodup {α : Type} [DecidableEq α] (p : Pattern α) : (consts p).Nodup := by
  induction p with
  | nil => simp [consts]
  | cons t ps ih =>
      cases t with
      | var _ => simpa [consts] using ih
      | const _ =>
          dsimp [consts]; split
          · exact ih
          · exact List.nodup_cons.mpr ⟨by assumption, ih⟩

theorem mem_consts_iff {α : Type} [DecidableEq α] {p : Pattern α} {c : α} :
    c ∈ consts p ↔ Token.const c ∈ p := by
  induction p with
  | nil => simp [consts]
  | cons t ps ih =>
      cases t with
      | var _ => simp [consts, ih]
      | const _ =>
          dsimp [consts]; split
          · rename_i hd
            simp only [List.mem_cons, Token.const.injEq, ih]
            constructor
            · intro h; exact Or.inr h
            · intro h; cases h with
              | inl heq => subst heq; exact ih.mp hd
              | inr hmem => exact hmem
          · simp [List.mem_cons, ih]

theorem sum_constCount_le {α : Type} [DecidableEq α] (p : Pattern α) :
    ∀ cs : List α, cs.Nodup → (cs.map (fun c => constCount c p)).sum ≤ totalConsts p := by
  induction p with
  | nil =>
      intro cs _
      have h0 : (cs.map (fun _ => 0)).sum = 0 := sum_map_zero_of_forall cs _ (fun _ _ => rfl)
      simp [constCount, totalConsts, h0]
  | cons t ps ih =>
      intro cs hnd
      cases t with
      | var _ =>
          simp only [constCount, totalConsts]
          exact ih cs hnd
      | const d =>
          have hind_le : (cs.map (fun c => if d = c then 1 else 0)).sum ≤ 1 :=
            sum_map_indicator_le_of_nodup cs hnd d 1
          have hih := ih cs hnd
          have hmap_eq : cs.map (fun c => constCount c (Token.const d :: ps)) =
              cs.map (fun c => (if d = c then 1 else 0) + constCount c ps) := rfl
          rw [hmap_eq, sum_map_add]
          simp only [totalConsts]
          omega

theorem sum_constCount_eq_totalConsts {α : Type} [DecidableEq α] {p : Pattern α} :
    ∀ cs : List α, cs.Nodup → (∀ c, Token.const c ∈ p → c ∈ cs) →
      (cs.map (fun c => constCount c p)).sum = totalConsts p := by
  induction p with
  | nil =>
      intro cs _ _
      have h0 : (cs.map (fun _ => 0)).sum = 0 := sum_map_zero_of_forall cs _ (fun _ _ => rfl)
      simp [constCount, totalConsts, h0]
  | cons t ps ih =>
      intro cs hnd hsub
      cases t with
      | var _ =>
          simp only [constCount, totalConsts]
          exact ih cs hnd (fun c hc => hsub c (List.mem_cons_of_mem _ hc))
      | const d =>
          have hd : d ∈ cs := hsub d (List.mem_cons_self ..)
          have hind_eq : (cs.map (fun c => if d = c then 1 else 0)).sum = 1 :=
            sum_map_indicator_of_nodup cs hnd d hd 1
          have hih := ih cs hnd (fun c hc => hsub c (List.mem_cons_of_mem _ hc))
          have hmap_eq : cs.map (fun c => constCount c (Token.const d :: ps)) =
              cs.map (fun c => (if d = c then 1 else 0) + constCount c ps) := rfl
          rw [hmap_eq, sum_map_add, hind_eq, hih]
          simp [totalConsts]

theorem totalConsts_le_of_langSub {α : Type} [DecidableEq α] (a₀ a₁ : α) (h01 : a₀ ≠ a₁)
    {p q : Pattern α} (hsub : LangSub p q) : totalConsts q ≤ totalConsts p := by
  have heq := sum_constCount_eq_totalConsts (consts q) (consts_nodup q) (fun _ hc => mem_consts_iff.mpr hc)
  have hle := sum_constCount_le p (consts q) (consts_nodup q)
  have hterm := sum_map_le (fun c => constCount c q) (fun c => constCount c p) (consts q)
    (fun c _ => constCount_le_of_langSub a₀ a₁ h01 hsub c)
  omega

/-- Theorem 7b: Conjecture 1 holds whenever `q` is regular (every variable appears at most once). -/
theorem conjecture1_of_regular {α : Type} [DecidableEq α] (a₀ a₁ : α) (h01 : a₀ ≠ a₁)
    {p q : Pattern α} (hreg : IsRegular q) (hstrict : LangStrict p q) :
    phi q < phi p := by
  have hlen := length_le_of_langSub a₀ hstrict.1
  by_cases hlen_eq : p.length = q.length
  · exact (conjecture1_of_equal_length a₀ a₁ h01 hlen_eq hstrict).2
  · have hlt_len : q.length < p.length := by omega
    have hreg_q := regular_length_eq hreg
    have htc := totalConsts_le_of_langSub a₀ a₁ h01 hstrict.1
    have htp := totalConsts_add_numVars_le p
    unfold phi
    omega

theorem numVars_pos_of_langStrict {α : Type} (a₀ a₁ : α) (h01 : a₀ ≠ a₁)
    {p q : Pattern α} (hstrict : LangStrict p q) :
    1 ≤ numVars q := by
  apply Classical.byContradiction
  intro h0
  have hv0 : numVars q = 0 := by omega
  have hno_var_q : ∀ v, Token.var v ∉ q := fun v hv => by
    have hmem := mem_vars_iff.mpr hv
    have hnil : vars q = [] := List.eq_nil_of_length_eq_zero hv0
    rw [hnil] at hmem; cases hmem
  have hq_const : ∀ σ : GroundSubst α, applyGround σ q = applyGround (fun _ => [a₀]) q :=
    fun σ => applyGround_congr (fun v hv => absurd hv (hno_var_q v))
  by_cases hp0 : numVars p = 0
  · have hw : Lang p (applyGround (fun _ => [a₀]) p) := ⟨fun _ => [a₀], (fun _ h => by cases h), rfl⟩
    obtain ⟨_, _, hτ⟩ := hstrict.1 _ hw
    rw [hq_const _] at hτ
    apply hstrict.2
    intro w ⟨σ, _, hw2⟩
    rw [hq_const σ, hτ] at hw2
    exact ⟨fun _ => [a₀], (fun _ h => by cases h), hw2⟩
  · have hv_ex : ∃ v₀, Token.var v₀ ∈ p := by
      cases hvp : vars p with
      | nil => simp [numVars, hvp] at hp0
      | cons v₀ _ => exact ⟨v₀, mem_vars_iff.mp (by rw [hvp]; exact List.mem_cons_self ..)⟩
    obtain ⟨v₀, hv₀⟩ := hv_ex
    let σ₀ : GroundSubst α := fun _ => [a₀]
    let σ₁ : GroundSubst α := fun _ => [a₁]
    have hσ₀ : NonErasing σ₀ := fun _ h => by cases h
    have hσ₁ : NonErasing σ₁ := fun _ h => by cases h
    obtain ⟨_, _, heq₀⟩ := hstrict.1 (applyGround σ₀ p) ⟨σ₀, hσ₀, rfl⟩
    obtain ⟨_, _, heq₁⟩ := hstrict.1 (applyGround σ₁ p) ⟨σ₁, hσ₁, rfl⟩
    rw [hq_const _] at heq₀ heq₁
    have hsame : applyGround σ₀ p = applyGround σ₁ p := heq₀.symm.trans heq₁
    have hveq := var_eq_of_applyGround_eq hσ₀ hσ₁ hsame
      (length_applyGround_const a₀ p) (length_applyGround_const a₁ p) hv₀
    exact h01 (List.cons.inj hveq).1

/-- Theorem 8: Conjecture 1 holds whenever `2 * |q| ≤ |p|`. -/
theorem conjecture1_of_length_ge_two_mul {α : Type} (a₀ a₁ : α) (h01 : a₀ ≠ a₁)
    {p q : Pattern α} (h2 : 2 * q.length ≤ p.length)
    (hstrict : LangStrict p q) : phi q < phi p := by
  have hvq := numVars_pos_of_langStrict a₀ a₁ h01 hstrict
  have hvp := numVars_le_length p
  have hqv := numVars_le_length q
  unfold phi
  omega

/-- Theorem 9 (Large Alphabet): if there exists an injective map `f : Nat → α` on `vars p`
    whose image avoids all constants in `p ++ q`, then `LangSub p q` implies `p = applyPat h q`
    for a non-erasing `h`, and hence `LangStrict p q → phi q < phi p`. -/
theorem patSubst_of_large_alphabet {α : Type} [DecidableEq α]
    {p q : Pattern α} (f : Nat → α)
    (hf_inj : ∀ u v, u ∈ vars p → v ∈ vars p → f u = f v → u = v)
    (hf_const : ∀ u c, u ∈ vars p → Token.const c ∈ p ++ q → f u ≠ c)
    (hsub : LangSub p q) :
    ∃ h : PatSubst α, PatNonErasing h ∧ applyPat h q = p := by
  let σ₀ : GroundSubst α := fun u => [f u]
  have hσ₀ : NonErasing σ₀ := fun _ h => by cases h
  obtain ⟨τ, hτ, heq⟩ := hsub (applyGround σ₀ p) ⟨σ₀, hσ₀, rfl⟩
  let decode : α → Token α := fun a =>
    match (vars p).find? (fun u => f u == a) with
    | some u => Token.var u
    | none => Token.const a
  have hdecode_const : ∀ c, Token.const c ∈ p ++ q → decode c = Token.const c := by
    intro c hc
    have hnone := find?_eq_none_of_forall (p := fun u => f u == c) (l := vars p)
      (fun u hu => beq_false_of_ne (hf_const u c hu hc))
    dsimp [decode]; rw [hnone]
  have hdecode_var : ∀ u, u ∈ vars p → decode (f u) = Token.var u := by
    intro u hu
    have hsome : (vars p).find? (fun w => f w == f u) = some u := by
      have hnd := vars_nodup p
      have hinj := hf_inj
      have hu_vs := hu
      generalize vars p = vs at hnd hinj hu_vs
      clear heq hτ hsub hσ₀ σ₀ hf_const
      induction vs with
      | nil => cases hu_vs
      | cons w ws ih =>
          have hnd' := List.nodup_cons.mp hnd
          simp only [List.find?]
          cases List.mem_cons.mp hu_vs with
          | inl huw => subst huw; simp
          | inr huws =>
              by_cases hfw : f w = f u
              · exfalso
                have heqwu := hinj w u (List.mem_cons_self ..) (List.mem_cons_of_mem _ huws) hfw
                exact hnd'.1 (heqwu ▸ huws)
              · have hbeq : (f w == f u) = false := beq_false_of_ne hfw
                simp only [hbeq]
                exact ih hnd'.2 (fun a b ha hb => hinj a b (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ hb)) huws
    dsimp [decode]; rw [hsome]
  let h : PatSubst α := fun v => (τ v).map decode
  refine ⟨h, ?_, ?_⟩
  · intro v
    have hne := hτ v
    dsimp [h]
    cases hv : τ v with
    | nil => exact absurd hv hne
    | cons _ _ => simp
  · have map_decode_tau : ∀ r : Pattern α, (∀ c, Token.const c ∈ r → Token.const c ∈ p ++ q) →
        (applyGround τ r).map decode = applyPat h r := by
      intro r hr
      induction r with
      | nil => rfl
      | cons t rs ih =>
          cases t with
          | const c =>
              simp only [applyGround, List.map_cons, applyPat]
              rw [hdecode_const c (hr c (List.mem_cons_self ..)),
                  ih (fun d hd => hr d (List.mem_cons_of_mem _ hd))]
          | var v =>
              simp only [applyGround, List.map_append, applyPat]
              rw [ih (fun d hd => hr d (List.mem_cons_of_mem _ hd))]
    have map_decode_sigma : ∀ r : Pattern α,
        (∀ c, Token.const c ∈ r → Token.const c ∈ p ++ q) →
        (∀ u, Token.var u ∈ r → u ∈ vars p) →
        (applyGround σ₀ r).map decode = r := by
      intro r hrc hru
      induction r with
      | nil => rfl
      | cons t rs ih =>
          cases t with
          | const c =>
              simp only [applyGround, List.map_cons]
              rw [hdecode_const c (hrc c (List.mem_cons_self ..)),
                  ih (fun d hd => hrc d (List.mem_cons_of_mem _ hd))
                     (fun u hu => hru u (List.mem_cons_of_mem _ hu))]
          | var u =>
              simp only [applyGround, σ₀, List.singleton_append, List.map_cons]
              rw [hdecode_var u (hru u (List.mem_cons_self ..)),
                  ih (fun d hd => hrc d (List.mem_cons_of_mem _ hd))
                     (fun v hv => hru v (List.mem_cons_of_mem _ hv))]
    have h1 := map_decode_tau q (fun c hc => List.mem_append_right _ hc)
    have h2 := map_decode_sigma p (fun c hc => List.mem_append_left _ hc) (fun _ hu => mem_vars_iff.mpr hu)
    rw [← h1, heq, h2]

theorem conjecture1_of_large_alphabet {α : Type} [DecidableEq α]
    {p q : Pattern α} (f : Nat → α)
    (hf_inj : ∀ u v, u ∈ vars p → v ∈ vars p → f u = f v → u = v)
    (hf_const : ∀ u c, u ∈ vars p → Token.const c ∈ p ++ q → f u ≠ c)
    (hstrict : LangStrict p q) : phi q < phi p := by
  obtain ⟨h, hh, hpq⟩ := patSubst_of_large_alphabet f hf_inj hf_const hstrict.1
  exact conjecture1_of_patSubst hpq.symm hh hstrict

/-! ## Theorem 10: Complete Proof for All Patterns with `#var(p) ≤ 5` -/

def expandVar1 {α : Type} (u z : Nat) : Pattern α → Pattern α
  | [] => []
  | Token.const c :: qs => Token.const c :: expandVar1 u z qs
  | Token.var v :: qs =>
      if v = u then Token.var v :: Token.var z :: expandVar1 u z qs
      else Token.var v :: expandVar1 u z qs

theorem expandVar1_length {α : Type} (u z : Nat) (q : Pattern α) :
    (expandVar1 u z q).length = q.length + varOcc u q := by
  induction q with
  | nil => simp [expandVar1, varOcc]
  | cons t qs ih =>
      cases t with
      | const _ => simp only [expandVar1, varOcc, List.length_cons]; omega
      | var v =>
          dsimp [expandVar1, varOcc]
          split <;> simp [ih] <;> omega

theorem mem_expandVar1 {α : Type} {u z x : Nat} {q : Pattern α}
    (hx : Token.var x ∈ expandVar1 u z q) : Token.var x ∈ q ∨ x = z := by
  induction q with
  | nil => simp [expandVar1] at hx
  | cons t qs ih =>
      cases t with
      | const _ =>
          simp only [expandVar1, List.mem_cons, reduceCtorEq, false_or] at hx
          cases ih hx with
          | inl h => exact Or.inl (List.mem_cons_of_mem _ h)
          | inr h => exact Or.inr h
      | var v =>
          dsimp [expandVar1] at hx
          split at hx
          · simp only [List.mem_cons, Token.var.injEq] at hx
            rcases hx with rfl | rfl | hmem
            · exact Or.inl (List.mem_cons_self ..)
            · exact Or.inr rfl
            · cases ih hmem with
              | inl h => exact Or.inl (List.mem_cons_of_mem _ h)
              | inr h => exact Or.inr h
          · cases hx with
            | head => exact Or.inl (List.mem_cons_self ..)
            | tail _ hmem =>
                cases ih hmem with
                | inl h => exact Or.inl (List.mem_cons_of_mem _ h)
                | inr h => exact Or.inr h

theorem expandVar1_vars_le {α : Type} (u z : Nat) (q : Pattern α) :
    numVars (expandVar1 u z q) ≤ numVars q + 1 := by
  have hsub : ∀ x, x ∈ vars (expandVar1 u z q) → x ∈ z :: vars q := by
    intro x hx
    rw [mem_vars_iff] at hx
    cases mem_expandVar1 hx with
    | inl h => exact List.mem_cons_of_mem _ (mem_vars_iff.mpr h)
    | inr h => subst h; exact List.mem_cons_self ..
  have hle := nodup_length_le_of_subset (vars_nodup _) hsub
  simp only [numVars, List.length_cons] at hle ⊢
  exact hle

theorem expandVar1_totalConsts {α : Type} (u z : Nat) (q : Pattern α) :
    totalConsts (expandVar1 u z q) = totalConsts q := by
  induction q with
  | nil => simp [expandVar1, totalConsts]
  | cons t qs ih =>
      cases t with
      | const _ => simp [expandVar1, totalConsts, ih]
      | var v =>
          dsimp [expandVar1]
          split <;> simp [totalConsts, ih]

theorem exists_unique_len2_of_len_plus_one {α : Type} {q : Pattern α} {τ : GroundSubst α}
    (hτ : NonErasing τ) (hlen : (applyGround τ q).length = q.length + 1) :
    ∃ u : Nat, Token.var u ∈ q ∧ varOcc u q = 1 ∧ (τ u).length = 2 ∧
      ∀ x, Token.var x ∈ q → x ≠ u → (τ x).length = 1 := by
  induction q with
  | nil => simp [applyGround] at hlen
  | cons t qs ih =>
      cases t with
      | const _ =>
          simp only [applyGround, List.length_cons, Nat.succ.injEq] at hlen
          obtain ⟨u, hu, hocc, hτu, hall⟩ := ih hlen
          refine ⟨u, List.mem_cons_of_mem _ hu, ?_, hτu, ?_⟩
          · simp [varOcc, hocc]
          · intro x hx hxu
            cases hx with
            | tail _ hm => exact hall x hm hxu
      | var v =>
          simp only [applyGround, List.length_append, List.length_cons] at hlen
          have hv1 := len_pos_of_ne_nil (hτ v)
          have hqs := length_le_applyGround hτ qs
          by_cases hv_len1 : (τ v).length = 1
          · have hqs1 : (applyGround τ qs).length = qs.length + 1 := by omega
            obtain ⟨u, hu, hocc, hτu, hall⟩ := ih hqs1
            have hvu : v ≠ u := by intro h; subst h; omega
            refine ⟨u, List.mem_cons_of_mem _ hu, ?_, hτu, ?_⟩
            · simp [varOcc, hvu, hocc]
            · intro x hx hxu
              cases hx with
              | head => exact hv_len1
              | tail _ hm => exact hall x hm hxu
          · have hv_len2 : (τ v).length = 2 := by omega
            have hqs0 : (applyGround τ qs).length = qs.length := by omega
            have hv_not : Token.var v ∉ qs := by
              intro hm; have := (applyGround_len_eq_iff hτ).mp hqs0 v hm; omega
            refine ⟨v, List.mem_cons_self .., ?_, hv_len2, ?_⟩
            · simp [varOcc, varOcc_zero_of_not_mem hv_not]
            · intro x hx hxv
              cases hx with
              | head => exact absurd rfl hxv
              | tail _ hm => exact (applyGround_len_eq_iff hτ).mp hqs0 x hm

theorem length_plus_one_from_expandVar1 {α : Type} (a₀ : α) {q : Pattern α} {τ : GroundSubst α}
    (hτ : NonErasing τ) (hlen : (applyGround τ q).length = q.length + 1) :
    ∃ u : Nat, Token.var u ∈ q ∧ varOcc u q = 1 ∧
      ∃ σ : GroundSubst α, (∀ x, (σ x).length = 1) ∧
        applyGround σ (expandVar1 u (maxVar q) q) = applyGround τ q := by
  obtain ⟨u, hu, hocc, hτu, hall⟩ := exists_unique_len2_of_len_plus_one hτ hlen
  let z := maxVar q
  have hz_not : Token.var z ∉ q := maxVar_not_mem (Nat.le_refl _)
  match htu : τ u with
  | [a, b] =>
      let σ : GroundSubst α := fun x =>
        if x = z then [b]
        else if x = u then [a]
        else if x ∈ vars q then τ x else [a₀]
      have hσ1 : ∀ x, (σ x).length = 1 := by
        intro x; dsimp [σ]
        by_cases hxz : x = z
        · simp [hxz]
        · by_cases hxu : x = u
          · simp only [hxz, ite_false]; simp [hxu]
          · by_cases hxq : x ∈ vars q
            · simp only [hxz, hxu, ite_false, hxq, ite_true]; exact hall x (mem_vars_iff.mp hxq) hxu
            · simp only [hxz, hxu, ite_false, hxq]; rfl
      refine ⟨u, hu, hocc, σ, hσ1, ?_⟩
      have heq_gen : ∀ r : Pattern α, (∀ x, Token.var x ∈ r → Token.var x ∈ q) →
          (∀ x, Token.var x ∈ r → x ≠ u → σ x = τ x) →
          Token.var z ∉ r →
          applyGround σ (expandVar1 u z r) = applyGround τ r := by
        intro r hr hagree hzr
        induction r with
        | nil => rfl
        | cons t rs ih =>
            cases t with
            | const _ =>
                simp only [expandVar1, applyGround]
                congr 1
                exact ih (fun x hx => hr x (List.mem_cons_of_mem _ hx))
                  (fun x hx hxu => hagree x (List.mem_cons_of_mem _ hx) hxu)
                  (fun h => hzr (List.mem_cons_of_mem _ h))
            | var v =>
                have hih := ih (fun x hx => hr x (List.mem_cons_of_mem _ hx))
                  (fun x hx hxu => hagree x (List.mem_cons_of_mem _ hx) hxu)
                  (fun h => hzr (List.mem_cons_of_mem _ h))
                dsimp [expandVar1]
                by_cases hvu : v = u
                · subst hvu
                  simp only [ite_true, applyGround]
                  have huz : v ≠ z := fun h => hz_not (h ▸ hu)
                  have hσu : σ v = [a] := by simp [σ, huz]
                  have hσz : σ z = [b] := by simp [σ]
                  rw [hσu, hσz, htu]
                  simp [hih]
                · simp only [hvu, ite_false, applyGround]
                  rw [hagree v (List.mem_cons_self ..) hvu, hih]
      refine heq_gen q (fun _ h => h) ?_ hz_not
      intro x hxq hxu
      have hxz : x ≠ z := fun h => hz_not (h ▸ hxq)
      have hxv : x ∈ vars q := mem_vars_iff.mpr hxq
      dsimp [σ]
      simp [hxz, hxu, hxv]
  | [] => simp [htu] at hτu
  | [_] => simp [htu] at hτu
  | _ :: _ :: _ :: _ => simp [htu] at hτu

theorem single_var_len_plus_two {α : Type} (a₀ : α) {q : Pattern α} {τ : GroundSubst α}
    (hτ : NonErasing τ) (hv1 : numVars q = 1) (hlen : (applyGround τ q).length = q.length + 2)
    (u : Nat) (hu : Token.var u ∈ q) (hocc2 : 2 ≤ varOcc u q) :
    varOcc u q = 2 ∧
      ∃ σ : GroundSubst α, (∀ x, (σ x).length = 1) ∧
        applyGround σ (expandVar1 u (maxVar q) q) = applyGround τ q := by
  have hall_u : ∀ x, Token.var x ∈ q → x = u := by
    intro x hx
    apply Classical.byContradiction
    intro hne
    have hle := nodup_length_le_of_subset (l₁ := [x, u]) (l₂ := vars q)
      (by simp [hne]) (fun y hy => by
        cases hy with
        | head => exact mem_vars_iff.mpr hx
        | tail _ hm =>
            cases hm with
            | head => exact mem_vars_iff.mpr hu
            | tail _ h0 => cases h0)
    unfold numVars at hv1
    simp only [List.length_cons, List.length_nil] at hle
    omega
  have hlen_formula : ∀ r : Pattern α, (∀ x, Token.var x ∈ r → x = u) →
      (applyGround τ r).length + varOcc u r = r.length + varOcc u r * (τ u).length := by
    intro r hr
    induction r with
    | nil => simp [applyGround, varOcc]
    | cons t rs ih =>
        cases t with
        | const _ =>
            simp only [applyGround, varOcc, List.length_cons]
            have := ih (fun x hx => hr x (List.mem_cons_of_mem _ hx))
            omega
        | var v =>
            have hvu := hr v (List.mem_cons_self ..)
            subst hvu
            have := ih (fun x hx => hr x (List.mem_cons_of_mem _ hx))
            simp only [applyGround, varOcc, ite_true, List.length_append, List.length_cons,
              Nat.add_mul, Nat.one_mul]
            omega
  have hf := hlen_formula q hall_u
  have hτu1 := len_pos_of_ne_nil (hτ u)
  have hprod : varOcc u q * ((τ u).length - 1) = 2 := by
    have hsplit : varOcc u q * (τ u).length = varOcc u q * ((τ u).length - 1 + 1) := by
      congr 1; omega
    rw [hsplit, Nat.mul_add, Nat.mul_one] at hf
    omega
  have hτu2 : (τ u).length = 2 := by
    apply Classical.byContradiction
    intro hne2
    have hge1 : 1 ≤ (τ u).length - 1 := by
      cases hk : (τ u).length - 1 with
      | zero => simp [hk] at hprod
      | succ _ => omega
    have hge2 : 2 ≤ (τ u).length - 1 := by omega
    have hmul := Nat.mul_le_mul hocc2 hge2
    omega
  have hocc_eq2 : varOcc u q = 2 := by rw [hτu2] at hprod; omega
  refine ⟨hocc_eq2, ?_⟩
  let z := maxVar q
  have hz_not : Token.var z ∉ q := maxVar_not_mem (Nat.le_refl _)
  match htu : τ u with
  | [a, b] =>
      let σ : GroundSubst α := fun x =>
        if x = z then [b] else if x = u then [a] else [a₀]
      have hσ1 : ∀ x, (σ x).length = 1 := by
        intro x; dsimp [σ]
        by_cases h1 : x = z
        · simp [h1]
        · by_cases h2 : x = u
          · simp only [h1, ite_false]; simp [h2]
          · simp only [h1, h2, ite_false]; rfl
      refine ⟨σ, hσ1, ?_⟩
      have heq_gen : ∀ r : Pattern α, (∀ x, Token.var x ∈ r → x = u) → Token.var z ∉ r →
          applyGround σ (expandVar1 u z r) = applyGround τ r := by
        intro r hr hzr
        induction r with
        | nil => rfl
        | cons t rs ih =>
            cases t with
            | const _ =>
                simp only [expandVar1, applyGround]
                congr 1
                exact ih (fun x hx => hr x (List.mem_cons_of_mem _ hx)) (fun h => hzr (List.mem_cons_of_mem _ h))
            | var v =>
                have hvu := hr v (List.mem_cons_self ..)
                subst hvu
                have huz : v ≠ z := fun h => hz_not (h ▸ hu)
                simp only [expandVar1, ite_true, applyGround]
                have hσu : σ v = [a] := by simp [σ, huz]
                have hσz : σ z = [b] := by simp [σ]
                rw [hσu, hσz, htu]
                simp [ih (fun x hx => hr x (List.mem_cons_of_mem _ hx)) (fun h => hzr (List.mem_cons_of_mem _ h))]
      exact heq_gen q hall_u hz_not
  | [] => simp [htu] at hτu2
  | [_] => simp [htu] at hτu2
  | _ :: _ :: _ :: _ => simp [htu] at hτu2

def choicesForVar {α : Type} (p pat : Pattern α) (a₀ a₁ : α) (v : Nat) : List (List α) :=
  match (List.zip pat p).find? (fun pr => match pr.1 with | Token.var u => u == v | _ => false) with
  | some (_, Token.const c) => [[c]]
  | _ => [[a₀], [a₁]]

theorem choicesForVar_length_le {α : Type} (p pat : Pattern α) (a₀ a₁ : α) (v : Nat) :
    (choicesForVar p pat a₀ a₁ v).length ≤ 2 := by
  dsimp [choicesForVar]
  cases hf : (List.zip pat p).find? (fun pr => match pr.1 with | Token.var u => u == v | _ => false) with
  | none => simp
  | some pr =>
      obtain ⟨t₁, t₂⟩ := pr
      cases t₂ <;> simp

def choicesSubsts {α : Type} (vs : List Nat) (ch : Nat → List (List α)) (a₀ : α) : List (GroundSubst α) :=
  match vs with
  | [] => [fun _ => [a₀]]
  | v :: rest =>
      (ch v).flatMap (fun val => (choicesSubsts rest ch a₀).map (fun σ u => if u = v then val else σ u))

theorem choicesSubsts_length_le {α : Type} (vs : List Nat) (ch : Nat → List (List α)) (a₀ : α)
    (hch : ∀ v, (ch v).length ≤ 2) :
    (choicesSubsts vs ch a₀).length ≤ 2 ^ vs.length := by
  induction vs with
  | nil => simp [choicesSubsts]
  | cons v rest ih =>
      simp only [choicesSubsts, List.length_flatMap, List.length_cons, Nat.pow_succ]
      have hmap_len : ∀ l : List (List α),
          (l.map (fun val => ((choicesSubsts rest ch a₀).map (fun σ u => if u = v then val else σ u)).length)).sum =
          l.length * (choicesSubsts rest ch a₀).length := by
        intro l; induction l with
        | nil => simp
        | cons _ xs ihx =>
            simp only [List.length_map] at ihx
            simp only [List.map_cons, List.sum_cons, List.length_map, List.length_cons]
            rw [ihx, Nat.add_mul, Nat.one_mul]
            omega
      rw [hmap_len]
      have hv := hch v
      calc (ch v).length * (choicesSubsts rest ch a₀).length
          ≤ 2 * 2 ^ rest.length := Nat.mul_le_mul hv ih
        _ = 2 ^ rest.length * 2 := Nat.mul_comm _ _

theorem choicesSubsts_unit {α : Type} (vs : List Nat) (ch : Nat → List (List α)) (a₀ : α)
    (hch : ∀ v ∈ vs, ∀ w ∈ ch v, w.length = 1) :
    ∀ σ ∈ choicesSubsts vs ch a₀, ∀ x, (σ x).length = 1 := by
  induction vs with
  | nil =>
      intro σ hσ x
      simp only [choicesSubsts, List.mem_singleton] at hσ
      subst hσ; rfl
  | cons v rest ih =>
      intro σ hσ x
      simp only [choicesSubsts, List.mem_flatMap, List.mem_map] at hσ
      obtain ⟨val, hval, τ, hτ, rfl⟩ := hσ
      dsimp; split
      · exact hch v (List.mem_cons_self ..) val hval
      · exact ih (fun u hu => hch u (List.mem_cons_of_mem _ hu)) τ hτ x

theorem choicesForVar_unit {α : Type} (p pat : Pattern α) (a₀ a₁ : α) (v : Nat) :
    ∀ w ∈ choicesForVar p pat a₀ a₁ v, w.length = 1 := by
  intro w hw
  dsimp [choicesForVar] at hw
  cases hf : (List.zip pat p).find? (fun pr => match pr.1 with | Token.var u => u == v | _ => false) with
  | none =>
      rw [hf] at hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      cases hw with | inl h => subst h; rfl | inr h => subst h; rfl
  | some pr =>
      rw [hf] at hw
      obtain ⟨t₁, t₂⟩ := pr
      cases t₂ with
      | const c =>
          simp only [List.mem_singleton] at hw
          subst hw; rfl
      | var _ =>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          cases hw with | inl h => subst h; rfl | inr h => subst h; rfl

theorem mem_choicesSubsts_of_agree {α : Type} {vs : List Nat} {ch : Nat → List (List α)} {a₀ : α}
    {σ : GroundSubst α} (hmem : ∀ v ∈ vs, σ v ∈ ch v) :
    ∃ τ ∈ choicesSubsts vs ch a₀, ∀ v ∈ vs, τ v = σ v := by
  induction vs with
  | nil => exact ⟨fun _ => [a₀], by simp [choicesSubsts], fun _ hv => by cases hv⟩
  | cons v rest ih =>
      obtain ⟨τ₀, hτ₀_mem, hτ₀_eq⟩ := ih (fun u hu => hmem u (List.mem_cons_of_mem _ hu))
      let τ : GroundSubst α := fun u => if u = v then σ v else τ₀ u
      refine ⟨τ, ?_, ?_⟩
      · simp only [choicesSubsts, List.mem_flatMap, List.mem_map]
        exact ⟨σ v, hmem v (List.mem_cons_self ..), τ₀, hτ₀_mem, rfl⟩
      · intro u hu
        cases List.mem_cons.mp hu with
        | inl huv => subst huv; simp [τ]
        | inr hurest =>
            by_cases huv : u = v
            · subst huv; simp [τ]
            · simp [τ, huv, hτ₀_eq u hurest]

theorem pat_match_in_choicesSubsts {α : Type} (a₀ a₁ : α)
    {p pat : Pattern α} (hlen : pat.length = p.length)
    {σp : GroundSubst α} (hσp : σp ∈ allBoolSubsts (vars p) a₀ a₁)
    {σq : GroundSubst α} (hσq1 : ∀ x, (σq x).length = 1)
    (heq : applyGround σq pat = applyGround σp p) :
    ∃ τ ∈ choicesSubsts (vars pat) (choicesForVar p pat a₀ a₁) a₀,
      applyGround τ pat = applyGround σp p := by
  have hσp1 := allBoolSubsts_unit (vars p) a₀ a₁ σp hσp
  have hσp_vals := allBoolSubsts_only_vals (vars p) a₀ a₁ σp hσp
  have hmem : ∀ v ∈ vars pat, σq v ∈ choicesForVar p pat a₀ a₁ v := by
    intro v hv
    dsimp [choicesForVar]
    let pred : Token α × Token α → Bool :=
      fun pr => match pr.1 with | Token.var u => u == v | _ => false
    cases hf : (List.zip pat p).find? pred with
    | none =>
        exfalso
        have hvmem := mem_vars_iff.mp hv
        have hex : ∃ pr ∈ List.zip pat p, pred pr = true := by
          clear hf heq hσp_vals hσp1 hσp hσq1 hv
          induction pat generalizing p with
          | nil => cases hvmem
          | cons a as ih =>
              cases p with
              | nil => simp at hlen
              | cons b bs =>
                  simp only [List.length_cons, Nat.succ.injEq] at hlen
                  cases List.mem_cons.mp hvmem with
                  | inl ha =>
                      subst ha
                      exact ⟨(Token.var v, b), by simp [List.zip], by simp [pred]⟩
                  | inr has =>
                      obtain ⟨pr, hpr, hsat⟩ := ih hlen has
                      exact ⟨pr, by simp [List.zip]; exact Or.inr hpr, hsat⟩
        have hsome := find?_isSome_of_mem hex
        rw [hf] at hsome
        cases hsome
    | some pr =>
        have hpr_mem : pr ∈ List.zip pat p := List.mem_of_find?_eq_some hf
        have hpr_sat : pred pr = true := List.find?_some (p := pred) hf
        obtain ⟨i, hi, hpr_eq⟩ := idx_of_mem_zip hlen hpr_mem
        have hi_pat : i < pat.length := hlen.symm ▸ hi
        have hpati : pat[i]'hi_pat = Token.var v := by
          have h1 : pr.1 = pat[i]'hi_pat := congrArg Prod.fst hpr_eq
          dsimp [pred] at hpr_sat
          rw [h1] at hpr_sat
          cases hpi : pat[i]'hi_pat with
          | const _ => simp [hpi] at hpr_sat
          | var u =>
              simp only [hpi, beq_iff_eq] at hpr_sat
              rw [hpr_sat]
        have hlen_q := length_applyGround_unit hσq1 pat
        have hlen_p := length_applyGround_unit hσp1 p
        have hqi_w : i < (applyGround σq pat).length := by rw [hlen_q]; exact hi_pat
        have hpi_w : i < (applyGround σp p).length := by rw [hlen_p]; exact hi
        have hval_eq : (applyGround σq pat)[i]'hqi_w = (applyGround σp p)[i]'hpi_w := by
          simp only [heq]
        have hget_q := getElem_applyGround_unit hσq1 pat i hi_pat hqi_w
        have hget_p := getElem_applyGround_unit hσp1 p i hi hpi_w
        rw [hget_q, hget_p, hpati] at hval_eq
        obtain ⟨cq, hcq⟩ := eq_singleton_of_len_one (hσq1 v)
        have hc_eq0 : (σq v)[0]'(by rw [hcq]; simp) = cq := by simp [hcq]
        dsimp at hval_eq
        rw [hc_eq0] at hval_eq
        obtain ⟨t₁, t₂⟩ := pr
        cases hpi_tok : p[i]'hi with
        | const c =>
            have hpr2 : t₂ = Token.const c := (congrArg Prod.snd hpr_eq).trans hpi_tok
            subst hpr2
            rw [hpi_tok] at hval_eq
            dsimp at hval_eq
            rw [hcq, hval_eq]; simp
        | var w =>
            have hpr2 : t₂ = Token.var w := (congrArg Prod.snd hpr_eq).trans hpi_tok
            subst hpr2
            rw [hpi_tok] at hval_eq
            dsimp at hval_eq
            cases hσp_vals w with
            | inl ha0 =>
                have hw0 : (σp w)[0]'(by rw [hσp1 w]; omega) = a₀ := by simp [ha0]
                rw [hw0] at hval_eq
                rw [hcq, hval_eq]; simp
            | inr ha1 =>
                have hw1 : (σp w)[0]'(by rw [hσp1 w]; omega) = a₁ := by simp [ha1]
                rw [hw1] at hval_eq
                rw [hcq, hval_eq]; simp
  obtain ⟨τ, hτ_mem, hτ_eq⟩ := mem_choicesSubsts_of_agree hmem
  refine ⟨τ, hτ_mem, ?_⟩
  rw [← heq]
  apply applyGround_congr
  intro v hv
  exact hτ_eq v (mem_vars_iff.mpr hv)

/-- Helper: extract the list of distinct single-occurrence variables in `q`. -/
def singleVars {α : Type} (q : Pattern α) : List Nat :=
  (vars q).filter (fun u => varOcc u q == 1)

theorem mem_singleVars_iff {α : Type} {q : Pattern α} {u : Nat} :
    u ∈ singleVars q ↔ Token.var u ∈ q ∧ varOcc u q = 1 := by
  simp only [singleVars, List.mem_filter, mem_vars_iff, beq_iff_eq]

theorem nodup_filter {β : Type} (f : β → Bool) {l : List β} (hnd : l.Nodup) : (l.filter f).Nodup := by
  induction l with
  | nil => simp
  | cons a as ih =>
      have hnd' := List.nodup_cons.mp hnd
      simp only [List.filter_cons]
      split
      · exact List.nodup_cons.mpr ⟨fun hm => hnd'.1 (List.mem_filter.mp hm).1, ih hnd'.2⟩
      · exact ih hnd'.2

theorem singleVars_nodup {α : Type} (q : Pattern α) : (singleVars q).Nodup :=
  nodup_filter _ (vars_nodup q)

theorem singleVars_lt_numVars_of_not_regular {α : Type} {q : Pattern α} (hnot : ¬ IsRegular q) :
    (singleVars q).length < numVars q := by
  have hex : ∃ r, r ∈ vars q ∧ r ∉ singleVars q := by
    apply Classical.byContradiction
    intro hno
    apply hnot
    intro v
    by_cases hv : Token.var v ∈ q
    · have hvin : v ∈ vars q := mem_vars_iff.mpr hv
      have hvis : v ∈ singleVars q := by
        apply Classical.byContradiction
        intro hnot_in
        exact hno ⟨v, hvin, hnot_in⟩
      have := (mem_singleVars_iff.mp hvis).2
      omega
    · have := varOcc_zero_of_not_mem hv
      omega
  obtain ⟨r, hr_in, hr_out⟩ := hex
  have hsub : ∀ x, x ∈ r :: singleVars q → x ∈ vars q := by
    intro x hx
    cases List.mem_cons.mp hx with
    | inl hxr => subst hxr; exact hr_in
    | inr hxs => exact (List.mem_filter.mp hxs).1
  have hnd : (r :: singleVars q).Nodup := List.nodup_cons.mpr ⟨hr_out, singleVars_nodup q⟩
  have hle := nodup_length_le_of_subset hnd hsub
  simp only [List.length_cons, numVars] at hle ⊢
  omega

theorem totalConsts_le_of_pointwise_const {α : Type} :
    ∀ (pat p : Pattern α) (hlen : pat.length = p.length),
      (∀ i (hi : i < p.length) c, p[i]'hi = Token.const c → pat[i]'(hlen ▸ hi) = Token.const c) →
      totalConsts p ≤ totalConsts pat := by
  intro pat
  induction pat with
  | nil =>
      intro p hlen _
      cases p with
      | nil => simp [totalConsts]
      | cons _ _ => simp at hlen
  | cons tp ts ih =>
      intro p hlen hpt
      cases p with
      | nil => simp at hlen
      | cons tq qs =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          have htail := ih qs hlen (fun i hi c hc => hpt (i + 1) (Nat.succ_lt_succ hi) c hc)
          cases tq with
          | var _ =>
              simp only [totalConsts]
              cases tp <;> simp [totalConsts] <;> omega
          | const c =>
              have h0 := hpt 0 (Nat.zero_lt_succ _) c rfl
              simp only [List.getElem_cons_zero] at h0
              rw [h0]
              simp only [totalConsts]
              omega

theorem const_agree_of_totalConsts_le {α : Type} (a₀ : α) :
    ∀ (pat p : Pattern α) (hlen : pat.length = p.length),
      (∀ i (hi : i < p.length) c, p[i]'hi = Token.const c → pat[i]'(hlen ▸ hi) = Token.const c) →
      totalConsts pat ≤ totalConsts p →
      applyGround (fun _ => [a₀]) pat = applyGround (fun _ => [a₀]) p := by
  intro pat
  induction pat with
  | nil =>
      intro p hlen _ _
      cases p with
      | nil => rfl
      | cons _ _ => simp at hlen
  | cons tp ts ih =>
      intro p hlen hpt htc
      cases p with
      | nil => simp at hlen
      | cons tq qs =>
          have hlen' : ts.length = qs.length := Nat.add_right_cancel hlen
          have hpt_tail : ∀ i (hi : i < qs.length) c,
              qs[i]'hi = Token.const c → ts[i]'(hlen' ▸ hi) = Token.const c :=
            fun i hi c hc => hpt (i + 1) (Nat.succ_lt_succ hi) c hc
          have htc_tail := totalConsts_le_of_pointwise_const ts qs hlen' hpt_tail
          cases tq with
          | const c =>
              have h0 := hpt 0 (Nat.zero_lt_succ _) c rfl
              simp only [List.getElem_cons_zero] at h0
              rw [h0] at htc ⊢
              simp only [totalConsts] at htc
              have hih := ih qs hlen' hpt_tail (by omega)
              simp only [applyGround, hih]
          | var _ =>
              cases tp with
              | const _ =>
                  simp only [totalConsts] at htc
                  omega
              | var _ =>
                  simp only [totalConsts] at htc
                  have hih := ih qs hlen' hpt_tail htc
                  simp only [applyGround, hih]

theorem choicesSubsts_const_a0_mem {α : Type} (a₀ a₁ : α) (vs : List Nat) (ch : Nat → List (List α))
    (hch : ∀ v ∈ vs, ch v = [[a₀], [a₁]]) :
    ∃ σ ∈ choicesSubsts vs ch a₀, ∀ x, σ x = [a₀] := by
  induction vs with
  | nil => exact ⟨fun _ => [a₀], by simp [choicesSubsts], fun _ => rfl⟩
  | cons v rest ih =>
      obtain ⟨τ, hτ_mem, hτ_eq⟩ := ih (fun u hu => hch u (List.mem_cons_of_mem _ hu))
      refine ⟨fun u => if u = v then [a₀] else τ u, ?_, ?_⟩
      · simp only [choicesSubsts, List.mem_flatMap, List.mem_map]
        refine ⟨[a₀], ?_, τ, hτ_mem, rfl⟩
        rw [hch v (List.mem_cons_self ..)]
        simp
      · intro x
        by_cases hxv : x = v <;> simp [hxv, hτ_eq x]

theorem choicesSubsts_exists_val {α : Type} (a₀ a₁ : α) (vs : List Nat) (ch : Nat → List (List α))
    (hch : ∀ v ∈ vs, ch v = [[a₀], [a₁]]) (v : Nat) (hv : v ∈ vs) (val : List α)
    (hval : val = [a₀] ∨ val = [a₁]) :
    ∃ σ ∈ choicesSubsts vs ch a₀, σ v = val ∧ (∀ x, (σ x).length = 1) := by
  let σ₀ : GroundSubst α := fun u => if u = v then val else [a₀]
  have hmem : ∀ u ∈ vs, σ₀ u ∈ ch u := by
    intro u hu
    rw [hch u hu]
    dsimp [σ₀]
    by_cases huv : u = v
    · subst huv; simp only [ite_true]
      cases hval with | inl h => rw [h]; simp | inr h => rw [h]; simp
    · simp [huv]
  obtain ⟨τ, hτ_mem, hτ_eq⟩ := mem_choicesSubsts_of_agree (a₀ := a₀) hmem
  have hunit := choicesSubsts_unit vs ch a₀ (fun u hu w hw => by
    rw [hch u hu] at hw
    cases hw with
    | head => rfl
    | tail _ hm =>
        cases hm with
        | head => rfl
        | tail _ h0 => cases h0) τ hτ_mem
  refine ⟨τ, hτ_mem, ?_, hunit⟩
  rw [hτ_eq v hv]
  simp [σ₀]

/-- Theorem 10: Conjecture 1 holds unconditionally for all patterns `p, q` with `#var(p) ≤ 5`
    over any alphabet `α` with `|α| ≥ 2`. -/
theorem conjecture1_of_numVars_le_five {α : Type} [DecidableEq α] (a₀ a₁ : α) (h01 : a₀ ≠ a₁)
    {p q : Pattern α} (_hp : p ≠ []) (_hq : q ≠ []) (hvp5 : numVars p ≤ 5)
    (hstrict : LangStrict p q) : phi q < phi p := by
  have hlen := length_le_of_langSub a₀ hstrict.1
  by_cases hlen_eq : p.length = q.length
  · exact (conjecture1_of_equal_length a₀ a₁ h01 hlen_eq hstrict).2
  have hvq_pos := numVars_pos_of_langStrict a₀ a₁ h01 hstrict
  by_cases hreg : IsRegular q
  · exact conjecture1_of_regular a₀ a₁ h01 hreg hstrict
  by_cases hphi : phi q < phi p
  · exact hphi
  exfalso
  have hnv_p_le := numVars_le_length p
  have hnv_q_le := numVars_le_length q
  have hdiff : numVars q + 2 * (p.length - q.length) ≤ numVars p := by
    unfold phi at hphi; omega
  have hd_pos : 1 ≤ p.length - q.length := by omega
  have hd_le2 : p.length - q.length ≤ 2 := by omega
  let vpWords := (allBoolSubsts (vars p) a₀ a₁).map (fun σ => applyGround σ p)
  have hvp_nd : vpWords.Nodup := allBoolWords_nodup a₀ a₁ h01 p
  have hvp_len : vpWords.length = 2 ^ numVars p := by
    dsimp [vpWords, numVars]
    rw [List.length_map, allBoolSubsts_length]
  by_cases hd2 : p.length - q.length = 2
  · have hvq1 : numVars q = 1 := by omega
    have hvp5_eq : numVars p = 5 := by omega
    have hex_u : ∃ u, Token.var u ∈ q ∧ 2 ≤ varOcc u q := by
      apply Classical.byContradiction
      intro hno
      apply hreg
      intro v
      by_cases hv : Token.var v ∈ q
      · apply Classical.byContradiction
        intro hgt
        exact hno ⟨v, hv, by omega⟩
      · rw [varOcc_zero_of_not_mem hv]; omega
    obtain ⟨u, _, hocc2⟩ := hex_u
    let pat := expandVar1 u (maxVar q) q
    let candWords := (choicesSubsts (vars pat) (choicesForVar p pat a₀ a₁) a₀).map (fun σ => applyGround σ pat)
    have hcand_sub : ∀ w ∈ vpWords, w ∈ candWords := by
      intro w hw
      obtain ⟨σp, hσp, rfl⟩ := List.mem_map.mp hw
      have hσp_ne := allBoolSubsts_nonErasing (vars p) a₀ a₁ σp hσp
      obtain ⟨τ, hτ, hτeq⟩ := hstrict.1 (applyGround σp p) ⟨σp, hσp_ne, rfl⟩
      have hlen_τ : (applyGround τ q).length = q.length + 2 := by
        rw [hτeq, length_applyGround_unit (allBoolSubsts_unit (vars p) a₀ a₁ σp hσp) p]; omega
      obtain ⟨hocc_eq2, σq, hσq1, hσq_eq⟩ := single_var_len_plus_two a₀ hτ hvq1 hlen_τ u (by assumption) hocc2
      have hpat_len : pat.length = p.length := by
        dsimp [pat]; rw [expandVar1_length, hocc_eq2]; omega
      have hmatch := hσq_eq.trans hτeq
      obtain ⟨τ', hτ'_mem, hτ'_eq⟩ := pat_match_in_choicesSubsts a₀ a₁ hpat_len hσp hσq1 hmatch
      exact List.mem_map.mpr ⟨τ', hτ'_mem, hτ'_eq⟩
    have hle := nodup_length_le_of_subset hvp_nd hcand_sub
    have hcand_len : candWords.length ≤ 4 := by
      dsimp [candWords]
      rw [List.length_map]
      have h1 := choicesSubsts_length_le (vars pat) (choicesForVar p pat a₀ a₁) a₀
        (choicesForVar_length_le p pat a₀ a₁)
      have h2 : (vars pat).length ≤ 2 := by
        have hnv := expandVar1_vars_le u (maxVar q) q
        change (vars pat).length ≤ numVars q + 1 at hnv
        omega
      have hpow : 2 ^ (vars pat).length ≤ 2 ^ 2 := Nat.pow_le_pow_right (by omega : 0 < 2) h2
      omega
    rw [hvp_len, hvp5_eq] at hle
    omega
  · have hd1 : p.length = q.length + 1 := by omega
    have hsing_lt := singleVars_lt_numVars_of_not_regular hreg
    let wordsFor : Nat → List (List α) := fun u =>
      let pat := expandVar1 u (maxVar q) q
      (choicesSubsts (vars pat) (choicesForVar p pat a₀ a₁) a₀).map (fun σ => applyGround σ pat)
    let allCandWords := (singleVars q).flatMap wordsFor
    have hall_sub : ∀ w ∈ vpWords, w ∈ allCandWords := by
      intro w hw
      obtain ⟨σp, hσp, rfl⟩ := List.mem_map.mp hw
      have hσp_ne := allBoolSubsts_nonErasing (vars p) a₀ a₁ σp hσp
      obtain ⟨τ, hτ, hτeq⟩ := hstrict.1 (applyGround σp p) ⟨σp, hσp_ne, rfl⟩
      have hlen_τ : (applyGround τ q).length = q.length + 1 := by
        rw [hτeq, length_applyGround_unit (allBoolSubsts_unit (vars p) a₀ a₁ σp hσp) p, hd1]
      obtain ⟨u, hu, hocc, σq, hσq1, hσq_eq⟩ := length_plus_one_from_expandVar1 a₀ hτ hlen_τ
      have hu_sing : u ∈ singleVars q := mem_singleVars_iff.mpr ⟨hu, hocc⟩
      have hpat_len : (expandVar1 u (maxVar q) q).length = p.length := by
        rw [expandVar1_length, hocc, hd1]
      have hmatch := hσq_eq.trans hτeq
      obtain ⟨τ', hτ'_mem, hτ'_eq⟩ := pat_match_in_choicesSubsts a₀ a₁ hpat_len hσp hσq1 hmatch
      exact List.mem_flatMap.mpr ⟨u, hu_sing, List.mem_map.mpr ⟨τ', hτ'_mem, hτ'_eq⟩⟩
    have hwordsFor_len : ∀ u, (wordsFor u).length ≤ 2 ^ (numVars q + 1) := by
      intro u
      dsimp [wordsFor]
      rw [List.length_map]
      have h1 := choicesSubsts_length_le (vars (expandVar1 u (maxVar q) q))
        (choicesForVar p (expandVar1 u (maxVar q) q) a₀ a₁) a₀
        (choicesForVar_length_le p (expandVar1 u (maxVar q) q) a₀ a₁)
      have h2 := expandVar1_vars_le u (maxVar q) q
      unfold numVars at h2
      have hpow : 2 ^ (vars (expandVar1 u (maxVar q) q)).length ≤ 2 ^ (numVars q + 1) :=
        Nat.pow_le_pow_right (by omega : 0 < 2) h2
      omega
    have hall_len : allCandWords.length ≤ (singleVars q).length * 2 ^ (numVars q + 1) := by
      dsimp [allCandWords]
      rw [List.length_flatMap]
      have gen : ∀ l : List Nat, (l.map (fun u => (wordsFor u).length)).sum ≤ l.length * 2 ^ (numVars q + 1) := by
        intro l; induction l with
        | nil => simp
        | cons a as ih =>
            have ha := hwordsFor_len a
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
            omega
      exact gen (singleVars q)
    have hle_vp := nodup_length_le_of_subset hvp_nd hall_sub
    rw [hvp_len] at hle_vp
    by_cases hsmall : (singleVars q).length * 2 ^ (numVars q + 1) < 2 ^ numVars p
    · omega
    · have hvq3 : numVars q = 3 := by
        have hsing_le : (singleVars q).length ≤ numVars q - 1 := by omega
        apply Classical.byContradiction
        intro hne3
        have hcases : numVars q = 1 ∨ numVars q = 2 := by omega
        cases hcases with
        | inl h1 =>
            rw [h1] at hsing_le
            have hs0 : (singleVars q).length = 0 := by omega
            rw [hs0] at hsmall; simp at hsmall
        | inr h2 =>
            rw [h2] at hsing_le hsmall
            have hs1 : (singleVars q).length ≤ 1 := by omega
            have hvp4 : 4 ≤ numVars p := by omega
            have hpow16 : 16 ≤ 2 ^ numVars p := by
              have hle_p := Nat.pow_le_pow_right (by omega : 0 < 2) hvp4
              have h16 : (2 ^ 4 : Nat) = 16 := rfl
              omega
            have hmul8 : (singleVars q).length * 2 ^ (2 + 1) ≤ 8 := by
              have := Nat.mul_le_mul_right (2 ^ 3) hs1
              omega
            omega
      have hvp5_eq : numVars p = 5 := by omega
      have hsing2 : (singleVars q).length = 2 := by
        rw [hvq3, hvp5_eq] at hsmall
        rw [hvq3] at hsing_lt
        have hlt2 : (singleVars q).length < 3 := hsing_lt
        apply Classical.byContradiction
        intro hne2
        have hs1 : (singleVars q).length ≤ 1 := by omega
        have := Nat.mul_le_mul_right (2 ^ 4) hs1
        simp only [Nat.one_mul] at this
        omega
      match hsq : singleVars q with
      | [u₁, u₂] =>
          have hs1_len : (wordsFor u₁).length ≤ 16 := by
            have := hwordsFor_len u₁; rw [hvq3] at this; exact this
          have hs2_len : (wordsFor u₂).length ≤ 16 := by
            have := hwordsFor_len u₂; rw [hvq3] at this; exact this
          have hall_eq : allCandWords = wordsFor u₁ ++ wordsFor u₂ := by
            simp [allCandWords, hsq]
          have hsub12 : ∀ w ∈ vpWords, w ∈ wordsFor u₁ ++ wordsFor u₂ := fun w hw => by
            rw [← hall_eq]; exact hall_sub w hw
          have h32_p : vpWords.length = 32 := by rw [hvp_len, hvp5_eq]
          have hlen_le32 : (wordsFor u₁ ++ wordsFor u₂).length ≤ 32 := by
            rw [List.length_append]; omega
          have hlen_ge32 := nodup_length_le_of_subset hvp_nd hsub12
          have hlen_eq32 : vpWords.length = (wordsFor u₁ ++ wordsFor u₂).length := by omega
          have hpig := nodup_pigeonhole vpWords (wordsFor u₁ ++ wordsFor u₂) hvp_nd hlen_eq32 hsub12
          have hall_in_vp : ∀ w ∈ wordsFor u₁ ++ wordsFor u₂, w ∈ vpWords := hpig.1
          have hnd_12 : (wordsFor u₁ ++ wordsFor u₂).Nodup := hpig.2
          have hs1_eq16 : (wordsFor u₁).length = 16 := by
            have hlen_app := @List.length_append _ (wordsFor u₁) (wordsFor u₂); omega
          have hs2_eq16 : (wordsFor u₂).length = 16 := by
            have hlen_app := @List.length_append _ (wordsFor u₁) (wordsFor u₂); omega
          have hconst_agree : ∀ (u : Nat), u ∈ singleVars q → (wordsFor u).length = 16 →
              (∀ w ∈ wordsFor u, w ∈ vpWords) →
              applyGround (fun _ => [a₀]) p ∈ wordsFor u := by
            intro u hu_sing hulen hu_in_vp
            let pat := expandVar1 u (maxVar q) q
            have hu_occ : varOcc u q = 1 := (mem_singleVars_iff.mp hu_sing).2
            have hpat_len : pat.length = p.length := by
              dsimp [pat]; rw [expandVar1_length, hu_occ, hd1]
            have hch_eq2 : ∀ v ∈ vars pat, choicesForVar p pat a₀ a₁ v = [[a₀], [a₁]] := by
              intro v hv
              apply Classical.byContradiction
              intro hne
              have hlen1 : (choicesForVar p pat a₀ a₁ v).length ≤ 1 := by
                dsimp [choicesForVar] at hne ⊢
                cases hfp : (List.zip pat p).find? (fun pr => match pr.1 with | Token.var w => w == v | _ => false) with
                | none => rw [hfp] at hne; exact absurd rfl hne
                | some pr =>
                    rw [hfp] at hne
                    obtain ⟨t₁, t₂⟩ := pr
                    cases t₂ <;> simp at hne ⊢
              have hle_sub : (choicesSubsts (vars pat) (choicesForVar p pat a₀ a₁) a₀).length ≤
                  2 ^ ((vars pat).length - 1) := by
                have hgen : ∀ vs : List Nat, vs.Nodup → v ∈ vs →
                    (choicesSubsts vs (choicesForVar p pat a₀ a₁) a₀).length ≤ 2 ^ (vs.length - 1) := by
                  intro vs hnd hv_in
                  induction vs with
                  | nil => cases hv_in
                  | cons a as ih =>
                      have hnd' := List.nodup_cons.mp hnd
                      simp only [choicesSubsts, List.length_flatMap]
                      have hmap_len : ∀ l : List (List α),
                          (l.map (fun val => ((choicesSubsts as (choicesForVar p pat a₀ a₁) a₀).map
                            (fun σ x => if x = a then val else σ x)).length)).sum =
                          l.length * (choicesSubsts as (choicesForVar p pat a₀ a₁) a₀).length := by
                        intro l; induction l with
                        | nil => simp
                        | cons _ xs ihx =>
                            simp only [List.length_map] at ihx
                            simp only [List.map_cons, List.sum_cons, List.length_map, List.length_cons]
                            rw [ihx, Nat.add_mul, Nat.one_mul]
                            omega
                      rw [hmap_len]
                      cases List.mem_cons.mp hv_in with
                      | inl hva =>
                          subst hva
                          have hrest := choicesSubsts_length_le as (choicesForVar p pat a₀ a₁) a₀
                            (choicesForVar_length_le p pat a₀ a₁)
                          have hmul := Nat.mul_le_mul hlen1 hrest
                          simp only [List.length_cons, Nat.add_sub_cancel, Nat.one_mul] at hmul ⊢
                          exact hmul
                      | inr hvas =>
                          have hrest := ih hnd'.2 hvas
                          have ha2 := choicesForVar_length_le p pat a₀ a₁ a
                          have has_pos : 1 ≤ as.length := len_pos_of_ne_nil (fun h => by rw [h] at hvas; cases hvas)
                          have hmul := Nat.mul_le_mul ha2 hrest
                          simp only [List.length_cons, Nat.add_sub_cancel]
                          have hpow : 2 * 2 ^ (as.length - 1) = 2 ^ as.length := by
                            have heq_as : as.length = (as.length - 1) + 1 := by omega
                            calc 2 * 2 ^ (as.length - 1)
                                = 2 ^ (as.length - 1) * 2 := Nat.mul_comm _ _
                              _ = 2 ^ ((as.length - 1) + 1) := (Nat.pow_succ _ _).symm
                              _ = 2 ^ as.length := by rw [← heq_as]
                          omega
                exact hgen (vars pat) (vars_nodup pat) hv
              have hpat_vars : (vars pat).length ≤ 4 := by
                have hnv := expandVar1_vars_le u (maxVar q) q
                change (vars pat).length ≤ numVars q + 1 at hnv
                omega
              have hpow8 : 2 ^ ((vars pat).length - 1) ≤ 8 := by
                have hle_p := Nat.pow_le_pow_right (by omega : 0 < 2) (show (vars pat).length - 1 ≤ 3 by omega)
                have h8 : (2 ^ 3 : Nat) = 8 := rfl
                omega
              have hlen_w : (wordsFor u).length ≤ (choicesSubsts (vars pat) (choicesForVar p pat a₀ a₁) a₀).length := by
                dsimp [wordsFor]; rw [List.length_map]; exact Nat.le_refl _
              omega
            obtain ⟨σ₀, hσ₀_mem, hσ₀_eq⟩ := choicesSubsts_const_a0_mem a₀ a₁ (vars pat)
              (choicesForVar p pat a₀ a₁) hch_eq2
            have hw₀_in : applyGround (fun _ => [a₀]) pat ∈ wordsFor u := by
              have heq_ag : applyGround σ₀ pat = applyGround (fun _ => [a₀]) pat :=
                applyGround_congr (fun v _ => hσ₀_eq v)
              rw [← heq_ag]
              exact List.mem_map.mpr ⟨σ₀, hσ₀_mem, rfl⟩
            have hpt : ∀ i (hi : i < p.length) c,
                p[i]'hi = Token.const c → pat[i]'(hpat_len ▸ hi) = Token.const c := by
              intro i hi c hpi
              have hforce : ∀ σ ∈ choicesSubsts (vars pat) (choicesForVar p pat a₀ a₁) a₀,
                  ∀ (hσ1 : ∀ x, (σ x).length = 1),
                  (applyGround σ pat)[i]'(by rw [length_applyGround_unit hσ1 pat, hpat_len]; exact hi) = c := by
                intro σ hσ hσ1
                have hw_vp : applyGround σ pat ∈ vpWords := hu_in_vp _ (List.mem_map.mpr ⟨σ, hσ, rfl⟩)
                obtain ⟨σp, hσp, hσp_eq⟩ := List.mem_map.mp hw_vp
                have hσp1 := allBoolSubsts_unit (vars p) a₀ a₁ σp hσp
                have hlen_pat_w := length_applyGround_unit hσ1 pat
                have hlen_p_w := length_applyGround_unit hσp1 p
                have hi_pat_w : i < (applyGround σ pat).length := by rw [hlen_pat_w, hpat_len]; exact hi
                have hi_p_w : i < (applyGround σp p).length := by rw [hlen_p_w]; exact hi
                have h1 : (applyGround σ pat)[i]'hi_pat_w = (applyGround σp p)[i]'hi_p_w := by
                  simp only [hσp_eq]
                rw [getElem_applyGround_unit hσp1 p i hi hi_p_w, hpi] at h1
                exact h1
              cases hpati : pat[i]'(hpat_len ▸ hi) with
              | const d =>
                  have hσ₀1 : ∀ x, (σ₀ x).length = 1 := fun x => by rw [hσ₀_eq x]; rfl
                  have hi_w : i < (applyGround σ₀ pat).length := by rw [length_applyGround_unit hσ₀1 pat, hpat_len]; exact hi
                  have hf := hforce σ₀ hσ₀_mem hσ₀1
                  rw [getElem_applyGround_unit hσ₀1 pat i (hpat_len ▸ hi) hi_w, hpati] at hf
                  dsimp at hf; rw [hf]
              | var v =>
                  exfalso
                  have hv_pat : v ∈ vars pat := by
                    rw [mem_vars_iff, ← hpati]
                    exact List.getElem_mem (hpat_len ▸ hi)
                  obtain ⟨τ₀, hτ₀_mem, hτ₀_v, hτ₀1⟩ := choicesSubsts_exists_val a₀ a₁ (vars pat)
                    (choicesForVar p pat a₀ a₁) hch_eq2 v hv_pat [a₀] (Or.inl rfl)
                  obtain ⟨τ₁, hτ₁_mem, hτ₁_v, hτ₁1⟩ := choicesSubsts_exists_val a₀ a₁ (vars pat)
                    (choicesForVar p pat a₀ a₁) hch_eq2 v hv_pat [a₁] (Or.inr rfl)
                  have hi_0 : i < (applyGround τ₀ pat).length := by rw [length_applyGround_unit hτ₀1 pat, hpat_len]; exact hi
                  have hi_1 : i < (applyGround τ₁ pat).length := by rw [length_applyGround_unit hτ₁1 pat, hpat_len]; exact hi
                  have hf0 := hforce τ₀ hτ₀_mem hτ₀1
                  have hf1 := hforce τ₁ hτ₁_mem hτ₁1
                  rw [getElem_applyGround_unit hτ₀1 pat i (hpat_len ▸ hi) hi_0, hpati] at hf0
                  rw [getElem_applyGround_unit hτ₁1 pat i (hpat_len ▸ hi) hi_1, hpati] at hf1
                  dsimp at hf0 hf1
                  simp [hτ₀_v] at hf0
                  simp [hτ₁_v] at hf1
                  exact h01 (hf0.trans hf1.symm)
            have htc_pat : totalConsts pat ≤ totalConsts p := by
              dsimp [pat]
              rw [expandVar1_totalConsts]
              exact totalConsts_le_of_langSub a₀ a₁ h01 hstrict.1
            have hag_eq := const_agree_of_totalConsts_le a₀ pat p hpat_len hpt htc_pat
            rw [← hag_eq]
            exact hw₀_in
          have hu1_sing : u₁ ∈ singleVars q := by rw [hsq]; simp
          have hu2_sing : u₂ ∈ singleVars q := by rw [hsq]; simp
          have hw1 := hconst_agree u₁ hu1_sing hs1_eq16 (fun w hw => hall_in_vp w (List.mem_append_left _ hw))
          have hw2 := hconst_agree u₂ hu2_sing hs2_eq16 (fun w hw => hall_in_vp w (List.mem_append_right _ hw))
          exact (List.nodup_append.mp hnd_12).2.2 _ hw1 _ hw2 rfl
      | [] => simp [hsq] at hsing2
      | [_] => simp [hsq] at hsing2
      | _ :: _ :: _ :: _ => simp [hsq] at hsing2

/-! ## Theorem 11: Concrete Binary Non-Substitution Witness & Dead-End Bug Refutation -/

/-- Witness pair from algorithmic learning theory over the binary alphabet `Bool`:
    `p = x₀ x₁ x₂ x₃ x₄ x₅` (all distinct, `#var = 6`) and `q = x₀ x₁ x₁ x₂`. -/
def witnessP : Pattern Bool :=
  [Token.var 0, Token.var 1, Token.var 2, Token.var 3, Token.var 4, Token.var 5]

def witnessQ : Pattern Bool :=
  [Token.var 0, Token.var 1, Token.var 1, Token.var 2]

theorem bool_four_has_square (b₀ b₁ b₂ b₃ : Bool) :
    ∃ (a b c : List Bool), b ≠ [] ∧ [b₀, b₁, b₂, b₃] = a ++ b ++ b ++ c := by
  match b₀, b₁, b₂, b₃ with
  | false, false, x, y => exact ⟨[], [false], [x, y], by decide, rfl⟩
  | false, true, false, true => exact ⟨[], [false, true], [], by decide, rfl⟩
  | false, true, false, false => exact ⟨[false, true], [false], [], by decide, rfl⟩
  | false, true, true, y => exact ⟨[false], [true], [y], by decide, rfl⟩
  | true, false, false, y => exact ⟨[true], [false], [y], by decide, rfl⟩
  | true, false, true, false => exact ⟨[], [true, false], [], by decide, rfl⟩
  | true, false, true, true => exact ⟨[true, false], [true], [], by decide, rfl⟩
  | true, true, x, y => exact ⟨[], [true], [x, y], by decide, rfl⟩

theorem witnessP_nodup : witnessP.Nodup := by decide

/-- Theorem 11a: Over `Bool`, `L(x₀x₁x₂x₃x₄x₅) ⊂neq L(x₀x₁x₁x₂)` is a true strict inclusion
    with no non-erasing pattern substitution (`q` cannot morph to `p`), yet `φ(q) = 5 < 6 = φ(p)` holds. -/
theorem non_subst_binary_inclusion :
    LangStrict witnessP witnessQ ∧
    (¬ ∃ h : PatSubst Bool, PatNonErasing h ∧ applyPat h witnessQ = witnessP) ∧
    phi witnessQ < phi witnessP := by
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro w ⟨σ, hσ, hw⟩
      have hlen6 : 6 ≤ w.length := by
        rw [← hw]
        have := length_le_applyGround hσ witnessP
        simpa [witnessP] using this
      match hw_list : w with
      | d₀ :: d₁ :: d₂ :: d₃ :: d₄ :: d₅ :: rest =>
          obtain ⟨a, b, c, hb_ne, hsq⟩ := bool_four_has_square d₁ d₂ d₃ d₄
          let τ : GroundSubst Bool := fun v =>
            match v with
            | 0 => d₀ :: a
            | 1 => b
            | 2 => c ++ d₅ :: rest
            | _ => [false]
          refine ⟨τ, ?_, ?_⟩
          · intro v
            cases v with
            | zero => simp [τ]
            | succ v =>
                cases v with
                | zero => simp [τ, hb_ne]
                | succ v =>
                    cases v with
                    | zero =>
                        intro h
                        have := (List.append_eq_nil_iff.mp h).2
                        cases this
                    | succ _ => simp [τ]
          · simp only [witnessQ, applyGround, τ, List.append_nil]
            have hcons : d₀ :: d₁ :: d₂ :: d₃ :: d₄ :: d₅ :: rest =
                [d₀] ++ ([d₁, d₂, d₃, d₄] ++ (d₅ :: rest)) := rfl
            have hsq' : [d₁, d₂, d₃, d₄] = a ++ b ++ b ++ c := hsq
            rw [hcons, hsq']
            simp [List.append_assoc]
      | [] => simp at hlen6
      | [_] => simp at hlen6
      | [_, _] => simp at hlen6
      | [_, _, _] => simp at hlen6
      | [_, _, _, _] => simp at hlen6
      | [_, _, _, _, _] => simp at hlen6
    · intro hsub
      have hw : Lang witnessQ [false, false, false, false] :=
        ⟨fun _ => [false], (fun _ h => by cases h), rfl⟩
      obtain ⟨σ, hσ, hmem⟩ := hsub _ hw
      have h6 := length_le_applyGround hσ witnessP
      rw [hmem] at h6
      simp [witnessP] at h6
  · rintro ⟨h, hh, heq⟩
    have hnd : (h 0 ++ (h 1 ++ (h 1 ++ (h 2 ++ [])))).Nodup := by
      have : applyPat h witnessQ = h 0 ++ (h 1 ++ (h 1 ++ (h 2 ++ []))) := rfl
      rw [← this, heq]
      exact witnessP_nodup
    have h1_tail : (h 1 ++ (h 1 ++ h 2)).Nodup := by
      have h1 := (List.nodup_append.mp hnd).2.1
      simpa [List.append_assoc] using h1
    cases hhv : h 1 with
    | nil => exact absurd hhv (hh 1)
    | cons x xs =>
        rw [hhv] at h1_tail
        have hdis := (List.nodup_append.mp h1_tail).2.2 x (List.mem_cons_self ..)
        exact hdis x (List.mem_append.mpr (Or.inl (List.mem_cons_self ..))) rfl
  · decide

/-- Theorem 11b (Dead-End Bug Witness): `jakeybakeypants-audit-arxc-30131.py` claimed that every
    constant-free pattern of length `n` has inclusion depth `n - 1` (by omitting variable-unlinking
    steps such as `x₀ x₁ → x₀ x₀`). Even for `n = 2`, `p = x₀ x₀` has `φ(p) - 1 = 2 > 1 = n - 1`
    and unconditionally admits a strict inclusion chain of length `2`. -/
theorem dead_end_bug_witness :
    StrictChain ([Token.var 0, Token.var 0] : Pattern Bool) 2 :=
  unconditional_lower_bound false true Bool.false_ne_true [Token.var 0, Token.var 0] (by simp)

/-! ## Section 12: Universal Length-Composition Word-Counting Bound -/

/-- Binomial coefficient `C(n, k)` in core Lean 4. -/
def binChoose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binChoose n k + binChoose n (k + 1)

theorem binChoose_lt_eq_zero : ∀ (n k : Nat), n < k → binChoose n k = 0
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | n + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, k + 1, h => by
      simp only [binChoose]
      rw [binChoose_lt_eq_zero n k (by omega), binChoose_lt_eq_zero n (k + 1) (by omega)]

theorem binChoose_self_add (n : Nat) : binChoose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [binChoose, ih, binChoose_lt_eq_zero n (n + 1) (Nat.lt_succ_self n)]

theorem binChoose_pos : ∀ (n k : Nat), k ≤ n → 1 ≤ binChoose n k
  | _, 0, _ => by simp [binChoose]
  | 0, k + 1, h => by omega
  | n + 1, k + 1, h => by
      simp only [binChoose]
      have h1 := binChoose_pos n k (by omega)
      omega

theorem binChoose_mono_left : ∀ {n₁ n₂ : Nat} (k : Nat), n₁ ≤ n₂ → binChoose n₁ k ≤ binChoose n₂ k := by
  intro n₁ n₂ k hle
  induction hle generalizing k with
  | refl => exact Nat.le_refl _
  | step _ ih =>
      cases k with
      | zero => simp [binChoose]
      | succ k =>
          simp only [binChoose]
          have := ih (k + 1)
          omega

/-- Hockey-stick identity summed via `List.range (s + 1)` descending `s - a`. -/
theorem sum_binChoose_sub (m s : Nat) :
    ((List.range (s + 1)).map (fun a => binChoose ((s - a) + m) m)).sum =
      binChoose (s + m + 1) (m + 1) := by
  induction s with
  | zero =>
      simp only [List.range_succ, List.range_zero, List.nil_append, List.map_singleton,
        List.sum_singleton, Nat.sub_zero, Nat.zero_add]
      cases m with
      | zero => rfl
      | succ m =>
          rw [binChoose_self_add, binChoose_self_add]
  | succ s ih =>
      rw [List.range_succ_eq_map]
      simp only [List.map_cons, List.map_map, List.sum_cons, Nat.sub_zero]
      have hmap : List.map ((fun a => binChoose (s + 1 - a + m) m) ∘ Nat.succ) (List.range (s + 1)) =
          List.map (fun a => binChoose (s - a + m) m) (List.range (s + 1)) := by
        apply List.map_congr_left
        intro x _; simp only [Function.comp_apply, Nat.succ_eq_add_one, Nat.succ_sub_succ]
      rw [hmap, ih]
      rw [show s + m + 1 = s + 1 + m by omega]
      rfl

/-- All lists of `m` natural numbers summing to `s`. -/
def compsExact : Nat → Nat → List (List Nat)
  | 0, 0 => [[]]
  | 0, _ + 1 => []
  | m + 1, s => (List.range (s + 1)).flatMap (fun a =>
      (compsExact m (s - a)).map (fun rest => a :: rest))

theorem mem_compsExact : ∀ (m s : Nat) (l : List Nat),
    l.length = m → l.sum = s → l ∈ compsExact m s
  | 0, _, [], _, hs => by subst hs; simp [compsExact]
  | 0, _, _ :: _, hlen, _ => by simp at hlen
  | _ + 1, _, [], hlen, _ => by simp at hlen
  | m + 1, s, a :: rest, hlen, hs => by
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.sum_cons] at hs
      simp only [compsExact, List.mem_flatMap, List.mem_range, List.mem_map]
      refine ⟨a, by omega, rest, mem_compsExact m (s - a) rest hlen (by omega), rfl⟩

theorem compsExact_length_one (s : Nat) : (compsExact 1 s).length = 1 := by
  simp only [compsExact, List.length_flatMap]
  have hzero : ∀ k, k ≤ s →
      ((List.range k).map (fun a => ((compsExact 0 (s - a)).map (fun rest => a :: rest)).length)).sum = 0 := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
        rw [List.range_succ, List.map_append, List.sum_append, ih (by omega)]
        simp only [List.map_singleton, List.sum_singleton, List.length_map]
        have hpos : s - k = (s - k - 1) + 1 := by omega
        rw [hpos]
        simp [compsExact]
  rw [List.range_succ, List.map_append, List.sum_append, hzero s (Nat.le_refl s)]
  simp [compsExact]

theorem compsExact_length : ∀ (m s : Nat),
    (compsExact (m + 1) s).length = binChoose (s + m) m
  | 0, s => by rw [compsExact_length_one, Nat.add_zero, binChoose]
  | m + 1, s => by
      change ((List.range (s + 1)).flatMap (fun a =>
        (compsExact (m + 1) (s - a)).map (fun rest => a :: rest))).length = binChoose (s + (m + 1)) (m + 1)
      rw [List.length_flatMap]
      have hmap : ((List.range (s + 1)).map (fun a =>
          ((compsExact (m + 1) (s - a)).map (fun rest => a :: rest)).length)) =
          (List.range (s + 1)).map (fun a => binChoose ((s - a) + m) m) := by
        congr 1; funext a
        rw [List.length_map, compsExact_length m (s - a)]
      rw [hmap]
      exact sum_binChoose_sub m s

/-- Helper indexing into a pattern or token list without index proof terms. -/
def tokAt {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => tokAt xs n

theorem tokAt_append_left {α : Type} : ∀ (l₁ l₂ : List α) (i : Nat),
    i < l₁.length → tokAt (l₁ ++ l₂) i = tokAt l₁ i
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, _, 0, _ => rfl
  | _ :: xs, l₂, i + 1, h => by
      simp only [List.cons_append, tokAt]
      exact tokAt_append_left xs l₂ i (by simp at h; omega)

theorem tokAt_append_right {α : Type} : ∀ (l₁ l₂ : List α) (i : Nat),
    tokAt (l₁ ++ l₂) (l₁.length + i) = tokAt l₂ i
  | [], l₂, i => by simp
  | _ :: xs, l₂, i => by
      simp only [List.length_cons, Nat.succ_add, List.cons_append, tokAt]
      exact tokAt_append_right xs l₂ i

/-- At word position `pos` relative to `p`, the only possible terminal symbols under binary unit substitutions on `vars p`. -/
def charChoices {α : Type} (p : Pattern α) (a₀ a₁ : α) (pos : Nat) : List α :=
  match tokAt p pos with
  | some (Token.const c) => [c]
  | _ => [a₀, a₁]

theorem charChoices_length_le {α : Type} (p : Pattern α) (a₀ a₁ : α) (pos : Nat) :
    (charChoices p a₀ a₁ pos).length ≤ 2 := by
  dsimp [charChoices]
  cases tokAt p pos with
  | none => simp
  | some t => cases t <;> simp

theorem tokAt_applyGround_unit_mem {α : Type} (a₀ a₁ : α) {σ : GroundSubst α}
    (h1 : ∀ x, (σ x).length = 1) (hvals : ∀ x, σ x = [a₀] ∨ σ x = [a₁]) :
    ∀ (p : Pattern α) (pos : Nat) (c : α),
      tokAt (applyGround σ p) pos = some c → c ∈ charChoices p a₀ a₁ pos
  | [], pos, c, h => by cases pos <;> simp [applyGround, tokAt] at h
  | Token.const d :: ps, 0, c, h => by
      simp [applyGround, tokAt] at h
      subst h
      simp [charChoices, tokAt]
  | Token.const _ :: ps, pos + 1, c, h => by
      simp only [applyGround, tokAt] at h
      have ih := tokAt_applyGround_unit_mem a₀ a₁ h1 hvals ps pos c h
      simpa [charChoices, tokAt] using ih
  | Token.var x :: ps, pos, c, h => by
      obtain ⟨ch, hch⟩ := eq_singleton_of_len_one (h1 x)
      simp only [applyGround, hch, List.singleton_append] at h
      cases pos with
      | zero =>
          simp only [tokAt, Option.some.injEq] at h
          subst h
          simp only [charChoices, tokAt]
          cases hvals x with
          | inl ha => rw [ha] at hch; simp at hch; simp [hch]
          | inr ha => rw [ha] at hch; simp at hch; simp [hch]
      | succ k =>
          simp only [tokAt] at h
          have ih := tokAt_applyGround_unit_mem a₀ a₁ h1 hvals ps k c h
          simpa [charChoices, tokAt] using ih

/-- All candidate strings of length `len` matching `charChoices` starting at `start`. -/
def posStrings {α : Type} (p : Pattern α) (a₀ a₁ : α) (start : Nat) : Nat → List (List α)
  | 0 => [[]]
  | len + 1 =>
      (charChoices p a₀ a₁ start).flatMap (fun c =>
        (posStrings p a₀ a₁ (start + 1) len).map (fun rest => c :: rest))

theorem sum_map_const_le {β : Type} (l : List β) (k : Nat) (f : β → Nat)
    (hf : ∀ x ∈ l, f x ≤ k) : (l.map f).sum ≤ l.length * k := by
  induction l with
  | nil => simp
  | cons a as ih =>
      have ha := hf a (List.mem_cons_self ..)
      have has := ih (fun x hx => hf x (List.mem_cons_of_mem _ hx))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      omega

theorem posStrings_length_le {α : Type} (p : Pattern α) (a₀ a₁ : α) :
    ∀ (len start : Nat), (posStrings p a₀ a₁ start len).length ≤ 2 ^ len
  | 0, _ => by simp [posStrings]
  | len + 1, start => by
      simp only [posStrings, List.length_flatMap]
      have hc := charChoices_length_le p a₀ a₁ start
      have ih := posStrings_length_le p a₀ a₁ len (start + 1)
      have hm := sum_map_const_le (charChoices p a₀ a₁ start) (2 ^ len)
        (fun c => ((posStrings p a₀ a₁ (start + 1) len).map (fun rest => c :: rest)).length)
        (fun _ _ => by rw [List.length_map]; exact ih)
      calc ((charChoices p a₀ a₁ start).map _).sum
          ≤ (charChoices p a₀ a₁ start).length * 2 ^ len := hm
        _ ≤ 2 * 2 ^ len := Nat.mul_le_mul_right _ hc
        _ = 2 ^ (len + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

theorem tokAt_drop_succ {α : Type} : ∀ (w : List α) (k : Nat) (c : α),
    tokAt w k = some c → w.drop k = c :: w.drop (k + 1)
  | [], _, _, h => by simp [tokAt] at h
  | x :: xs, 0, c, h => by
      simp only [tokAt, Option.some.injEq] at h
      subst h
      simp
  | _ :: xs, k + 1, c, h => by
      simp only [List.drop_succ_cons]
      exact tokAt_drop_succ xs k c h

theorem tokAt_isSome_of_lt {α : Type} : ∀ (w : List α) (k : Nat),
    k < w.length → ∃ c, tokAt w k = some c
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | x :: _, 0, _ => ⟨x, rfl⟩
  | _ :: xs, k + 1, h => tokAt_isSome_of_lt xs k (by simp at h; omega)

theorem slice_mem_posStrings {α : Type} (p : Pattern α) (a₀ a₁ : α) (w : List α)
    (hw_char : ∀ k c, tokAt w k = some c → c ∈ charChoices p a₀ a₁ k) :
    ∀ (len start : Nat), start + len ≤ w.length →
      (w.drop start).take len ∈ posStrings p a₀ a₁ start len
  | 0, start, _ => by simp [posStrings]
  | len + 1, start, hlt => by
      obtain ⟨c, hc_eq⟩ := tokAt_isSome_of_lt w start (by omega)
      have hc_mem := hw_char start c hc_eq
      have hdrop := tokAt_drop_succ w start c hc_eq
      rw [hdrop, List.take_succ_cons]
      simp only [posStrings, List.mem_flatMap, List.mem_map]
      refine ⟨c, hc_mem, (w.drop (start + 1)).take len,
        slice_mem_posStrings p a₀ a₁ w hw_char len (start + 1) (by omega), rfl⟩

theorem choicesSubsts_length_pow_le {α : Type} (vs : List Nat) (ch : Nat → List (List α))
    (a₀ : α) (b : Nat → Nat) (hch : ∀ v ∈ vs, (ch v).length ≤ 2 ^ b v) :
    (choicesSubsts vs ch a₀).length ≤ 2 ^ (vs.map b).sum := by
  induction vs with
  | nil => simp [choicesSubsts]
  | cons v rest ih =>
      simp only [choicesSubsts, List.length_flatMap, List.map_cons, List.sum_cons, Nat.pow_add]
      have hv := hch v (List.mem_cons_self ..)
      have hr := ih (fun x hx => hch x (List.mem_cons_of_mem _ hx))
      have hm := sum_map_const_le (ch v) (2 ^ (rest.map b).sum)
        (fun val => ((choicesSubsts rest ch a₀).map (fun σ x => if x = v then val else σ x)).length)
        (fun _ _ => by rw [List.length_map]; exact hr)
      calc ((ch v).map _).sum
          ≤ (ch v).length * 2 ^ (rest.map b).sum := hm
        _ ≤ 2 ^ b v * 2 ^ (rest.map b).sum := Nat.mul_le_mul_right _ hv

/-- Offset in `applyGround τ r` of the first occurrence of variable `x` under fixed lengths `lenFn`. -/
def firstOffset {α : Type} (lenFn : Nat → Nat) : Pattern α → Nat → Nat → Nat
  | [], acc, _ => acc
  | Token.const _ :: ps, acc, x => firstOffset lenFn ps (acc + 1) x
  | Token.var v :: ps, acc, x =>
      if v = x then acc else firstOffset lenFn ps (acc + lenFn v) x

theorem drop_take_firstOffset {α : Type} (τ : GroundSubst α) (lenFn : Nat → Nat) :
    ∀ (r : Pattern α) (pre suf : List α) (x : Nat),
      (∀ v, Token.var v ∈ r → (τ v).length = lenFn v) →
      Token.var x ∈ r →
      ((pre ++ applyGround τ r ++ suf).drop (firstOffset lenFn r pre.length x)).take (lenFn x) = τ x ∧
      firstOffset lenFn r pre.length x + lenFn x ≤ (pre ++ applyGround τ r ++ suf).length
  | [], _, _, _, _, hx => by cases hx
  | Token.const c :: ps, pre, suf, x, hl, hx => by
      have hx' : Token.var x ∈ ps := by
        cases List.mem_cons.mp hx with | inl h => cases h | inr h => exact h
      have hlen_p : (pre ++ [c]).length = pre.length + 1 := by simp
      have happ : pre ++ applyGround τ (Token.const c :: ps) ++ suf =
          (pre ++ [c]) ++ applyGround τ ps ++ suf := by
        simp [applyGround, List.append_assoc]
      simp only [firstOffset, happ]
      rw [← hlen_p]
      exact drop_take_firstOffset τ lenFn ps (pre ++ [c]) suf x
        (fun v hv => hl v (List.mem_cons_of_mem _ hv)) hx'
  | Token.var v :: ps, pre, suf, x, hl, hx => by
      have hvlen : (τ v).length = lenFn v := hl v (List.mem_cons_self ..)
      by_cases hvx : v = x
      · subst hvx
        simp only [firstOffset, ite_true, applyGround, List.append_assoc]
        have hdrop : (pre ++ (τ v ++ (applyGround τ ps ++ suf))).drop pre.length =
            τ v ++ (applyGround τ ps ++ suf) := drop_exact_len
        have htake : (τ v ++ (applyGround τ ps ++ suf)).take (lenFn v) = τ v := by
          rw [← hvlen]; exact take_exact_len
        refine ⟨by rw [hdrop, htake], ?_⟩
        simp only [List.length_append]
        omega
      · have hx' : Token.var x ∈ ps := by
          cases List.mem_cons.mp hx with
          | inl h => cases h; exact absurd rfl hvx
          | inr h => exact h
        have hlen_p : (pre ++ τ v).length = pre.length + lenFn v := by simp [hvlen]
        have happ : pre ++ applyGround τ (Token.var v :: ps) ++ suf =
            (pre ++ τ v) ++ applyGround τ ps ++ suf := by
          simp [applyGround, List.append_assoc]
        simp only [firstOffset, hvx, ite_false, happ]
        rw [← hlen_p]
        exact drop_take_firstOffset τ lenFn ps (pre ++ τ v) suf x
          (fun w hw => hl w (List.mem_cons_of_mem _ hw)) hx'

theorem map_ite_zero_of_not_mem (u k : Nat) :
    ∀ (l : List Nat), u ∉ l → (l.map (fun v => if v = u then k else 0)).sum = 0
  | [], _ => rfl
  | b :: bs, hu => by
      have hbu : b ≠ u := fun h => hu (h ▸ List.mem_cons_self ..)
      have hbs : u ∉ bs := fun h => hu (List.mem_cons_of_mem _ h)
      simp only [List.map_cons, List.sum_cons, hbu, ite_false, Nat.zero_add]
      exact map_ite_zero_of_not_mem u k bs hbs

theorem sum_ite_eq_of_mem_nodup (f : Nat → Nat) :
    ∀ (vs : List Nat) (u : Nat), vs.Nodup → u ∈ vs →
      (vs.map (fun v => if v = u then f u else 0)).sum = f u
  | [], _, _, h => by cases h
  | a :: as, u, hnd, hu => by
      have hnd' := List.nodup_cons.mp hnd
      simp only [List.map_cons, List.sum_cons]
      cases List.mem_cons.mp hu with
      | inl hau =>
          subst hau
          simp only [ite_true]
          rw [map_ite_zero_of_not_mem u (f u) as hnd'.1, Nat.add_zero]
      | inr hus =>
          have hau : a ≠ u := fun h => hnd'.1 (h ▸ hus)
          simp only [hau, ite_false, Nat.zero_add]
          exact sum_ite_eq_of_mem_nodup f as u hnd'.2 hus

theorem map_varOcc_nil {α : Type} (τ : GroundSubst α) :
    ∀ (vs : List Nat), (vs.map (fun v => varOcc v ([] : Pattern α) * ((τ v).length - 1))).sum = 0
  | [] => rfl
  | x :: xs => by
      have h0 : varOcc x ([] : Pattern α) = 0 := rfl
      simp only [List.map_cons, List.sum_cons, h0, Nat.zero_mul, Nat.zero_add]
      exact map_varOcc_nil τ xs

theorem applyGround_excess_sum {α : Type} (τ : GroundSubst α) (hτ : NonErasing τ) :
    ∀ (r : Pattern α) (vs : List Nat), vs.Nodup → (∀ v, Token.var v ∈ r → v ∈ vs) →
      (applyGround τ r).length = r.length + (vs.map (fun v => varOcc v r * ((τ v).length - 1))).sum
  | [], vs, _, _ => by
      rw [map_varOcc_nil]; rfl
  | Token.const c :: rs, vs, hnd, hmem => by
      have ih := applyGround_excess_sum τ hτ rs vs hnd (fun v hv => hmem v (List.mem_cons_of_mem _ hv))
      have hvar : vs.map (fun v => varOcc v (Token.const c :: rs) * ((τ v).length - 1)) =
          vs.map (fun v => varOcc v rs * ((τ v).length - 1)) :=
        List.map_congr_left (fun v _ => by simp [varOcc])
      simp only [applyGround, List.length_cons, ih, hvar]
      omega
  | Token.var u :: rs, vs, hnd, hmem => by
      have ih := applyGround_excess_sum τ hτ rs vs hnd (fun v hv => hmem v (List.mem_cons_of_mem _ hv))
      have hu_in : u ∈ vs := hmem u (List.mem_cons_self ..)
      have hτu : 1 ≤ (τ u).length := len_pos_of_ne_nil (hτ u)
      have hsplit : (vs.map (fun v => varOcc v (Token.var u :: rs) * ((τ v).length - 1))).sum =
          (vs.map (fun v => if v = u then (τ u).length - 1 else 0)).sum +
          (vs.map (fun v => varOcc v rs * ((τ v).length - 1))).sum := by
        clear ih hu_in hnd hmem hτu
        induction vs with
        | nil => rfl
        | cons x xs ihx =>
            simp only [List.map_cons, List.sum_cons]
            rw [ihx]
            by_cases hxu : x = u
            · subst hxu
              have hx1 : varOcc x (Token.var x :: rs) * ((τ x).length - 1) =
                  ((τ x).length - 1) + varOcc x rs * ((τ x).length - 1) := by
                simp only [varOcc, ite_true, Nat.add_mul, Nat.one_mul]
              simp only [hx1, ite_true]
              omega
            · have hux : u ≠ x := fun h => hxu h.symm
              have hx0 : varOcc x (Token.var u :: rs) = varOcc x rs := by simp [varOcc, hux]
              simp only [hx0, hxu, ite_false]
              omega
      rw [hsplit, sum_ite_eq_of_mem_nodup (fun v => (τ v).length - 1) vs u hnd hu_in]
      simp only [applyGround, List.length_append, List.length_cons, ih]
      omega

/-- Exact excess lookup over `pairs = vs.zip us`, plus `tr` for repeated variable `r`. -/
def lookupEx (r tr : Nat) (occ : Nat → Nat) (pairs : List (Nat × Nat)) (v : Nat) : Nat :=
  if v = r then tr
  else match pairs.find? (fun p => p.1 == v) with
    | some p => p.2 / occ v
    | none => 0

theorem sum_lookupEx_le (r tr : Nat) (occ : Nat → Nat) :
    ∀ (vs us : List Nat), vs.Nodup → r ∉ vs → vs.length = us.length →
      (vs.map (fun v => lookupEx r tr occ (vs.zip us) v)).sum ≤ us.sum
  | [], [], _, _, _ => by simp
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | a :: as, u :: bs, hnd, hr_not, hlen => by
      have hnd' := List.nodup_cons.mp hnd
      have har : a ≠ r := fun h => hr_not (h ▸ List.mem_cons_self ..)
      have hras : r ∉ as := fun h => hr_not (List.mem_cons_of_mem _ h)
      have hhead : lookupEx r tr occ ((a :: as).zip (u :: bs)) a ≤ u := by
        simp only [lookupEx, har, ite_false, List.zip_cons_cons, List.find?_cons, beq_self_eq_true]
        exact Nat.div_le_self u (occ a)
      have htail : (as.map (fun v => lookupEx r tr occ ((a :: as).zip (u :: bs)) v)).sum =
          (as.map (fun v => lookupEx r tr occ (as.zip bs) v)).sum := by
        congr 1; apply List.map_congr_left
        intro v hv
        have hvr : v ≠ r := fun h => hras (h ▸ hv)
        have hva : v ≠ a := fun h => hnd'.1 (h ▸ hv)
        have hba : (a == v) = false := beq_false_of_ne hva.symm
        simp only [lookupEx, hvr, ite_false, List.zip_cons_cons, List.find?_cons, hba]
      have ih := sum_lookupEx_le r tr occ as bs hnd'.2 hras (by simp at hlen; omega)
      simp only [List.map_cons, List.sum_cons, htail]
      omega

theorem lookupEx_zip_mem (r tr : Nat) (occ : Nat → Nat) (f : Nat → Nat) :
    ∀ (vs : List Nat), (∀ v, v ∈ vs → 1 ≤ occ v) → vs.Nodup → r ∉ vs → ∀ v ∈ vs,
      lookupEx r tr occ (vs.zip (vs.map (fun x => occ x * f x))) v = f v
  | [], _, _, _, _, h => by cases h
  | a :: as, hocc, hnd, hr_not, v, hv => by
      have hnd' := List.nodup_cons.mp hnd
      have hras : r ∉ as := fun h => hr_not (List.mem_cons_of_mem _ h)
      by_cases hva : v = a
      · subst hva
        have har : v ≠ r := fun h => hr_not (h ▸ List.mem_cons_self ..)
        have hpos : 0 < occ v := hocc v (List.mem_cons_self ..)
        simp only [lookupEx, har, ite_false, List.map_cons, List.zip_cons_cons, List.find?_cons, beq_self_eq_true]
        exact Nat.mul_div_cancel_left (f v) hpos
      · have hvas : v ∈ as := by
          cases List.mem_cons.mp hv with
          | inl h => exact absurd h hva
          | inr h => exact h
        have hvr : v ≠ r := fun h => hras (h ▸ hvas)
        have hba : (a == v) = false := beq_false_of_ne (fun e => hva e.symm)
        have ih := lookupEx_zip_mem r tr occ f as (fun w hw => hocc w (List.mem_cons_of_mem _ hw))
          hnd'.2 hras v hvas
        simp only [lookupEx, hvr, ite_false, List.map_cons, List.zip_cons_cons, List.find?_cons, hba]
        simpa [lookupEx, hvr] using ih

theorem one_le_varOcc_of_mem {α : Type} : ∀ {x : Nat} {q : Pattern α},
    Token.var x ∈ q → 1 ≤ varOcc x q
  | _, [], h => by cases h
  | x, Token.const _ :: ps, h => by
      simp only [varOcc]
      exact one_le_varOcc_of_mem (by cases List.mem_cons.mp h with | inl e => cases e | inr e => exact e)
  | x, Token.var u :: ps, h => by
      by_cases hux : u = x
      · subst hux; simp [varOcc]
      · simp only [varOcc, hux, ite_false, Nat.zero_add]
        exact one_le_varOcc_of_mem (by cases List.mem_cons.mp h with | inl e => cases e; exact absurd rfl hux | inr e => exact e)

theorem mem_erase_of_mem_ne {β : Type} [DecidableEq β] {x y : β} {l : List β}
    (hx : x ∈ l) (hne : x ≠ y) : x ∈ l.erase y :=
  (List.mem_erase_of_ne hne).mpr hx

theorem geo_sum_pow_lt (M m : Nat) (hm : m ≤ M) :
    ((List.range (m + 1)).map (fun tr => 2 ^ (M - tr))).sum + 2 ^ (M - m) = 2 ^ (M + 1) := by
  induction m with
  | zero =>
      simp only [List.range_succ, List.range_zero, List.nil_append, List.map_singleton,
        List.sum_singleton, Nat.sub_zero]
      rw [Nat.pow_succ]; omega
  | succ m ih =>
      rw [List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_singleton, List.sum_singleton]
      have ih' := ih (by omega)
      have hstep : 2 ^ (M - (m + 1)) + 2 ^ (M - (m + 1)) = 2 ^ (M - m) := by
        have heq : M - m = (M - (m + 1)) + 1 := by omega
        rw [heq, Nat.pow_succ]; omega
      omega

theorem exists_repeated_var_of_not_regular {α : Type} {q : Pattern α} (hnot : ¬ IsRegular q) :
    ∃ r, r ∈ vars q ∧ 2 ≤ varOcc r q := by
  apply Classical.byContradiction
  intro hno
  apply hnot
  intro v
  by_cases hv : v ∈ vars q
  · apply Classical.byContradiction
    intro hlt
    exact hno ⟨v, hv, by omega⟩
  · have hnv : Token.var v ∉ q := fun h => hv (mem_vars_iff.mpr h)
    rw [varOcc_zero_of_not_mem hnv]; omega

theorem not_mem_erase_self_of_nodup {β : Type} [DecidableEq β] :
    ∀ {l : List β} {r : β}, l.Nodup → r ∉ l.erase r
  | [], _, _ => by simp
  | a :: as, r, hnd => by
      have hnd' := List.nodup_cons.mp hnd
      simp only [List.erase_cons]
      by_cases har : a = r
      · subst har; simp [hnd'.1]
      · have hba : (a == r) = false := beq_false_of_ne har
        rw [hba]
        intro hm
        cases List.mem_cons.mp hm with
        | inl h => exact har h.symm
        | inr h => exact not_mem_erase_self_of_nodup hnd'.2 h

/-- Universal weighted-composition counting bound for any non-regular `q` and `LangSub p q` (`d = |p| - |q| ≥ 1`). -/
theorem boolWords_card_le_qCompBound {α : Type} [DecidableEq α] (a₀ a₁ : α) (h01 : a₀ ≠ a₁)
    {p q : Pattern α} (hsub : LangSub p q) (_hnot : ¬ IsRegular q) (_hd : 1 ≤ p.length - q.length) :
    ∀ r, r ∈ vars q → 2 ≤ varOcc r q →
      (numVars q = 1 → 2 ^ numVars p ≤ 2 ^ (1 + (p.length - q.length) / 2)) ∧
      (2 ≤ numVars q → 2 ^ numVars p ≤
        ((List.range ((p.length - q.length) / 2 + 1)).map (fun tr =>
          binChoose ((p.length - q.length) - 2 * tr + (numVars q - 2)) (numVars q - 2) *
            2 ^ (numVars q + (p.length - q.length) - tr))).sum) := by
  intro r hr_in hocc_r
  let d := p.length - q.length
  let vs := (vars q).erase r
  let qs := r :: vs
  have hr_not_vs : r ∉ vs := not_mem_erase_self_of_nodup (vars_nodup q)
  have hvs_nd : vs.Nodup := nodup_erase_of_nodup (vars_nodup q)
  have hqs_nd : qs.Nodup := List.nodup_cons.mpr ⟨hr_not_vs, hvs_nd⟩
  have hqs_mem : ∀ v, Token.var v ∈ q → v ∈ qs := by
    intro v hv
    have hv' : v ∈ vars q := mem_vars_iff.mpr hv
    by_cases hvr : v = r
    · subst hvr; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (mem_erase_of_mem_ne hv' hvr)
  have hvs_len : vs.length + 1 = numVars q := erase_length_of_mem hr_in
  let vpWords := (allBoolSubsts (vars p) a₀ a₁).map (fun σ => applyGround σ p)
  have hvp_nd : vpWords.Nodup := allBoolWords_nodup a₀ a₁ h01 p
  have hvp_len : vpWords.length = 2 ^ numVars p := by
    dsimp [vpWords, numVars]; rw [List.length_map, allBoolSubsts_length]
  let wordsForVec : Nat → List Nat → List (List α) := fun tr us =>
    let lenFn : Nat → Nat := fun v => lookupEx r tr (fun x => varOcc x q) (vs.zip us) v + 1
    (choicesSubsts qs (fun v => posStrings p a₀ a₁ (firstOffset lenFn q 0 v) (lenFn v)) a₀).map
      (fun σ => applyGround σ q)
  have hwords_len : ∀ tr us, vs.length = us.length →
      (wordsForVec tr us).length ≤ 2 ^ (numVars q + tr + us.sum) := by
    intro tr us hlen_u
    dsimp [wordsForVec]
    rw [List.length_map]
    let lenFn : Nat → Nat := fun v => lookupEx r tr (fun x => varOcc x q) (vs.zip us) v + 1
    have hch : ∀ v ∈ qs, (posStrings p a₀ a₁ (firstOffset lenFn q 0 v) (lenFn v)).length ≤ 2 ^ lenFn v :=
      fun v _ => posStrings_length_le p a₀ a₁ (lenFn v) (firstOffset lenFn q 0 v)
    have hcs := choicesSubsts_length_pow_le qs
      (fun v => posStrings p a₀ a₁ (firstOffset lenFn q 0 v) (lenFn v)) a₀ lenFn hch
    have hlex : (qs.map lenFn).sum ≤ numVars q + tr + us.sum := by
      have hlookup_r : lenFn r = tr + 1 := by simp [lenFn, lookupEx]
      have hmap_qs : (qs.map lenFn).sum =
          (tr + 1) + (vs.map (fun v => lookupEx r tr (fun x => varOcc x q) (vs.zip us) v + 1)).sum := by
        simp only [qs, List.map_cons, List.sum_cons, hlookup_r]
        rfl
      have hsplit_vs : ∀ l : List Nat,
          (l.map (fun v => lookupEx r tr (fun x => varOcc x q) (vs.zip us) v + 1)).sum =
          (l.map (fun v => lookupEx r tr (fun x => varOcc x q) (vs.zip us) v)).sum + l.length := by
        intro l; induction l with
        | nil => simp
        | cons _ _ ihl => simp only [List.map_cons, List.sum_cons, List.length_cons, ihl]; omega
      have hle_vs := sum_lookupEx_le r tr (fun x => varOcc x q) vs us hvs_nd hr_not_vs hlen_u
      rw [hmap_qs, hsplit_vs vs]
      omega
    exact Nat.le_trans hcs (Nat.pow_le_pow_right (by omega : 0 < 2) hlex)
  have hmem_vec : ∀ w ∈ vpWords, ∃ tr, tr ≤ d / 2 ∧
      ∃ us, us.length = vs.length ∧ varOcc r q * tr + us.sum = d ∧ w ∈ wordsForVec tr us := by
    intro w hw
    obtain ⟨σp, hσp, rfl⟩ := List.mem_map.mp hw
    have hσp_ne := allBoolSubsts_nonErasing (vars p) a₀ a₁ σp hσp
    have hσp1 := allBoolSubsts_unit (vars p) a₀ a₁ σp hσp
    have hσp_v := allBoolSubsts_only_vals (vars p) a₀ a₁ σp hσp
    obtain ⟨τ, hτ, hτeq⟩ := hsub (applyGround σp p) ⟨σp, hσp_ne, rfl⟩
    have hw_len : (applyGround τ q).length = q.length + d := by
      rw [hτeq, length_applyGround_unit hσp1 p]
      have := length_le_of_langSub a₀ hsub
      dsimp [d]; omega
    have hex_sum := applyGround_excess_sum τ hτ q qs hqs_nd hqs_mem
    let tr := (τ r).length - 1
    let us := vs.map (fun x => varOcc x q * ((τ x).length - 1))
    have hsum_qs : (qs.map (fun v => varOcc v q * ((τ v).length - 1))).sum =
        varOcc r q * tr + us.sum := by
      simp [qs, us, tr]
    have htot : varOcc r q * tr + us.sum = d := by omega
    have h2tr : 2 * tr ≤ d := by
      have hm := Nat.mul_le_mul_right tr hocc_r
      omega
    have htr_div : tr ≤ d / 2 := (Nat.le_div_iff_mul_le (by omega : 0 < 2)).mpr (by omega)
    refine ⟨tr, htr_div, us, by simp [us], htot, ?_⟩
    let lenFn : Nat → Nat := fun v => lookupEx r tr (fun x => varOcc x q) (vs.zip us) v + 1
    have hτ_lenFn : ∀ v ∈ qs, (τ v).length = lenFn v := by
      intro v hv
      have htv : 1 ≤ (τ v).length := len_pos_of_ne_nil (hτ v)
      cases List.mem_cons.mp hv with
      | inl hvr =>
          subst hvr
          simp only [lenFn, lookupEx, ite_true, tr]
          omega
      | inr hvs =>
          have hocc_pos : ∀ x, x ∈ vs → 1 ≤ varOcc x q := by
            intro x hx
            have hx_vq : x ∈ vars q := List.mem_of_mem_erase hx
            exact one_le_varOcc_of_mem (mem_vars_iff.mp hx_vq)
          have hlk := lookupEx_zip_mem r tr (fun x => varOcc x q) (fun x => (τ x).length - 1)
            vs hocc_pos hvs_nd hr_not_vs v hvs
          simp only [lenFn]
          rw [hlk]
          omega
    have hw_char : ∀ k c, tokAt (applyGround σp p) k = some c → c ∈ charChoices p a₀ a₁ k :=
      fun k c hc => tokAt_applyGround_unit_mem a₀ a₁ hσp1 hσp_v p k c hc
    have hch_mem : ∀ v ∈ qs, τ v ∈ posStrings p a₀ a₁ (firstOffset lenFn q 0 v) (lenFn v) := by
      intro v hv
      have hv_q : Token.var v ∈ q := by
        cases List.mem_cons.mp hv with
        | inl h => subst h; exact mem_vars_iff.mp hr_in
        | inr h => exact mem_vars_iff.mp (List.mem_of_mem_erase h)
      have hlen_r : ∀ wv, Token.var wv ∈ q → (τ wv).length = lenFn wv := fun wv hwv =>
        hτ_lenFn wv (hqs_mem wv hwv)
      obtain ⟨htake, hbound⟩ := drop_take_firstOffset τ lenFn q [] [] v hlen_r hv_q
      simp only [List.nil_append, List.append_nil, List.length_nil] at htake hbound
      have hbound_w : firstOffset lenFn q 0 v + lenFn v ≤ (applyGround σp p).length := by
        rw [← hτeq]; exact hbound
      have hmem_s := slice_mem_posStrings p a₀ a₁ (applyGround σp p) hw_char (lenFn v)
        (firstOffset lenFn q 0 v) hbound_w
      rw [← hτeq] at hmem_s
      rw [htake] at hmem_s
      exact hmem_s
    obtain ⟨σ, hσ_mem, hσ_eq⟩ := mem_choicesSubsts_of_agree (a₀ := a₀) hch_mem
    dsimp [wordsForVec]
    refine List.mem_map.mpr ⟨σ, hσ_mem, ?_⟩
    rw [← hτeq]
    apply applyGround_congr
    intro v hv_q
    exact hσ_eq v (hqs_mem v hv_q)
  constructor
  · intro hnv1
    have hvs0 : vs = [] := by
      cases hvs : vs with
      | nil => rfl
      | cons _ _ => rw [hvs, List.length_cons] at hvs_len; omega
    let cand1 := wordsForVec (d / varOcc r q) []
    have hsub1 : ∀ w ∈ vpWords, w ∈ cand1 := by
      intro w hw
      obtain ⟨tr, _, us, hus_len, hus_sum, hw_mem⟩ := hmem_vec w hw
      have hus0 : us = [] := by
        cases us with | nil => rfl | cons _ _ => rw [hvs0] at hus_len; simp at hus_len
      subst hus0
      simp only [List.sum_nil, Nat.add_zero] at hus_sum
      have heq_tr : tr = d / varOcc r q := by
        rw [← hus_sum]
        exact (Nat.mul_div_cancel_left tr (by omega : 0 < varOcc r q)).symm
      dsimp [cand1]
      rwa [← heq_tr]
    have hle := nodup_length_le_of_subset hvp_nd hsub1
    have htr_le : d / varOcc r q ≤ d / 2 := Nat.div_le_div_left hocc_r (by omega : 0 < 2)
    have hwl := hwords_len (d / varOcc r q) [] (by simp [hvs0])
    have hpow_le : 2 ^ (numVars q + d / varOcc r q + ([] : List Nat).sum) ≤ 2 ^ (1 + d / 2) := by
      apply Nat.pow_le_pow_right (by omega : 0 < 2)
      simp only [List.sum_nil, Nat.add_zero]
      rw [hnv1]; omega
    rw [hvp_len] at hle
    exact Nat.le_trans hle (Nat.le_trans hwl hpow_le)
  · intro hnv2
    have hvs_pos : 1 ≤ vs.length := by omega
    let m := numVars q - 2
    have hm_eq : vs.length = m + 1 := by dsimp [m]; omega
    let candForTr : Nat → List (List α) := fun tr =>
      (compsExact (m + 1) (d - varOcc r q * tr)).flatMap (fun us => wordsForVec tr us)
    let allCand := (List.range (d / 2 + 1)).flatMap candForTr
    have hsub_all : ∀ w ∈ vpWords, w ∈ allCand := by
      intro w hw
      obtain ⟨tr, htr_le, us, hus_len, hus_sum, hw_mem⟩ := hmem_vec w hw
      simp only [allCand, List.mem_flatMap, List.mem_range]
      refine ⟨tr, by omega, ?_⟩
      dsimp [candForTr]
      exact List.mem_flatMap.mpr ⟨us, mem_compsExact (m + 1) (d - varOcc r q * tr) us (by omega) (by omega), hw_mem⟩
    have hle := nodup_length_le_of_subset hvp_nd hsub_all
    have hcand_tr_len : ∀ tr ∈ List.range (d / 2 + 1),
        (candForTr tr).length ≤ binChoose (d - 2 * tr + (numVars q - 2)) (numVars q - 2) *
          2 ^ (numVars q + d - tr) := by
      intro tr htr_mem
      have htr_le : tr ≤ d / 2 := by
        have := List.mem_range.mp htr_mem; omega
      have h2tr : 2 * tr ≤ d := by
        have := (Nat.le_div_iff_mul_le (by omega : 0 < 2)).mp htr_le; omega
      dsimp [candForTr]
      rw [List.length_flatMap]
      have hmem_comp : ∀ us ∈ compsExact (m + 1) (d - varOcc r q * tr),
          (wordsForVec tr us).length ≤ 2 ^ (numVars q + d - tr) := by
        intro us hus
        have hus_props : us.length = m + 1 ∧ us.sum = d - varOcc r q * tr := by
          clear htr_mem hsub_all hle hvp_nd
          have gen : ∀ n s l, l ∈ compsExact n s → l.length = n ∧ l.sum = s := by
            intro n; induction n with
            | zero =>
                intro s l hl; cases s with
                | zero => simp [compsExact] at hl; subst hl; exact ⟨rfl, rfl⟩
                | succ _ => simp [compsExact] at hl
            | succ n ihn =>
                intro s l hl
                simp only [compsExact, List.mem_flatMap, List.mem_range, List.mem_map] at hl
                obtain ⟨a, _, rest, hrest, rfl⟩ := hl
                obtain ⟨hl1, hl2⟩ := ihn (s - a) rest hrest
                exact ⟨by simp [hl1], by simp [hl2]; omega⟩
          exact gen (m + 1) (d - varOcc r q * tr) us hus
        have hmul_tr : 2 * tr ≤ varOcc r q * tr := Nat.mul_le_mul_right tr hocc_r
        have hwl := hwords_len tr us (by omega)
        have hpow_le : 2 ^ (numVars q + tr + us.sum) ≤ 2 ^ (numVars q + d - tr) :=
          Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)
        exact Nat.le_trans hwl hpow_le
      have hsum_le := sum_map_const_le (compsExact (m + 1) (d - varOcc r q * tr))
        (2 ^ (numVars q + d - tr)) (fun us => (wordsForVec tr us).length) hmem_comp
      rw [compsExact_length m (d - varOcc r q * tr)] at hsum_le
      have hmono : binChoose (d - varOcc r q * tr + (numVars q - 2)) (numVars q - 2) ≤
          binChoose (d - 2 * tr + (numVars q - 2)) (numVars q - 2) := by
        apply binChoose_mono_left
        have := Nat.mul_le_mul_right tr hocc_r
        omega
      exact Nat.le_trans hsum_le (Nat.mul_le_mul_right _ hmono)
    have hall_len : allCand.length ≤
        ((List.range (d / 2 + 1)).map (fun tr =>
          binChoose (d - 2 * tr + (numVars q - 2)) (numVars q - 2) *
            2 ^ (numVars q + d - tr))).sum := by
      dsimp [allCand]
      rw [List.length_flatMap]
      have hlist_sum : ∀ (l : List Nat),
          (∀ x ∈ l, (candForTr x).length ≤
            binChoose (d - 2 * x + (numVars q - 2)) (numVars q - 2) * 2 ^ (numVars q + d - x)) →
          (l.map (fun x => (candForTr x).length)).sum ≤
            (l.map (fun tr => binChoose (d - 2 * tr + (numVars q - 2)) (numVars q - 2) *
              2 ^ (numVars q + d - tr))).sum := by
        intro l; induction l with
        | nil => intro _; simp
        | cons a as iha =>
            intro hmem
            have ha := hmem a (List.mem_cons_self ..)
            have has := iha (fun x hx => hmem x (List.mem_cons_of_mem _ hx))
            simp only [List.map_cons, List.sum_cons]
            omega
      exact hlist_sum (List.range (d / 2 + 1)) hcand_tr_len
    rw [hvp_len] at hle
    exact Nat.le_trans hle hall_len

/-! ## Section 13: Unbounded `#singleVars(q) ≤ 2` at `d = 1` & Complete `#var(q) ≤ 3` Theorem -/

/-- General `d = 1` impossibility when `#singleVars(q) ≤ 2`: holds for ALL `#var(p)` and ALL `#var(q)`. -/
theorem conjecture1_of_singleVars_le_two_diff_one {α : Type} [DecidableEq α] (a₀ a₁ : α) (h01 : a₀ ≠ a₁)
    {p q : Pattern α} (hstrict : LangStrict p q) (hd1 : p.length = q.length + 1)
    (_hnot : ¬ IsRegular q) (hsing : (singleVars q).length ≤ 2) : phi q < phi p := by
  by_cases hphi : phi q < phi p
  · exact hphi
  exfalso
  have hvq_pos := numVars_pos_of_langStrict a₀ a₁ h01 hstrict
  have hnv_p_le := numVars_le_length p
  have hnv_q_le := numVars_le_length q
  have hdiff : numVars q + 2 ≤ numVars p := by
    unfold phi at hphi; omega
  let vpWords := (allBoolSubsts (vars p) a₀ a₁).map (fun σ => applyGround σ p)
  have hvp_nd : vpWords.Nodup := allBoolWords_nodup a₀ a₁ h01 p
  have hvp_len : vpWords.length = 2 ^ numVars p := by
    dsimp [vpWords, numVars]; rw [List.length_map, allBoolSubsts_length]
  let wordsFor : Nat → List (List α) := fun u =>
    let pat := expandVar1 u (maxVar q) q
    (choicesSubsts (vars pat) (choicesForVar p pat a₀ a₁) a₀).map (fun σ => applyGround σ pat)
  let allCandWords := (singleVars q).flatMap wordsFor
  have hall_sub : ∀ w ∈ vpWords, w ∈ allCandWords := by
    intro w hw
    obtain ⟨σp, hσp, rfl⟩ := List.mem_map.mp hw
    have hσp_ne := allBoolSubsts_nonErasing (vars p) a₀ a₁ σp hσp
    obtain ⟨τ, hτ, hτeq⟩ := hstrict.1 (applyGround σp p) ⟨σp, hσp_ne, rfl⟩
    have hlen_τ : (applyGround τ q).length = q.length + 1 := by
      rw [hτeq, length_applyGround_unit (allBoolSubsts_unit (vars p) a₀ a₁ σp hσp) p, hd1]
    obtain ⟨u, hu, hocc, σq, hσq1, hσq_eq⟩ := length_plus_one_from_expandVar1 a₀ hτ hlen_τ
    have hu_sing : u ∈ singleVars q := mem_singleVars_iff.mpr ⟨hu, hocc⟩
    have hpat_len : (expandVar1 u (maxVar q) q).length = p.length := by
      rw [expandVar1_length, hocc, hd1]
    have hmatch := hσq_eq.trans hτeq
    obtain ⟨τ', hτ'_mem, hτ'_eq⟩ := pat_match_in_choicesSubsts a₀ a₁ hpat_len hσp hσq1 hmatch
    exact List.mem_flatMap.mpr ⟨u, hu_sing, List.mem_map.mpr ⟨τ', hτ'_mem, hτ'_eq⟩⟩
  have hwordsFor_len : ∀ u, (wordsFor u).length ≤ 2 ^ (numVars q + 1) := by
    intro u
    dsimp [wordsFor]; rw [List.length_map]
    have h1 := choicesSubsts_length_le (vars (expandVar1 u (maxVar q) q))
      (choicesForVar p (expandVar1 u (maxVar q) q) a₀ a₁) a₀
      (choicesForVar_length_le p (expandVar1 u (maxVar q) q) a₀ a₁)
    have h2 := expandVar1_vars_le u (maxVar q) q
    unfold numVars at h2 ⊢
    exact Nat.le_trans h1 (Nat.pow_le_pow_right (by omega : 0 < 2) h2)
  have hall_len : allCandWords.length ≤ (singleVars q).length * 2 ^ (numVars q + 1) := by
    dsimp [allCandWords]; rw [List.length_flatMap]
    exact sum_map_const_le (singleVars q) (2 ^ (numVars q + 1)) (fun u => (wordsFor u).length)
      (fun u _ => hwordsFor_len u)
  have hle_vp := nodup_length_le_of_subset hvp_nd hall_sub
  rw [hvp_len] at hle_vp
  have hpow_ge : 2 ^ (numVars q + 2) ≤ 2 ^ numVars p :=
    Nat.pow_le_pow_right (by omega : 0 < 2) hdiff
  have hsing_ge2 : (singleVars q).length = 2 := by
    apply Classical.byContradiction
    intro hne2
    have hs1 : (singleVars q).length ≤ 1 := by omega
    have hmul := Nat.mul_le_mul_right (2 ^ (numVars q + 1)) hs1
    simp only [Nat.one_mul] at hmul
    have hpow_strict : 2 ^ (numVars q + 1) < 2 ^ (numVars q + 2) := by
      rw [show numVars q + 2 = (numVars q + 1) + 1 by omega, Nat.pow_succ 2 (numVars q + 1)]
      have : 0 < 2 ^ (numVars q + 1) := Nat.pow_pos (by omega); omega
    omega
  have hvp_eq : numVars p = numVars q + 2 := by
    apply Classical.byContradiction
    intro hne
    have hvp_ge3 : numVars q + 3 ≤ numVars p := by omega
    have hpow3 : 2 ^ (numVars q + 3) ≤ 2 ^ numVars p := Nat.pow_le_pow_right (by omega : 0 < 2) hvp_ge3
    have h2mul : 2 * 2 ^ (numVars q + 1) = 2 ^ (numVars q + 2) := by
      rw [show numVars q + 2 = (numVars q + 1) + 1 by omega, Nat.pow_succ 2 (numVars q + 1), Nat.mul_comm]
    have hpow_strict : 2 ^ (numVars q + 2) < 2 ^ (numVars q + 3) := by
      rw [show numVars q + 3 = (numVars q + 2) + 1 by omega, Nat.pow_succ 2 (numVars q + 2)]
      have : 0 < 2 ^ (numVars q + 2) := Nat.pow_pos (by omega); omega
    rw [hsing_ge2, h2mul] at hall_len
    omega
  match hsq : singleVars q with
  | [u₁, u₂] =>
      have hs1_len : (wordsFor u₁).length ≤ 2 ^ (numVars q + 1) := hwordsFor_len u₁
      have hs2_len : (wordsFor u₂).length ≤ 2 ^ (numVars q + 1) := hwordsFor_len u₂
      have hall_eq : allCandWords = wordsFor u₁ ++ wordsFor u₂ := by simp [allCandWords, hsq]
      have hsub12 : ∀ w ∈ vpWords, w ∈ wordsFor u₁ ++ wordsFor u₂ := fun w hw => by
        rw [← hall_eq]; exact hall_sub w hw
      have hvp_sz : vpWords.length = 2 ^ (numVars q + 2) := by rw [hvp_len, hvp_eq]
      have hsum_sz : (wordsFor u₁ ++ wordsFor u₂).length ≤ 2 ^ (numVars q + 2) := by
        rw [List.length_append]
        have h2mul : 2 * 2 ^ (numVars q + 1) = 2 ^ (numVars q + 2) := by
          rw [show numVars q + 2 = (numVars q + 1) + 1 by omega, Nat.pow_succ 2 (numVars q + 1), Nat.mul_comm]
        omega
      have hlen_ge := nodup_length_le_of_subset hvp_nd hsub12
      have hlen_eq : vpWords.length = (wordsFor u₁ ++ wordsFor u₂).length := by omega
      have hpig := nodup_pigeonhole vpWords (wordsFor u₁ ++ wordsFor u₂) hvp_nd hlen_eq hsub12
      have hall_in_vp : ∀ w ∈ wordsFor u₁ ++ wordsFor u₂, w ∈ vpWords := hpig.1
      have hnd_12 : (wordsFor u₁ ++ wordsFor u₂).Nodup := hpig.2
      have hs1_eq : (wordsFor u₁).length = 2 ^ (numVars q + 1) := by
        have hlen_app := @List.length_append _ (wordsFor u₁) (wordsFor u₂)
        have h2mul : 2 ^ (numVars q + 1) + 2 ^ (numVars q + 1) = 2 ^ (numVars q + 2) := by
          rw [show numVars q + 2 = (numVars q + 1) + 1 by omega, Nat.pow_succ 2 (numVars q + 1)]; omega
        omega
      have hs2_eq : (wordsFor u₂).length = 2 ^ (numVars q + 1) := by
        have hlen_app := @List.length_append _ (wordsFor u₁) (wordsFor u₂)
        have h2mul : 2 ^ (numVars q + 1) + 2 ^ (numVars q + 1) = 2 ^ (numVars q + 2) := by
          rw [show numVars q + 2 = (numVars q + 1) + 1 by omega, Nat.pow_succ 2 (numVars q + 1)]; omega
        omega
      have hconst_agree : ∀ (u : Nat), u ∈ singleVars q → (wordsFor u).length = 2 ^ (numVars q + 1) →
          (∀ w ∈ wordsFor u, w ∈ vpWords) →
          applyGround (fun _ => [a₀]) p ∈ wordsFor u := by
        intro u hu_sing hulen hu_in_vp
        let pat := expandVar1 u (maxVar q) q
        have hu_occ : varOcc u q = 1 := (mem_singleVars_iff.mp hu_sing).2
        have hpat_len : pat.length = p.length := by
          dsimp [pat]; rw [expandVar1_length, hu_occ, hd1]
        have hch_eq2 : ∀ v ∈ vars pat, choicesForVar p pat a₀ a₁ v = [[a₀], [a₁]] := by
          intro v hv
          apply Classical.byContradiction
          intro hne
          have hlen1 : (choicesForVar p pat a₀ a₁ v).length ≤ 1 := by
            dsimp [choicesForVar] at hne ⊢
            cases hfp : (List.zip pat p).find? (fun pr => match pr.1 with | Token.var w => w == v | _ => false) with
            | none => rw [hfp] at hne; exact absurd rfl hne
            | some pr =>
                rw [hfp] at hne
                obtain ⟨_, t₂⟩ := pr
                cases t₂ <;> simp at hne ⊢
          have hle_sub : (choicesSubsts (vars pat) (choicesForVar p pat a₀ a₁) a₀).length ≤
              2 ^ ((vars pat).length - 1) := by
            have hgen : ∀ vs : List Nat, vs.Nodup → v ∈ vs →
                (choicesSubsts vs (choicesForVar p pat a₀ a₁) a₀).length ≤ 2 ^ (vs.length - 1) := by
              intro vs hnd hv_in
              induction vs with
              | nil => cases hv_in
              | cons a as ih =>
                  have hnd' := List.nodup_cons.mp hnd
                  simp only [choicesSubsts, List.length_flatMap]
                  have hmap_len : ∀ l : List (List α),
                      (l.map (fun val => ((choicesSubsts as (choicesForVar p pat a₀ a₁) a₀).map
                        (fun σ x => if x = a then val else σ x)).length)).sum =
                      l.length * (choicesSubsts as (choicesForVar p pat a₀ a₁) a₀).length := by
                    intro l; induction l with
                    | nil => simp
                    | cons _ xs ihx =>
                        simp only [List.length_map] at ihx
                        simp only [List.map_cons, List.sum_cons, List.length_map, List.length_cons]
                        rw [ihx, Nat.add_mul, Nat.one_mul]; omega
                  rw [hmap_len]
                  cases List.mem_cons.mp hv_in with
                  | inl hva =>
                      subst hva
                      have hrest := choicesSubsts_length_le as (choicesForVar p pat a₀ a₁) a₀
                        (choicesForVar_length_le p pat a₀ a₁)
                      have hmul := Nat.mul_le_mul hlen1 hrest
                      simp only [List.length_cons, Nat.add_sub_cancel, Nat.one_mul] at hmul ⊢
                      exact hmul
                  | inr hvas =>
                      have hrest := ih hnd'.2 hvas
                      have ha2 := choicesForVar_length_le p pat a₀ a₁ a
                      have has_pos : 1 ≤ as.length := len_pos_of_ne_nil (fun h => by rw [h] at hvas; cases hvas)
                      have hmul := Nat.mul_le_mul ha2 hrest
                      simp only [List.length_cons, Nat.add_sub_cancel]
                      have hpow : 2 * 2 ^ (as.length - 1) = 2 ^ as.length := by
                        have heq_as : as.length = (as.length - 1) + 1 := by omega
                        calc 2 * 2 ^ (as.length - 1) = 2 ^ (as.length - 1) * 2 := Nat.mul_comm _ _
                          _ = 2 ^ ((as.length - 1) + 1) := (Nat.pow_succ _ _).symm
                          _ = 2 ^ as.length := by rw [← heq_as]
                      omega
            exact hgen (vars pat) (vars_nodup pat) hv
          have hpat_vars : (vars pat).length ≤ numVars q + 1 := by
            have hnv := expandVar1_vars_le u (maxVar q) q
            change (vars pat).length ≤ numVars q + 1 at hnv
            exact hnv
          have hpow_le : 2 ^ ((vars pat).length - 1) ≤ 2 ^ numVars q :=
            Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)
          have hpow_lt : 2 ^ numVars q < 2 ^ (numVars q + 1) := by
            rw [Nat.pow_succ]; have : 0 < 2 ^ numVars q := Nat.pow_pos (by omega); omega
          have hlen_w : (wordsFor u).length ≤ (choicesSubsts (vars pat) (choicesForVar p pat a₀ a₁) a₀).length := by
            dsimp [wordsFor]; rw [List.length_map]; exact Nat.le_refl _
          omega
        obtain ⟨σ₀, hσ₀_mem, hσ₀_eq⟩ := choicesSubsts_const_a0_mem a₀ a₁ (vars pat)
          (choicesForVar p pat a₀ a₁) hch_eq2
        have hw₀_in : applyGround (fun _ => [a₀]) pat ∈ wordsFor u := by
          have heq_ag : applyGround σ₀ pat = applyGround (fun _ => [a₀]) pat :=
            applyGround_congr (fun v _ => hσ₀_eq v)
          rw [← heq_ag]
          exact List.mem_map.mpr ⟨σ₀, hσ₀_mem, rfl⟩
        have hpt : ∀ i (hi : i < p.length) c,
            p[i]'hi = Token.const c → pat[i]'(hpat_len ▸ hi) = Token.const c := by
          intro i hi c hpi
          have hforce : ∀ σ ∈ choicesSubsts (vars pat) (choicesForVar p pat a₀ a₁) a₀,
              ∀ (hσ1 : ∀ x, (σ x).length = 1),
              (applyGround σ pat)[i]'(by rw [length_applyGround_unit hσ1 pat, hpat_len]; exact hi) = c := by
            intro σ hσ hσ1
            have hw_vp : applyGround σ pat ∈ vpWords := hu_in_vp _ (List.mem_map.mpr ⟨σ, hσ, rfl⟩)
            obtain ⟨σp, hσp, hσp_eq⟩ := List.mem_map.mp hw_vp
            have hσp1 := allBoolSubsts_unit (vars p) a₀ a₁ σp hσp
            have hlen_pat_w := length_applyGround_unit hσ1 pat
            have hlen_p_w := length_applyGround_unit hσp1 p
            have hi_pat_w : i < (applyGround σ pat).length := by rw [hlen_pat_w, hpat_len]; exact hi
            have hi_p_w : i < (applyGround σp p).length := by rw [hlen_p_w]; exact hi
            have h1 : (applyGround σ pat)[i]'hi_pat_w = (applyGround σp p)[i]'hi_p_w := by simp only [hσp_eq]
            rw [getElem_applyGround_unit hσp1 p i hi hi_p_w, hpi] at h1
            exact h1
          cases hpati : pat[i]'(hpat_len ▸ hi) with
          | const d =>
              have hσ₀1 : ∀ x, (σ₀ x).length = 1 := fun x => by rw [hσ₀_eq x]; rfl
              have hi_w : i < (applyGround σ₀ pat).length := by rw [length_applyGround_unit hσ₀1 pat, hpat_len]; exact hi
              have hf := hforce σ₀ hσ₀_mem hσ₀1
              rw [getElem_applyGround_unit hσ₀1 pat i (hpat_len ▸ hi) hi_w, hpati] at hf
              dsimp at hf; rw [hf]
          | var v =>
              exfalso
              have hv_pat : v ∈ vars pat := by
                rw [mem_vars_iff, ← hpati]; exact List.getElem_mem (hpat_len ▸ hi)
              obtain ⟨τ₀, hτ₀_mem, hτ₀_v, hτ₀1⟩ := choicesSubsts_exists_val a₀ a₁ (vars pat)
                (choicesForVar p pat a₀ a₁) hch_eq2 v hv_pat [a₀] (Or.inl rfl)
              obtain ⟨τ₁, hτ₁_mem, hτ₁_v, hτ₁1⟩ := choicesSubsts_exists_val a₀ a₁ (vars pat)
                (choicesForVar p pat a₀ a₁) hch_eq2 v hv_pat [a₁] (Or.inr rfl)
              have hi_0 : i < (applyGround τ₀ pat).length := by rw [length_applyGround_unit hτ₀1 pat, hpat_len]; exact hi
              have hi_1 : i < (applyGround τ₁ pat).length := by rw [length_applyGround_unit hτ₁1 pat, hpat_len]; exact hi
              have hf0 := hforce τ₀ hτ₀_mem hτ₀1
              have hf1 := hforce τ₁ hτ₁_mem hτ₁1
              rw [getElem_applyGround_unit hτ₀1 pat i (hpat_len ▸ hi) hi_0, hpati] at hf0
              rw [getElem_applyGround_unit hτ₁1 pat i (hpat_len ▸ hi) hi_1, hpati] at hf1
              dsimp at hf0 hf1
              simp [hτ₀_v] at hf0
              simp [hτ₁_v] at hf1
              exact h01 (hf0.trans hf1.symm)
        have htc_pat : totalConsts pat ≤ totalConsts p := by
          dsimp [pat]; rw [expandVar1_totalConsts]
          exact totalConsts_le_of_langSub a₀ a₁ h01 hstrict.1
        have hag_eq := const_agree_of_totalConsts_le a₀ pat p hpat_len hpt htc_pat
        rw [← hag_eq]
        exact hw₀_in
      have hu1_sing : u₁ ∈ singleVars q := by rw [hsq]; simp
      have hu2_sing : u₂ ∈ singleVars q := by rw [hsq]; simp
      have hw1 := hconst_agree u₁ hu1_sing hs1_eq (fun w hw => hall_in_vp w (List.mem_append_left _ hw))
      have hw2 := hconst_agree u₂ hu2_sing hs2_eq (fun w hw => hall_in_vp w (List.mem_append_right _ hw))
      exact (List.nodup_append.mp hnd_12).2.2 _ hw1 _ hw2 rfl
  | [] => simp [hsq] at hsing_ge2
  | [_] => simp [hsq] at hsing_ge2
  | _ :: _ :: _ :: _ => simp [hsq] at hsing_ge2

theorem two_mul_add_one_lt_pow : ∀ d : Nat, 4 ≤ d → 2 * (d + 1) < 2 ^ d
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, _ => by decide
  | d + 5, _ => by
      have ih := two_mul_add_one_lt_pow (d + 4) (by omega)
      rw [Nat.pow_succ]
      omega

theorem sum_map_mul_le {β : Type} (l : List β) (M : Nat) (c f : β → Nat)
    (hc : ∀ x ∈ l, c x ≤ M) :
    (l.map (fun x => c x * f x)).sum ≤ M * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
      have ha := hc a (List.mem_cons_self ..)
      have has := ih (fun x hx => hc x (List.mem_cons_of_mem _ hx))
      have hmul := Nat.mul_le_mul_right (f a) ha
      simp only [List.map_cons, List.sum_cons, Nat.mul_add]
      omega

/-- Complete theorem for `#var(q) ≤ 3`: Conjecture 1 holds for ALL `p, q` with `#var(q) ≤ 3`
    (unbounded `#var(p)`, unbounded lengths, any alphabet with `|α| ≥ 2`). -/
theorem conjecture1_of_numVars_q_le_three {α : Type} [DecidableEq α] (a₀ a₁ : α) (h01 : a₀ ≠ a₁)
    {p q : Pattern α} (_hp : p ≠ []) (_hq : q ≠ []) (hvq3 : numVars q ≤ 3)
    (hstrict : LangStrict p q) : phi q < phi p := by
  have hlen := length_le_of_langSub a₀ hstrict.1
  by_cases hlen_eq : p.length = q.length
  · exact (conjecture1_of_equal_length a₀ a₁ h01 hlen_eq hstrict).2
  have hvq_pos := numVars_pos_of_langStrict a₀ a₁ h01 hstrict
  by_cases hreg : IsRegular q
  · exact conjecture1_of_regular a₀ a₁ h01 hreg hstrict
  by_cases hphi : phi q < phi p
  · exact hphi
  exfalso
  have hd_pos : 1 ≤ p.length - q.length := by omega
  have hnv_p_le := numVars_le_length p
  have hnv_q_le := numVars_le_length q
  have hdiff_vp : numVars q + 2 * (p.length - q.length) ≤ numVars p := by
    unfold phi at hphi; omega
  have hsing_lt := singleVars_lt_numVars_of_not_regular hreg
  by_cases hd1 : p.length - q.length = 1
  · have := conjecture1_of_singleVars_le_two_diff_one a₀ a₁ h01 hstrict (by omega) hreg (by omega)
    exact absurd this hphi
  obtain ⟨r, hr_in, hocc_r⟩ := exists_repeated_var_of_not_regular hreg
  have hcb := boolWords_card_le_qCompBound a₀ a₁ h01 hstrict.1 hreg hd_pos r hr_in hocc_r
  have h2d_le : 2 ^ (numVars q + 2 * (p.length - q.length)) ≤ 2 ^ numVars p :=
    Nat.pow_le_pow_right (by omega : 0 < 2) hdiff_vp
  have hvq_cases : numVars q = 1 ∨ numVars q = 2 ∨ numVars q = 3 := by omega
  rcases hvq_cases with h1 | h2 | h3
  · have h1b := hcb.1 h1
    rw [h1] at h2d_le
    have : 1 + (p.length - q.length) / 2 < 1 + 2 * (p.length - q.length) := by omega
    have hpow_lt := Nat.pow_lt_pow_right (by omega : 1 < 2) this
    omega
  · have h2b := hcb.2 (by omega)
    rw [h2] at h2b h2d_le
    simp only [Nat.sub_self, binChoose, Nat.one_mul] at h2b
    have hgeo := geo_sum_pow_lt (2 + (p.length - q.length)) ((p.length - q.length) / 2) (by omega)
    have hgeo_map : ((List.range ((p.length - q.length) / 2 + 1)).map (fun tr => 2 ^ (2 + (p.length - q.length) - tr))).sum <
        2 ^ (2 + (p.length - q.length) + 1) := by
      have : 0 < 2 ^ (2 + (p.length - q.length) - (p.length - q.length) / 2) := Nat.pow_pos (by omega)
      omega
    have hpow_le : 2 ^ (2 + (p.length - q.length) + 1) ≤ 2 ^ (2 + 2 * (p.length - q.length)) :=
      Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)
    omega
  · have h3b := hcb.2 (by omega)
    rw [h3] at h3b h2d_le
    simp only [show (3 : Nat) - 2 = 1 by decide] at h3b
    by_cases hd2_eq : p.length - q.length = 2
    · rw [hd2_eq] at h3b h2d_le
      have heval_rhs : ((List.range (2 / 2 + 1)).map (fun tr =>
          binChoose (2 - 2 * tr + 1) 1 * 2 ^ (3 + 2 - tr))).sum = 112 := by decide
      have heval_lhs : 2 ^ (3 + 2 * 2) = 128 := by decide
      omega
    · by_cases hd3_eq : p.length - q.length = 3
      · rw [hd3_eq] at h3b h2d_le
        have heval_rhs : ((List.range (3 / 2 + 1)).map (fun tr =>
            binChoose (3 - 2 * tr + 1) 1 * 2 ^ (3 + 3 - tr))).sum = 320 := by decide
        have heval_lhs : 2 ^ (3 + 2 * 3) = 512 := by decide
        omega
      · have hd4 : 4 ≤ p.length - q.length := by omega
        have hval1 : ∀ n, binChoose n 1 = n := by
          intro n; induction n with | zero => rfl | succ n ihn => simp [binChoose, ihn]; omega
        have hbin_le : ∀ tr ∈ List.range ((p.length - q.length) / 2 + 1),
            binChoose ((p.length - q.length) - 2 * tr + 1) 1 ≤ (p.length - q.length) + 1 := by
          intro tr _
          have hle1 := binChoose_mono_left 1 (n₁ := (p.length - q.length) - 2 * tr + 1)
            (n₂ := (p.length - q.length) + 1) (by omega)
          rw [hval1 ((p.length - q.length) + 1)] at hle1
          exact hle1
        have hsum_le := sum_map_mul_le (List.range ((p.length - q.length) / 2 + 1))
          ((p.length - q.length) + 1)
          (fun tr => binChoose ((p.length - q.length) - 2 * tr + 1) 1)
          (fun tr => 2 ^ (3 + (p.length - q.length) - tr)) hbin_le
        have hgeo := geo_sum_pow_lt (3 + (p.length - q.length)) ((p.length - q.length) / 2) (by omega)
        have hgeo_lt : ((List.range ((p.length - q.length) / 2 + 1)).map
            (fun tr => 2 ^ (3 + (p.length - q.length) - tr))).sum < 2 ^ (3 + (p.length - q.length) + 1) := by
          have : 0 < 2 ^ (3 + (p.length - q.length) - (p.length - q.length) / 2) := Nat.pow_pos (by omega)
          omega
        have hpow_mul : ((p.length - q.length) + 1) * 2 ^ (3 + (p.length - q.length) + 1) =
            (2 * ((p.length - q.length) + 1)) * 2 ^ (3 + (p.length - q.length)) := by
          rw [Nat.pow_succ 2 (3 + (p.length - q.length))]
          rw [Nat.mul_comm (2 ^ (3 + (p.length - q.length))) 2, ← Nat.mul_assoc,
              Nat.mul_comm ((p.length - q.length) + 1) 2]
        have h2d := two_mul_add_one_lt_pow (p.length - q.length) hd4
        have hmul_lt := Nat.mul_lt_mul_of_pos_right h2d (@Nat.pow_pos 2 (3 + (p.length - q.length)) (by omega))
        rw [← Nat.pow_add] at hmul_lt
        have hpow_eq : (p.length - q.length) + (3 + (p.length - q.length)) = 3 + 2 * (p.length - q.length) := by omega
        rw [hpow_eq] at hmul_lt
        have hmul_le2 := Nat.mul_lt_mul_of_pos_left hgeo_lt (by omega : 0 < (p.length - q.length) + 1)
        have hstepA : 2 ^ numVars p ≤ ((p.length - q.length) + 1) *
            ((List.range ((p.length - q.length) / 2 + 1)).map
              (fun tr => 2 ^ (3 + (p.length - q.length) - tr))).sum :=
          Nat.le_trans h3b hsum_le
        have hstepC := Nat.lt_of_le_of_lt hstepA hmul_le2
        rw [hpow_mul] at hstepC
        have hstepD := Nat.lt_trans hstepC hmul_lt
        exact absurd (Nat.lt_of_le_of_lt h2d_le hstepD) (Nat.lt_irrefl _)

/-- Corollary: Conjecture 1 holds whenever `#var(p) ≤ 7` and `|q| + 2 ≤ |p|`. -/
theorem conjecture1_of_numVars_p_le_seven_diff_ge_two {α : Type} [DecidableEq α] (a₀ a₁ : α) (h01 : a₀ ≠ a₁)
    {p q : Pattern α} (hp : p ≠ []) (hq : q ≠ []) (hvp7 : numVars p ≤ 7)
    (hd2 : q.length + 2 ≤ p.length) (hstrict : LangStrict p q) : phi q < phi p := by
  by_cases hphi : phi q < phi p
  · exact hphi
  exfalso
  have hnv_p_le := numVars_le_length p
  have hnv_q_le := numVars_le_length q
  have hvq3 : numVars q ≤ 3 := by
    unfold phi at hphi; omega
  exact hphi (conjecture1_of_numVars_q_le_three a₀ a₁ h01 hp hq hvq3 hstrict)

/-! ## Section 14: Linear Length-Difference Bound (`4 · #var(q) ≤ |p| - |q|`) -/

theorem binChoose_absorp : ∀ n : Nat,
    ∀ k : Nat,
      (k + 1) * binChoose (n + 1) (k + 1) = (n + 1) * binChoose n k ∧
      (k ≤ n + 1 → (n + 1 - k) * binChoose (n + 1) k = (n + 1) * binChoose n k) := by
  intro n
  induction n with
  | zero =>
      intro k
      constructor
      · cases k with | zero => rfl | succ k => simp [binChoose]
      · intro hk
        cases k with
        | zero => rfl
        | succ k =>
            have hk0 : k = 0 := by omega
            subst hk0; simp [binChoose]
  | succ n ih =>
      intro k
      have hk1 : (k + 1) * binChoose (n + 2) (k + 1) = (n + 2) * binChoose (n + 1) k := by
        by_cases hkn : k ≤ n + 1
        · have h2 := (ih k).2 hkn
          have h1 := (ih k).1
          calc (k + 1) * binChoose (n + 2) (k + 1)
              = (k + 1) * (binChoose (n + 1) k + binChoose (n + 1) (k + 1)) := rfl
            _ = (k + 1) * binChoose (n + 1) k + (k + 1) * binChoose (n + 1) (k + 1) := Nat.mul_add ..
            _ = (k + 1) * binChoose (n + 1) k + (n + 1) * binChoose n k := by rw [h1]
            _ = (k + 1) * binChoose (n + 1) k + (n + 1 - k) * binChoose (n + 1) k := by rw [← h2]
            _ = (k + 1 + (n + 1 - k)) * binChoose (n + 1) k := (Nat.add_mul ..).symm
            _ = (n + 2) * binChoose (n + 1) k := by rw [show k + 1 + (n + 1 - k) = n + 2 by omega]
        · have h0a : binChoose (n + 1) k = 0 := binChoose_lt_eq_zero (n + 1) k (by omega)
          have h0b : binChoose (n + 2) (k + 1) = 0 := binChoose_lt_eq_zero (n + 2) (k + 1) (by omega)
          rw [h0a, h0b, Nat.mul_zero, Nat.mul_zero]
      refine ⟨hk1, ?_⟩
      intro hk
      cases k with
      | zero => simp [binChoose]
      | succ j =>
          have hj : j ≤ n + 1 := by omega
          have h2a := (ih j).2 hj
          by_cases hj1 : j + 1 ≤ n + 1
          · have h2b := (ih (j + 1)).2 hj1
            have heq_sub : n + 1 + 1 - (j + 1) = n + 1 - j := Nat.succ_sub_succ (n + 1) j
            have hlhs_rec : binChoose (n + 1 + 1) (j + 1) =
                binChoose (n + 1) j + binChoose (n + 1) (j + 1) := rfl
            have hrec : binChoose (n + 1) (j + 1) = binChoose n j + binChoose n (j + 1) := rfl
            have hsplit : (n + 1 - j) * binChoose (n + 1) (j + 1) =
                (n + 1 - (j + 1)) * binChoose (n + 1) (j + 1) + binChoose (n + 1) (j + 1) := by
              have : n + 1 - j = (n + 1 - (j + 1)) + 1 := by omega
              rw [this, Nat.add_mul, Nat.one_mul]
            rw [heq_sub, hlhs_rec, Nat.mul_add, h2a, hsplit, h2b]
            have hmul_rec : (n + 1) * binChoose n j + (n + 1) * binChoose n (j + 1) =
                (n + 1) * binChoose (n + 1) (j + 1) := by
              rw [hrec, Nat.mul_add]
            rw [← Nat.add_assoc, hmul_rec, Nat.add_mul (n + 1) 1 (binChoose (n + 1) (j + 1)), Nat.one_mul]
          · have hjeq : j = n + 1 := by omega
            subst hjeq
            have h0 : binChoose (n + 1) (n + 2) = 0 := binChoose_lt_eq_zero (n + 1) (n + 2) (Nat.lt_succ_self _)
            simp [h0]

theorem two_mul_binChoose_lt_pow : ∀ r d : Nat, 4 * r + 2 ≤ d → 2 * binChoose (d + r) r < 2 ^ d := by
  intro r
  have hbase : ∀ r : Nat, 2 * binChoose (4 * r + 2 + r) r < 2 ^ (4 * r + 2) := by
    intro r'
    induction r' with
    | zero => decide
    | succ r' ih =>
        by_cases hr0 : r' = 0
        · subst hr0; decide
        · have hr1 : 1 ≤ r' := by omega
          have h1 := (binChoose_absorp (5 * r' + 6) r').1
          have h2 := (binChoose_absorp (5 * r' + 5) r').2 (by omega)
          have h3 := (binChoose_absorp (5 * r' + 4) r').2 (by omega)
          have h4 := (binChoose_absorp (5 * r' + 3) r').2 (by omega)
          have h5 := (binChoose_absorp (5 * r' + 2) r').2 (by omega)
          simp only [show 4 * (r' + 1) + 2 + (r' + 1) = 5 * r' + 7 by omega,
                     show 5 * r' + 6 - r' = 4 * r' + 6 by omega,
                     show 5 * r' + 5 - r' = 4 * r' + 5 by omega,
                     show 5 * r' + 4 - r' = 4 * r' + 4 by omega,
                     show 5 * r' + 3 - r' = 4 * r' + 3 by omega,
                     show 4 * r' + 2 + r' = 5 * r' + 2 by omega] at ih h1 h2 h3 h4 h5 ⊢
          let a0 := r' + 1
          let a1 := 4 * r' + 6
          let a2 := 4 * r' + 5
          let a3 := 4 * r' + 4
          let a4 := 4 * r' + 3
          let b0 := 5 * r' + 7
          let b1 := 5 * r' + 6
          let b2 := 5 * r' + 5
          let b3 := 5 * r' + 4
          let b4 := 5 * r' + 3
          let den := a0 * a1 * a2 * a3 * a4
          let num := b0 * b1 * b2 * b3 * b4
          have hden_pos : 0 < den := by
            dsimp [den, a0, a1, a2, a3, a4]
            exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)) (by omega)
          have hnum_pos : 0 < num := by
            dsimp [num, b0, b1, b2, b3, b4]
            exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)) (by omega)
          have hlhs_eq : den * (2 * binChoose (5 * r' + 7) (r' + 1)) =
              num * (2 * binChoose (5 * r' + 2) r') := by
            have step1 : a0 * binChoose (5 * r' + 7) (r' + 1) = b0 * binChoose (5 * r' + 6) r' := h1
            have step2 : a1 * binChoose (5 * r' + 6) r' = b1 * binChoose (5 * r' + 5) r' := h2
            have step3 : a2 * binChoose (5 * r' + 5) r' = b2 * binChoose (5 * r' + 4) r' := h3
            have step4 : a3 * binChoose (5 * r' + 4) r' = b3 * binChoose (5 * r' + 3) r' := h4
            have step5 : a4 * binChoose (5 * r' + 3) r' = b4 * binChoose (5 * r' + 2) r' := h5
            have chain : (a0 * a1 * a2 * a3 * a4) * binChoose (5 * r' + 7) (r' + 1) =
                (b0 * b1 * b2 * b3 * b4) * binChoose (5 * r' + 2) r' := by
              calc (a0 * a1 * a2 * a3 * a4) * binChoose (5 * r' + 7) (r' + 1)
                  = (a1 * a2 * a3 * a4) * (a0 * binChoose (5 * r' + 7) (r' + 1)) := by ac_rfl
                _ = (a1 * a2 * a3 * a4) * (b0 * binChoose (5 * r' + 6) r') := by rw [step1]
                _ = b0 * (a2 * a3 * a4) * (a1 * binChoose (5 * r' + 6) r') := by ac_rfl
                _ = b0 * (a2 * a3 * a4) * (b1 * binChoose (5 * r' + 5) r') := by rw [step2]
                _ = (b0 * b1) * (a3 * a4) * (a2 * binChoose (5 * r' + 5) r') := by ac_rfl
                _ = (b0 * b1) * (a3 * a4) * (b2 * binChoose (5 * r' + 4) r') := by rw [step3]
                _ = (b0 * b1 * b2) * a4 * (a3 * binChoose (5 * r' + 4) r') := by ac_rfl
                _ = (b0 * b1 * b2) * a4 * (b3 * binChoose (5 * r' + 3) r') := by rw [step4]
                _ = (b0 * b1 * b2 * b3) * (a4 * binChoose (5 * r' + 3) r') := by ac_rfl
                _ = (b0 * b1 * b2 * b3) * (b4 * binChoose (5 * r' + 2) r') := by rw [step5]
                _ = (b0 * b1 * b2 * b3 * b4) * binChoose (5 * r' + 2) r' := by ac_rfl
            calc den * (2 * binChoose (5 * r' + 7) (r' + 1))
                = 2 * (den * binChoose (5 * r' + 7) (r' + 1)) := by ac_rfl
              _ = 2 * (num * binChoose (5 * r' + 2) r') := by dsimp [den, num]; rw [chain]
              _ = num * (2 * binChoose (5 * r' + 2) r') := by ac_rfl
          have hf0 : b0 ≤ 6 * a0 := by dsimp [b0, a0]; omega
          have hf1 : 4 * b1 ≤ 5 * a1 := by dsimp [b1, a1]; omega
          have hf2 : 4 * b2 ≤ 5 * a2 := by dsimp [b2, a2]; omega
          have hf3 : 4 * b3 ≤ 5 * a3 := by dsimp [b3, a3]; omega
          have hf4 : 4 * b4 ≤ 5 * a4 := by dsimp [b4, a4]; omega
          have hmul_f := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hf0 hf1) hf2) hf3) hf4
          have hnum_le : 256 * num ≤ 3750 * den := by
            have e1 : 256 * num = b0 * (4 * b1) * (4 * b2) * (4 * b3) * (4 * b4) := by
              dsimp [num]
              simp only [show (256 : Nat) = 4 * 4 * 4 * 4 by rfl]
              ac_rfl
            have e2 : 3750 * den = (6 * a0) * (5 * a1) * (5 * a2) * (5 * a3) * (5 * a4) := by
              dsimp [den]
              simp only [show (3750 : Nat) = 6 * 5 * 5 * 5 * 5 by rfl]
              ac_rfl
            rw [e1, e2]; exact hmul_f
          have h16 : num ≤ 16 * den := by
            have hle4096 : 256 * num ≤ 256 * (16 * den) := by
              have hle1 : 3750 * den ≤ 4096 * den := Nat.mul_le_mul_right den (by decide)
              have h4096 : 4096 * den = 256 * (16 * den) := by
                have hc : 4096 = 256 * 16 := rfl
                rw [hc, Nat.mul_assoc]
              exact Nat.le_trans hnum_le (h4096 ▸ hle1)
            exact Nat.le_of_mul_le_mul_left hle4096 (by decide : 0 < 256)
          have hstep1 := Nat.mul_lt_mul_of_pos_left ih hnum_pos
          have hstep2 := Nat.mul_le_mul_right (2 ^ (4 * r' + 2)) h16
          have hpow4 : 16 * 2 ^ (4 * r' + 2) = 2 ^ (4 * (r' + 1) + 2) := by
            have : 4 * (r' + 1) + 2 = (4 * r' + 2) + 4 := by omega
            have h24 : 2 ^ 4 = 16 := rfl
            rw [this, Nat.pow_add 2 (4 * r' + 2) 4, h24, Nat.mul_comm]
          have hlt_den : den * (2 * binChoose (5 * r' + 7) (r' + 1)) < den * 2 ^ (4 * (r' + 1) + 2) := by
            calc den * (2 * binChoose (5 * r' + 7) (r' + 1))
                = num * (2 * binChoose (5 * r' + 2) r') := hlhs_eq
              _ < num * 2 ^ (4 * r' + 2) := hstep1
              _ ≤ (16 * den) * 2 ^ (4 * r' + 2) := hstep2
              _ = den * (16 * 2 ^ (4 * r' + 2)) := by ac_rfl
              _ = den * 2 ^ (4 * (r' + 1) + 2) := by rw [hpow4]
          exact Nat.lt_of_mul_lt_mul_left hlt_den
  intro d hd
  have ⟨k, hk⟩ : ∃ k, d = 4 * r + 2 + k := ⟨d - (4 * r + 2), by omega⟩
  subst hk
  induction k with
  | zero => simp only [Nat.add_zero]; exact hbase r
  | succ k ihk =>
      let d' := 4 * r + 2 + k
      have habs := (binChoose_absorp (d' + r) r).2 (by omega)
      have hsub : d' + r + 1 - r = d' + 1 := by omega
      have hadj : d' + r + 1 = d' + 1 + r := by omega
      rw [hsub, hadj] at habs
      have ih' : 2 * binChoose (d' + r) r < 2 ^ d' := ihk (by omega)
      have hrle : d' + r + 1 ≤ 2 * (d' + 1) := by dsimp [d']; omega
      have hmul1 : (d' + 1) * (2 * binChoose (d' + 1 + r) r) = (d' + r + 1) * (2 * binChoose (d' + r) r) := by
        calc (d' + 1) * (2 * binChoose (d' + 1 + r) r)
            = 2 * ((d' + 1) * binChoose (d' + 1 + r) r) := by ac_rfl
          _ = 2 * ((d' + r + 1) * binChoose (d' + r) r) := by rw [habs, ← hadj]
          _ = (d' + r + 1) * (2 * binChoose (d' + r) r) := by ac_rfl
      have hlt1 := Nat.mul_lt_mul_of_pos_left ih' (by omega : 0 < d' + r + 1)
      have hle2 := Nat.mul_le_mul_right (2 ^ d') hrle
      have hpow : (2 * (d' + 1)) * 2 ^ d' = (d' + 1) * 2 ^ (d' + 1) := by
        rw [Nat.pow_succ 2 d']; ac_rfl
      have hlt_tot : (d' + 1) * (2 * binChoose (d' + 1 + r) r) < (d' + 1) * 2 ^ (d' + 1) := by
        calc (d' + 1) * (2 * binChoose (d' + 1 + r) r) = _ := hmul1
          _ < (d' + r + 1) * 2 ^ d' := hlt1
          _ ≤ (2 * (d' + 1)) * 2 ^ d' := hle2
          _ = (d' + 1) * 2 ^ (d' + 1) := hpow
      change 2 * binChoose (d' + 1 + r) r < 2 ^ (d' + 1)
      exact Nat.lt_of_mul_lt_mul_left hlt_tot

/-- Conjecture 1 holds unconditionally for ALL `(p, q)` with `4 * #var(q) ≤ |p| - |q|`
    (unbounded `#var(p)`, unbounded `#var(q)`, any alphabet with `|α| ≥ 2`). -/
theorem conjecture1_of_diff_ge_four_numVars_q {α : Type} [DecidableEq α] (a₀ a₁ : α) (h01 : a₀ ≠ a₁)
    {p q : Pattern α} (_hp : p ≠ []) (_hq : q ≠ [])
    (hd4 : 4 * numVars q ≤ p.length - q.length) (hstrict : LangStrict p q) :
    phi q < phi p := by
  have hlen := length_le_of_langSub a₀ hstrict.1
  have hvq_pos := numVars_pos_of_langStrict a₀ a₁ h01 hstrict
  by_cases hreg : IsRegular q
  · exact conjecture1_of_regular a₀ a₁ h01 hreg hstrict
  by_cases hphi : phi q < phi p
  · exact hphi
  exfalso
  have hd_pos : 1 ≤ p.length - q.length := by omega
  have hnv_p_le := numVars_le_length p
  have hnv_q_le := numVars_le_length q
  have hdiff_vp : numVars q + 2 * (p.length - q.length) ≤ numVars p := by
    unfold phi at hphi; omega
  have h2d_le : 2 ^ (numVars q + 2 * (p.length - q.length)) ≤ 2 ^ numVars p :=
    Nat.pow_le_pow_right (by omega : 0 < 2) hdiff_vp
  by_cases hvq1 : numVars q = 1
  · exact absurd (conjecture1_of_numVars_q_le_three a₀ a₁ h01 _hp _hq (by omega) hstrict) hphi
  have hvq2 : 2 ≤ numVars q := by omega
  obtain ⟨r, hr_in, hocc_r⟩ := exists_repeated_var_of_not_regular hreg
  have hcb := (boolWords_card_le_qCompBound a₀ a₁ h01 hstrict.1 hreg hd_pos r hr_in hocc_r).2 hvq2
  let d := p.length - q.length
  let k := numVars q
  have hbin_le : ∀ tr ∈ List.range (d / 2 + 1),
      binChoose (d - 2 * tr + (k - 2)) (k - 2) ≤ binChoose (d + (k - 2)) (k - 2) :=
    fun tr _ => binChoose_mono_left (k - 2) (by omega)
  have hsum_le := sum_map_mul_le (List.range (d / 2 + 1)) (binChoose (d + (k - 2)) (k - 2))
    (fun tr => binChoose (d - 2 * tr + (k - 2)) (k - 2))
    (fun tr => 2 ^ (k + d - tr)) hbin_le
  have hgeo := geo_sum_pow_lt (k + d) (d / 2) (by omega)
  have hgeo_lt : ((List.range (d / 2 + 1)).map (fun tr => 2 ^ (k + d - tr))).sum < 2 ^ (k + d + 1) := by
    have : 0 < 2 ^ (k + d - d / 2) := Nat.pow_pos (by omega)
    omega
  have hbin_pos : 0 < binChoose (d + (k - 2)) (k - 2) := binChoose_pos (d + (k - 2)) (k - 2) (by omega)
  have hmul_lt1 := Nat.mul_lt_mul_of_pos_left hgeo_lt hbin_pos
  have hpow_bind : binChoose (d + (k - 2)) (k - 2) * 2 ^ (k + d + 1) =
      (2 * binChoose (d + (k - 2)) (k - 2)) * 2 ^ (k + d) := by
    rw [Nat.pow_succ 2 (k + d)]
    have : binChoose (d + (k - 2)) (k - 2) * (2 ^ (k + d) * 2) =
        (2 * binChoose (d + (k - 2)) (k - 2)) * 2 ^ (k + d) := by
      rw [Nat.mul_comm (2 ^ (k + d)) 2, ← Nat.mul_assoc, Nat.mul_comm (binChoose _ _) 2]
    exact this
  have h2bin := two_mul_binChoose_lt_pow (k - 2) d (by dsimp [k, d]; omega)
  have hmul_lt2 := Nat.mul_lt_mul_of_pos_right h2bin (@Nat.pow_pos 2 (k + d) (by omega))
  rw [← Nat.pow_add] at hmul_lt2
  have hpow_eq : d + (k + d) = k + 2 * d := by omega
  rw [hpow_eq] at hmul_lt2
  have hstep1 : 2 ^ numVars p ≤ binChoose (d + (k - 2)) (k - 2) *
      ((List.range (d / 2 + 1)).map (fun tr => 2 ^ (k + d - tr))).sum :=
    Nat.le_trans hcb hsum_le
  have hstep2 := Nat.lt_of_le_of_lt hstep1 hmul_lt1
  rw [hpow_bind] at hstep2
  have hstep3 := Nat.lt_trans hstep2 hmul_lt2
  exact absurd (Nat.lt_of_le_of_lt h2d_le hstep3) (Nat.lt_irrefl _)

/-! ## Section 15: Unbounded Constant-Free All-Distinct `p` at `d = 1` -/

def allDistSubst {α : Type} (p : Pattern α) (w : List α) (a₀ : α) : GroundSubst α :=
  fun x => match (List.zip p w).find? (fun pr => match pr.1 with | Token.var u => u == x | _ => false) with
    | some (_, c) => [c]
    | none => [a₀]

theorem applyGround_allDistSubst {α : Type} (a₀ : α) :
    ∀ (p : Pattern α) (w : List α),
      totalConsts p = 0 → numVars p = p.length → w.length = p.length →
      applyGround (allDistSubst p w a₀) p = w
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, hw => by simp at hw
  | Token.const _ :: _, _, hc, _, _ => by simp [totalConsts] at hc
  | Token.var _ :: _, [], _, _, hw => by simp at hw
  | Token.var v :: ps, c :: cs, hc, hnv, hw => by
      have hc_ps : totalConsts ps = 0 := by simpa [totalConsts] using hc
      have hlen_ps : cs.length = ps.length := by simp at hw; omega
      have hvars_le := numVars_le_length ps
      have hv_not : v ∉ vars ps := by
        intro hmem
        have hnv_eq : vars (Token.var v :: ps) = vars ps := by simp [vars, hmem]
        unfold numVars at hnv
        rw [hnv_eq] at hnv
        simp only [List.length_cons] at hnv
        have := numVars_le_length ps
        unfold numVars at this
        omega
      have hnv_ps : numVars ps = ps.length := by
        have hdef : vars (Token.var v :: ps) = v :: vars ps := by simp [vars, hv_not]
        unfold numVars at hnv ⊢
        rw [hdef, List.length_cons] at hnv
        simp only [List.length_cons] at hnv
        omega
      have ih := applyGround_allDistSubst a₀ ps cs hc_ps hnv_ps hlen_ps
      have hhead : allDistSubst (Token.var v :: ps) (c :: cs) a₀ v = [c] := by
        simp [allDistSubst, List.zip_cons_cons]
      have htail : applyGround (allDistSubst (Token.var v :: ps) (c :: cs) a₀) ps =
          applyGround (allDistSubst ps cs a₀) ps := by
        apply applyGround_congr
        intro x hx
        have hxv : x ≠ v := fun heq => hv_not (heq ▸ mem_vars_iff.mpr hx)
        have hbv : (v == x) = false := beq_false_of_ne hxv.symm
        simp [allDistSubst, List.zip_cons_cons, hbv]
      simp only [applyGround, hhead, List.singleton_append, htail, ih]

theorem tokAt_vars_eq_of_varOcc_ge_two {α : Type} :
    ∀ (q : Pattern α) (r : Nat), 2 ≤ varOcc r q →
      ∃ a b, a < b ∧ b < q.length ∧ tokAt q a = some (Token.var r) ∧ tokAt q b = some (Token.var r)
  | [], _, h => by simp [varOcc] at h
  | t :: qs, r, h => by
      cases t with
      | const _ =>
          simp only [varOcc] at h
          obtain ⟨a, b, hab, hb, ha, hbt⟩ := tokAt_vars_eq_of_varOcc_ge_two qs r h
          exact ⟨a + 1, b + 1, by omega, by simp; omega, ha, hbt⟩
      | var v =>
          by_cases hvr : v = r
          · subst hvr
            have h1 : 1 ≤ varOcc v qs := by simp [varOcc] at h; omega
            have hmem : ∃ b, b < qs.length ∧ tokAt qs b = some (Token.var v) := by
              clear h
              induction qs with
              | nil => simp [varOcc] at h1
              | cons u us ihu =>
                  cases u with
                  | const _ =>
                      obtain ⟨b, hb, hbt⟩ := ihu (by simpa [varOcc] using h1)
                      exact ⟨b + 1, by simp; omega, hbt⟩
                  | var w =>
                      by_cases hwv : w = v
                      · subst hwv; exact ⟨0, by simp, rfl⟩
                      · obtain ⟨b, hb, hbt⟩ := ihu (by simpa [varOcc, hwv] using h1)
                        exact ⟨b + 1, by simp; omega, hbt⟩
            obtain ⟨b, hb, hbt⟩ := hmem
            exact ⟨0, b + 1, by omega, by simp; omega, rfl, hbt⟩
          · simp only [varOcc, hvr, ite_false, Nat.zero_add] at h
            obtain ⟨a, b, hab, hb, ha, hbt⟩ := tokAt_vars_eq_of_varOcc_ge_two qs r h
            exact ⟨a + 1, b + 1, by omega, by simp; omega, ha, hbt⟩

theorem mem_of_tokAt {α : Type} : ∀ {l : List α} {k : Nat} {x : α},
    tokAt l k = some x → x ∈ l
  | [], _, _, h => by simp [tokAt] at h
  | y :: _, 0, x, h => by simp [tokAt] at h; subst h; exact List.mem_cons_self ..
  | _ :: ys, k + 1, x, h => List.mem_cons_of_mem _ (mem_of_tokAt h)

theorem tokAt_applyGround_len_eq {α : Type} (τ : GroundSubst α) {v : Nat} :
    ∀ (r : Pattern α) (k : Nat), (∀ x, Token.var x ∈ r → (τ x).length = 1) →
      tokAt r k = some (Token.var v) → tokAt (applyGround τ r) k = tokAt (τ v) 0
  | [], _, _, h => by simp [tokAt] at h
  | Token.const _ :: ps, 0, _, h => by simp [tokAt] at h
  | Token.const _ :: ps, k + 1, hl, h => by
      simp only [applyGround, tokAt]
      exact tokAt_applyGround_len_eq τ ps k (fun x hx => hl x (List.mem_cons_of_mem _ hx)) h
  | Token.var u :: ps, k, hl, h => by
      have hu1 : (τ u).length = 1 := hl u (List.mem_cons_self ..)
      obtain ⟨c, hc⟩ := eq_singleton_of_len_one hu1
      cases k with
      | zero =>
          simp only [tokAt, Option.some.injEq, Token.var.injEq] at h
          subst h; simp [applyGround, hc, tokAt]
      | succ k =>
          simp only [applyGround, hc, List.singleton_append, tokAt]
          exact tokAt_applyGround_len_eq τ ps k (fun x hx => hl x (List.mem_cons_of_mem _ hx)) h

theorem tokAt_plus_one_at {α : Type} {τ : GroundSubst α} (hτ : NonErasing τ) (v : Nat) :
    ∀ (r : Pattern α) (k : Nat),
      (applyGround τ r).length = r.length + 1 → tokAt r k = some (Token.var v) → (τ v).length = 1 →
      tokAt (applyGround τ r) k = tokAt (τ v) 0 ∨
      (0 < k ∧ tokAt (applyGround τ r) (k + 1) = tokAt (τ v) 0)
  | [], _, hlen, h, _ => by simp [tokAt] at h
  | t :: ps, k, hlen, hk, hv1 => by
      have hge_ps := length_le_applyGround hτ ps
      cases t with
      | const _ =>
          cases k with
          | zero => simp [tokAt] at hk
          | succ k' =>
              have hlen' : (applyGround τ ps).length = ps.length + 1 := by simp [applyGround] at hlen; omega
              rcases tokAt_plus_one_at hτ v ps k' hlen' hk hv1 with e1 | ⟨_, e2⟩
              · exact Or.inl e1
              · exact Or.inr ⟨Nat.zero_lt_succ k', e2⟩
      | var u =>
          have hu1 := len_pos_of_ne_nil (hτ u)
          have hlen_sum : (τ u).length + (applyGround τ ps).length = ps.length + 2 := by
            simp [applyGround] at hlen; omega
          by_cases hu2 : (τ u).length = 2
          · have hps_eq : (applyGround τ ps).length = ps.length := by omega
            have hunit := (applyGround_len_eq_iff hτ).mp hps_eq
            cases k with
            | zero =>
                simp only [tokAt, Option.some.injEq, Token.var.injEq] at hk
                subst hk; omega
            | succ k' =>
                have ea := tokAt_applyGround_len_eq τ ps k' hunit hk
                have hshift : tokAt (τ u ++ applyGround τ ps) (k' + 2) = tokAt (applyGround τ ps) k' := by
                  rw [show k' + 2 = (τ u).length + k' by omega]
                  exact tokAt_append_right (τ u) (applyGround τ ps) k'
                exact Or.inr ⟨Nat.zero_lt_succ k', by simp only [applyGround, hshift]; exact ea⟩
          · have hu1' : (τ u).length = 1 := by omega
            obtain ⟨c, hc⟩ := eq_singleton_of_len_one hu1'
            have hlen' : (applyGround τ ps).length = ps.length + 1 := by omega
            cases k with
            | zero =>
                simp only [tokAt, Option.some.injEq, Token.var.injEq] at hk
                subst hk; exact Or.inl (by simp [applyGround, hc, tokAt])
            | succ k' =>
                rcases tokAt_plus_one_at hτ v ps k' hlen' hk hv1 with e1 | ⟨_, e2⟩
                · exact Or.inl (by simp [applyGround, hc, tokAt, e1])
                · exact Or.inr ⟨Nat.zero_lt_succ k', by simp [applyGround, hc, tokAt, e2]⟩

theorem repeated_var_tokAt_eq_of_plus_one {α : Type} {τ : GroundSubst α} (hτ : NonErasing τ) :
    ∀ (q : Pattern α) (r a b : Nat),
      (applyGround τ q).length = q.length + 1 →
      a < b → b < q.length → tokAt q a = some (Token.var r) → tokAt q b = some (Token.var r) →
      (tokAt (applyGround τ q) a = tokAt (applyGround τ q) b) ∨
      (a + 1 < b ∧ tokAt (applyGround τ q) a = tokAt (applyGround τ q) (b + 1)) ∨
      (tokAt (applyGround τ q) (a + 1) = tokAt (applyGround τ q) (b + 1)) := by
  intro q
  induction q with
  | nil => intro _ _ _ _ _ hb; simp at hb
  | cons t qs ih =>
      intro r a b hlen hab hb ha hbt
      have hge_qs : qs.length ≤ (applyGround τ qs).length := length_le_applyGround hτ qs
      cases t with
      | const _ =>
          cases a with
          | zero => simp [tokAt] at ha
          | succ a' =>
              cases b with
              | zero => omega
              | succ b' =>
                  have hlen' : (applyGround τ qs).length = qs.length + 1 := by
                    simp [applyGround] at hlen; omega
                  rcases ih r a' b' hlen' (by omega) (by simp at hb; omega) ha hbt with e1 | ⟨hgt, e2⟩ | e3
                  · exact Or.inl e1
                  · exact Or.inr (Or.inl ⟨by omega, e2⟩)
                  · exact Or.inr (Or.inr e3)
      | var u =>
          have hu1 : 1 ≤ (τ u).length := len_pos_of_ne_nil (hτ u)
          have hlen_sum : (τ u).length + (applyGround τ qs).length = qs.length + 2 := by
            simp [applyGround] at hlen; omega
          by_cases hu2 : (τ u).length = 2
          · have hqs_eq : (applyGround τ qs).length = qs.length := by omega
            have hunit : ∀ x, Token.var x ∈ qs → (τ x).length = 1 :=
              (applyGround_len_eq_iff hτ).mp hqs_eq
            cases a with
            | zero =>
                exfalso
                simp only [tokAt, Option.some.injEq, Token.var.injEq] at ha
                subst ha
                cases b with
                | zero => omega
                | succ b' =>
                    have hbt' : tokAt qs b' = some (Token.var u) := hbt
                    have hmem := mem_of_tokAt hbt'
                    exact absurd (hunit u hmem) (by omega)
            | succ a' =>
                cases b with
                | zero => omega
                | succ b' =>
                    have ea := tokAt_applyGround_len_eq τ qs a' hunit ha
                    have eb := tokAt_applyGround_len_eq τ qs b' hunit hbt
                    have hshift : ∀ k, tokAt (τ u ++ applyGround τ qs) (k + 2) = tokAt (applyGround τ qs) k := by
                      intro k
                      rw [show k + 2 = (τ u).length + k by omega]
                      exact tokAt_append_right (τ u) (applyGround τ qs) k
                    exact Or.inr (Or.inr (by simp only [applyGround, hshift a', hshift b', ea, eb]))
          · have hu1' : (τ u).length = 1 := by omega
            obtain ⟨c, hc⟩ := eq_singleton_of_len_one hu1'
            have hlen' : (applyGround τ qs).length = qs.length + 1 := by omega
            cases a with
            | zero =>
                simp only [tokAt, Option.some.injEq, Token.var.injEq] at ha
                subst ha
                cases b with
                | zero => omega
                | succ b' =>
                    rcases tokAt_plus_one_at hτ u qs b' hlen' hbt hu1' with e1 | ⟨hgt, e2⟩
                    · exact Or.inl (by simp [applyGround, hc, tokAt, e1])
                    · exact Or.inr (Or.inl ⟨by omega, by simp [applyGround, hc, tokAt, e2]⟩)
            | succ a' =>
                cases b with
                | zero => omega
                | succ b' =>
                    simp only [applyGround, hc, List.singleton_append, tokAt]
                    rcases ih r a' b' hlen' (by omega) (by simp at hb; omega) ha hbt with e1 | ⟨hgt, e2⟩ | e3
                    · exact Or.inl e1
                    · exact Or.inr (Or.inl ⟨by omega, e2⟩)
                    · exact Or.inr (Or.inr e3)

theorem tokAt_map_range {α : Type} (f : Nat → α) : ∀ (n i : Nat),
    i < n → tokAt ((List.range n).map f) i = some (f i) := by
  intro n; induction n with
  | zero => intro _ h; omega
  | succ n ih =>
      intro i hi
      rw [List.range_succ, List.map_append]
      by_cases hin : i < n
      · rw [tokAt_append_left _ _ i (by rw [List.length_map, List.length_range]; exact hin)]
        exact ih i hin
      · have hieq : i = n := by omega
        subst hieq
        have hlen : ((List.range i).map f).length = i := by simp
        have happ := tokAt_append_right ((List.range i).map f) [f i] 0
        rw [hlen, Nat.add_zero] at happ
        simpa [List.map_singleton, tokAt] using happ

theorem allDistSubst_nonErasing {α : Type} (p : Pattern α) (w : List α) (a₀ : α) :
    NonErasing (allDistSubst p w a₀) := by
  intro x
  dsimp [allDistSubst]
  cases (List.zip p w).find? (fun pr => match pr.1 with | Token.var u => u == x | _ => false) with
  | none => intro h; cases h
  | some _ => intro h; cases h

/-- Conjecture 1 holds unconditionally whenever `|p| = |q| + 1` and `p` is constant-free with all-distinct
    variables (unbounded `#var(p)` and `#var(q)` over any alphabet `|α| ≥ 2`). -/
theorem conjecture1_of_all_distinct_p_diff_one {α : Type} [DecidableEq α] (a₀ a₁ : α) (h01 : a₀ ≠ a₁)
    {p q : Pattern α} (hstrict : LangStrict p q) (hd1 : p.length = q.length + 1)
    (hc0 : totalConsts p = 0) (hall : numVars p = p.length) : phi q < phi p := by
  by_cases hreg : IsRegular q
  · exact conjecture1_of_regular a₀ a₁ h01 hreg hstrict
  exfalso
  obtain ⟨r, _, hocc⟩ := exists_repeated_var_of_not_regular hreg
  obtain ⟨a, b, hab, hb, ha, hbt⟩ := tokAt_vars_eq_of_varOcc_ge_two q r hocc
  by_cases hadj : a + 1 = b
  · let f : Nat → α := fun i => if i = b then a₁ else a₀
    let w := (List.range p.length).map f
    have hw_len : w.length = p.length := by simp [w]
    have hw_p : Lang p w :=
      ⟨allDistSubst p w a₀, allDistSubst_nonErasing p w a₀, applyGround_allDistSubst a₀ p w hc0 hall hw_len⟩
    obtain ⟨τ, hτ, hτeq⟩ := hstrict.1 w hw_p
    have hτ_len : (applyGround τ q).length = q.length + 1 := by rw [hτeq, hw_len, hd1]
    rcases repeated_var_tokAt_eq_of_plus_one hτ q r a b hτ_len hab hb ha hbt with e1 | ⟨hgt, _⟩ | e3
    · rw [hτeq] at e1
      have ha_tok := tokAt_map_range f p.length a (by omega)
      have hb_tok := tokAt_map_range f p.length b (by omega)
      rw [ha_tok, hb_tok] at e1
      dsimp [f] at e1
      simp only [show a ≠ b by omega, ite_false, ite_true, Option.some.injEq] at e1
      exact h01 e1
    · omega
    · rw [hτeq, hadj] at e3
      have hb_tok := tokAt_map_range f p.length b (by omega)
      have hb1_tok := tokAt_map_range f p.length (b + 1) (by omega)
      rw [hb_tok, hb1_tok] at e3
      dsimp [f] at e3
      simp only [ite_true, show b + 1 ≠ b by omega, ite_false, Option.some.injEq] at e3
      exact h01 e3.symm
  · have hlt2 : a + 1 < b := by omega
    let f : Nat → α := fun i => if i = a ∨ i = a + 1 then a₀ else a₁
    let w := (List.range p.length).map f
    have hw_len : w.length = p.length := by simp [w]
    have hw_p : Lang p w :=
      ⟨allDistSubst p w a₀, allDistSubst_nonErasing p w a₀, applyGround_allDistSubst a₀ p w hc0 hall hw_len⟩
    obtain ⟨τ, hτ, hτeq⟩ := hstrict.1 w hw_p
    have hτ_len : (applyGround τ q).length = q.length + 1 := by rw [hτeq, hw_len, hd1]
    have ha_tok : tokAt w a = some a₀ := by
      have h1 := tokAt_map_range f p.length a (by omega)
      have hv : f a = a₀ := by dsimp [f]; simp
      exact h1.trans (congrArg some hv)
    have ha1_tok : tokAt w (a + 1) = some a₀ := by
      have h1 := tokAt_map_range f p.length (a + 1) (by omega)
      have hv : f (a + 1) = a₀ := by dsimp [f]; simp
      exact h1.trans (congrArg some hv)
    have hb_tok : tokAt w b = some a₁ := by
      have h1 := tokAt_map_range f p.length b (by omega)
      have hnb : ¬ (b = a ∨ b = a + 1) := by omega
      dsimp [f] at h1; simp only [hnb, ite_false] at h1; exact h1
    have hb1_tok : tokAt w (b + 1) = some a₁ := by
      have h1 := tokAt_map_range f p.length (b + 1) (by omega)
      have hnb : ¬ (b + 1 = a ∨ b + 1 = a + 1) := by omega
      dsimp [f] at h1; simp only [hnb, ite_false] at h1; exact h1
    rcases repeated_var_tokAt_eq_of_plus_one hτ q r a b hτ_len hab hb ha hbt with e1 | ⟨_, e2⟩ | e3
    · rw [hτeq, ha_tok, hb_tok] at e1; cases e1; exact h01 rfl
    · rw [hτeq, ha_tok, hb1_tok] at e2; cases e2; exact h01 rfl
    · rw [hτeq, ha1_tok, hb1_tok] at e3; cases e3; exact h01 rfl

/-! ## Section 16: Refined Single/Repeated-Variable Binary Counting Bounds (`#singleVars(q) ≤ 1`) -/

theorem binChoose_symm : ∀ (n k : Nat), k ≤ n → binChoose n k = binChoose n (n - k)
  | 0, k, hk => by
      have hk0 : k = 0 := by omega
      subst hk0; rfl
  | n + 1, 0, _ => by
      simp [binChoose, Nat.sub_zero]
      exact (binChoose_self_add (n + 1)).symm
  | n + 1, k + 1, hk => by
      simp only [Nat.succ_sub_succ]
      by_cases hkn : k + 1 = n + 1
      · have hkn' : k = n := by omega
        subst hkn'
        rw [Nat.sub_self, binChoose_self_add]; rfl
      · have hkn1 : k ≤ n := by omega
        have hkn2 : k + 1 ≤ n := by omega
        have h1 := binChoose_symm n k hkn1
        have h2 := binChoose_symm n (k + 1) hkn2
        have hrec : binChoose (n + 1) (k + 1) = binChoose n k + binChoose n (k + 1) := rfl
        have hsub1 : n - k = (n - (k + 1)) + 1 := by omega
        have hrec2 : binChoose (n + 1) (n - k) =
            binChoose n (n - (k + 1)) + binChoose n (n - k) := by
          rw [hsub1]; rfl
        rw [hrec, hrec2, h1, h2, Nat.add_comm]

theorem sum_map_range_succ (f : Nat → Nat) :
    ∀ m : Nat, ((List.range (m + 1)).map f).sum = f 0 + ((List.range m).map (fun i => f (i + 1))).sum
  | 0 => by simp
  | m + 1 => by
      have ih := sum_map_range_succ f m
      have h1 : (List.range (m + 1 + 1)).map f = (List.range (m + 1)).map f ++ [f (m + 1)] := by
        rw [List.range_succ, List.map_append, List.map_singleton]
      have h2 : (List.range (m + 1)).map (fun i => f (i + 1)) =
          (List.range m).map (fun i => f (i + 1)) ++ [f (m + 1)] := by
        rw [List.range_succ, List.map_append, List.map_singleton]
      rw [h1, h2, List.sum_append, List.sum_append, List.sum_singleton, ih]
      omega

theorem sum_binChoose_shifted (n : Nat) :
    ∀ m : Nat,
      ((List.range m).map (fun i => binChoose (n + 1) (i + 1))).sum =
      ((List.range m).map (binChoose n)).sum + ((List.range m).map (fun i => binChoose n (i + 1))).sum
  | 0 => by simp
  | m + 1 => by
      have ih := sum_binChoose_shifted n m
      have h1 : (List.range (m + 1)).map (fun i => binChoose (n + 1) (i + 1)) =
          (List.range m).map (fun i => binChoose (n + 1) (i + 1)) ++ [binChoose (n + 1) (m + 1)] := by
        rw [List.range_succ, List.map_append, List.map_singleton]
      have h2 : (List.range (m + 1)).map (binChoose n) =
          (List.range m).map (binChoose n) ++ [binChoose n m] := by
        rw [List.range_succ, List.map_append, List.map_singleton]
      have h3 : (List.range (m + 1)).map (fun i => binChoose n (i + 1)) =
          (List.range m).map (fun i => binChoose n (i + 1)) ++ [binChoose n (m + 1)] := by
        rw [List.range_succ, List.map_append, List.map_singleton]
      rw [h1, h2, h3, List.sum_append, List.sum_append, List.sum_append,
          List.sum_singleton, List.sum_singleton, List.sum_singleton, ih]
      have hrec : binChoose (n + 1) (m + 1) = binChoose n m + binChoose n (m + 1) := rfl
      omega

theorem sum_binChoose : ∀ n : Nat, ((List.range (n + 1)).map (binChoose n)).sum = 2 ^ n
  | 0 => rfl
  | n + 1 => by
      have ih := sum_binChoose n
      rw [sum_map_range_succ (binChoose (n + 1)) (n + 1)]
      rw [sum_binChoose_shifted n (n + 1)]
      have hsplit2 : ((List.range (n + 1)).map (fun i => binChoose n (i + 1))).sum =
          ((List.range n).map (fun i => binChoose n (i + 1))).sum + binChoose n (n + 1) := by
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      have hzero : binChoose n (n + 1) = 0 := binChoose_lt_eq_zero n (n + 1) (Nat.lt_succ_self n)
      have hs := sum_map_range_succ (binChoose n) n
      have h0a : binChoose (n + 1) 0 = 1 := rfl
      have h0b : binChoose n 0 = 1 := by cases n <;> rfl
      rw [Nat.pow_succ]
      omega

theorem sum_range_get_le (f : Nat → Nat) (N : Nat) :
    ∀ {a b c : Nat}, a < b → b < c → c < N →
      f a + f b + f c ≤ ((List.range N).map f).sum := by
  intro a b c hab hbc hcN
  have hgen : ∀ (M : Nat) (l : List Nat), l.Nodup → (∀ x ∈ l, x < M) →
      (l.map f).sum ≤ ((List.range M).map f).sum := by
    intro M
    induction M with
    | zero =>
        intro l _ hl
        cases l with
        | nil => simp
        | cons x _ => exact absurd (hl x (List.mem_cons_self ..)) (Nat.not_lt_zero _)
    | succ M ih =>
        intro l hnd hl
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        by_cases hM : M ∈ l
        · have hnd' := nodup_erase_of_nodup (x := M) hnd
          have hl' : ∀ x ∈ l.erase M, x < M := fun x hx => by
            have hxM := hl x (List.mem_of_mem_erase hx)
            by_cases heq : x = M
            · subst heq; exact absurd hx (not_mem_erase_self_of_nodup hnd)
            · omega
          have hsum_er : (l.map f).sum = f M + ((l.erase M).map f).sum := by
            clear ih hl hl' hnd'
            induction l with
            | nil => cases hM
            | cons x xs ihx =>
                have hnd_x := List.nodup_cons.mp hnd
                simp only [List.erase_cons]
                by_cases hxM : x = M
                · subst hxM; simp
                · have hbx : (x == M) = false := beq_false_of_ne hxM
                  rw [hbx]
                  have hMxs : M ∈ xs := by
                    cases List.mem_cons.mp hM with
                    | inl e => exact absurd e.symm hxM
                    | inr m => exact m
                  have ih' := ihx hnd_x.2 hMxs
                  change f x + (xs.map f).sum = f M + (f x + ((xs.erase M).map f).sum)
                  omega
          have hle_er := ih (l.erase M) hnd' hl'
          omega
        · have hl' : ∀ x ∈ l, x < M := fun x hx => by
            have hxM := hl x hx
            have hne : x ≠ M := fun e => hM (e ▸ hx)
            omega
          have hle := ih l hnd hl'
          omega
  have hnd : ([a, b, c] : List Nat).Nodup :=
    List.nodup_cons.mpr ⟨by simp; omega, List.nodup_cons.mpr ⟨by simp; omega, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩⟩
  have hres := hgen N [a, b, c] hnd (fun x hx => by simp at hx; rcases hx with rfl | rfl | rfl <;> omega)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hres
  omega

theorem two_mul_binChoose_central_lt_pow : ∀ u : Nat, 1 ≤ u →
    2 * binChoose (2 * u - 1) (u - 1) < 2 ^ (2 * u) := by
  intro u hu
  have hsym := binChoose_symm (2 * u - 1) (u - 1) (by omega)
  have hsub_eq : 2 * u - 1 - (u - 1) = u := by omega
  rw [hsub_eq] at hsym
  have hpas : binChoose (2 * u) u = binChoose (2 * u - 1) (u - 1) + binChoose (2 * u - 1) u := by
    obtain ⟨u', rfl⟩ : ∃ u', u = u' + 1 := ⟨u - 1, by omega⟩
    have e1 : 2 * (u' + 1) - 1 = 2 * u' + 1 := by omega
    have e2 : u' + 1 - 1 = u' := by omega
    rw [e1, e2, show 2 * (u' + 1) = (2 * u' + 1) + 1 by omega]
    rfl
  have h2eq : 2 * binChoose (2 * u - 1) (u - 1) = binChoose (2 * u) u := by omega
  have hsum := sum_binChoose (2 * u)
  have h3 := sum_range_get_le (binChoose (2 * u)) (2 * u + 1) (by omega : 0 < u) (by omega : u < 2 * u) (Nat.lt_succ_self _)
  have h0 : binChoose (2 * u) 0 = 1 := by
    obtain ⟨k, hk⟩ : ∃ k, 2 * u = k + 1 := ⟨2 * u - 1, by omega⟩
    rw [hk]; rfl
  have hn : binChoose (2 * u) (2 * u) = 1 := binChoose_self_add (2 * u)
  omega

theorem two_mul_binChoose_le_lt_four_pow {u r : Nat} (hu : 1 ≤ u) (hru : r < u) :
    2 * binChoose (u + r) r < 2 ^ (2 * u) := by
  have h1 : binChoose (u + r) r = binChoose (u + r) u := by
    have hsym := binChoose_symm (u + r) r (by omega)
    rw [show u + r - r = u by omega] at hsym
    exact hsym
  have h2 := binChoose_mono_left u (n₁ := u + r) (n₂ := 2 * u - 1) (by omega)
  have h3 := binChoose_symm (2 * u - 1) (u - 1) (by omega)
  rw [show 2 * u - 1 - (u - 1) = u by omega] at h3
  have hlt := two_mul_binChoose_central_lt_pow u hu
  omega

def repVars {α : Type} (q : Pattern α) : List Nat :=
  (vars q).filter (fun v => decide (2 ≤ varOcc v q))

theorem repVars_nodup {α : Type} (q : Pattern α) : (repVars q).Nodup :=
  nodup_filter _ (vars_nodup q)

theorem mem_repVars_iff {α : Type} {q : Pattern α} {v : Nat} :
    v ∈ repVars q ↔ Token.var v ∈ q ∧ 2 ≤ varOcc v q := by
  simp only [repVars, List.mem_filter, mem_vars_iff, decide_eq_true_eq]

theorem length_singleVars_add_repVars {α : Type} (q : Pattern α) :
    (singleVars q).length + (repVars q).length = numVars q := by
  unfold singleVars repVars numVars
  have hpart : ∀ (l : List Nat), (∀ v ∈ l, 1 ≤ varOcc v q) →
      (l.filter (fun u => varOcc u q == 1)).length +
      (l.filter (fun v => decide (2 ≤ varOcc v q))).length = l.length := by
    intro l hl
    induction l with
    | nil => rfl
    | cons x xs ih =>
        have hx := hl x (List.mem_cons_self ..)
        have ih' := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
        simp only [List.filter_cons, List.length_cons]
        by_cases hx1 : varOcc x q = 1
        · have hx2 : ¬ 2 ≤ varOcc x q := by omega
          simp [hx1]; omega
        · have hx2 : 2 ≤ varOcc x q := by omega
          simp [hx1, hx2]; omega
  exact hpart (vars q) (fun v hv => one_le_varOcc_of_mem (mem_vars_iff.mp hv))

theorem singleVars_disjoint_repVars {α : Type} {q : Pattern α} {v : Nat} :
    v ∈ singleVars q → v ∉ repVars q := by
  intro hs hr
  have h1 := (mem_singleVars_iff.mp hs).2
  have h2 := (mem_repVars_iff.mp hr).2
  omega

theorem list_sum_map_lookup_add_one {β : Type} (l : List β) (g : β → Nat) :
    (l.map (fun x => g x + 1)).sum = (l.map g).sum + l.length := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega

theorem compsExact_mem_spec : ∀ (m s : Nat) {l : List Nat},
    l ∈ compsExact m s → l.length = m ∧ l.sum = s
  | 0, 0, l, h => by simp [compsExact] at h; subst h; simp
  | 0, _ + 1, _, h => by simp [compsExact] at h
  | m + 1, s, l, h => by
      simp only [compsExact, List.mem_flatMap, List.mem_range, List.mem_map] at h
      obtain ⟨a, ha, rest, hrest, rfl⟩ := h
      have ih := compsExact_mem_spec m (s - a) hrest
      simp [ih.1, ih.2]; omega

def lookupExact (pairs : List (Nat × Nat)) (v : Nat) : Nat :=
  match pairs.find? (fun p => p.1 == v) with
  | some p => p.2
  | none => 0

theorem lookupExact_zip_mem :
    ∀ (vs ts : List Nat), vs.Nodup → ts.length = vs.length →
      (vs.map (fun v => lookupExact (vs.zip ts) v)).sum = ts.sum ∧
      (∀ (occ : Nat → Nat),
        (vs.map (fun v => occ v * lookupExact (vs.zip ts) v)).sum =
        ((vs.zip ts).map (fun pr => occ pr.1 * pr.2)).sum) ∧
      (∀ (f : Nat → Nat), ts = vs.map f → ∀ v ∈ vs, lookupExact (vs.zip ts) v = f v)
  | [], [], _, _ => by simp [lookupExact]
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | a :: as, t :: ts', hnd, hlen => by
      have hnd' := List.nodup_cons.mp hnd
      have ih := lookupExact_zip_mem as ts' hnd'.2 (by simp at hlen; omega)
      have heq_map : as.map (fun v => lookupExact ((a :: as).zip (t :: ts')) v) =
          as.map (fun v => lookupExact (as.zip ts') v) := by
        apply List.map_congr_left
        intro v hv
        have hva : a ≠ v := fun h => hnd'.1 (h ▸ hv)
        have hba : (a == v) = false := beq_false_of_ne hva
        simp [lookupExact, List.zip_cons_cons, hba]
      have hhead : lookupExact ((a, t) :: as.zip ts') a = t := by simp [lookupExact]
      have heq_occ : ∀ occ : Nat → Nat,
          as.map (fun v => occ v * lookupExact ((a, t) :: as.zip ts') v) =
          as.map (fun v => occ v * lookupExact (as.zip ts') v) := by
        intro occ
        apply List.map_congr_left
        intro v hv
        have hva : a ≠ v := fun h => hnd'.1 (h ▸ hv)
        have hba : (a == v) = false := beq_false_of_ne hva
        simp [lookupExact, hba]
      refine ⟨?_, ?_, ?_⟩
      · simp only [List.map_cons, List.sum_cons]
        rw [List.zip_cons_cons, hhead, ← List.zip_cons_cons, heq_map, ih.1]
      · intro occ
        simp only [List.map_cons, List.sum_cons, List.zip_cons_cons]
        rw [hhead, heq_occ occ, ih.2.1 occ]
      · intro f hts v hv
        simp only [List.map_cons] at hts
        have ht0 : t = f a := (List.cons.inj hts).1
        have hts0 : ts' = as.map f := (List.cons.inj hts).2
        cases List.mem_cons.mp hv with
        | inl hva => subst hva; rw [List.zip_cons_cons, hhead, ht0]
        | inr hvas =>
            have hva : a ≠ v := fun h => hnd'.1 (h ▸ hvas)
            have hba : (a == v) = false := beq_false_of_ne hva
            simpa [lookupExact, List.zip_cons_cons, hba] using ih.2.2 f hts0 v hvas

theorem two_mul_sum_le_sum_occ {α : Type} (q : Pattern α) :
    ∀ (vs ts : List Nat), (∀ v ∈ vs, 2 ≤ varOcc v q) → ts.length = vs.length →
      2 * ts.sum ≤ ((vs.zip ts).map (fun pr => varOcc pr.1 q * pr.2)).sum
  | [], [], _, _ => by simp
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | a :: as, t :: ts', hocc, hlen => by
      have ha := hocc a (List.mem_cons_self ..)
      have ih := two_mul_sum_le_sum_occ q as ts' (fun v hv => hocc v (List.mem_cons_of_mem _ hv))
        (by simp at hlen; omega)
      simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]
      have hmul : 2 * t ≤ varOcc a q * t := Nat.mul_le_mul_right t ha
      omega

theorem zip_map_occ_eq {α : Type} (q : Pattern α) (τ : GroundSubst α) :
    ∀ qs : List Nat,
      (qs.zip (qs.map (fun v => (τ v).length - 1))).map (fun pr => varOcc pr.1 q * pr.2) =
      qs.map (fun v => varOcc v q * ((τ v).length - 1))
  | [] => rfl
  | a :: as => by
      simp only [List.map_cons, List.zip_cons_cons]
      exact congrArg (varOcc a q * ((τ a).length - 1) :: ·) (zip_map_occ_eq q τ as)

theorem mem_eq_zero_of_sum_eq_zero : ∀ l : List Nat, l.sum = 0 → ∀ x ∈ l, x = 0
  | [], _, _, hx => by cases hx
  | a :: as, hsum, x, hx => by
      simp only [List.sum_cons] at hsum
      cases List.mem_cons.mp hx with
      | inl h => subst h; omega
      | inr h => exact mem_eq_zero_of_sum_eq_zero as (by omega) x h

theorem boolWords_card_le_qSingleRepBound {α : Type} [DecidableEq α] (a₀ a₁ : α) (h01 : a₀ ≠ a₁)
    {p q : Pattern α} (hsub : LangSub p q) (hnot : ¬ IsRegular q) (_hd : 1 ≤ p.length - q.length) :
    (singleVars q = [] →
      2 ^ numVars p ≤ ((List.range ((p.length - q.length) / 2)).map (fun i =>
        let tr := i + 1
        binChoose (tr + (numVars q - 1)) (numVars q - 1) * 2 ^ (numVars q + tr))).sum) ∧
    ((singleVars q).length = 1 → 2 ≤ numVars q →
      2 ^ numVars p ≤ ((List.range ((p.length - q.length) / 2 + 1)).map (fun tr =>
        binChoose (tr + (numVars q - 2)) (numVars q - 2) * 2 ^ (numVars q + (p.length - q.length) - tr))).sum) := by
  have hlen_le := length_le_of_langSub a₀ hsub
  let d := p.length - q.length
  let vpWords := (allBoolSubsts (vars p) a₀ a₁).map (fun σ => applyGround σ p)
  have hvp_nd : vpWords.Nodup := allBoolWords_nodup a₀ a₁ h01 p
  have hvp_len : vpWords.length = 2 ^ numVars p := by
    dsimp [vpWords, numVars]; rw [List.length_map, allBoolSubsts_length]
  have hwords_cov : ∀ (qs : List Nat) (lenFn : Nat → Nat) (τ : GroundSubst α) (σp : GroundSubst α),
      (∀ v, Token.var v ∈ q → v ∈ qs) →
      (∀ v ∈ qs, Token.var v ∈ q) →
      σp ∈ allBoolSubsts (vars p) a₀ a₁ →
      (∀ v, Token.var v ∈ q → (τ v).length = lenFn v) →
      applyGround τ q = applyGround σp p →
      applyGround σp p ∈
        (choicesSubsts qs (fun v => posStrings p a₀ a₁ (firstOffset lenFn q 0 v) (lenFn v)) a₀).map
          (fun σ => applyGround σ q) := by
    intro qs lenFn τ σp hqs_mem hqs_sub hσp hτlen hτeq
    have hσp1 := allBoolSubsts_unit (vars p) a₀ a₁ σp hσp
    have hσp_v := allBoolSubsts_only_vals (vars p) a₀ a₁ σp hσp
    have hw_char : ∀ k c, tokAt (applyGround σp p) k = some c → c ∈ charChoices p a₀ a₁ k :=
      fun k c hc => tokAt_applyGround_unit_mem a₀ a₁ hσp1 hσp_v p k c hc
    have hch_mem : ∀ v ∈ qs, τ v ∈ posStrings p a₀ a₁ (firstOffset lenFn q 0 v) (lenFn v) := by
      intro v hv
      have hvq : Token.var v ∈ q := hqs_sub v hv
      obtain ⟨htake, hbound⟩ := drop_take_firstOffset τ lenFn q [] [] v hτlen hvq
      simp only [List.nil_append, List.append_nil, List.length_nil] at htake hbound
      have hbound_w : firstOffset lenFn q 0 v + lenFn v ≤ (applyGround σp p).length := by
        rw [← hτeq]; exact hbound
      have hmem_s := slice_mem_posStrings p a₀ a₁ (applyGround σp p) hw_char (lenFn v)
        (firstOffset lenFn q 0 v) hbound_w
      rw [← hτeq, htake] at hmem_s
      exact hmem_s
    obtain ⟨σ, hσ_mem, hσ_eq⟩ := mem_choicesSubsts_of_agree (a₀ := a₀) hch_mem
    refine List.mem_map.mpr ⟨σ, hσ_mem, ?_⟩
    rw [← hτeq]
    apply applyGround_congr
    intro v hv_q
    exact hσ_eq v (hqs_mem v hv_q)
  constructor
  · intro hs0
    let qs := vars q
    have hqs_nd : qs.Nodup := vars_nodup q
    have hqs_mem : ∀ v, Token.var v ∈ q → v ∈ qs := fun v hv => mem_vars_iff.mpr hv
    have hqs_sub : ∀ v ∈ qs, Token.var v ∈ q := fun v hv => mem_vars_iff.mp hv
    have hocc2 : ∀ v ∈ qs, 2 ≤ varOcc v q := by
      intro v hv
      have h1 := one_le_varOcc_of_mem (hqs_sub v hv)
      apply Classical.byContradiction
      intro hlt
      have hv1 : varOcc v q = 1 := by omega
      have hvs : v ∈ singleVars q := mem_singleVars_iff.mpr ⟨hqs_sub v hv, hv1⟩
      rw [hs0] at hvs; cases hvs
    have hqs_pos : 1 ≤ qs.length := by
      obtain ⟨r, hr, _⟩ := exists_repeated_var_of_not_regular hnot
      change r ∈ qs at hr
      cases hq' : qs with
      | nil => rw [hq'] at hr; cases hr
      | cons _ _ => simp
    let m := qs.length - 1
    have hm_eq : qs.length = m + 1 := by dsimp [m]; omega
    let wordsFor0 : List Nat → List (List α) := fun ts =>
      let lenFn : Nat → Nat := fun v => lookupExact (qs.zip ts) v + 1
      (choicesSubsts qs (fun v => posStrings p a₀ a₁ (firstOffset lenFn q 0 v) (lenFn v)) a₀).map
        (fun σ => applyGround σ q)
    let candForTr0 : Nat → List (List α) := fun i =>
      (compsExact (m + 1) (i + 1)).flatMap wordsFor0
    let allCand0 := (List.range (d / 2)).flatMap candForTr0
    have hwords0_len : ∀ tr ts, ts.length = qs.length → ts.sum = tr →
        (wordsFor0 ts).length ≤ 2 ^ (numVars q + tr) := by
      intro tr ts hlen_ts hsum_ts
      dsimp [wordsFor0]; rw [List.length_map]
      let lenFn : Nat → Nat := fun v => lookupExact (qs.zip ts) v + 1
      have hch : ∀ v ∈ qs, (posStrings p a₀ a₁ (firstOffset lenFn q 0 v) (lenFn v)).length ≤ 2 ^ lenFn v :=
        fun v _ => posStrings_length_le p a₀ a₁ (lenFn v) (firstOffset lenFn q 0 v)
      have hcs := choicesSubsts_length_pow_le qs
        (fun v => posStrings p a₀ a₁ (firstOffset lenFn q 0 v) (lenFn v)) a₀ lenFn hch
      have hsum_lf : (qs.map lenFn).sum = ts.sum + qs.length := by
        dsimp [lenFn]
        rw [list_sum_map_lookup_add_one qs (fun v => lookupExact (qs.zip ts) v)]
        rw [(lookupExact_zip_mem qs ts hqs_nd hlen_ts).1]
      have hnv_eq : numVars q + tr = (qs.map lenFn).sum := by
        unfold numVars; change qs.length + tr = (qs.map lenFn).sum; omega
      rw [← hnv_eq] at hcs
      exact hcs
    have hsub0 : ∀ w ∈ vpWords, w ∈ allCand0 := by
      intro w hw
      obtain ⟨σp, hσp, rfl⟩ := List.mem_map.mp hw
      have hσp_ne := allBoolSubsts_nonErasing (vars p) a₀ a₁ σp hσp
      have hσp1 := allBoolSubsts_unit (vars p) a₀ a₁ σp hσp
      obtain ⟨τ, hτ, hτeq⟩ := hsub (applyGround σp p) ⟨σp, hσp_ne, rfl⟩
      have hw_len : (applyGround τ q).length = q.length + d := by
        rw [hτeq, length_applyGround_unit hσp1 p]; dsimp [d]; omega
      have hex_sum := applyGround_excess_sum τ hτ q qs hqs_nd hqs_mem
      have hsum_occ : (qs.map (fun v => varOcc v q * ((τ v).length - 1))).sum = d := by omega
      let ts := qs.map (fun v => (τ v).length - 1)
      have hts_len : ts.length = qs.length := by simp [ts]
      have h2_le_d : 2 * ts.sum ≤ d := by
        have h1 := two_mul_sum_le_sum_occ q qs ts hocc2 hts_len
        have hmap_occ := zip_map_occ_eq q τ qs
        change (qs.zip ts).map (fun pr => varOcc pr.1 q * pr.2) =
            qs.map (fun v => varOcc v q * ((τ v).length - 1)) at hmap_occ
        rw [hmap_occ, hsum_occ] at h1
        exact h1
      have hts_pos : 1 ≤ ts.sum := by
        apply Classical.byContradiction
        intro hlt
        have hsum0 : ts.sum = 0 := by omega
        have hall0 : ∀ v ∈ qs, (τ v).length - 1 = 0 := fun v hv =>
          mem_eq_zero_of_sum_eq_zero ts hsum0 _ (List.mem_map.mpr ⟨v, hv, rfl⟩)
        have hmap_z : qs.map (fun v => varOcc v q * ((τ v).length - 1)) = qs.map (fun _ => 0) :=
          List.map_congr_left (fun v hv => by rw [hall0 v hv, Nat.mul_zero])
        have hsum_z : (qs.map (fun _ => 0)).sum = 0 := by
          clear hlt h2_le_d hsum_occ hmap_z hall0; induction qs with | nil => rfl | cons _ _ ih => simp [ih]
        rw [hmap_z, hsum_z] at hsum_occ
        omega
      let tr := ts.sum
      have hi_lt : tr - 1 < d / 2 := by
        have htr_div : tr ≤ d / 2 := (Nat.le_div_iff_mul_le (by omega : 0 < 2)).mpr (by omega)
        omega
      simp only [allCand0, List.mem_flatMap, List.mem_range]
      refine ⟨tr - 1, hi_lt, ?_⟩
      dsimp [candForTr0]
      rw [show tr - 1 + 1 = tr by omega]
      refine List.mem_flatMap.mpr ⟨ts, mem_compsExact (m + 1) tr ts (by omega) rfl, ?_⟩
      dsimp [wordsFor0]
      apply hwords_cov qs (fun v => lookupExact (qs.zip ts) v + 1) τ σp hqs_mem hqs_sub hσp _ hτeq
      intro v hv
      have htv := len_pos_of_ne_nil (hτ v)
      have hlk := (lookupExact_zip_mem qs ts hqs_nd hts_len).2.2 (fun x => (τ x).length - 1) rfl v (hqs_mem v hv)
      change (τ v).length = lookupExact (qs.zip ts) v + 1
      rw [hlk]; omega
    have hle := nodup_length_le_of_subset hvp_nd hsub0
    have hall_len : allCand0.length ≤ ((List.range (d / 2)).map (fun i =>
        let tr := i + 1
        binChoose (tr + (numVars q - 1)) (numVars q - 1) * 2 ^ (numVars q + tr))).sum := by
      dsimp [allCand0]; rw [List.length_flatMap]
      clear hle hsub0 hvp_nd hvp_len
      induction (List.range (d / 2)) with
      | nil => simp
      | cons i is ih =>
          simp only [List.map_cons, List.sum_cons]
          have hci : (candForTr0 i).length ≤
              binChoose (i + 1 + (numVars q - 1)) (numVars q - 1) * 2 ^ (numVars q + (i + 1)) := by
            dsimp [candForTr0]; rw [List.length_flatMap]
            have hbound_ts := sum_map_const_le (compsExact (m + 1) (i + 1)) (2 ^ (numVars q + (i + 1)))
              (fun ts => (wordsFor0 ts).length)
              (fun ts hts => by
                have hsp := compsExact_mem_spec (m + 1) (i + 1) hts
                exact hwords0_len (i + 1) ts (by omega) hsp.2)
            have hcl := compsExact_length m (i + 1)
            have hm_nv : m = numVars q - 1 := rfl
            rw [hcl, hm_nv] at hbound_ts
            exact hbound_ts
          omega
    rw [hvp_len] at hle
    exact Nat.le_trans hle hall_len
  · intro hs1 hvq2
    obtain ⟨u₀, hsq⟩ : ∃ u₀, singleVars q = [u₀] := by
      cases hs : singleVars q with
      | nil => rw [hs] at hs1; simp at hs1
      | cons u₀ rest =>
          rw [hs] at hs1; simp at hs1
          cases rest with | nil => exact ⟨u₀, rfl⟩ | cons _ _ => simp at hs1
    have hu0_mem : u₀ ∈ singleVars q := by rw [hsq]; exact List.mem_cons_self ..
    have hu0_q : Token.var u₀ ∈ q := (mem_singleVars_iff.mp hu0_mem).1
    have hu0_occ : varOcc u₀ q = 1 := (mem_singleVars_iff.mp hu0_mem).2
    let vs := repVars q
    have hvs_nd : vs.Nodup := repVars_nodup q
    have hvs_len : vs.length = numVars q - 1 := by
      have hp := length_singleVars_add_repVars q
      rw [hs1] at hp; change 1 + vs.length = numVars q at hp; omega
    have hu0_not_vs : u₀ ∉ vs := singleVars_disjoint_repVars hu0_mem
    let qs := u₀ :: vs
    have hqs_nd : qs.Nodup := List.nodup_cons.mpr ⟨hu0_not_vs, hvs_nd⟩
    have hqs_len : qs.length = numVars q := by simp [qs, hvs_len]; omega
    have hqs_mem : ∀ v, Token.var v ∈ q → v ∈ qs := by
      intro v hv
      by_cases hv1 : varOcc v q = 1
      · have hvs' : v ∈ singleVars q := mem_singleVars_iff.mpr ⟨hv, hv1⟩
        rw [hsq] at hvs'; simp at hvs'; rw [hvs']; exact List.mem_cons_self ..
      · have h1 := one_le_varOcc_of_mem hv
        exact List.mem_cons_of_mem _ (mem_repVars_iff.mpr ⟨hv, by omega⟩)
    have hqs_sub : ∀ v ∈ qs, Token.var v ∈ q := fun v hv => by
      cases List.mem_cons.mp hv with
      | inl h => subst h; exact hu0_q
      | inr h => exact (mem_repVars_iff.mp h).1
    have hocc2 : ∀ v ∈ vs, 2 ≤ varOcc v q := fun v hv => (mem_repVars_iff.mp hv).2
    let m := numVars q - 2
    have hm_eq : vs.length = m + 1 := by dsimp [m]; omega
    let lenFnFor : List Nat → Nat → Nat := fun ts v =>
      if v = u₀ then (d - (vs.map (fun x => varOcc x q * lookupExact (vs.zip ts) x)).sum) + 1
      else lookupExact (vs.zip ts) v + 1
    let wordsFor1 : List Nat → List (List α) := fun ts =>
      (choicesSubsts qs (fun v => posStrings p a₀ a₁ (firstOffset (lenFnFor ts) q 0 v) (lenFnFor ts v)) a₀).map
        (fun σ => applyGround σ q)
    let candForTr1 : Nat → List (List α) := fun tr =>
      (compsExact (m + 1) tr).flatMap wordsFor1
    let allCand1 := (List.range (d / 2 + 1)).flatMap candForTr1
    have hwords1_len : ∀ tr ts, ts.length = vs.length → ts.sum = tr → 2 * tr ≤ d →
        (wordsFor1 ts).length ≤ 2 ^ (numVars q + d - tr) := by
      intro tr ts hlen_ts hsum_ts h2d
      dsimp [wordsFor1]; rw [List.length_map]
      have hch : ∀ v ∈ qs, (posStrings p a₀ a₁ (firstOffset (lenFnFor ts) q 0 v) (lenFnFor ts v)).length ≤
          2 ^ lenFnFor ts v :=
        fun v _ => posStrings_length_le p a₀ a₁ (lenFnFor ts v) (firstOffset (lenFnFor ts) q 0 v)
      have hcs := choicesSubsts_length_pow_le qs
        (fun v => posStrings p a₀ a₁ (firstOffset (lenFnFor ts) q 0 v) (lenFnFor ts v)) a₀ (lenFnFor ts) hch
      have h2tr : 2 * tr ≤ (vs.map (fun x => varOcc x q * lookupExact (vs.zip ts) x)).sum := by
        rw [(lookupExact_zip_mem vs ts hvs_nd hlen_ts).2.1 (fun x => varOcc x q)]
        rw [← hsum_ts]
        exact two_mul_sum_le_sum_occ q vs ts hocc2 hlen_ts
      have hsum_map : (qs.map (lenFnFor ts)).sum =
          (d - (vs.map (fun x => varOcc x q * lookupExact (vs.zip ts) x)).sum + 1) +
          (ts.sum + vs.length) := by
        have hhead : lenFnFor ts u₀ =
            (d - (vs.map (fun x => varOcc x q * lookupExact (vs.zip ts) x)).sum) + 1 := by
          simp [lenFnFor]
        have htail : vs.map (lenFnFor ts) = vs.map (fun v => lookupExact (vs.zip ts) v + 1) := by
          apply List.map_congr_left
          intro v hv
          have hvu : v ≠ u₀ := fun e => hu0_not_vs (e ▸ hv)
          simp [lenFnFor, hvu]
        simp only [qs, List.map_cons, List.sum_cons, hhead, htail]
        rw [list_sum_map_lookup_add_one vs (fun v => lookupExact (vs.zip ts) v)]
        rw [(lookupExact_zip_mem vs ts hvs_nd hlen_ts).1]
      have hle_exp : (qs.map (lenFnFor ts)).sum ≤ numVars q + d - tr := by
        omega
      exact Nat.le_trans hcs (Nat.pow_le_pow_right (by omega : 0 < 2) hle_exp)
    have hsub1 : ∀ w ∈ vpWords, w ∈ allCand1 := by
      intro w hw
      obtain ⟨σp, hσp, rfl⟩ := List.mem_map.mp hw
      have hσp_ne := allBoolSubsts_nonErasing (vars p) a₀ a₁ σp hσp
      have hσp1 := allBoolSubsts_unit (vars p) a₀ a₁ σp hσp
      obtain ⟨τ, hτ, hτeq⟩ := hsub (applyGround σp p) ⟨σp, hσp_ne, rfl⟩
      have hw_len : (applyGround τ q).length = q.length + d := by
        rw [hτeq, length_applyGround_unit hσp1 p]; dsimp [d]; omega
      have hex_sum := applyGround_excess_sum τ hτ q qs hqs_nd hqs_mem
      have hsum_qs : (qs.map (fun v => varOcc v q * ((τ v).length - 1))).sum =
          ((τ u₀).length - 1) + (vs.map (fun v => varOcc v q * ((τ v).length - 1))).sum := by
        simp [qs, hu0_occ]
      let ts := vs.map (fun v => (τ v).length - 1)
      have hts_len : ts.length = vs.length := by simp [ts]
      have h2_le_d : 2 * ts.sum ≤ d := by
        have h1 := two_mul_sum_le_sum_occ q vs ts hocc2 hts_len
        have hmap_occ := zip_map_occ_eq q τ vs
        change (vs.zip ts).map (fun pr => varOcc pr.1 q * pr.2) =
            vs.map (fun v => varOcc v q * ((τ v).length - 1)) at hmap_occ
        rw [hmap_occ] at h1
        omega
      let tr := ts.sum
      have htr_div : tr ≤ d / 2 := (Nat.le_div_iff_mul_le (by omega : 0 < 2)).mpr (by omega)
      simp only [allCand1, List.mem_flatMap, List.mem_range]
      refine ⟨tr, by omega, ?_⟩
      dsimp [candForTr1]
      refine List.mem_flatMap.mpr ⟨ts, mem_compsExact (m + 1) tr ts (by omega) rfl, ?_⟩
      dsimp [wordsFor1]
      apply hwords_cov qs (lenFnFor ts) τ σp hqs_mem hqs_sub hσp _ hτeq
      intro v hv
      have htv := len_pos_of_ne_nil (hτ v)
      have hmem_v := hqs_mem v hv
      cases List.mem_cons.mp hmem_v with
      | inl hvu =>
          subst hvu
          simp only [lenFnFor, ite_true]
          have hocc_map : vs.map (fun x => varOcc x q * lookupExact (vs.zip ts) x) =
              vs.map (fun x => varOcc x q * ((τ x).length - 1)) := by
            apply List.map_congr_left
            intro x hx
            have hlk := (lookupExact_zip_mem vs ts hvs_nd hts_len).2.2 (fun y => (τ y).length - 1) rfl x hx
            rw [hlk]
          rw [hocc_map]
          omega
      | inr hvs_m =>
          have hvu : v ≠ u₀ := fun e => hu0_not_vs (e ▸ hvs_m)
          simp only [lenFnFor, hvu, ite_false]
          have hlk := (lookupExact_zip_mem vs ts hvs_nd hts_len).2.2 (fun x => (τ x).length - 1) rfl v hvs_m
          rw [hlk]; omega
    have hle := nodup_length_le_of_subset hvp_nd hsub1
    have hall_len : allCand1.length ≤ ((List.range (d / 2 + 1)).map (fun tr =>
        binChoose (tr + (numVars q - 2)) (numVars q - 2) * 2 ^ (numVars q + d - tr))).sum := by
      dsimp [allCand1]; rw [List.length_flatMap]
      clear hle hsub1 hvp_nd hvp_len
      apply sum_map_le
      intro tr htr
      have htr_lt : tr < d / 2 + 1 := List.mem_range.mp htr
      have h2d : 2 * tr ≤ d := by omega
      dsimp [candForTr1]; rw [List.length_flatMap]
      have hbound_ts := sum_map_const_le (compsExact (m + 1) tr) (2 ^ (numVars q + d - tr))
        (fun ts => (wordsFor1 ts).length)
        (fun ts hts => by
          have hsp := compsExact_mem_spec (m + 1) tr hts
          exact hwords1_len tr ts (by omega) hsp.2 h2d)
      have hcl := compsExact_length m tr
      have hm_nv : m = numVars q - 2 := rfl
      rw [hcl, hm_nv] at hbound_ts
      exact hbound_ts
    rw [hvp_len] at hle
    exact Nat.le_trans hle hall_len


theorem two_mul_binChoose_add_six_lt_pow_three : ∀ u : Nat, 2 ≤ u →
    2 * binChoose (u + 6) 6 < 2 ^ (3 * u)
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => by decide
  | u + 3, _ => by
      have ih := two_mul_binChoose_add_six_lt_pow_three (u + 2) (by omega)
      have habs := (binChoose_absorp (u + 8) 6).2 (by omega)
      rw [show u + 8 + 1 - 6 = (u + 2) + 1 by omega,
          show u + 8 + 1 = (u + 3) + 6 by omega,
          show u + 8 = (u + 2) + 6 by omega] at habs
      have hmul : (u + 3) * (2 * binChoose ((u + 3) + 6) 6) =
          (u + 9) * (2 * binChoose ((u + 2) + 6) 6) := by
        calc (u + 3) * (2 * binChoose ((u + 3) + 6) 6)
            = 2 * (((u + 2) + 1) * binChoose ((u + 3) + 6) 6) := by ac_rfl
          _ = 2 * (((u + 2) + 6 + 1) * binChoose ((u + 2) + 6) 6) := by rw [habs]
          _ = (u + 9) * (2 * binChoose ((u + 2) + 6) 6) := by
              rw [show (u + 2) + 6 + 1 = u + 9 by omega]; ac_rfl
      have hle_c : u + 9 ≤ 8 * (u + 3) := by omega
      have h1 := Nat.mul_lt_mul_of_pos_left ih (by omega : 0 < u + 9)
      have h2 := Nat.mul_le_mul_right (2 ^ (3 * (u + 2))) hle_c
      have hpow : 8 * 2 ^ (3 * (u + 2)) = 2 ^ (3 * (u + 3)) := by
        rw [show 3 * (u + 3) = 3 * (u + 2) + 3 by omega, Nat.pow_add, show 2 ^ 3 = 8 by decide, Nat.mul_comm]
      have htot : (u + 3) * (2 * binChoose ((u + 3) + 6) 6) < (u + 3) * 2 ^ (3 * (u + 3)) := by
        calc (u + 3) * (2 * binChoose ((u + 3) + 6) 6) = _ := hmul
          _ < (u + 9) * 2 ^ (3 * (u + 2)) := h1
          _ ≤ 8 * (u + 3) * 2 ^ (3 * (u + 2)) := h2
          _ = (u + 3) * (8 * 2 ^ (3 * (u + 2))) := by ac_rfl
          _ = (u + 3) * 2 ^ (3 * (u + 3)) := by rw [hpow]
      exact Nat.lt_of_mul_lt_mul_left htot

/-- Complete `s = 0` (`singleVars q = []`) theorem up to `#var(q) ≤ 7` over any `|α| ≥ 2`. -/
theorem conjecture1_of_no_singleVars_numVars_q_le_seven {α : Type} [DecidableEq α] (a₀ a₁ : α) (h01 : a₀ ≠ a₁)
    {p q : Pattern α} (_hp : p ≠ []) (_hq : q ≠ []) (hs0 : singleVars q = []) (hvq7 : numVars q ≤ 7)
    (hstrict : LangStrict p q) : phi q < phi p := by
  have hlen := length_le_of_langSub a₀ hstrict.1
  by_cases hlen_eq : p.length = q.length
  · exact (conjecture1_of_equal_length a₀ a₁ h01 hlen_eq hstrict).2
  by_cases hreg : IsRegular q
  · exact conjecture1_of_regular a₀ a₁ h01 hreg hstrict
  by_cases hphi : phi q < phi p
  · exact hphi
  exfalso
  have hd_pos : 1 ≤ p.length - q.length := by omega
  have hvq_pos := numVars_pos_of_langStrict a₀ a₁ h01 hstrict
  have hnv_p_le := numVars_le_length p
  have hnv_q_le := numVars_le_length q
  have hdiff_vp : numVars q + 2 * (p.length - q.length) ≤ numVars p := by
    unfold phi at hphi; omega
  have h2d_le : 2 ^ (numVars q + 2 * (p.length - q.length)) ≤ 2 ^ numVars p :=
    Nat.pow_le_pow_right (by omega : 0 < 2) hdiff_vp
  by_cases hd1 : p.length - q.length = 1
  · exact absurd (conjecture1_of_singleVars_le_two_diff_one a₀ a₁ h01 hstrict (by omega) hreg (by rw [hs0]; simp)) hphi
  let d := p.length - q.length
  let k := numVars q
  have hcb := (boolWords_card_le_qSingleRepBound a₀ a₁ h01 hstrict.1 hreg hd_pos).1 hs0
  have hd2 : 2 ≤ d := by dsimp [d]; omega
  let u := d / 2
  have hu1 : 1 ≤ u := by dsimp [u]; omega
  by_cases hu_eq1 : u = 1
  · have hrange : List.range (d / 2) = [0] := by change List.range u = [0]; rw [hu_eq1]; rfl
    rw [hrange] at hcb
    simp only [List.map_singleton, List.sum_singleton, Nat.zero_add] at hcb
    have hk_eq : binChoose (1 + (k - 1)) (k - 1) = k := by
      have h1 : 1 + (k - 1) = k := by omega
      rw [h1, binChoose_symm k (k - 1) (by omega), show k - (k - 1) = 1 by omega]
      clear hcb hrange hu_eq1 hu1 hd2 h2d_le hdiff_vp hnv_q_le hnv_p_le hd1 hphi
      have : ∀ n : Nat, binChoose n 1 = n := fun n => by
        induction n with | zero => rfl | succ n ihn => simp [binChoose, ihn]; omega
      exact this k
    rw [hk_eq] at hcb
    have hpow4 : 2 ^ (k + 4) ≤ 2 ^ numVars p :=
      Nat.le_trans (Nat.pow_le_pow_right (by omega : 0 < 2) (by dsimp [k, d]; omega)) h2d_le
    have hpow_cmp : k * 2 ^ (k + 1) < 2 ^ (k + 4) := by
      calc k * 2 ^ (k + 1) < 8 * 2 ^ (k + 1) := Nat.mul_lt_mul_of_pos_right (by omega : k < 8) (Nat.pow_pos (by omega))
        _ = 2 ^ 3 * 2 ^ (k + 1) := by rw [show (8 : Nat) = 2 ^ 3 by decide]
        _ = 2 ^ (k + 4) := by rw [← Nat.pow_add, show 3 + (k + 1) = k + 4 by omega]
    exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans hpow4 hcb) hpow_cmp) (Nat.lt_irrefl _)
  · have hu2 : 2 ≤ u := by omega
    have hbin_le : ∀ i ∈ List.range (d / 2),
        binChoose (i + 1 + (k - 1)) (k - 1) ≤ binChoose (u + 6) 6 := fun i hi => by
      have hi_lt : i < u := List.mem_range.mp hi
      have h1 := binChoose_mono_left (k - 1) (n₁ := i + 1 + (k - 1)) (n₂ := u + (k - 1)) (by omega)
      have hsym1 := binChoose_symm (u + (k - 1)) (k - 1) (by omega)
      rw [show u + (k - 1) - (k - 1) = u by omega] at hsym1
      have h2 := binChoose_mono_left u (n₁ := u + (k - 1)) (n₂ := u + 6) (by omega)
      have hsym2 := binChoose_symm (u + 6) u (by omega)
      rw [show u + 6 - u = 6 by omega] at hsym2
      omega
    have hsum_le := sum_map_mul_le (List.range (d / 2)) (binChoose (u + 6) 6)
      (fun i => binChoose (i + 1 + (k - 1)) (k - 1)) (fun i => 2 ^ (k + (i + 1))) hbin_le
    have hpow_sum : ((List.range u).map (fun i => 2 ^ (k + (i + 1)))).sum < 2 ^ (k + u + 1) := by
      clear hsum_le hbin_le hu2 hcb h2d_le hdiff_vp
      induction u with
      | zero => simp; exact Nat.pow_pos (by omega)
      | succ u' ihu =>
          rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
          have hpow_eq : 2 ^ (k + (u' + 1)) = 2 ^ (k + u' + 1) := by
            rw [show k + (u' + 1) = k + u' + 1 by omega]
          have hpow_succ : 2 ^ (k + (u' + 1) + 1) = 2 * 2 ^ (k + u' + 1) := by
            rw [Nat.pow_succ, Nat.mul_comm, show k + (u' + 1) = k + u' + 1 by omega]
          omega
    have hstep1 : 2 ^ numVars p ≤ binChoose (u + 6) 6 * ((List.range u).map (fun i => 2 ^ (k + (i + 1)))).sum :=
      Nat.le_trans hcb hsum_le
    have hbin_pos : 0 < binChoose (u + 6) 6 := binChoose_pos (u + 6) 6 (by omega)
    have hstep2 := Nat.lt_of_le_of_lt hstep1 (Nat.mul_lt_mul_of_pos_left hpow_sum hbin_pos)
    have hbind : binChoose (u + 6) 6 * 2 ^ (k + u + 1) = (2 * binChoose (u + 6) 6) * 2 ^ (k + u) := by
      rw [Nat.pow_succ 2 (k + u), Nat.mul_comm (2 ^ (k + u)) 2, ← Nat.mul_assoc, Nat.mul_comm _ 2]
    have h2bin := two_mul_binChoose_add_six_lt_pow_three u hu2
    have hstep3 := Nat.mul_lt_mul_of_pos_right h2bin (@Nat.pow_pos 2 (k + u) (by omega))
    rw [← Nat.pow_add] at hstep3
    have h4u : 3 * u + (k + u) ≤ k + 2 * d := by dsimp [u]; omega
    have hle_4u := Nat.pow_le_pow_right (by omega : 0 < 2) h4u
    rw [hbind] at hstep2
    exact absurd (Nat.lt_of_le_of_lt h2d_le (Nat.lt_of_lt_of_le (Nat.lt_trans hstep2 hstep3) hle_4u)) (Nat.lt_irrefl _)

theorem two_mul_binChoose_add_four_lt_four_pow : ∀ u : Nat, 4 ≤ u →
    2 * binChoose (u + 4) 4 < 2 ^ (2 * u)
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, _ => by decide
  | u + 5, _ => by
      have ih := two_mul_binChoose_add_four_lt_four_pow (u + 4) (by omega)
      have habs := (binChoose_absorp (u + 8) 4).2 (by omega)
      rw [show u + 8 + 1 - 4 = (u + 4) + 1 by omega,
          show u + 8 + 1 = (u + 5) + 4 by omega,
          show u + 8 = (u + 4) + 4 by omega] at habs
      have hmul : (u + 5) * (2 * binChoose ((u + 5) + 4) 4) =
          (u + 9) * (2 * binChoose ((u + 4) + 4) 4) := by
        calc (u + 5) * (2 * binChoose ((u + 5) + 4) 4)
            = 2 * (((u + 4) + 1) * binChoose ((u + 5) + 4) 4) := by ac_rfl
          _ = 2 * (((u + 4) + 4 + 1) * binChoose ((u + 4) + 4) 4) := by rw [habs]
          _ = (u + 9) * (2 * binChoose ((u + 4) + 4) 4) := by
              rw [show (u + 4) + 4 + 1 = u + 9 by omega]; ac_rfl
      have hle_c : u + 9 ≤ 4 * (u + 5) := by omega
      have h1 := Nat.mul_lt_mul_of_pos_left ih (by omega : 0 < u + 9)
      have h2 := Nat.mul_le_mul_right (2 ^ (2 * (u + 4))) hle_c
      have hpow : 4 * 2 ^ (2 * (u + 4)) = 2 ^ (2 * (u + 5)) := by
        rw [show 2 * (u + 5) = 2 * (u + 4) + 2 by omega, Nat.pow_add, show 2 ^ 2 = 4 by decide, Nat.mul_comm]
      have htot : (u + 5) * (2 * binChoose ((u + 5) + 4) 4) < (u + 5) * 2 ^ (2 * (u + 5)) := by
        calc (u + 5) * (2 * binChoose ((u + 5) + 4) 4) = _ := hmul
          _ < (u + 9) * 2 ^ (2 * (u + 4)) := h1
          _ ≤ 4 * (u + 5) * 2 ^ (2 * (u + 4)) := h2
          _ = (u + 5) * (4 * 2 ^ (2 * (u + 4))) := by ac_rfl
          _ = (u + 5) * 2 ^ (2 * (u + 5)) := by rw [hpow]
      exact Nat.lt_of_mul_lt_mul_left htot

theorem sum_bin_pow_factor (k d : Nat) : ∀ l : List Nat,
    (∀ tr ∈ l, tr ≤ d) →
    (l.map (fun tr => binChoose (tr + (k - 2)) (k - 2) * 2 ^ (k + d - tr))).sum =
    2 ^ k * (l.map (fun tr => binChoose (tr + (k - 2)) (k - 2) * 2 ^ (d - tr))).sum
  | [], _ => by simp
  | t :: ts, hle => by
      have ht_le : t ≤ d := hle t (List.mem_cons_self ..)
      have hts_le : ∀ x ∈ ts, x ≤ d := fun x hx => hle x (List.mem_cons_of_mem _ hx)
      have ih := sum_bin_pow_factor k d ts hts_le
      have hex : k + d - t = k + (d - t) := by omega
      simp only [List.map_cons, List.sum_cons, ih, hex, Nat.pow_add, Nat.mul_add]
      ac_rfl

theorem finite_s1_k456_d27_lt : ∀ k ∈ [4, 5, 6], ∀ d ∈ [2, 3, 4, 5, 6, 7],
    ((List.range (d / 2 + 1)).map (fun tr =>
      binChoose (tr + (k - 2)) (k - 2) * 2 ^ (d - tr))).sum < 2 ^ (2 * d) := by
  have hall : ([4, 5, 6].all (fun k => [2, 3, 4, 5, 6, 7].all (fun d =>
      decide (((List.range (d / 2 + 1)).map (fun tr =>
        binChoose (tr + (k - 2)) (k - 2) * 2 ^ (d - tr))).sum < 2 ^ (2 * d))))) = true := by decide
  intro k hk d hd
  have hk' := List.all_eq_true.mp hall k hk
  exact decide_eq_true_eq.mp (List.all_eq_true.mp hk' d hd)

/-- Complete `#singleVars(q) ≤ 1` theorem up to `#var(q) ≤ 6` over any `|α| ≥ 2`. -/
theorem conjecture1_of_singleVars_le_one_numVars_q_le_six {α : Type} [DecidableEq α] (a₀ a₁ : α) (h01 : a₀ ≠ a₁)
    {p q : Pattern α} (hp : p ≠ []) (hq : q ≠ []) (hs1 : (singleVars q).length ≤ 1) (hvq6 : numVars q ≤ 6)
    (hstrict : LangStrict p q) : phi q < phi p := by
  by_cases hs0 : singleVars q = []
  · exact conjecture1_of_no_singleVars_numVars_q_le_seven a₀ a₁ h01 hp hq hs0 (by omega) hstrict
  by_cases hvq3 : numVars q ≤ 3
  · exact conjecture1_of_numVars_q_le_three a₀ a₁ h01 hp hq hvq3 hstrict
  have hlen := length_le_of_langSub a₀ hstrict.1
  by_cases hlen_eq : p.length = q.length
  · exact (conjecture1_of_equal_length a₀ a₁ h01 hlen_eq hstrict).2
  by_cases hreg : IsRegular q
  · exact conjecture1_of_regular a₀ a₁ h01 hreg hstrict
  by_cases hphi : phi q < phi p
  · exact hphi
  exfalso
  have hd_pos : 1 ≤ p.length - q.length := by omega
  by_cases hd1 : p.length - q.length = 1
  · exact absurd (conjecture1_of_singleVars_le_two_diff_one a₀ a₁ h01 hstrict (by omega) hreg (by omega)) hphi
  have hs_eq1 : (singleVars q).length = 1 := by
    cases hsq : singleVars q with
    | nil => exact absurd hsq hs0
    | cons _ rest =>
        cases rest with
        | nil => rfl
        | cons _ _ =>
            have hlen_s := congrArg List.length hsq
            simp only [List.length_cons] at hlen_s
            omega
  have hvq4 : 4 ≤ numVars q := by omega
  have hnv_p_le := numVars_le_length p
  have hnv_q_le := numVars_le_length q
  have hdiff_vp : numVars q + 2 * (p.length - q.length) ≤ numVars p := by
    unfold phi at hphi; omega
  have h2d_le : 2 ^ (numVars q + 2 * (p.length - q.length)) ≤ 2 ^ numVars p :=
    Nat.pow_le_pow_right (by omega : 0 < 2) hdiff_vp
  let d := p.length - q.length
  let k := numVars q
  let u := d / 2
  have hcb := (boolWords_card_le_qSingleRepBound a₀ a₁ h01 hstrict.1 hreg hd_pos).2 hs_eq1 (by omega)
  by_cases hd8 : d ≤ 7
  · have hfac := sum_bin_pow_factor k d (List.range (d / 2 + 1))
      (fun tr htr => by have := List.mem_range.mp htr; omega)
    have hk_mem : k ∈ [4, 5, 6] := by simp; omega
    have hd_mem : d ∈ [2, 3, 4, 5, 6, 7] := by simp; omega
    have hfin := finite_s1_k456_d27_lt k hk_mem d hd_mem
    have hmul := Nat.mul_lt_mul_of_pos_left hfin (@Nat.pow_pos 2 k (by omega))
    rw [← Nat.pow_add, ← hfac] at hmul
    exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans h2d_le hcb) hmul) (Nat.lt_irrefl _)
  · have hu4 : 4 ≤ u := by dsimp [u]; omega
    have hbin_le : ∀ tr ∈ List.range (d / 2 + 1),
        binChoose (tr + (k - 2)) (k - 2) ≤ binChoose (u + 4) 4 := fun tr htr => by
      have htr_le : tr ≤ u := by have := List.mem_range.mp htr; dsimp [u]; omega
      have h1 := binChoose_mono_left (k - 2) (n₁ := tr + (k - 2)) (n₂ := u + (k - 2)) (by omega)
      have hsym1 := binChoose_symm (u + (k - 2)) (k - 2) (by omega)
      rw [show u + (k - 2) - (k - 2) = u by omega] at hsym1
      have h2 := binChoose_mono_left u (n₁ := u + (k - 2)) (n₂ := u + 4) (by omega)
      have hsym2 := binChoose_symm (u + 4) u (by omega)
      rw [show u + 4 - u = 4 by omega] at hsym2
      omega
    have hsum_le := sum_map_mul_le (List.range (d / 2 + 1)) (binChoose (u + 4) 4)
      (fun tr => binChoose (tr + (k - 2)) (k - 2)) (fun tr => 2 ^ (k + d - tr)) hbin_le
    have hgeo := geo_sum_pow_lt (k + d) (d / 2) (by omega)
    have hgeo_lt : ((List.range (d / 2 + 1)).map (fun tr => 2 ^ (k + d - tr))).sum < 2 ^ (k + d + 1) := by
      have : 0 < 2 ^ (k + d - d / 2) := Nat.pow_pos (by omega); omega
    have hbin_pos : 0 < binChoose (u + 4) 4 := binChoose_pos (u + 4) 4 (by omega)
    have hstep1 := Nat.lt_of_le_of_lt (Nat.le_trans hcb hsum_le) (Nat.mul_lt_mul_of_pos_left hgeo_lt hbin_pos)
    have hbind : binChoose (u + 4) 4 * 2 ^ (k + d + 1) = (2 * binChoose (u + 4) 4) * 2 ^ (k + d) := by
      rw [Nat.pow_succ 2 (k + d), Nat.mul_comm (2 ^ (k + d)) 2, ← Nat.mul_assoc, Nat.mul_comm _ 2]
    have h2bin := two_mul_binChoose_add_four_lt_four_pow u hu4
    have hstep2 := Nat.mul_lt_mul_of_pos_right h2bin (@Nat.pow_pos 2 (k + d) (by omega))
    rw [← Nat.pow_add] at hstep2
    have hpow_le : 2 ^ (2 * u + (k + d)) ≤ 2 ^ (k + 2 * d) :=
      Nat.pow_le_pow_right (by omega : 0 < 2) (by dsimp [u]; omega)
    rw [hbind] at hstep1
    exact absurd (Nat.lt_of_le_of_lt h2d_le (Nat.lt_of_lt_of_le (Nat.lt_trans hstep1 hstep2) hpow_le)) (Nat.lt_irrefl _)

/-- Unbounded `#singleVars(q) ≤ 1` theorem at slope `2 · #var(q) ≤ |p| - |q|` over any `|α| ≥ 2`. -/
theorem conjecture1_of_singleVars_le_one_two_numVars_q_le_diff {α : Type} [DecidableEq α] (a₀ a₁ : α) (h01 : a₀ ≠ a₁)
    {p q : Pattern α} (hp : p ≠ []) (hq : q ≠ []) (hs1 : (singleVars q).length ≤ 1)
    (hd2 : 2 * numVars q ≤ p.length - q.length) (hstrict : LangStrict p q) : phi q < phi p := by
  have hlen := length_le_of_langSub a₀ hstrict.1
  by_cases hvq3 : numVars q ≤ 3
  · exact conjecture1_of_numVars_q_le_three a₀ a₁ h01 hp hq hvq3 hstrict
  by_cases hreg : IsRegular q
  · exact conjecture1_of_regular a₀ a₁ h01 hreg hstrict
  by_cases hphi : phi q < phi p
  · exact hphi
  exfalso
  have hd_pos : 1 ≤ p.length - q.length := by omega
  have hnv_p_le := numVars_le_length p
  have hnv_q_le := numVars_le_length q
  have hdiff_vp : numVars q + 2 * (p.length - q.length) ≤ numVars p := by
    unfold phi at hphi; omega
  have h2d_le : 2 ^ (numVars q + 2 * (p.length - q.length)) ≤ 2 ^ numVars p :=
    Nat.pow_le_pow_right (by omega : 0 < 2) hdiff_vp
  let d := p.length - q.length
  let k := numVars q
  let u := d / 2
  have hu_ge_k : k ≤ u := (Nat.le_div_iff_mul_le (by omega : 0 < 2)).mpr (by dsimp [k, d]; omega)
  by_cases hs0 : singleVars q = []
  · have hcb := (boolWords_card_le_qSingleRepBound a₀ a₁ h01 hstrict.1 hreg hd_pos).1 hs0
    have hbin_le : ∀ i ∈ List.range u, binChoose (i + 1 + (k - 1)) (k - 1) ≤ binChoose (u + (k - 1)) (k - 1) :=
      fun i hi => binChoose_mono_left (k - 1) (by have := List.mem_range.mp hi; omega)
    have hsum_le := sum_map_mul_le (List.range u) (binChoose (u + (k - 1)) (k - 1))
      (fun i => binChoose (i + 1 + (k - 1)) (k - 1)) (fun i => 2 ^ (k + (i + 1))) hbin_le
    have hpow_sum : ((List.range u).map (fun i => 2 ^ (k + (i + 1)))).sum < 2 ^ (k + u + 1) := by
      clear hsum_le hbin_le hcb h2d_le hdiff_vp hu_ge_k
      induction u with
      | zero => simp; exact Nat.pow_pos (by omega)
      | succ u' ihu =>
          rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
          have hpow_eq : 2 ^ (k + (u' + 1)) = 2 ^ (k + u' + 1) := by
            rw [show k + (u' + 1) = k + u' + 1 by omega]
          have hpow_succ : 2 ^ (k + (u' + 1) + 1) = 2 * 2 ^ (k + u' + 1) := by
            rw [Nat.pow_succ, Nat.mul_comm, show k + (u' + 1) = k + u' + 1 by omega]
          omega
    have hbin_pos : 0 < binChoose (u + (k - 1)) (k - 1) := binChoose_pos _ _ (by omega)
    have hstep1 := Nat.lt_of_le_of_lt (Nat.le_trans hcb hsum_le) (Nat.mul_lt_mul_of_pos_left hpow_sum hbin_pos)
    have hbind : binChoose (u + (k - 1)) (k - 1) * 2 ^ (k + u + 1) =
        (2 * binChoose (u + (k - 1)) (k - 1)) * 2 ^ (k + u) := by
      rw [Nat.pow_succ 2 (k + u), Nat.mul_comm (2 ^ (k + u)) 2, ← Nat.mul_assoc, Nat.mul_comm _ 2]
    have h2bin := two_mul_binChoose_le_lt_four_pow (u := u) (r := k - 1) (by omega) (by omega)
    have hstep2 := Nat.mul_lt_mul_of_pos_right h2bin (@Nat.pow_pos 2 (k + u) (by omega))
    rw [← Nat.pow_add] at hstep2
    have hle_exp : 2 * u + (k + u) ≤ k + 2 * d := by dsimp [u]; omega
    have hpow_le := Nat.pow_le_pow_right (by omega : 0 < 2) hle_exp
    rw [hbind] at hstep1
    exact absurd (Nat.lt_of_le_of_lt h2d_le (Nat.lt_of_lt_of_le (Nat.lt_trans hstep1 hstep2) hpow_le)) (Nat.lt_irrefl _)
  · have hs_eq1 : (singleVars q).length = 1 := by
      cases hsq : singleVars q with
      | nil => exact absurd hsq hs0
      | cons _ rest =>
          cases rest with
          | nil => rfl
          | cons _ _ =>
              have hlen_s := congrArg List.length hsq
              simp only [List.length_cons] at hlen_s
              omega
    have hcb := (boolWords_card_le_qSingleRepBound a₀ a₁ h01 hstrict.1 hreg hd_pos).2 hs_eq1 (by omega)
    have hbin_le : ∀ tr ∈ List.range (d / 2 + 1),
        binChoose (tr + (k - 2)) (k - 2) ≤ binChoose (u + (k - 2)) (k - 2) :=
      fun tr htr => binChoose_mono_left (k - 2) (by have := List.mem_range.mp htr; dsimp [u]; omega)
    have hsum_le := sum_map_mul_le (List.range (d / 2 + 1)) (binChoose (u + (k - 2)) (k - 2))
      (fun tr => binChoose (tr + (k - 2)) (k - 2)) (fun tr => 2 ^ (k + d - tr)) hbin_le
    have hgeo := geo_sum_pow_lt (k + d) (d / 2) (by omega)
    have hgeo_lt : ((List.range (d / 2 + 1)).map (fun tr => 2 ^ (k + d - tr))).sum < 2 ^ (k + d + 1) := by
      have : 0 < 2 ^ (k + d - d / 2) := Nat.pow_pos (by omega); omega
    have hbin_pos : 0 < binChoose (u + (k - 2)) (k - 2) := binChoose_pos _ _ (by omega)
    have hstep1 := Nat.lt_of_le_of_lt (Nat.le_trans hcb hsum_le) (Nat.mul_lt_mul_of_pos_left hgeo_lt hbin_pos)
    have hbind : binChoose (u + (k - 2)) (k - 2) * 2 ^ (k + d + 1) =
        (2 * binChoose (u + (k - 2)) (k - 2)) * 2 ^ (k + d) := by
      rw [Nat.pow_succ 2 (k + d), Nat.mul_comm (2 ^ (k + d)) 2, ← Nat.mul_assoc, Nat.mul_comm _ 2]
    have h2bin := two_mul_binChoose_le_lt_four_pow (u := u) (r := k - 2) (by omega) (by omega)
    have hstep2 := Nat.mul_lt_mul_of_pos_right h2bin (@Nat.pow_pos 2 (k + d) (by omega))
    rw [← Nat.pow_add] at hstep2
    have hle_exp : 2 * u + (k + d) ≤ k + 2 * d := by dsimp [u]; omega
    have hpow_le := Nat.pow_le_pow_right (by omega : 0 < 2) hle_exp
    rw [hbind] at hstep1
    exact absurd (Nat.lt_of_le_of_lt h2d_le (Nat.lt_of_lt_of_le (Nat.lt_trans hstep1 hstep2) hpow_le)) (Nat.lt_irrefl _)

/-! ## Section 17: General Alphabet Bounds (`|α| ≥ 3` and `|α| ≥ 4`) -/

theorem choicesSubsts_length_eq {α : Type} (vs : List Nat) (ch : Nat → List (List α)) (a₀ : α)
    (A : Nat) (hch : ∀ v, (ch v).length = A) :
    (choicesSubsts vs ch a₀).length = A ^ vs.length := by
  induction vs with
  | nil => simp [choicesSubsts]
  | cons v rest ih =>
      simp only [choicesSubsts, List.length_flatMap, List.length_cons, Nat.pow_succ]
      have hmap_len : ∀ l : List (List α),
          (l.map (fun val => ((choicesSubsts rest ch a₀).map (fun σ u => if u = v then val else σ u)).length)).sum =
          l.length * (choicesSubsts rest ch a₀).length := by
        intro l; induction l with
        | nil => simp
        | cons _ xs ihx =>
            simp only [List.length_map] at ihx
            simp only [List.map_cons, List.sum_cons, List.length_map, List.length_cons]
            rw [ihx, Nat.add_mul, Nat.one_mul]; omega
      rw [hmap_len, hch v, ih, Nat.mul_comm]

theorem choicesSubsts_length_le_of {α : Type} (vs : List Nat) (ch : Nat → List (List α)) (a₀ : α)
    (A : Nat) (hch : ∀ v, (ch v).length ≤ A) :
    (choicesSubsts vs ch a₀).length ≤ A ^ vs.length := by
  induction vs with
  | nil => simp [choicesSubsts]
  | cons v rest ih =>
      simp only [choicesSubsts, List.length_flatMap, List.length_cons, Nat.pow_succ]
      have hmap_len : ∀ l : List (List α),
          (l.map (fun val => ((choicesSubsts rest ch a₀).map (fun σ u => if u = v then val else σ u)).length)).sum =
          l.length * (choicesSubsts rest ch a₀).length := by
        intro l; induction l with
        | nil => simp
        | cons _ xs ihx =>
            simp only [List.length_map] at ihx
            simp only [List.map_cons, List.sum_cons, List.length_map, List.length_cons]
            rw [ihx, Nat.add_mul, Nat.one_mul]; omega
      rw [hmap_len]
      calc (ch v).length * (choicesSubsts rest ch a₀).length
          ≤ A * A ^ rest.length := Nat.mul_le_mul (hch v) ih
        _ = A ^ rest.length * A := Nat.mul_comm _ _

theorem choicesSubsts_length_pow_le_base {α : Type} (A : Nat) (vs : List Nat)
    (ch : Nat → List (List α)) (a₀ : α) (b : Nat → Nat)
    (hch : ∀ v ∈ vs, (ch v).length ≤ A ^ b v) :
    (choicesSubsts vs ch a₀).length ≤ A ^ (vs.map b).sum := by
  induction vs with
  | nil => simp [choicesSubsts]
  | cons v rest ih =>
      simp only [choicesSubsts, List.length_flatMap, List.map_cons, List.sum_cons, Nat.pow_add]
      have hv := hch v (List.mem_cons_self ..)
      have hr := ih (fun x hx => hch x (List.mem_cons_of_mem _ hx))
      have hm := sum_map_const_le (ch v) (A ^ (rest.map b).sum)
        (fun val => ((choicesSubsts rest ch a₀).map (fun σ x => if x = v then val else σ x)).length)
        (fun _ _ => by rw [List.length_map]; exact hr)
      calc ((ch v).map _).sum
          ≤ (ch v).length * A ^ (rest.map b).sum := hm
        _ ≤ A ^ b v * A ^ (rest.map b).sum := Nat.mul_le_mul_right _ hv

theorem choicesSubsts_const_outside_gen {α : Type} (vs : List Nat) (ch : Nat → List (List α)) (a₀ : α) :
    ∀ σ ∈ choicesSubsts vs ch a₀, ∀ x, x ∉ vs → σ x = [a₀] := by
  induction vs with
  | nil =>
      intro σ hσ x _
      simp only [choicesSubsts, List.mem_singleton] at hσ
      subst hσ; rfl
  | cons v rest ih =>
      intro σ hσ x hx
      have hx1 : x ≠ v := fun h => hx (h ▸ List.mem_cons_self ..)
      have hx2 : x ∉ rest := fun h => hx (List.mem_cons_of_mem _ h)
      simp only [choicesSubsts, List.mem_flatMap, List.mem_map] at hσ
      obtain ⟨val, _, τ, hτ, rfl⟩ := hσ
      dsimp; simp [hx1, ih τ hτ x hx2]

theorem nodup_flatMap_branch {β γ : Type} {f : β → List γ}
    (hf_nd : ∀ val, (f val).Nodup)
    (hf_disj : ∀ val₁ val₂ x, x ∈ f val₁ → x ∈ f val₂ → val₁ = val₂) :
    ∀ vals : List β, vals.Nodup → (vals.flatMap f).Nodup
  | [], _ => by simp
  | val :: vals, hnd => by
      have hnd' := List.nodup_cons.mp hnd
      simp only [List.flatMap_cons]
      apply List.nodup_append.mpr
      refine ⟨hf_nd val, nodup_flatMap_branch hf_nd hf_disj vals hnd'.2, ?_⟩
      intro x hx y hy heq
      obtain ⟨val', hval', hy'⟩ := List.mem_flatMap.mp (heq ▸ hy)
      exact hnd'.1 ((hf_disj val val' x hx hy') ▸ hval')

theorem choicesSubsts_eval_nodup {α : Type} (ch : Nat → List (List α)) (a₀ : α)
    (hch_nd : ∀ v, (ch v).Nodup) :
    ∀ (vs : List Nat), vs.Nodup → ((choicesSubsts vs ch a₀).map (fun σ => vs.map σ)).Nodup
  | [], _ => by simp [choicesSubsts]
  | v :: rest, hnd => by
      have hnd' := List.nodup_cons.mp hnd
      have ih_rest := choicesSubsts_eval_nodup ch a₀ hch_nd rest hnd'.2
      have hmap_branch : ∀ val : List α, ∀ τ : GroundSubst α,
          (v :: rest).map (fun u => if u = v then val else τ u) = val :: rest.map τ := by
        intro val τ
        simp only [List.map_cons, ite_true, List.cons.injEq, true_and]
        have hnot_in : v ∉ rest := hnd'.1
        clear ih_rest hnd hnd'
        induction rest with
        | nil => rfl
        | cons r rs ihr =>
            have hrv : r ≠ v := fun h => hnot_in (by rw [h]; exact List.mem_cons_self ..)
            simp only [List.map_cons, hrv, ite_false]
            congr 1
            exact ihr (fun h => hnot_in (List.mem_cons_of_mem _ h))
      have hbranch_nd : ∀ val : List α,
          (((choicesSubsts rest ch a₀).map (fun τ => (v :: rest).map (fun u => if u = v then val else τ u)))).Nodup := by
        intro val
        apply nodup_map_of_inj _ (fun τ => rest.map τ) _ ih_rest
        intro σ _ τ _ heq
        rw [hmap_branch val σ, hmap_branch val τ] at heq
        exact (List.cons.inj heq).2
      simp only [choicesSubsts, List.map_flatMap, List.map_map]
      dsimp only [Function.comp_def]
      refine nodup_flatMap_branch (f := fun a =>
        (choicesSubsts rest ch a₀).map (fun σ => (v :: rest).map (fun u => if u = v then a else σ u)))
        (fun val => hbranch_nd val) ?_ (ch v) (hch_nd v)
      intro val₁ val₂ x hx hy
      obtain ⟨σ, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨τ, _, heq⟩ := List.mem_map.mp hy
      rw [hmap_branch val₁ σ, hmap_branch val₂ τ] at heq
      exact (List.cons.inj heq).1.symm

theorem alphaWords_nodup {α : Type} (alpha : List α) (hnd : alpha.Nodup) (a₀ : α) (p : Pattern α) :
    ((choicesSubsts (vars p) (fun _ => alpha.map (fun a => [a])) a₀).map (fun σ => applyGround σ p)).Nodup := by
  let ch : Nat → List (List α) := fun _ => alpha.map (fun a => [a])
  have hch_nd : ∀ v, (ch v).Nodup := fun _ =>
    nodup_map_of_inj alpha id (fun a => [a]) (by simpa using hnd)
      (fun a _ b _ h => (List.cons.inj h).1)
  have hch_u : ∀ v ∈ vars p, ∀ w ∈ ch v, w.length = 1 := fun _ _ w hw => by
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hw; rfl
  have heval := choicesSubsts_eval_nodup ch a₀ hch_nd (vars p) (vars_nodup p)
  apply nodup_map_of_inj _ (fun σ => (vars p).map σ) _ heval
  intro σ hσ τ hτ heq
  have hfeq : σ = τ := by
    funext x
    by_cases hx : x ∈ vars p
    · have hσ1 := choicesSubsts_unit (vars p) ch a₀ hch_u σ hσ
      have hτ1 := choicesSubsts_unit (vars p) ch a₀ hch_u τ hτ
      have hσne : NonErasing σ := fun z e => by have h := hσ1 z; rw [e] at h; simp at h
      have hτne : NonErasing τ := fun z e => by have h := hτ1 z; rw [e] at h; simp at h
      exact var_eq_of_applyGround_eq hσne hτne heq (length_applyGround_unit hσ1 p) (length_applyGround_unit hτ1 p)
        (mem_vars_iff.mp hx)
    · rw [choicesSubsts_const_outside_gen (vars p) ch a₀ σ hσ x hx,
          choicesSubsts_const_outside_gen (vars p) ch a₀ τ hτ x hx]
  exact congrArg (vars p).map hfeq

def alphaCharChoices {α : Type} (p : Pattern α) (alpha : List α) (pos : Nat) : List α :=
  match tokAt p pos with
  | some (Token.const c) => [c]
  | _ => alpha

theorem alphaCharChoices_length_le {α : Type} (p : Pattern α) (alpha : List α) (hpos : 1 ≤ alpha.length) (pos : Nat) :
    (alphaCharChoices p alpha pos).length ≤ alpha.length := by
  dsimp [alphaCharChoices]
  cases tokAt p pos with
  | none => exact Nat.le_refl _
  | some t => cases t <;> simp [hpos]

theorem tokAt_applyGround_alpha_mem {α : Type} (alpha : List α) {σ : GroundSubst α}
    (h1 : ∀ x, (σ x).length = 1) (hvals : ∀ x a, σ x = [a] → a ∈ alpha) :
    ∀ (p : Pattern α) (pos : Nat) (c : α),
      tokAt (applyGround σ p) pos = some c → c ∈ alphaCharChoices p alpha pos
  | [], pos, c, h => by cases pos <;> simp [applyGround, tokAt] at h
  | Token.const d :: ps, 0, c, h => by
      simp [applyGround, tokAt] at h; subst h; simp [alphaCharChoices, tokAt]
  | Token.const _ :: ps, pos + 1, c, h => by
      simp only [applyGround, tokAt] at h
      have ih := tokAt_applyGround_alpha_mem alpha h1 hvals ps pos c h
      simpa [alphaCharChoices, tokAt] using ih
  | Token.var x :: ps, pos, c, h => by
      obtain ⟨ch, hch⟩ := eq_singleton_of_len_one (h1 x)
      simp only [applyGround, hch, List.singleton_append] at h
      cases pos with
      | zero =>
          simp only [tokAt, Option.some.injEq] at h
          subst h; simp only [alphaCharChoices, tokAt]
          exact hvals x ch hch
      | succ k =>
          simp only [tokAt] at h
          have ih := tokAt_applyGround_alpha_mem alpha h1 hvals ps k c h
          simpa [alphaCharChoices, tokAt] using ih

def alphaPosStrings {α : Type} (p : Pattern α) (alpha : List α) (start : Nat) : Nat → List (List α)
  | 0 => [[]]
  | len + 1 =>
      (alphaCharChoices p alpha start).flatMap (fun c =>
        (alphaPosStrings p alpha (start + 1) len).map (fun rest => c :: rest))

theorem alphaPosStrings_length_le {α : Type} (p : Pattern α) (alpha : List α) (hpos : 1 ≤ alpha.length) :
    ∀ (len start : Nat), (alphaPosStrings p alpha start len).length ≤ alpha.length ^ len
  | 0, _ => by simp [alphaPosStrings]
  | len + 1, start => by
      simp only [alphaPosStrings, List.length_flatMap]
      have hc := alphaCharChoices_length_le p alpha hpos start
      have ih := alphaPosStrings_length_le p alpha hpos len (start + 1)
      have hm := sum_map_const_le (alphaCharChoices p alpha start) (alpha.length ^ len)
        (fun c => ((alphaPosStrings p alpha (start + 1) len).map (fun rest => c :: rest)).length)
        (fun _ _ => by rw [List.length_map]; exact ih)
      calc ((alphaCharChoices p alpha start).map _).sum
          ≤ (alphaCharChoices p alpha start).length * alpha.length ^ len := hm
        _ ≤ alpha.length * alpha.length ^ len := Nat.mul_le_mul_right _ hc
        _ = alpha.length ^ (len + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

theorem slice_mem_alphaPosStrings {α : Type} (p : Pattern α) (alpha : List α) (w : List α)
    (hw_char : ∀ k c, tokAt w k = some c → c ∈ alphaCharChoices p alpha k) :
    ∀ (len start : Nat), start + len ≤ w.length →
      (w.drop start).take len ∈ alphaPosStrings p alpha start len
  | 0, start, _ => by simp [alphaPosStrings]
  | len + 1, start, hlt => by
      obtain ⟨c, hc_eq⟩ := tokAt_isSome_of_lt w start (by omega)
      have hc_mem := hw_char start c hc_eq
      have hdrop := tokAt_drop_succ w start c hc_eq
      rw [hdrop, List.take_succ_cons]
      simp only [alphaPosStrings, List.mem_flatMap, List.mem_map]
      refine ⟨c, hc_mem, (w.drop (start + 1)).take len,
        slice_mem_alphaPosStrings p alpha w hw_char len (start + 1) (by omega), rfl⟩

def alphaChoicesForVar {α : Type} (p pat : Pattern α) (alpha : List α) (v : Nat) : List (List α) :=
  match (List.zip pat p).find? (fun pr => match pr.1 with | Token.var u => u == v | _ => false) with
  | some (_, Token.const c) => [[c]]
  | _ => alpha.map (fun a => [a])

theorem alphaChoicesForVar_length_le {α : Type} (p pat : Pattern α) (alpha : List α) (hpos : 1 ≤ alpha.length) (v : Nat) :
    (alphaChoicesForVar p pat alpha v).length ≤ alpha.length := by
  dsimp [alphaChoicesForVar]
  cases (List.zip pat p).find? (fun pr => match pr.1 with | Token.var u => u == v | _ => false) with
  | none => simp
  | some pr =>
      obtain ⟨_, t₂⟩ := pr
      cases t₂ <;> simp [hpos]

theorem alphaChoicesForVar_unit {α : Type} (p pat : Pattern α) (alpha : List α) (v : Nat) :
    ∀ w ∈ alphaChoicesForVar p pat alpha v, w.length = 1 := by
  intro w hw
  dsimp [alphaChoicesForVar] at hw
  cases hf : (List.zip pat p).find? (fun pr => match pr.1 with | Token.var u => u == v | _ => false) with
  | none => rw [hf] at hw; obtain ⟨a, _, rfl⟩ := List.mem_map.mp hw; rfl
  | some pr =>
      rw [hf] at hw; obtain ⟨_, t₂⟩ := pr
      cases t₂ with
      | const _ => simp at hw; subst hw; rfl
      | var _ => obtain ⟨a, _, rfl⟩ := List.mem_map.mp hw; rfl

theorem alphaSubsts_vals {α : Type} (alpha : List α) (a₀ : α) (ha0 : a₀ ∈ alpha) (vs : List Nat)
    {σ : GroundSubst α} (hσ : σ ∈ choicesSubsts vs (fun _ => alpha.map (fun a => [a])) a₀) :
    ∀ x a, σ x = [a] → a ∈ alpha := by
  let ch : Nat → List (List α) := fun _ => alpha.map (fun a => [a])
  change σ ∈ choicesSubsts vs ch a₀ at hσ
  intro x a hxa
  by_cases hx : x ∈ vs
  · induction vs generalizing σ with
    | nil => cases hx
    | cons u us ihu =>
        simp only [choicesSubsts, ch, List.mem_flatMap, List.mem_map] at hσ
        obtain ⟨val, hval, ρ, hρ, rfl⟩ := hσ
        by_cases hxu : x = u
        · subst hxu; simp only [ite_true] at hxa
          obtain ⟨b, hb, hbeq⟩ := hval
          rw [← hbeq] at hxa; cases hxa; exact hb
        · have hxu_m : x ∈ us := by cases List.mem_cons.mp hx with | inl h => exact absurd h hxu | inr h => exact h
          simp only [hxu, ite_false] at hxa
          exact ihu hρ hxa hxu_m
  · have hco := choicesSubsts_const_outside_gen vs ch a₀ σ hσ x hx
    rw [hco] at hxa; cases hxa; exact ha0

theorem exists_zip_var_mem {α : Type} (v : Nat) :
    ∀ (pat p : Pattern α), pat.length = p.length → Token.var v ∈ pat →
      ∃ pr ∈ List.zip pat p, (match pr.1 with | Token.var u => u == v | _ => false) = true
  | [], _, _, h => by cases h
  | _ :: _, [], hlen, _ => by simp at hlen
  | a :: as, b :: bs, hlen, hvmem => by
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      cases List.mem_cons.mp hvmem with
      | inl ha => subst ha; exact ⟨(Token.var v, b), by simp [List.zip], by simp⟩
      | inr has =>
          obtain ⟨pr, hpr, hsat⟩ := exists_zip_var_mem v as bs hlen has
          exact ⟨pr, by simp [List.zip]; exact Or.inr hpr, hsat⟩

theorem alpha_pat_match_in_choicesSubsts {α : Type} (alpha : List α) (a₀ : α) (ha0 : a₀ ∈ alpha)
    {p pat : Pattern α} (hlen : pat.length = p.length)
    {σp : GroundSubst α} (hσp : σp ∈ choicesSubsts (vars p) (fun _ => alpha.map (fun a => [a])) a₀)
    {σq : GroundSubst α} (hσq1 : ∀ x, (σq x).length = 1)
    (heq : applyGround σq pat = applyGround σp p) :
    ∃ τ ∈ choicesSubsts (vars pat) (alphaChoicesForVar p pat alpha) a₀,
      applyGround τ pat = applyGround σp p := by
  let ch : Nat → List (List α) := fun _ => alpha.map (fun a => [a])
  have hch_u : ∀ v ∈ vars p, ∀ w ∈ ch v, w.length = 1 := fun _ _ w hw => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hw; rfl
  have hσp1 := choicesSubsts_unit (vars p) ch a₀ hch_u σp hσp
  have hσp_vals := alphaSubsts_vals alpha a₀ ha0 (vars p) hσp
  have hmem : ∀ v ∈ vars pat, σq v ∈ alphaChoicesForVar p pat alpha v := by
    intro v hv
    dsimp [alphaChoicesForVar]
    let pred : Token α × Token α → Bool :=
      fun pr => match pr.1 with | Token.var u => u == v | _ => false
    cases hf : (List.zip pat p).find? pred with
    | none =>
        exfalso
        have hex := exists_zip_var_mem v pat p hlen (mem_vars_iff.mp hv)
        have hsome := find?_isSome_of_mem hex
        rw [hf] at hsome; cases hsome
    | some pr =>
        have hpr_mem : pr ∈ List.zip pat p := List.mem_of_find?_eq_some hf
        have hpr_sat : pred pr = true := List.find?_some (p := pred) hf
        obtain ⟨i, hi, hpr_eq⟩ := idx_of_mem_zip hlen hpr_mem
        have hi_pat : i < pat.length := hlen.symm ▸ hi
        have hpati : pat[i]'hi_pat = Token.var v := by
          have h1 : pr.1 = pat[i]'hi_pat := congrArg Prod.fst hpr_eq
          dsimp [pred] at hpr_sat; rw [h1] at hpr_sat
          cases hpi : pat[i]'hi_pat with
          | const _ => simp [hpi] at hpr_sat
          | var u => simp only [hpi, beq_iff_eq] at hpr_sat; rw [hpr_sat]
        have hqi_w : i < (applyGround σq pat).length := by rw [length_applyGround_unit hσq1 pat]; exact hi_pat
        have hpi_w : i < (applyGround σp p).length := by rw [length_applyGround_unit hσp1 p]; exact hi
        have hval_eq : (applyGround σq pat)[i]'hqi_w = (applyGround σp p)[i]'hpi_w := by simp only [heq]
        rw [getElem_applyGround_unit hσq1 pat i hi_pat hqi_w,
            getElem_applyGround_unit hσp1 p i hi hpi_w, hpati] at hval_eq
        obtain ⟨cq, hcq⟩ := eq_singleton_of_len_one (hσq1 v)
        have hc_eq0 : (σq v)[0]'(by rw [hcq]; simp) = cq := by simp [hcq]
        dsimp at hval_eq; rw [hc_eq0] at hval_eq
        obtain ⟨t₁, t₂⟩ := pr
        cases hpi_tok : p[i]'hi with
        | const c =>
            have hpr2 : t₂ = Token.const c := (congrArg Prod.snd hpr_eq).trans hpi_tok
            subst hpr2; rw [hpi_tok] at hval_eq; dsimp at hval_eq; rw [hcq, hval_eq]; simp
        | var w =>
            have hpr2 : t₂ = Token.var w := (congrArg Prod.snd hpr_eq).trans hpi_tok
            subst hpr2; rw [hpi_tok] at hval_eq; dsimp at hval_eq
            obtain ⟨cw, hcw⟩ := eq_singleton_of_len_one (hσp1 w)
            have hwa : cw ∈ alpha := hσp_vals w cw hcw
            have hcw0 : (σp w)[0]'(by rw [hcw]; simp) = cw := by simp [hcw]
            rw [hcw0] at hval_eq
            rw [hcq, hval_eq]
            exact List.mem_map.mpr ⟨cw, hwa, rfl⟩
  obtain ⟨τ, hτ_mem, hτ_eq⟩ := mem_choicesSubsts_of_agree hmem
  refine ⟨τ, hτ_mem, ?_⟩
  rw [← heq]
  apply applyGround_congr
  intro v hv
  exact hτ_eq v (mem_vars_iff.mpr hv)

/-- General alphabet `d = 1` impossibility when `#singleVars(q) ≤ |α|`. -/
theorem conjecture1_of_singleVars_le_alpha_diff_one {α : Type} [DecidableEq α]
    (alpha : List α) (hnd : alpha.Nodup) (ha2 : 2 ≤ alpha.length)
    {p q : Pattern α} (hstrict : LangStrict p q) (hd1 : p.length = q.length + 1)
    (_hnot : ¬ IsRegular q) (hsing : (singleVars q).length ≤ alpha.length) : phi q < phi p := by
  match alpha with
  | [] => simp at ha2
  | [_] => simp at ha2
  | a₀ :: a₁ :: al =>
      have hnd' := List.nodup_cons.mp hnd
      have h01 : a₀ ≠ a₁ := fun h => hnd'.1 (h ▸ List.mem_cons_self ..)
      have ha0 : a₀ ∈ (a₀ :: a₁ :: al) := List.mem_cons_self ..
      have ha1 : a₁ ∈ (a₀ :: a₁ :: al) := List.mem_cons_of_mem _ (List.mem_cons_self ..)
      let alph := a₀ :: a₁ :: al
      let A := alph.length
      have hA2 : 2 ≤ A := ha2
      by_cases hphi : phi q < phi p
      · exact hphi
      exfalso
      have hvq_pos := numVars_pos_of_langStrict a₀ a₁ h01 hstrict
      have hnv_p_le := numVars_le_length p
      have hnv_q_le := numVars_le_length q
      have hdiff : numVars q + 2 ≤ numVars p := by unfold phi at hphi; omega
      let chP : Nat → List (List α) := fun _ => alph.map (fun a => [a])
      have hchP_u : ∀ v ∈ vars p, ∀ w ∈ chP v, w.length = 1 := fun _ _ w hw => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hw; rfl
      have hchP_len : ∀ v, (chP v).length = A := fun _ => by simp [chP, A]
      let vpWords := (choicesSubsts (vars p) chP a₀).map (fun σ => applyGround σ p)
      have hvp_nd : vpWords.Nodup := alphaWords_nodup alph hnd a₀ p
      have hvp_len : vpWords.length = A ^ numVars p := by
        dsimp [vpWords, numVars]; rw [List.length_map, choicesSubsts_length_eq (vars p) chP a₀ A hchP_len]
      let wordsFor : Nat → List (List α) := fun u =>
        let pat := expandVar1 u (maxVar q) q
        (choicesSubsts (vars pat) (alphaChoicesForVar p pat alph) a₀).map (fun σ => applyGround σ pat)
      let allCandWords := (singleVars q).flatMap wordsFor
      have hall_sub : ∀ w ∈ vpWords, w ∈ allCandWords := by
        intro w hw
        obtain ⟨σp, hσp, rfl⟩ := List.mem_map.mp hw
        have hσp1 := choicesSubsts_unit (vars p) chP a₀ hchP_u σp hσp
        have hσp_ne : NonErasing σp := fun z e => by have h := hσp1 z; rw [e] at h; simp at h
        obtain ⟨τ, hτ, hτeq⟩ := hstrict.1 (applyGround σp p) ⟨σp, hσp_ne, rfl⟩
        have hlen_τ : (applyGround τ q).length = q.length + 1 := by
          rw [hτeq, length_applyGround_unit hσp1 p, hd1]
        obtain ⟨u, hu, hocc, σq, hσq1, hσq_eq⟩ := length_plus_one_from_expandVar1 a₀ hτ hlen_τ
        have hu_sing : u ∈ singleVars q := mem_singleVars_iff.mpr ⟨hu, hocc⟩
        have hpat_len : (expandVar1 u (maxVar q) q).length = p.length := by rw [expandVar1_length, hocc, hd1]
        have hmatch := hσq_eq.trans hτeq
        obtain ⟨τ', hτ'_mem, hτ'_eq⟩ := alpha_pat_match_in_choicesSubsts alph a₀ ha0 hpat_len hσp hσq1 hmatch
        exact List.mem_flatMap.mpr ⟨u, hu_sing, List.mem_map.mpr ⟨τ', hτ'_mem, hτ'_eq⟩⟩
      have hwordsFor_len : ∀ u, (wordsFor u).length ≤ A ^ (numVars q + 1) := by
        intro u
        dsimp [wordsFor]; rw [List.length_map]
        have h1 := choicesSubsts_length_le_of (vars (expandVar1 u (maxVar q) q))
          (alphaChoicesForVar p (expandVar1 u (maxVar q) q) alph) a₀ A
          (alphaChoicesForVar_length_le p (expandVar1 u (maxVar q) q) alph (by omega))
        have h2 := expandVar1_vars_le u (maxVar q) q
        unfold numVars at h2 ⊢
        exact Nat.le_trans h1 (Nat.pow_le_pow_right (by omega : 0 < A) h2)
      have hall_len : allCandWords.length ≤ (singleVars q).length * A ^ (numVars q + 1) := by
        dsimp [allCandWords]; rw [List.length_flatMap]
        exact sum_map_const_le (singleVars q) (A ^ (numVars q + 1)) (fun u => (wordsFor u).length)
          (fun u _ => hwordsFor_len u)
      have hle_vp := nodup_length_le_of_subset hvp_nd hall_sub
      rw [hvp_len] at hle_vp
      have hpow_ge : A ^ (numVars q + 2) ≤ A ^ numVars p :=
        Nat.pow_le_pow_right (by omega : 0 < A) hdiff
      have hA_pos : 0 < A := by omega
      have hsing_leA : (singleVars q).length ≤ A := hsing
      have hsing_eqA : (singleVars q).length = A := by
        apply Classical.byContradiction
        intro hneA
        have hs_lt : (singleVars q).length ≤ A - 1 := by omega
        have hmul := Nat.mul_le_mul_right (A ^ (numVars q + 1)) hs_lt
        have hpow_strict : (A - 1) * A ^ (numVars q + 1) < A ^ (numVars q + 2) := by
          rw [show numVars q + 2 = (numVars q + 1) + 1 by omega, Nat.pow_succ A (numVars q + 1), Nat.mul_comm _ A]
          exact Nat.mul_lt_mul_of_pos_right (by omega : A - 1 < A) (Nat.pow_pos (by omega))
        exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_trans hpow_ge hle_vp) (Nat.le_trans hall_len hmul)) hpow_strict) (Nat.lt_irrefl _)
      have hvp_eq : numVars p = numVars q + 2 := by
        apply Classical.byContradiction
        intro hne
        have hvp_ge3 : numVars q + 3 ≤ numVars p := by omega
        have hpow3 : A ^ (numVars q + 3) ≤ A ^ numVars p := Nat.pow_le_pow_right (by omega : 0 < A) hvp_ge3
        have hAmul : A * A ^ (numVars q + 1) = A ^ (numVars q + 2) := by
          rw [show numVars q + 2 = (numVars q + 1) + 1 by omega, Nat.pow_succ A (numVars q + 1), Nat.mul_comm]
        have hpow_strict : A ^ (numVars q + 2) < A ^ (numVars q + 3) :=
          Nat.pow_lt_pow_right (by omega : 1 < A) (by omega)
        rw [hsing_eqA, hAmul] at hall_len
        exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans hpow3 (Nat.le_trans hle_vp hall_len)) hpow_strict) (Nat.lt_irrefl _)
      match hsq : singleVars q with
      | [] =>
          have h0 : (singleVars q).length = 0 := by rw [hsq]; rfl
          rw [h0] at hsing_eqA; dsimp [A] at hsing_eqA; omega
      | [_] =>
          have h1 : (singleVars q).length = 1 := by rw [hsq]; rfl
          rw [h1] at hsing_eqA; dsimp [A] at hsing_eqA; omega
      | u₁ :: u₂ :: rest =>
          have hAmul : A * A ^ (numVars q + 1) = A ^ (numVars q + 2) := by
            rw [show numVars q + 2 = (numVars q + 1) + 1 by omega, Nat.pow_succ A (numVars q + 1), Nat.mul_comm]
          have hrest_len : (rest.flatMap wordsFor).length ≤ rest.length * A ^ (numVars q + 1) := by
            rw [List.length_flatMap]
            exact sum_map_const_le rest (A ^ (numVars q + 1)) (fun u => (wordsFor u).length)
              (fun u _ => hwordsFor_len u)
          have hlen_sq : rest.length + 2 = A := by
            have := congrArg List.length hsq
            simp only [List.length_cons] at this
            omega
          have hall_eq : allCandWords = wordsFor u₁ ++ wordsFor u₂ ++ rest.flatMap wordsFor := by
            simp [allCandWords, hsq, List.append_assoc]
          have hvp_sz : vpWords.length = A ^ (numVars q + 2) := by rw [hvp_len, hvp_eq]
          have hsub_all : ∀ w ∈ vpWords, w ∈ wordsFor u₁ ++ wordsFor u₂ ++ rest.flatMap wordsFor :=
            fun w hw => hall_eq ▸ hall_sub w hw
          have hall_le_sz : (wordsFor u₁ ++ wordsFor u₂ ++ rest.flatMap wordsFor).length ≤ A ^ (numVars q + 2) := by
            rw [← hall_eq]; rw [hsing_eqA, hAmul] at hall_len; exact hall_len
          have hlen_ge := nodup_length_le_of_subset hvp_nd hsub_all
          have hlen_eq : vpWords.length = (wordsFor u₁ ++ wordsFor u₂ ++ rest.flatMap wordsFor).length := by omega
          have hpig := nodup_pigeonhole vpWords (wordsFor u₁ ++ wordsFor u₂ ++ rest.flatMap wordsFor)
            hvp_nd hlen_eq hsub_all
          have hall_in_vp := hpig.1
          have hnd_all := hpig.2
          have hs1_len : (wordsFor u₁).length ≤ A ^ (numVars q + 1) := hwordsFor_len u₁
          have hs2_len : (wordsFor u₂).length ≤ A ^ (numVars q + 1) := hwordsFor_len u₂
          have hA_split : A ^ (numVars q + 1) + A ^ (numVars q + 1) + rest.length * A ^ (numVars q + 1) =
              A ^ (numVars q + 2) := by
            calc A ^ (numVars q + 1) + A ^ (numVars q + 1) + rest.length * A ^ (numVars q + 1)
                = 2 * A ^ (numVars q + 1) + rest.length * A ^ (numVars q + 1) := by omega
              _ = (2 + rest.length) * A ^ (numVars q + 1) := (Nat.add_mul 2 rest.length _).symm
              _ = A * A ^ (numVars q + 1) := by rw [show 2 + rest.length = A by omega]
              _ = A ^ (numVars q + 2) := hAmul
          have ha := @List.length_append _ (wordsFor u₁ ++ wordsFor u₂) (rest.flatMap wordsFor)
          have hb := @List.length_append _ (wordsFor u₁) (wordsFor u₂)
          have hs1_eq : (wordsFor u₁).length = A ^ (numVars q + 1) := by omega
          have hs2_eq : (wordsFor u₂).length = A ^ (numVars q + 1) := by omega
          have hnd_12 : (wordsFor u₁ ++ wordsFor u₂).Nodup := (List.nodup_append.mp hnd_all).1
          have hconst_agree : ∀ (u : Nat), u ∈ singleVars q → (wordsFor u).length = A ^ (numVars q + 1) →
              (∀ w ∈ wordsFor u, w ∈ vpWords) →
              applyGround (fun _ => [a₀]) p ∈ wordsFor u := by
            intro u hu_sing hulen hu_in_vp
            let pat := expandVar1 u (maxVar q) q
            have hu_occ : varOcc u q = 1 := (mem_singleVars_iff.mp hu_sing).2
            have hpat_len : pat.length = p.length := by dsimp [pat]; rw [expandVar1_length, hu_occ, hd1]
            have hch_all : ∀ v ∈ vars pat, ∀ w ∈ alphaChoicesForVar p pat alph v, w.length = 1 :=
              fun v _ => alphaChoicesForVar_unit p pat alph v
            have hch_len_full : ∀ v ∈ vars pat, (alphaChoicesForVar p pat alph v).length = A := by
              intro v hv
              apply Classical.byContradiction
              intro hne_A
              have hlen1 : (alphaChoicesForVar p pat alph v).length ≤ 1 := by
                dsimp [alphaChoicesForVar] at hne_A ⊢
                cases hfp : (List.zip pat p).find? (fun pr => match pr.1 with | Token.var w => w == v | _ => false) with
                | none => rw [hfp] at hne_A; simp [alph, A] at hne_A
                | some pr =>
                    rw [hfp] at hne_A; obtain ⟨_, t₂⟩ := pr
                    cases t₂ with | const _ => simp | var _ => simp [alph, A] at hne_A
              have hle_sub : (choicesSubsts (vars pat) (alphaChoicesForVar p pat alph) a₀).length ≤
                  A ^ ((vars pat).length - 1) := by
                have hgen : ∀ vs : List Nat, vs.Nodup → v ∈ vs →
                    (choicesSubsts vs (alphaChoicesForVar p pat alph) a₀).length ≤ A ^ (vs.length - 1) := by
                  intro vs hnd_vs hv_in
                  induction vs with
                  | nil => cases hv_in
                  | cons a as ih =>
                      have hnd_vs' := List.nodup_cons.mp hnd_vs
                      simp only [choicesSubsts, List.length_flatMap]
                      have hmap_len : ∀ l : List (List α),
                          (l.map (fun val => ((choicesSubsts as (alphaChoicesForVar p pat alph) a₀).map
                            (fun σ x => if x = a then val else σ x)).length)).sum =
                          l.length * (choicesSubsts as (alphaChoicesForVar p pat alph) a₀).length := by
                        intro l; induction l with
                        | nil => simp
                        | cons _ xs ihx =>
                            simp only [List.length_map] at ihx
                            simp only [List.map_cons, List.sum_cons, List.length_map, List.length_cons]
                            rw [ihx, Nat.add_mul, Nat.one_mul]; omega
                      rw [hmap_len]
                      cases List.mem_cons.mp hv_in with
                      | inl hva =>
                          subst hva
                          have hrest := choicesSubsts_length_le_of as (alphaChoicesForVar p pat alph) a₀ A
                            (alphaChoicesForVar_length_le p pat alph (by omega))
                          have hmul := Nat.mul_le_mul hlen1 hrest
                          simp only [List.length_cons, Nat.add_sub_cancel, Nat.one_mul] at hmul ⊢
                          exact hmul
                      | inr hvas =>
                          have hrest := ih hnd_vs'.2 hvas
                          have haA := alphaChoicesForVar_length_le p pat alph (by omega) a
                          have has_pos : 1 ≤ as.length := len_pos_of_ne_nil (fun h => by rw [h] at hvas; cases hvas)
                          have hmul := Nat.mul_le_mul haA hrest
                          simp only [List.length_cons, Nat.add_sub_cancel]
                          have hpow : A * A ^ (as.length - 1) = A ^ as.length := by
                            have heq_as : as.length = (as.length - 1) + 1 := by omega
                            calc A * A ^ (as.length - 1) = A ^ (as.length - 1) * A := Nat.mul_comm _ _
                              _ = A ^ ((as.length - 1) + 1) := (Nat.pow_succ _ _).symm
                              _ = A ^ as.length := by rw [← heq_as]
                          exact Nat.le_trans hmul (Nat.le_of_eq hpow)
                exact hgen (vars pat) (vars_nodup pat) hv
              have hpat_vars : (vars pat).length ≤ numVars q + 1 := expandVar1_vars_le u (maxVar q) q
              have hpow_le : A ^ ((vars pat).length - 1) ≤ A ^ numVars q :=
                Nat.pow_le_pow_right (by omega : 0 < A) (by omega)
              have hpow_lt : A ^ numVars q < A ^ (numVars q + 1) := by
                have hA_gt1 : 1 < A := by omega
                calc A ^ numVars q = A ^ numVars q * 1 := (Nat.mul_one _).symm
                  _ < A ^ numVars q * A := Nat.mul_lt_mul_of_pos_left hA_gt1 (Nat.pow_pos hA_pos)
                  _ = A ^ (numVars q + 1) := (Nat.pow_succ _ _).symm
              have hlen_w : (wordsFor u).length ≤ (choicesSubsts (vars pat) (alphaChoicesForVar p pat alph) a₀).length := by
                dsimp [wordsFor]; rw [List.length_map]; exact Nat.le_refl _
              exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_of_eq hulen.symm) (Nat.le_trans hlen_w (Nat.le_trans hle_sub hpow_le))) hpow_lt) (Nat.lt_irrefl _)
            have hch_eq_alph : ∀ v ∈ vars pat, alphaChoicesForVar p pat alph v = alph.map (fun a => [a]) := by
              intro v hv
              have hlen_v := hch_len_full v hv
              dsimp [alphaChoicesForVar] at hlen_v ⊢
              cases hfp : (List.zip pat p).find? (fun pr => match pr.1 with | Token.var w => w == v | _ => false) with
              | none => rfl
              | some pr =>
                  rw [hfp] at hlen_v; obtain ⟨_, t₂⟩ := pr
                  cases t₂ with
                  | const c => simp at hlen_v; omega
                  | var _ => rfl
            obtain ⟨σ₀, hσ₀_mem, hσ₀_eq⟩ := mem_choicesSubsts_of_agree (a₀ := a₀) (σ := fun _ => [a₀])
              (vs := vars pat) (ch := alphaChoicesForVar p pat alph)
              (fun v hv => by rw [hch_eq_alph v hv]; exact List.mem_map.mpr ⟨a₀, ha0, rfl⟩)
            have hw₀_in : applyGround (fun _ => [a₀]) pat ∈ wordsFor u := by
              have heq_ag : applyGround σ₀ pat = applyGround (fun _ => [a₀]) pat :=
                applyGround_congr (fun v hv => hσ₀_eq v (mem_vars_iff.mpr hv))
              rw [← heq_ag]; exact List.mem_map.mpr ⟨σ₀, hσ₀_mem, rfl⟩
            have hpt : ∀ i (hi : i < p.length) c,
                p[i]'hi = Token.const c → pat[i]'(hpat_len ▸ hi) = Token.const c := by
              intro i hi c hpi
              have hforce : ∀ σ ∈ choicesSubsts (vars pat) (alphaChoicesForVar p pat alph) a₀,
                  ∀ (hσ1 : ∀ x, (σ x).length = 1),
                  (applyGround σ pat)[i]'(by rw [length_applyGround_unit hσ1 pat, hpat_len]; exact hi) = c := by
                intro σ hσ hσ1
                have hw_vp : applyGround σ pat ∈ vpWords := hu_in_vp _ (List.mem_map.mpr ⟨σ, hσ, rfl⟩)
                obtain ⟨σp, hσp, hσp_eq⟩ := List.mem_map.mp hw_vp
                have hσp1 := choicesSubsts_unit (vars p) chP a₀ hchP_u σp hσp
                have hi_pat_w : i < (applyGround σ pat).length := by rw [length_applyGround_unit hσ1 pat, hpat_len]; exact hi
                have hi_p_w : i < (applyGround σp p).length := by rw [length_applyGround_unit hσp1 p]; exact hi
                have h1 : (applyGround σ pat)[i]'hi_pat_w = (applyGround σp p)[i]'hi_p_w := by simp only [hσp_eq]
                rw [getElem_applyGround_unit hσp1 p i hi hi_p_w, hpi] at h1
                exact h1
              cases hpati : pat[i]'(hpat_len ▸ hi) with
              | const d =>
                  obtain ⟨σ₀', hσ₀'_mem, _⟩ := mem_choicesSubsts_of_agree (a₀ := a₀) (σ := fun _ => [a₀])
                    (vs := vars pat) (ch := alphaChoicesForVar p pat alph)
                    (fun v hv => by rw [hch_eq_alph v hv]; exact List.mem_map.mpr ⟨a₀, ha0, rfl⟩)
                  have hσ₀'1 := choicesSubsts_unit (vars pat) (alphaChoicesForVar p pat alph) a₀ hch_all σ₀' hσ₀'_mem
                  have hi_w : i < (applyGround σ₀' pat).length := by rw [length_applyGround_unit hσ₀'1 pat, hpat_len]; exact hi
                  have hf := hforce σ₀' hσ₀'_mem hσ₀'1
                  rw [getElem_applyGround_unit hσ₀'1 pat i (hpat_len ▸ hi) hi_w, hpati] at hf
                  dsimp at hf; rw [hf]
              | var v =>
                  exfalso
                  have hv_pat : v ∈ vars pat := by rw [mem_vars_iff, ← hpati]; exact List.getElem_mem (hpat_len ▸ hi)
                  obtain ⟨τ₀, hτ₀_mem, hτ₀_eq⟩ := mem_choicesSubsts_of_agree (a₀ := a₀)
                    (σ := fun _ => [a₀]) (vs := vars pat) (ch := alphaChoicesForVar p pat alph)
                    (fun w hw => by rw [hch_eq_alph w hw]; exact List.mem_map.mpr ⟨a₀, ha0, rfl⟩)
                  obtain ⟨τ₁, hτ₁_mem, hτ₁_eq⟩ := mem_choicesSubsts_of_agree (a₀ := a₀)
                    (σ := fun x => if x = v then [a₁] else [a₀]) (vs := vars pat) (ch := alphaChoicesForVar p pat alph)
                    (fun w hw => by
                      rw [hch_eq_alph w hw]; by_cases hwv : w = v
                      · simp only [hwv, ite_true]; exact List.mem_map.mpr ⟨a₁, ha1, rfl⟩
                      · simp only [hwv, ite_false]; exact List.mem_map.mpr ⟨a₀, ha0, rfl⟩)
                  have hτ₀1 := choicesSubsts_unit (vars pat) (alphaChoicesForVar p pat alph) a₀ hch_all τ₀ hτ₀_mem
                  have hτ₁1 := choicesSubsts_unit (vars pat) (alphaChoicesForVar p pat alph) a₀ hch_all τ₁ hτ₁_mem
                  have hi_0 : i < (applyGround τ₀ pat).length := by rw [length_applyGround_unit hτ₀1 pat, hpat_len]; exact hi
                  have hi_1 : i < (applyGround τ₁ pat).length := by rw [length_applyGround_unit hτ₁1 pat, hpat_len]; exact hi
                  have hf0 := hforce τ₀ hτ₀_mem hτ₀1
                  have hf1 := hforce τ₁ hτ₁_mem hτ₁1
                  rw [getElem_applyGround_unit hτ₀1 pat i (hpat_len ▸ hi) hi_0, hpati] at hf0
                  rw [getElem_applyGround_unit hτ₁1 pat i (hpat_len ▸ hi) hi_1, hpati] at hf1
                  dsimp at hf0 hf1
                  have h0v : τ₀ v = [a₀] := hτ₀_eq v hv_pat
                  have h1v : τ₁ v = [a₁] := by simpa using hτ₁_eq v hv_pat
                  simp [h0v] at hf0; simp [h1v] at hf1
                  exact h01 (hf0.trans hf1.symm)
            have htc_pat : totalConsts pat ≤ totalConsts p := by
              dsimp [pat]; rw [expandVar1_totalConsts]
              exact totalConsts_le_of_langSub a₀ a₁ h01 hstrict.1
            have hag_eq := const_agree_of_totalConsts_le a₀ pat p hpat_len hpt htc_pat
            rw [← hag_eq]; exact hw₀_in
          have hu1_sing : u₁ ∈ singleVars q := by rw [hsq]; simp
          have hu2_sing : u₂ ∈ singleVars q := by rw [hsq]; simp
          have hw1 := hconst_agree u₁ hu1_sing hs1_eq (fun w hw => hall_in_vp w (List.mem_append_left _ (List.mem_append_left _ hw)))
          have hw2 := hconst_agree u₂ hu2_sing hs2_eq (fun w hw => hall_in_vp w (List.mem_append_left _ (List.mem_append_right _ hw)))
          exact (List.nodup_append.mp hnd_12).2.2 _ hw1 _ hw2 rfl

theorem alphaWords_card_le_qCompBound {α : Type} [DecidableEq α]
    (alpha : List α) (hnd : alpha.Nodup) (ha2 : 2 ≤ alpha.length)
    {p q : Pattern α} (hsub : LangSub p q) (_hnot : ¬ IsRegular q) (_hd : 1 ≤ p.length - q.length) :
    ∀ r, r ∈ vars q → 2 ≤ varOcc r q → 2 ≤ numVars q →
      alpha.length ^ numVars p ≤
        ((List.range ((p.length - q.length) / 2 + 1)).map (fun tr =>
          binChoose ((p.length - q.length) - 2 * tr + (numVars q - 2)) (numVars q - 2) *
            alpha.length ^ (numVars q + (p.length - q.length) - tr))).sum := by
  intro r hr_in hocc_r hnv2
  match alpha with
  | [] => simp at ha2
  | a₀ :: rest_a =>
      have ha0 : a₀ ∈ (a₀ :: rest_a) := List.mem_cons_self ..
      let alph := a₀ :: rest_a
      let A := alph.length
      have hA_pos : 1 ≤ A := by simp [A, alph]
      let d := p.length - q.length
      let vs := (vars q).erase r
      let qs := r :: vs
      have hr_not_vs : r ∉ vs := not_mem_erase_self_of_nodup (vars_nodup q)
      have hvs_nd : vs.Nodup := nodup_erase_of_nodup (vars_nodup q)
      have hqs_nd : qs.Nodup := List.nodup_cons.mpr ⟨hr_not_vs, hvs_nd⟩
      have hqs_mem : ∀ v, Token.var v ∈ q → v ∈ qs := fun v hv => by
        have hv' : v ∈ vars q := mem_vars_iff.mpr hv
        by_cases hvr : v = r
        · subst hvr; exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (mem_erase_of_mem_ne hv' hvr)
      have hvs_len : vs.length + 1 = numVars q := erase_length_of_mem hr_in
      let chP : Nat → List (List α) := fun _ => alph.map (fun a => [a])
      have hchP_u : ∀ v ∈ vars p, ∀ w ∈ chP v, w.length = 1 := fun _ _ w hw => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hw; rfl
      have hchP_len : ∀ v, (chP v).length = A := fun _ => by simp [chP, A]
      let vpWords := (choicesSubsts (vars p) chP a₀).map (fun σ => applyGround σ p)
      have hvp_nd : vpWords.Nodup := alphaWords_nodup alph hnd a₀ p
      have hvp_len : vpWords.length = A ^ numVars p := by
        dsimp [vpWords, numVars]; rw [List.length_map, choicesSubsts_length_eq (vars p) chP a₀ A hchP_len]
      let wordsForVec : Nat → List Nat → List (List α) := fun tr us =>
        let lenFn : Nat → Nat := fun v => lookupEx r tr (fun x => varOcc x q) (vs.zip us) v + 1
        (choicesSubsts qs (fun v => alphaPosStrings p alph (firstOffset lenFn q 0 v) (lenFn v)) a₀).map
          (fun σ => applyGround σ q)
      have hwords_len : ∀ tr us, vs.length = us.length →
          (wordsForVec tr us).length ≤ A ^ (numVars q + tr + us.sum) := by
        intro tr us hlen_u
        dsimp [wordsForVec]; rw [List.length_map]
        let lenFn : Nat → Nat := fun v => lookupEx r tr (fun x => varOcc x q) (vs.zip us) v + 1
        have hch : ∀ v ∈ qs, (alphaPosStrings p alph (firstOffset lenFn q 0 v) (lenFn v)).length ≤ A ^ lenFn v :=
          fun v _ => alphaPosStrings_length_le p alph hA_pos (lenFn v) (firstOffset lenFn q 0 v)
        have hcs := choicesSubsts_length_pow_le_base A qs
          (fun v => alphaPosStrings p alph (firstOffset lenFn q 0 v) (lenFn v)) a₀ lenFn hch
        have hlex : (qs.map lenFn).sum ≤ numVars q + tr + us.sum := by
          have hlookup_r : lenFn r = tr + 1 := by simp [lenFn, lookupEx]
          have hmap_qs : (qs.map lenFn).sum =
              (tr + 1) + (vs.map (fun v => lookupEx r tr (fun x => varOcc x q) (vs.zip us) v + 1)).sum := by
            simp only [qs, List.map_cons, List.sum_cons, hlookup_r]; rfl
          have hsplit_vs := list_sum_map_lookup_add_one vs (fun v => lookupEx r tr (fun x => varOcc x q) (vs.zip us) v)
          have hle_vs := sum_lookupEx_le r tr (fun x => varOcc x q) vs us hvs_nd hr_not_vs hlen_u
          rw [hmap_qs, hsplit_vs]; omega
        exact Nat.le_trans hcs (Nat.pow_le_pow_right hA_pos hlex)
      have hmem_vec : ∀ w ∈ vpWords, ∃ tr, tr ≤ d / 2 ∧
          ∃ us, us.length = vs.length ∧ varOcc r q * tr + us.sum = d ∧ w ∈ wordsForVec tr us := by
        intro w hw
        obtain ⟨σp, hσp, rfl⟩ := List.mem_map.mp hw
        have hσp1 := choicesSubsts_unit (vars p) chP a₀ hchP_u σp hσp
        have hσp_ne : NonErasing σp := fun z e => by have h := hσp1 z; rw [e] at h; simp at h
        have hσp_v := alphaSubsts_vals alph a₀ ha0 (vars p) hσp
        obtain ⟨τ, hτ, hτeq⟩ := hsub (applyGround σp p) ⟨σp, hσp_ne, rfl⟩
        have hw_len : (applyGround τ q).length = q.length + d := by
          rw [hτeq, length_applyGround_unit hσp1 p]
          have := length_le_of_langSub a₀ hsub; dsimp [d]; omega
        have hex_sum := applyGround_excess_sum τ hτ q qs hqs_nd hqs_mem
        let tr := (τ r).length - 1
        let us := vs.map (fun x => varOcc x q * ((τ x).length - 1))
        have hsum_qs : (qs.map (fun v => varOcc v q * ((τ v).length - 1))).sum =
            varOcc r q * tr + us.sum := by simp [qs, us, tr]
        have htot : varOcc r q * tr + us.sum = d := by omega
        have h2tr : 2 * tr ≤ d := by have hm := Nat.mul_le_mul_right tr hocc_r; omega
        have htr_div : tr ≤ d / 2 := (Nat.le_div_iff_mul_le (by omega : 0 < 2)).mpr (by omega)
        refine ⟨tr, htr_div, us, by simp [us], htot, ?_⟩
        let lenFn : Nat → Nat := fun v => lookupEx r tr (fun x => varOcc x q) (vs.zip us) v + 1
        have hτ_lenFn : ∀ v ∈ qs, (τ v).length = lenFn v := by
          intro v hv
          have htv : 1 ≤ (τ v).length := len_pos_of_ne_nil (hτ v)
          cases List.mem_cons.mp hv with
          | inl hvr => subst hvr; simp only [lenFn, lookupEx, ite_true, tr]; omega
          | inr hvs =>
              have hocc_pos : ∀ x, x ∈ vs → 1 ≤ varOcc x q := fun x hx =>
                one_le_varOcc_of_mem (mem_vars_iff.mp (List.mem_of_mem_erase hx))
              have hlk := lookupEx_zip_mem r tr (fun x => varOcc x q) (fun x => (τ x).length - 1)
                vs hocc_pos hvs_nd hr_not_vs v hvs
              simp only [lenFn]; rw [hlk]; omega
        have hw_char : ∀ k c, tokAt (applyGround σp p) k = some c → c ∈ alphaCharChoices p alph k :=
          fun k c hc => tokAt_applyGround_alpha_mem alph hσp1 hσp_v p k c hc
        have hch_mem : ∀ v ∈ qs, τ v ∈ alphaPosStrings p alph (firstOffset lenFn q 0 v) (lenFn v) := by
          intro v hv
          have hv_q : Token.var v ∈ q := by
            cases List.mem_cons.mp hv with
            | inl h => subst h; exact mem_vars_iff.mp hr_in
            | inr h => exact mem_vars_iff.mp (List.mem_of_mem_erase h)
          have hlen_r : ∀ wv, Token.var wv ∈ q → (τ wv).length = lenFn wv :=
            fun wv hwv => hτ_lenFn wv (hqs_mem wv hwv)
          obtain ⟨htake, hbound⟩ := drop_take_firstOffset τ lenFn q [] [] v hlen_r hv_q
          simp only [List.nil_append, List.append_nil, List.length_nil] at htake hbound
          have hbound_w : firstOffset lenFn q 0 v + lenFn v ≤ (applyGround σp p).length := by
            rw [← hτeq]; exact hbound
          have hmem_s := slice_mem_alphaPosStrings p alph (applyGround σp p) hw_char (lenFn v)
            (firstOffset lenFn q 0 v) hbound_w
          rw [← hτeq, htake] at hmem_s
          exact hmem_s
        obtain ⟨σ, hσ_mem, hσ_eq⟩ := mem_choicesSubsts_of_agree (a₀ := a₀) hch_mem
        dsimp [wordsForVec]
        refine List.mem_map.mpr ⟨σ, hσ_mem, ?_⟩
        rw [← hτeq]
        apply applyGround_congr
        intro v hv_q
        exact hσ_eq v (hqs_mem v hv_q)
      have hvs_pos : 1 ≤ vs.length := by omega
      let m := numVars q - 2
      have hm_eq : vs.length = m + 1 := by dsimp [m]; omega
      let candForTr : Nat → List (List α) := fun tr =>
        (compsExact (m + 1) (d - varOcc r q * tr)).flatMap (fun us => wordsForVec tr us)
      let allCand := (List.range (d / 2 + 1)).flatMap candForTr
      have hsub_all : ∀ w ∈ vpWords, w ∈ allCand := by
        intro w hw
        obtain ⟨tr, htr_le, us, hus_len, hus_sum, hw_mem⟩ := hmem_vec w hw
        simp only [allCand, List.mem_flatMap, List.mem_range]
        refine ⟨tr, by omega, ?_⟩
        dsimp [candForTr]
        exact List.mem_flatMap.mpr ⟨us, mem_compsExact (m + 1) (d - varOcc r q * tr) us (by omega) (by omega), hw_mem⟩
      have hle := nodup_length_le_of_subset hvp_nd hsub_all
      have hall_len : allCand.length ≤ ((List.range (d / 2 + 1)).map (fun tr =>
          binChoose (d - 2 * tr + (numVars q - 2)) (numVars q - 2) * A ^ (numVars q + d - tr))).sum := by
        dsimp [allCand]; rw [List.length_flatMap]
        apply sum_map_le
        intro tr htr
        have htr_lt : tr < d / 2 + 1 := List.mem_range.mp htr
        have htr_le : tr ≤ d / 2 := by omega
        dsimp [candForTr]; rw [List.length_flatMap]
        let sumU := d - varOcc r q * tr
        have hcl := compsExact_length m sumU
        have hsum_le_2 : sumU ≤ d - 2 * tr := by
          dsimp [sumU]; have := Nat.mul_le_mul_right tr hocc_r; omega
        have hbin_mono : binChoose (sumU + (numVars q - 2)) (numVars q - 2) ≤
            binChoose (d - 2 * tr + (numVars q - 2)) (numVars q - 2) :=
          binChoose_mono_left (numVars q - 2) (by omega)
        have hbound_us := sum_map_const_le (compsExact (m + 1) sumU) (A ^ (numVars q + d - tr))
          (fun us => (wordsForVec tr us).length)
          (fun us hus => by
            have hsp := compsExact_mem_spec (m + 1) sumU hus
            have hwl := hwords_len tr us (by omega)
            have hsum_bound : numVars q + tr + us.sum ≤ numVars q + d - tr := by
              rw [hsp.2]; dsimp [sumU]; omega
            exact Nat.le_trans hwl (Nat.pow_le_pow_right hA_pos hsum_bound))
        have hcl' : binChoose (sumU + m) m = binChoose (sumU + (numVars q - 2)) (numVars q - 2) := rfl
        rw [hcl, hcl'] at hbound_us
        exact Nat.le_trans hbound_us (Nat.mul_le_mul_right _ hbin_mono)
      rw [hvp_len] at hle
      exact Nat.le_trans hle hall_len

theorem geo_sum_base_lt (A M : Nat) (hA : 2 ≤ A) :
    ∀ m : Nat, m ≤ M →
      (A - 1) * ((List.range (m + 1)).map (fun tr => A ^ (M - tr))).sum + A ^ (M - m) = A ^ (M + 1)
  | 0, _ => by
      simp only [List.range_succ, List.range_zero, List.nil_append, List.map_singleton, List.sum_singleton, Nat.sub_zero]
      calc (A - 1) * A ^ M + A ^ M = (A - 1 + 1) * A ^ M := by rw [Nat.add_mul, Nat.one_mul]
        _ = A * A ^ M := by rw [show A - 1 + 1 = A by omega]
        _ = A ^ (M + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
  | m + 1, hm => by
      have ih := geo_sum_base_lt A M hA m (by omega)
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, Nat.mul_add]
      have hstep : (A - 1) * A ^ (M - (m + 1)) + A ^ (M - (m + 1)) = A ^ (M - m) := by
        have heq : M - m = (M - (m + 1)) + 1 := by omega
        calc (A - 1) * A ^ (M - (m + 1)) + A ^ (M - (m + 1))
            = (A - 1 + 1) * A ^ (M - (m + 1)) := by rw [Nat.add_mul, Nat.one_mul]
          _ = A * A ^ (M - (m + 1)) := by rw [show A - 1 + 1 = A by omega]
          _ = A ^ ((M - (m + 1)) + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
          _ = A ^ (M - m) := by rw [← heq]
      omega

theorem three_mul_binChoose_lt_two_pow_three : ∀ r d : Nat, 2 * r + 2 ≤ d →
    3 * binChoose (d + r) r < 2 * 3 ^ d := by
  intro r
  have hbase : ∀ r : Nat, 3 * binChoose (2 * r + 2 + r) r < 2 * 3 ^ (2 * r + 2) := by
    intro r'
    induction r' with
    | zero => decide
    | succ r' ih =>
        have h1 := (binChoose_absorp (3 * r' + 4) r').1
        have h2 := (binChoose_absorp (3 * r' + 3) r').2 (by omega)
        have h3 := (binChoose_absorp (3 * r' + 2) r').2 (by omega)
        simp only [show 3 * r' + 4 + 1 = 3 * r' + 5 by omega,
                   show 3 * r' + 3 + 1 = 3 * r' + 4 by omega,
                   show 3 * r' + 2 + 1 = 3 * r' + 3 by omega,
                   show 3 * r' + 4 - r' = 2 * r' + 4 by omega,
                   show 3 * r' + 3 - r' = 2 * r' + 3 by omega,
                   show 2 * (r' + 1) + 2 + (r' + 1) = 3 * r' + 5 by omega,
                   show 2 * r' + 2 + r' = 3 * r' + 2 by omega] at ih h1 h2 h3 ⊢
        let a0 := r' + 1; let a1 := 2 * r' + 4; let a2 := 2 * r' + 3
        let b0 := 3 * r' + 5; let b1 := 3 * r' + 4; let b2 := 3 * r' + 3
        let den := a0 * a1 * a2; let num := b0 * b1 * b2
        have hden_pos : 0 < den := by dsimp [den, a0, a1, a2]; exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
        have hnum_pos : 0 < num := by dsimp [num, b0, b1, b2]; exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
        have hlhs_eq : den * (3 * binChoose (3 * r' + 5) (r' + 1)) =
            num * (3 * binChoose (3 * r' + 2) r') := by
          have chain : (a0 * a1 * a2) * binChoose (3 * r' + 5) (r' + 1) =
              (b0 * b1 * b2) * binChoose (3 * r' + 2) r' := by
            calc (a0 * a1 * a2) * binChoose (3 * r' + 5) (r' + 1)
                = (a1 * a2) * (a0 * binChoose (3 * r' + 5) (r' + 1)) := by ac_rfl
              _ = (a1 * a2) * (b0 * binChoose (3 * r' + 4) r') := by rw [h1]
              _ = b0 * a2 * (a1 * binChoose (3 * r' + 4) r') := by ac_rfl
              _ = b0 * a2 * (b1 * binChoose (3 * r' + 3) r') := by rw [h2]
              _ = (b0 * b1) * (a2 * binChoose (3 * r' + 3) r') := by ac_rfl
              _ = (b0 * b1) * (b2 * binChoose (3 * r' + 2) r') := by rw [h3]
              _ = (b0 * b1 * b2) * binChoose (3 * r' + 2) r' := by ac_rfl
          calc den * (3 * binChoose (3 * r' + 5) (r' + 1))
              = 3 * (den * binChoose (3 * r' + 5) (r' + 1)) := by ac_rfl
            _ = 3 * (num * binChoose (3 * r' + 2) r') := by dsimp [den, num]; rw [chain]
            _ = num * (3 * binChoose (3 * r' + 2) r') := by ac_rfl
        have hf0 : 2 * b0 ≤ 3 * a1 := by dsimp [b0, a1]; omega
        have hf1 : b1 ≤ 2 * a2 := by dsimp [b1, a2]; omega
        have hf2 : b2 ≤ 3 * a0 := by dsimp [b2, a0]; omega
        have hmul_f := Nat.mul_le_mul (Nat.mul_le_mul hf0 hf1) hf2
        have hnum_le : num ≤ 9 * den := by
          have e1 : 2 * num = (2 * b0) * b1 * b2 := by dsimp [num]; ac_rfl
          have e2 : 2 * (9 * den) = (3 * a1) * (2 * a2) * (3 * a0) := by
            dsimp [den]; rw [show 2 * (9 * (a0 * a1 * a2)) = (3 * a1) * (2 * a2) * (3 * a0) by ac_rfl]
          have h2le : 2 * num ≤ 2 * (9 * den) := by rw [e1, e2]; exact hmul_f
          exact Nat.le_of_mul_le_mul_left h2le (by omega)
        have hstep1 := Nat.mul_lt_mul_of_pos_left ih hnum_pos
        have hstep2 := Nat.mul_le_mul_right (2 * 3 ^ (2 * r' + 2)) hnum_le
        have hpow9 : 9 * (2 * 3 ^ (2 * r' + 2)) = 2 * 3 ^ (2 * r' + 2 + 2) := by
          calc 9 * (2 * 3 ^ (2 * r' + 2)) = 2 * (3 ^ 2 * 3 ^ (2 * r' + 2)) := by
                rw [show (9 : Nat) = 3 ^ 2 by decide]; ac_rfl
            _ = 2 * 3 ^ (2 * r' + 2 + 2) := by rw [← Nat.pow_add, Nat.add_comm 2 (2 * r' + 2)]
        have hlt_den : den * (3 * binChoose (3 * r' + 5) (r' + 1)) < den * (2 * 3 ^ (2 * r' + 2 + 2)) := by
          calc den * (3 * binChoose (3 * r' + 5) (r' + 1))
              = num * (3 * binChoose (3 * r' + 2) r') := hlhs_eq
            _ < num * (2 * 3 ^ (2 * r' + 2)) := hstep1
            _ ≤ (9 * den) * (2 * 3 ^ (2 * r' + 2)) := hstep2
            _ = den * (9 * (2 * 3 ^ (2 * r' + 2))) := by ac_rfl
            _ = den * (2 * 3 ^ (2 * r' + 2 + 2)) := by rw [hpow9]
        exact Nat.lt_of_mul_lt_mul_left hlt_den
  intro d hd
  obtain ⟨k, rfl⟩ : ∃ k, d = 2 * r + 2 + k := ⟨d - (2 * r + 2), by omega⟩
  induction k with
  | zero => simp only [Nat.add_zero]; exact hbase r
  | succ k ihk =>
      let d' := 2 * r + 2 + k
      have habs := (binChoose_absorp (d' + r) r).2 (by omega)
      rw [show d' + r + 1 - r = d' + 1 by omega, show d' + r + 1 = d' + 1 + r by omega] at habs
      have ih' : 3 * binChoose (d' + r) r < 2 * 3 ^ d' := ihk (by omega)
      have hrle : d' + r + 1 ≤ 3 * (d' + 1) := by dsimp [d']; omega
      have hmul1 : (d' + 1) * (3 * binChoose (d' + 1 + r) r) = (d' + r + 1) * (3 * binChoose (d' + r) r) := by
        calc (d' + 1) * (3 * binChoose (d' + 1 + r) r)
            = 3 * ((d' + 1) * binChoose (d' + 1 + r) r) := by ac_rfl
          _ = 3 * ((d' + 1 + r) * binChoose (d' + r) r) := by rw [habs]
          _ = (d' + r + 1) * (3 * binChoose (d' + r) r) := by rw [show d' + 1 + r = d' + r + 1 by omega]; ac_rfl
      have hlt1 := Nat.mul_lt_mul_of_pos_left ih' (by omega : 0 < d' + r + 1)
      have hle2 := Nat.mul_le_mul_right (2 * 3 ^ d') hrle
      have hpow : (3 * (d' + 1)) * (2 * 3 ^ d') = (d' + 1) * (2 * 3 ^ (d' + 1)) := by
        rw [Nat.pow_succ 3 d']; ac_rfl
      have hlt_tot : (d' + 1) * (3 * binChoose (d' + 1 + r) r) < (d' + 1) * (2 * 3 ^ (d' + 1)) := by
        calc (d' + 1) * (3 * binChoose (d' + 1 + r) r) = _ := hmul1
          _ < (d' + r + 1) * (2 * 3 ^ d') := hlt1
          _ ≤ (3 * (d' + 1)) * (2 * 3 ^ d') := hle2
          _ = (d' + 1) * (2 * 3 ^ (d' + 1)) := hpow
      exact Nat.lt_of_mul_lt_mul_left hlt_tot

/-- Conjecture 1 for ALL `(p, q)` with `2 · #var(q) ≤ |p| - |q|` over any alphabet `|α| ≥ 3`. -/
theorem conjecture1_of_diff_ge_two_numVars_q_of_alpha_ge_three {α : Type} [DecidableEq α]
    (alpha : List α) (hnd : alpha.Nodup) (ha3 : 3 ≤ alpha.length)
    {p q : Pattern α} (hp : p ≠ []) (hq : q ≠ [])
    (hd2 : 2 * numVars q ≤ p.length - q.length) (hstrict : LangStrict p q) : phi q < phi p := by
  match alpha with
  | [] => simp at ha3
  | [_] => simp at ha3
  | a₀ :: a₁ :: al =>
      have hnd' := List.nodup_cons.mp hnd
      have h01 : a₀ ≠ a₁ := fun h => hnd'.1 (h ▸ List.mem_cons_self ..)
      let alph := a₀ :: a₁ :: al
      let A := alph.length
      have hA3 : 3 ≤ A := ha3
      have hlen := length_le_of_langSub a₀ hstrict.1
      have hvq_pos := numVars_pos_of_langStrict a₀ a₁ h01 hstrict
      by_cases hvq3 : numVars q ≤ 3
      · exact conjecture1_of_numVars_q_le_three a₀ a₁ h01 hp hq hvq3 hstrict
      by_cases hreg : IsRegular q
      · exact conjecture1_of_regular a₀ a₁ h01 hreg hstrict
      by_cases hphi : phi q < phi p
      · exact hphi
      exfalso
      have hd_pos : 1 ≤ p.length - q.length := by omega
      have hnv_p_le := numVars_le_length p
      have hnv_q_le := numVars_le_length q
      have hdiff_vp : numVars q + 2 * (p.length - q.length) ≤ numVars p := by unfold phi at hphi; omega
      have hAd_le : A ^ (numVars q + 2 * (p.length - q.length)) ≤ A ^ numVars p :=
        Nat.pow_le_pow_right (by omega : 0 < A) hdiff_vp
      obtain ⟨r, hr_in, hocc_r⟩ := exists_repeated_var_of_not_regular hreg
      have hcb := alphaWords_card_le_qCompBound alph hnd (by omega) hstrict.1 hreg hd_pos r hr_in hocc_r (by omega)
      let d := p.length - q.length
      let k := numVars q
      have hbin_le : ∀ tr ∈ List.range (d / 2 + 1),
          binChoose (d - 2 * tr + (k - 2)) (k - 2) ≤ binChoose (d + (k - 2)) (k - 2) :=
        fun tr _ => binChoose_mono_left (k - 2) (by omega)
      have hsum_le := sum_map_mul_le (List.range (d / 2 + 1)) (binChoose (d + (k - 2)) (k - 2))
        (fun tr => binChoose (d - 2 * tr + (k - 2)) (k - 2)) (fun tr => A ^ (k + d - tr)) hbin_le
      have hgeo := geo_sum_base_lt A (k + d) (by omega) (d / 2) (by omega)
      have hA_pos : 0 < A := by omega
      have hgeo_lt : (A - 1) * ((List.range (d / 2 + 1)).map (fun tr => A ^ (k + d - tr))).sum < A ^ (k + d + 1) := by
        have : 0 < A ^ (k + d - d / 2) := Nat.pow_pos hA_pos; omega
      have hbin_pos : 0 < binChoose (d + (k - 2)) (k - 2) := binChoose_pos _ _ (by omega)
      have hlt_A1 : (A - 1) * A ^ numVars p < binChoose (d + (k - 2)) (k - 2) * A ^ (k + d + 1) := by
        have h1 := Nat.mul_le_mul_left (A - 1) (Nat.le_trans hcb hsum_le)
        have h2 := Nat.mul_lt_mul_of_pos_left hgeo_lt hbin_pos
        have hassoc : (A - 1) * (binChoose (d + (k - 2)) (k - 2) *
            ((List.range (d / 2 + 1)).map (fun tr => A ^ (k + d - tr))).sum) =
            binChoose (d + (k - 2)) (k - 2) *
            ((A - 1) * ((List.range (d / 2 + 1)).map (fun tr => A ^ (k + d - tr))).sum) := by ac_rfl
        rw [hassoc] at h1
        exact Nat.lt_of_le_of_lt h1 h2
      have hbind : binChoose (d + (k - 2)) (k - 2) * A ^ (k + d + 1) =
          (A * binChoose (d + (k - 2)) (k - 2)) * A ^ (k + d) := by
        rw [Nat.pow_succ A (k + d), Nat.mul_comm (A ^ (k + d)) A, ← Nat.mul_assoc, Nat.mul_comm _ A]
      have h3bin := three_mul_binChoose_lt_two_pow_three (k - 2) d (by dsimp [k, d]; omega)
      have h3leA : 3 ^ d ≤ A ^ d := Nat.pow_le_pow_left (by omega) d
      have h2A_le : 2 * A ≤ 3 * (A - 1) := by omega
      have h3lt : 3 * (A * binChoose (d + (k - 2)) (k - 2)) < 3 * ((A - 1) * A ^ d) := by
        calc 3 * (A * binChoose (d + (k - 2)) (k - 2))
            = A * (3 * binChoose (d + (k - 2)) (k - 2)) := by ac_rfl
          _ < A * (2 * 3 ^ d) := Nat.mul_lt_mul_of_pos_left h3bin (by omega)
          _ = (2 * A) * 3 ^ d := by ac_rfl
          _ ≤ (3 * (A - 1)) * 3 ^ d := Nat.mul_le_mul_right (3 ^ d) h2A_le
          _ ≤ (3 * (A - 1)) * A ^ d := Nat.mul_le_mul_left (3 * (A - 1)) h3leA
          _ = 3 * ((A - 1) * A ^ d) := by ac_rfl
      have hA_bin_lt : A * binChoose (d + (k - 2)) (k - 2) < (A - 1) * A ^ d :=
        Nat.lt_of_mul_lt_mul_left h3lt
      have hstep2 := Nat.mul_lt_mul_of_pos_right hA_bin_lt (@Nat.pow_pos A (k + d) (by omega))
      have hrhs_eq : ((A - 1) * A ^ d) * A ^ (k + d) = (A - 1) * A ^ (k + 2 * d) := by
        rw [Nat.mul_assoc, ← Nat.pow_add, show d + (k + d) = k + 2 * d by omega]
      rw [hbind] at hlt_A1
      rw [hrhs_eq] at hstep2
      have hfin := Nat.lt_trans hlt_A1 hstep2
      have hAd_mul := Nat.mul_le_mul_left (A - 1) hAd_le
      exact absurd (Nat.lt_of_le_of_lt hAd_mul hfin) (Nat.lt_irrefl _)

theorem finite_three_binChoose_d37 : ∀ d ∈ [3, 4, 5, 6, 7],
    3 * binChoose (d + 2) 2 < 2 * 3 ^ d := by
  have hall : ([3, 4, 5, 6, 7].all (fun d => decide (3 * binChoose (d + 2) 2 < 2 * 3 ^ d))) = true := by decide
  intro d hd
  exact decide_eq_true_eq.mp (List.all_eq_true.mp hall d hd)

/-- Complete `#var(q) ≤ 4` theorem over any alphabet `|α| ≥ 3`. -/
theorem conjecture1_of_numVars_q_le_four_of_alpha_ge_three {α : Type} [DecidableEq α]
    (alpha : List α) (hnd : alpha.Nodup) (ha3 : 3 ≤ alpha.length)
    {p q : Pattern α} (hp : p ≠ []) (hq : q ≠ [])
    (hvq4 : numVars q ≤ 4) (hstrict : LangStrict p q) : phi q < phi p := by
  by_cases hvq3 : numVars q ≤ 3
  · match alpha with
    | [] => simp at ha3
    | [_] => simp at ha3
    | a₀ :: a₁ :: _ =>
        have h01 : a₀ ≠ a₁ := fun h => (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self ..)
        exact conjecture1_of_numVars_q_le_three a₀ a₁ h01 hp hq hvq3 hstrict
  by_cases hreg : IsRegular q
  · match alpha with
    | [] => simp at ha3
    | [_] => simp at ha3
    | a₀ :: a₁ :: _ =>
        have h01 : a₀ ≠ a₁ := fun h => (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self ..)
        exact conjecture1_of_regular a₀ a₁ h01 hreg hstrict
  match alpha with
  | [] => simp at ha3
  | a₀ :: rest_a =>
      have hlen := length_le_of_langSub a₀ hstrict.1
      by_cases hlen_eq : p.length = q.length
      · match rest_a with
        | [] => simp at ha3
        | a₁ :: _ =>
            have h01 : a₀ ≠ a₁ := fun h => (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self ..)
            exact (conjecture1_of_equal_length a₀ a₁ h01 hlen_eq hstrict).2
      by_cases hd1 : p.length - q.length = 1
      · have hsing := singleVars_lt_numVars_of_not_regular hreg
        exact conjecture1_of_singleVars_le_alpha_diff_one (a₀ :: rest_a) hnd (by omega) hstrict (by omega) hreg
          (by change (singleVars q).length ≤ (a₀ :: rest_a).length; omega)
      by_cases hd8 : 8 ≤ p.length - q.length
      · exact conjecture1_of_diff_ge_two_numVars_q_of_alpha_ge_three (a₀ :: rest_a) hnd ha3 hp hq (by omega) hstrict
      by_cases hphi : phi q < phi p
      · exact hphi
      exfalso
      let alph := a₀ :: rest_a
      let A := alph.length
      have hA3 : 3 ≤ A := ha3
      have hA_pos : 0 < A := by omega
      have hnv_p_le := numVars_le_length p
      have hnv_q_le := numVars_le_length q
      have hk4 : numVars q = 4 := by omega
      have hdiff_vp : 4 + 2 * (p.length - q.length) ≤ numVars p := by
        unfold phi at hphi; omega
      have hAd_le : A ^ (4 + 2 * (p.length - q.length)) ≤ A ^ numVars p :=
        Nat.pow_le_pow_right hA_pos hdiff_vp
      obtain ⟨r, hr_in, hocc_r⟩ := exists_repeated_var_of_not_regular hreg
      have hcb := alphaWords_card_le_qCompBound alph hnd (by omega) hstrict.1 hreg (by omega) r hr_in hocc_r (by omega)
      rw [hk4] at hcb
      simp only [show (4 : Nat) - 2 = 2 by decide] at hcb
      let d := p.length - q.length
      have hd_ge2 : 2 ≤ d := by dsimp [d]; omega
      have hd_le7 : d ≤ 7 := by dsimp [d]; omega
      by_cases hd2_eq : d = 2
      · have hd_raw : p.length - q.length = 2 := hd2_eq
        rw [hd_raw] at hcb hAd_le
        have hexp2 : ((List.range (2 / 2 + 1)).map (fun tr => binChoose (2 - 2 * tr + 2) 2 * A ^ (4 + 2 - tr))).sum =
            6 * A ^ 6 + A ^ 5 := by
          have hr2 : List.range (2 / 2 + 1) = [0, 1] := rfl
          rw [hr2]
          simp [binChoose]
        rw [hexp2] at hcb
        have h61 : 6 * A ^ 6 + A ^ 5 = (6 * A + 1) * A ^ 5 := by
          rw [Nat.pow_succ A 5, Nat.add_mul, Nat.one_mul]; ac_rfl
        have h7lt : 6 * A + 1 < A ^ 3 := by
          have h9 : 9 * A ≤ A ^ 3 := by
            have h32 : 9 ≤ A * A := Nat.mul_le_mul hA3 hA3
            calc 9 * A ≤ (A * A) * A := Nat.mul_le_mul_right A h32
              _ = A ^ 3 := by rw [Nat.pow_succ A 2, Nat.pow_succ A 1, Nat.pow_one]
          omega
        have hmul5 := Nat.mul_lt_mul_of_pos_right h7lt (@Nat.pow_pos A 5 hA_pos)
        have h58 : A ^ 3 * A ^ 5 = A ^ (4 + 2 * 2) := by
          rw [← Nat.pow_add]
        rw [← h61] at hmul5; rw [h58] at hmul5
        exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans hAd_le hcb) hmul5) (Nat.lt_irrefl _)
      · have hbin_le : ∀ tr ∈ List.range (d / 2 + 1), binChoose (d - 2 * tr + 2) 2 ≤ binChoose (d + 2) 2 :=
          fun tr _ => binChoose_mono_left 2 (by omega)
        have hsum_le := sum_map_mul_le (List.range (d / 2 + 1)) (binChoose (d + 2) 2)
          (fun tr => binChoose (d - 2 * tr + 2) 2) (fun tr => A ^ (4 + d - tr)) hbin_le
        have hgeo := geo_sum_base_lt A (4 + d) (by omega) (d / 2) (by omega)
        have hgeo_lt : (A - 1) * ((List.range (d / 2 + 1)).map (fun tr => A ^ (4 + d - tr))).sum < A ^ (4 + d + 1) := by
          have : 0 < A ^ (4 + d - d / 2) := Nat.pow_pos hA_pos; omega
        have hbin_pos : 0 < binChoose (d + 2) 2 := binChoose_pos _ _ (by omega)
        have hmul1 : (A - 1) * A ^ numVars p < binChoose (d + 2) 2 * A ^ (4 + d + 1) := by
          have h1 := Nat.mul_le_mul_left (A - 1) (Nat.le_trans hcb hsum_le)
          have h2 := Nat.mul_lt_mul_of_pos_left hgeo_lt hbin_pos
          have hassoc : (A - 1) * (binChoose (d + 2) 2 *
              ((List.range (d / 2 + 1)).map (fun tr => A ^ (4 + d - tr))).sum) =
              binChoose (d + 2) 2 *
              ((A - 1) * ((List.range (d / 2 + 1)).map (fun tr => A ^ (4 + d - tr))).sum) := by ac_rfl
          rw [hassoc] at h1
          exact Nat.lt_of_le_of_lt h1 h2
        have hbind : binChoose (d + 2) 2 * A ^ (4 + d + 1) = (A * binChoose (d + 2) 2) * A ^ (4 + d) := by
          rw [Nat.pow_succ A (4 + d), Nat.mul_comm (A ^ (4 + d)) A, ← Nat.mul_assoc, Nat.mul_comm _ A]
        have hd_mem : d ∈ [3, 4, 5, 6, 7] := by simp; omega
        have h3bin_d := finite_three_binChoose_d37 d hd_mem
        have h3leA : 3 ^ d ≤ A ^ d := Nat.pow_le_pow_left hA3 d
        have h2A_le : 2 * A ≤ 3 * (A - 1) := by omega
        have hA_bin_lt : A * binChoose (d + 2) 2 < (A - 1) * A ^ d := by
          apply Nat.lt_of_mul_lt_mul_left (a := 3)
          calc 3 * (A * binChoose (d + 2) 2) = A * (3 * binChoose (d + 2) 2) := by ac_rfl
            _ < A * (2 * 3 ^ d) := Nat.mul_lt_mul_of_pos_left h3bin_d hA_pos
            _ = (2 * A) * 3 ^ d := by ac_rfl
            _ ≤ (3 * (A - 1)) * 3 ^ d := Nat.mul_le_mul_right _ h2A_le
            _ ≤ (3 * (A - 1)) * A ^ d := Nat.mul_le_mul_left _ h3leA
            _ = 3 * ((A - 1) * A ^ d) := by ac_rfl
        have hstep2 := Nat.mul_lt_mul_of_pos_right hA_bin_lt (@Nat.pow_pos A (4 + d) hA_pos)
        have hrhs_eq : ((A - 1) * A ^ d) * A ^ (4 + d) = (A - 1) * A ^ (4 + 2 * d) := by
          rw [Nat.mul_assoc, ← Nat.pow_add, show d + (4 + d) = 4 + 2 * d by omega]
        rw [hbind] at hmul1; rw [hrhs_eq] at hstep2
        have hfin := Nat.lt_trans hmul1 hstep2
        have hAd_mul := Nat.mul_le_mul_left (A - 1) hAd_le
        exact absurd (Nat.lt_of_le_of_lt hAd_mul hfin) (Nat.lt_irrefl _)

theorem binChoose_le_two_pow (n : Nat) : ∀ k : Nat, binChoose n k ≤ 2 ^ n := by
  intro k
  by_cases hkn : k ≤ n
  · have hmem : ∀ M i, i < M → binChoose n i ≤ ((List.range M).map (binChoose n)).sum := by
      intro M
      induction M with
      | zero => intro _ hi; cases hi
      | succ M ih =>
          intro i hi
          rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
          by_cases hiM : i < M
          · have := ih i hiM; omega
          · have heq : i = M := by omega
            subst heq; omega
    have hle := hmem (n + 1) k (by omega)
    rw [sum_binChoose n] at hle
    exact hle
  · rw [binChoose_lt_eq_zero n k (by omega)]; exact Nat.zero_le _

/-- Conjecture 1 for ALL `(p, q)` with `#var(q) ≤ |p| - |q|` over any alphabet `|α| ≥ 4`. -/
theorem conjecture1_of_diff_ge_numVars_q_of_alpha_ge_four {α : Type} [DecidableEq α]
    (alpha : List α) (hnd : alpha.Nodup) (ha4 : 4 ≤ alpha.length)
    {p q : Pattern α} (hp : p ≠ []) (hq : q ≠ [])
    (hd1 : numVars q ≤ p.length - q.length) (hstrict : LangStrict p q) : phi q < phi p := by
  match alpha with
  | [] => simp at ha4
  | [_] => simp at ha4
  | a₀ :: a₁ :: al =>
      have hnd' := List.nodup_cons.mp hnd
      have h01 : a₀ ≠ a₁ := fun h => hnd'.1 (h ▸ List.mem_cons_self ..)
      let alph := a₀ :: a₁ :: al
      let A := alph.length
      have hA4 : 4 ≤ A := ha4
      have hlen := length_le_of_langSub a₀ hstrict.1
      by_cases hvq3 : numVars q ≤ 3
      · exact conjecture1_of_numVars_q_le_three a₀ a₁ h01 hp hq hvq3 hstrict
      by_cases hreg : IsRegular q
      · exact conjecture1_of_regular a₀ a₁ h01 hreg hstrict
      by_cases hphi : phi q < phi p
      · exact hphi
      exfalso
      have hd_pos : 1 ≤ p.length - q.length := by omega
      have hnv_p_le := numVars_le_length p
      have hnv_q_le := numVars_le_length q
      have hdiff_vp : numVars q + 2 * (p.length - q.length) ≤ numVars p := by unfold phi at hphi; omega
      have hAd_le : A ^ (numVars q + 2 * (p.length - q.length)) ≤ A ^ numVars p :=
        Nat.pow_le_pow_right (by omega : 0 < A) hdiff_vp
      obtain ⟨r, hr_in, hocc_r⟩ := exists_repeated_var_of_not_regular hreg
      have hcb := alphaWords_card_le_qCompBound alph hnd (by omega) hstrict.1 hreg hd_pos r hr_in hocc_r (by omega)
      let d := p.length - q.length
      let k := numVars q
      have hd2 : 2 ≤ d := by dsimp [d, k] at *; omega
      have hbin_le : ∀ tr ∈ List.range (d / 2 + 1),
          binChoose (d - 2 * tr + (k - 2)) (k - 2) ≤ binChoose (d + (k - 2)) (k - 2) :=
        fun tr _ => binChoose_mono_left (k - 2) (by omega)
      have hsum_le := sum_map_mul_le (List.range (d / 2 + 1)) (binChoose (d + (k - 2)) (k - 2))
        (fun tr => binChoose (d - 2 * tr + (k - 2)) (k - 2)) (fun tr => A ^ (k + d - tr)) hbin_le
      have hA_pos : 0 < A := by omega
      have hgeo := geo_sum_base_lt A (k + d) (by omega) (d / 2) (by omega)
      have hgeo_lt : (A - 1) * ((List.range (d / 2 + 1)).map (fun tr => A ^ (k + d - tr))).sum < A ^ (k + d + 1) := by
        have : 0 < A ^ (k + d - d / 2) := Nat.pow_pos hA_pos; omega
      have hbin_pos : 0 < binChoose (d + (k - 2)) (k - 2) := binChoose_pos _ _ (by omega)
      have hmul1 : (A - 1) * A ^ numVars p < binChoose (d + (k - 2)) (k - 2) * A ^ (k + d + 1) := by
        have h1 := Nat.mul_le_mul_left (A - 1) (Nat.le_trans hcb hsum_le)
        have h2 := Nat.mul_lt_mul_of_pos_left hgeo_lt hbin_pos
        have hassoc : (A - 1) * (binChoose (d + (k - 2)) (k - 2) *
            ((List.range (d / 2 + 1)).map (fun tr => A ^ (k + d - tr))).sum) =
            binChoose (d + (k - 2)) (k - 2) *
            ((A - 1) * ((List.range (d / 2 + 1)).map (fun tr => A ^ (k + d - tr))).sum) := by ac_rfl
        rw [hassoc] at h1
        exact Nat.lt_of_le_of_lt h1 h2
      have hbind : binChoose (d + (k - 2)) (k - 2) * A ^ (k + d + 1) =
          (A * binChoose (d + (k - 2)) (k - 2)) * A ^ (k + d) := by
        rw [Nat.pow_succ A (k + d), Nat.mul_comm (A ^ (k + d)) A, ← Nat.mul_assoc, Nat.mul_comm _ A]
      have hbin_pow : binChoose (d + (k - 2)) (k - 2) ≤ 2 ^ (2 * (d - 1)) := by
        have h1 := binChoose_le_two_pow (d + (k - 2)) (k - 2)
        have h2 : 2 ^ (d + (k - 2)) ≤ 2 ^ (2 * (d - 1)) :=
          Nat.pow_le_pow_right (by omega : 0 < 2) (by dsimp [k, d] at *; omega)
        exact Nat.le_trans h1 h2
      have h4_le_A : 4 ^ (d - 1) ≤ A ^ (d - 1) := Nat.pow_le_pow_left hA4 (d - 1)
      have h2_eq_4 : 2 ^ (2 * (d - 1)) = 4 ^ (d - 1) := by
        rw [Nat.pow_mul 2 2 (d - 1), show 2 ^ 2 = 4 by decide]
      have hA_bin_le : A * binChoose (d + (k - 2)) (k - 2) ≤ A ^ d := by
        have h1 : A * binChoose (d + (k - 2)) (k - 2) ≤ A * A ^ (d - 1) :=
          Nat.mul_le_mul_left A (Nat.le_trans hbin_pow (h2_eq_4 ▸ h4_le_A))
        have hpow_d : A * A ^ (d - 1) = A ^ d := by
          have hd_s : d = (d - 1) + 1 := by omega
          calc A * A ^ (d - 1) = A ^ (d - 1) * A := Nat.mul_comm _ _
            _ = A ^ ((d - 1) + 1) := (Nat.pow_succ _ _).symm
            _ = A ^ d := by rw [← hd_s]
        exact Nat.le_trans h1 (Nat.le_of_eq hpow_d)
      have hstep_le := Nat.mul_le_mul_right (A ^ (k + d)) hA_bin_le
      have hAd_k : A ^ d * A ^ (k + d) = A ^ (k + 2 * d) := by
        rw [← Nat.pow_add, show d + (k + d) = k + 2 * d by omega]
      rw [hbind] at hmul1; rw [hAd_k] at hstep_le
      have hlt_tot : (A - 1) * A ^ numVars p < A ^ (k + 2 * d) := Nat.lt_of_lt_of_le hmul1 hstep_le
      have h1_lt : 1 ≤ A - 1 := by omega
      have hmul_1 : A ^ (k + 2 * d) ≤ (A - 1) * A ^ (k + 2 * d) := Nat.le_mul_of_pos_left _ (by omega)
      have hAd_mul := Nat.mul_le_mul_left (A - 1) hAd_le
      exact absurd (Nat.lt_of_le_of_lt hAd_mul (Nat.lt_of_lt_of_le hlt_tot hmul_1)) (Nat.lt_irrefl _)

/-- Complete `#var(q) ≤ 5` theorem over any alphabet `|α| ≥ 4`. -/
theorem conjecture1_of_numVars_q_le_five_of_alpha_ge_four {α : Type} [DecidableEq α]
    (alpha : List α) (hnd : alpha.Nodup) (ha4 : 4 ≤ alpha.length)
    {p q : Pattern α} (hp : p ≠ []) (hq : q ≠ [])
    (hvq5 : numVars q ≤ 5) (hstrict : LangStrict p q) : phi q < phi p := by
  by_cases hvq4 : numVars q ≤ 4
  · exact conjecture1_of_numVars_q_le_four_of_alpha_ge_three alpha hnd (by omega) hp hq hvq4 hstrict
  by_cases hreg : IsRegular q
  · match alpha with
    | [] => simp at ha4
    | [_] => simp at ha4
    | a₀ :: a₁ :: _ =>
        have h01 : a₀ ≠ a₁ := fun h => (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self ..)
        exact conjecture1_of_regular a₀ a₁ h01 hreg hstrict
  match alpha with
  | [] => simp at ha4
  | a₀ :: rest_a =>
      have hlen := length_le_of_langSub a₀ hstrict.1
      by_cases hlen_eq : p.length = q.length
      · match rest_a with
        | [] => simp at ha4
        | a₁ :: _ =>
            have h01 : a₀ ≠ a₁ := fun h => (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self ..)
            exact (conjecture1_of_equal_length a₀ a₁ h01 hlen_eq hstrict).2
      by_cases hd1 : p.length - q.length = 1
      · have hsing := singleVars_lt_numVars_of_not_regular hreg
        exact conjecture1_of_singleVars_le_alpha_diff_one (a₀ :: rest_a) hnd (by omega) hstrict (by omega) hreg
          (by change (singleVars q).length ≤ (a₀ :: rest_a).length; omega)
      by_cases hd5 : 5 ≤ p.length - q.length
      · exact conjecture1_of_diff_ge_numVars_q_of_alpha_ge_four (a₀ :: rest_a) hnd ha4 hp hq (by omega) hstrict
      by_cases hphi : phi q < phi p
      · exact hphi
      exfalso
      let alph := a₀ :: rest_a
      let A := alph.length
      have hA4 : 4 ≤ A := ha4
      have hA_pos : 0 < A := by omega
      have hnv_p_le := numVars_le_length p
      have hnv_q_le := numVars_le_length q
      have hk5 : numVars q = 5 := by omega
      have hdiff_vp : 5 + 2 * (p.length - q.length) ≤ numVars p := by unfold phi at hphi; omega
      have hAd_le : A ^ (5 + 2 * (p.length - q.length)) ≤ A ^ numVars p :=
        Nat.pow_le_pow_right hA_pos hdiff_vp
      obtain ⟨r, hr_in, hocc_r⟩ := exists_repeated_var_of_not_regular hreg
      have hcb := alphaWords_card_le_qCompBound alph hnd (by omega) hstrict.1 hreg (by omega) r hr_in hocc_r (by omega)
      rw [hk5] at hcb
      simp only [show (5 : Nat) - 2 = 3 by decide] at hcb
      let d := p.length - q.length
      have hd_ge2 : 2 ≤ d := by dsimp [d]; omega
      have hbin_le : ∀ tr ∈ List.range (d / 2 + 1), binChoose (d - 2 * tr + 3) 3 ≤ binChoose (d + 3) 3 :=
        fun tr _ => binChoose_mono_left 3 (by omega)
      have hsum_le := sum_map_mul_le (List.range (d / 2 + 1)) (binChoose (d + 3) 3)
        (fun tr => binChoose (d - 2 * tr + 3) 3) (fun tr => A ^ (5 + d - tr)) hbin_le
      have hgeo := geo_sum_base_lt A (5 + d) (by omega) (d / 2) (by omega)
      have hgeo_lt : (A - 1) * ((List.range (d / 2 + 1)).map (fun tr => A ^ (5 + d - tr))).sum < A ^ (5 + d + 1) := by
        have : 0 < A ^ (5 + d - d / 2) := Nat.pow_pos hA_pos; omega
      have hbin_pos : 0 < binChoose (d + 3) 3 := binChoose_pos _ _ (by omega)
      have hmul1 : (A - 1) * A ^ numVars p < binChoose (d + 3) 3 * A ^ (5 + d + 1) := by
        have h1 := Nat.mul_le_mul_left (A - 1) (Nat.le_trans hcb hsum_le)
        have h2 := Nat.mul_lt_mul_of_pos_left hgeo_lt hbin_pos
        have hassoc : (A - 1) * (binChoose (d + 3) 3 *
            ((List.range (d / 2 + 1)).map (fun tr => A ^ (5 + d - tr))).sum) =
            binChoose (d + 3) 3 *
            ((A - 1) * ((List.range (d / 2 + 1)).map (fun tr => A ^ (5 + d - tr))).sum) := by ac_rfl
        rw [hassoc] at h1
        exact Nat.lt_of_le_of_lt h1 h2
      have hbind : binChoose (d + 3) 3 * A ^ (5 + d + 1) = (A * binChoose (d + 3) 3) * A ^ (5 + d) := by
        rw [Nat.pow_succ A (5 + d), Nat.mul_comm (A ^ (5 + d)) A, ← Nat.mul_assoc, Nat.mul_comm _ A]
      have hA_bin_le : A * binChoose (d + 3) 3 ≤ (A - 1) * A ^ d := by
        have hd_cases : d = 2 ∨ d = 3 ∨ d = 4 := by dsimp [d] at *; omega
        have hbin_max : binChoose (d + 3) 3 ≤ 35 := by
          rcases hd_cases with h | h | h <;> rw [h] <;> decide
        by_cases hA4_eq : d = 2
        · have hb10 : binChoose (d + 3) 3 = 10 := by rw [hA4_eq]; decide
          rw [hb10, hA4_eq]
          have h12 : 12 ≤ (A - 1) * A := by
            calc 12 = 3 * 4 := rfl
              _ ≤ (A - 1) * A := Nat.mul_le_mul (by omega) hA4
          calc A * 10 = 10 * A := Nat.mul_comm _ _
            _ ≤ 12 * A := Nat.mul_le_mul_right A (by decide)
            _ ≤ ((A - 1) * A) * A := Nat.mul_le_mul_right A h12
            _ = (A - 1) * A ^ 2 := by rw [Nat.pow_succ A 1, Nat.pow_one]; ac_rfl
        · have hd3 : 3 ≤ d := by rcases hd_cases with h | h | h <;> omega
          have h3_pow : A ^ 3 ≤ A ^ d := Nat.pow_le_pow_right hA_pos hd3
          have h35 : A * 35 ≤ (A - 1) * A ^ 3 := by
            have h16 : 48 ≤ (A - 1) * A ^ 2 := by
              calc 48 = 3 * 4 ^ 2 := rfl
                _ ≤ (A - 1) * A ^ 2 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hA4 2)
            calc A * 35 = 35 * A := Nat.mul_comm _ _
              _ ≤ 48 * A := Nat.mul_le_mul_right A (by decide)
              _ ≤ ((A - 1) * A ^ 2) * A := Nat.mul_le_mul_right A h16
              _ = (A - 1) * A ^ 3 := by rw [Nat.pow_succ A 2]; ac_rfl
          calc A * binChoose (d + 3) 3 ≤ A * 35 := Nat.mul_le_mul_left A hbin_max
            _ ≤ (A - 1) * A ^ 3 := h35
            _ ≤ (A - 1) * A ^ d := Nat.mul_le_mul_left (A - 1) h3_pow
      have hstep2 := Nat.mul_le_mul_right (A ^ (5 + d)) hA_bin_le
      have hrhs_eq : ((A - 1) * A ^ d) * A ^ (5 + d) = (A - 1) * A ^ (5 + 2 * d) := by
        rw [Nat.mul_assoc, ← Nat.pow_add, show d + (5 + d) = 5 + 2 * d by omega]
      rw [hbind] at hmul1; rw [hrhs_eq] at hstep2
      have hfin := Nat.lt_of_lt_of_le hmul1 hstep2
      have hAd_mul := Nat.mul_le_mul_left (A - 1) hAd_le
      exact absurd (Nat.lt_of_le_of_lt hAd_mul hfin) (Nat.lt_irrefl _)

/-! ## Section 18: Single-Variable Block Compression, Normalization, and Two-Block Counting Bound -/

def singleBlockHeadsAux {α : Type} (q : Pattern α) : Bool → Pattern α → List Nat
  | _, [] => []
  | _, Token.const _ :: ps => singleBlockHeadsAux q false ps
  | prevSingle, Token.var v :: ps =>
      if varOcc v q = 1 then
        if prevSingle then singleBlockHeadsAux q true ps
        else v :: singleBlockHeadsAux q true ps
      else singleBlockHeadsAux q false ps

def singleBlockHeads {α : Type} (q : Pattern α) : List Nat :=
  singleBlockHeadsAux q false q

def singleBlockTails {α : Type} (q : Pattern α) : List Nat :=
  (singleVars q).filter (fun v => !(v ∈ singleBlockHeads q))

theorem mem_singleBlockHeadsAux {α : Type} (q : Pattern α) :
    ∀ (prev : Bool) (suf : Pattern α) (v : Nat),
      v ∈ singleBlockHeadsAux q prev suf → Token.var v ∈ suf ∧ varOcc v q = 1
  | _, [], _, h => by simp [singleBlockHeadsAux] at h
  | _, Token.const _ :: ps, v, h => by
      simp only [singleBlockHeadsAux] at h
      have ih := mem_singleBlockHeadsAux q false ps v h
      exact ⟨List.mem_cons_of_mem _ ih.1, ih.2⟩
  | prev, Token.var w :: ps, v, h => by
      simp only [singleBlockHeadsAux] at h
      by_cases hw : varOcc w q = 1
      · simp only [hw, ite_true] at h
        cases prev with
        | true =>
            simp only [ite_true] at h
            have ih := mem_singleBlockHeadsAux q true ps v h
            exact ⟨List.mem_cons_of_mem _ ih.1, ih.2⟩
        | false =>
            simp only [Bool.false_eq_true, ite_false] at h
            cases List.mem_cons.mp h with
            | inl hvw => subst hvw; exact ⟨List.mem_cons_self .., hw⟩
            | inr hvps =>
                have ih := mem_singleBlockHeadsAux q true ps v hvps
                exact ⟨List.mem_cons_of_mem _ ih.1, ih.2⟩
      · simp only [hw, ite_false] at h
        have ih := mem_singleBlockHeadsAux q false ps v h
        exact ⟨List.mem_cons_of_mem _ ih.1, ih.2⟩

theorem singleBlockHeads_sub_singleVars {α : Type} {q : Pattern α} {v : Nat}
    (hv : v ∈ singleBlockHeads q) : v ∈ singleVars q := by
  have h := mem_singleBlockHeadsAux q false q v hv
  exact mem_singleVars_iff.mpr h

theorem singleBlockHeadsAux_nodup {α : Type} (q : Pattern α) :
    ∀ (prev : Bool) (suf : Pattern α),
      (∀ v, Token.var v ∈ suf → varOcc v q = 1 → varOcc v suf = 1) →
      (singleBlockHeadsAux q prev suf).Nodup
  | _, [], _ => List.nodup_nil
  | _, Token.const _ :: ps, huniq => by
      simp only [singleBlockHeadsAux]
      exact singleBlockHeadsAux_nodup q false ps (fun v hv hvq => by
        have h1 := huniq v (List.mem_cons_of_mem _ hv) hvq
        simpa [varOcc] using h1)
  | prev, Token.var w :: ps, huniq => by
      simp only [singleBlockHeadsAux]
      have huniq_ps : ∀ v, Token.var v ∈ ps → varOcc v q = 1 → varOcc v ps = 1 := by
        intro v hv hvq
        have h1 := huniq v (List.mem_cons_of_mem _ hv) hvq
        by_cases hvw : w = v
        · subst hvw
          have hps := one_le_varOcc_of_mem hv
          simp only [varOcc, ite_true] at h1
          omega
        · simp only [varOcc, hvw, ite_false, Nat.zero_add] at h1
          exact h1
      by_cases hw : varOcc w q = 1
      · simp only [hw, ite_true]
        cases prev with
        | true => exact singleBlockHeadsAux_nodup q true ps huniq_ps
        | false =>
            apply List.nodup_cons.mpr
            refine ⟨?_, singleBlockHeadsAux_nodup q true ps huniq_ps⟩
            intro hw_mem
            have hm := (mem_singleBlockHeadsAux q true ps w hw_mem).1
            have h1 := huniq w (List.mem_cons_self ..) hw
            have hps := one_le_varOcc_of_mem hm
            simp only [varOcc, ite_true] at h1
            omega
      · simp only [hw, ite_false]
        exact singleBlockHeadsAux_nodup q false ps huniq_ps

theorem singleBlockHeads_nodup {α : Type} (q : Pattern α) : (singleBlockHeads q).Nodup :=
  singleBlockHeadsAux_nodup q false q (fun _ _ h => h)

theorem singleBlockHeadsAux_nil_of_none_single {α : Type} (q : Pattern α) :
    ∀ (prev : Bool) (suf : Pattern α),
      (∀ v, Token.var v ∈ suf → varOcc v q ≠ 1) →
      singleBlockHeadsAux q prev suf = []
  | _, [], _ => rfl
  | _, Token.const _ :: ps, hno =>
      singleBlockHeadsAux_nil_of_none_single q false ps (fun v hv => hno v (List.mem_cons_of_mem _ hv))
  | _, Token.var w :: ps, hno => by
      have hw : varOcc w q ≠ 1 := hno w (List.mem_cons_self ..)
      simp only [singleBlockHeadsAux, hw, ite_false]
      exact singleBlockHeadsAux_nil_of_none_single q false ps (fun v hv => hno v (List.mem_cons_of_mem _ hv))

theorem exists_mem_singleBlockHeadsAux_of_false {α : Type} (q : Pattern α) :
    ∀ (suf : Pattern α), (∃ v, Token.var v ∈ suf ∧ varOcc v q = 1) →
      (singleBlockHeadsAux q false suf).length ≥ 1
  | [], ⟨_, h, _⟩ => by cases h
  | Token.const _ :: ps, ⟨v, hv, hvq⟩ => by
      have hv' : Token.var v ∈ ps := by cases hv with | tail _ hm => exact hm
      simpa [singleBlockHeadsAux] using exists_mem_singleBlockHeadsAux_of_false q ps ⟨v, hv', hvq⟩
  | Token.var w :: ps, ⟨v, hv, hvq⟩ => by
      by_cases hw : varOcc w q = 1
      · simp [singleBlockHeadsAux, hw]
      · have hv' : Token.var v ∈ ps := by
          cases hv with
          | head => exact absurd hvq hw
          | tail _ hm => exact hm
        simpa [singleBlockHeadsAux, hw] using exists_mem_singleBlockHeadsAux_of_false q ps ⟨v, hv', hvq⟩

theorem singleBlockHeads_nil_iff {α : Type} (q : Pattern α) :
    singleBlockHeads q = [] ↔ singleVars q = [] := by
  constructor
  · intro hnil
    apply Classical.byContradiction
    intro hne
    cases hsv : singleVars q with
    | nil => exact hne hsv
    | cons v _ =>
        have hvm := mem_singleVars_iff.mp (hsv ▸ List.mem_cons_self ..)
        have hge := exists_mem_singleBlockHeadsAux_of_false q q ⟨v, hvm⟩
        change (singleBlockHeads q).length ≥ 1 at hge
        rw [hnil] at hge
        simp at hge
  · intro hnil
    unfold singleBlockHeads
    apply singleBlockHeadsAux_nil_of_none_single
    intro v hv hocc
    have hm : v ∈ singleVars q := mem_singleVars_iff.mpr ⟨hv, hocc⟩
    rw [hnil] at hm
    cases hm

theorem length_singleBlockHeads_le_singleVars {α : Type} (q : Pattern α) :
    (singleBlockHeads q).length ≤ (singleVars q).length :=
  nodup_length_le_of_subset (singleBlockHeads_nodup q) (fun _ hv => singleBlockHeads_sub_singleVars hv)

theorem singleBlockTails_nodup {α : Type} (q : Pattern α) : (singleBlockTails q).Nodup :=
  nodup_filter _ (singleVars_nodup q)

theorem singleBlockHeads_disjoint_tails {α : Type} (q : Pattern α) {v : Nat}
    (hh : v ∈ singleBlockHeads q) : v ∉ singleBlockTails q := by
  intro ht
  simp only [singleBlockTails, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at ht
  exact ht.2 hh

theorem singleBlockHeads_disjoint_repVars {α : Type} (q : Pattern α) {v : Nat}
    (hh : v ∈ singleBlockHeads q) : v ∉ repVars q :=
  singleVars_disjoint_repVars (singleBlockHeads_sub_singleVars hh)

theorem singleBlockTails_disjoint_repVars {α : Type} (q : Pattern α) {v : Nat}
    (ht : v ∈ singleBlockTails q) : v ∉ repVars q := by
  simp only [singleBlockTails, List.mem_filter] at ht
  exact singleVars_disjoint_repVars ht.1

theorem length_singleBlockHeads_add_tails {α : Type} (q : Pattern α) :
    (singleBlockHeads q).length + (singleBlockTails q).length = (singleVars q).length := by
  let pBool : Nat → Bool := fun v => decide (v ∈ singleBlockHeads q)
  have hpart : ∀ (l : List Nat),
      (l.filter pBool).length + (l.filter (fun v => !pBool v)).length = l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons a as ih =>
        simp only [List.filter_cons, List.length_cons]
        cases pBool a <;> simp <;> omega
  have h1 := hpart (singleVars q)
  have hsub1 : ((singleVars q).filter pBool).Nodup := nodup_filter _ (singleVars_nodup q)
  have heq_len : ((singleVars q).filter pBool).length = (singleBlockHeads q).length := by
    apply Nat.le_antisymm
    · exact nodup_length_le_of_subset hsub1 (fun v hv => by
        simp only [List.mem_filter, pBool, decide_eq_true_eq] at hv; exact hv.2)
    · exact nodup_length_le_of_subset (singleBlockHeads_nodup q) (fun v hv => by
        simp only [List.mem_filter, pBool, decide_eq_true_eq]
        exact ⟨singleBlockHeads_sub_singleVars hv, hv⟩)
  change ((singleVars q).filter pBool).length + (singleBlockTails q).length = (singleVars q).length at h1
  omega

theorem length_singleBlockHeads_add_tails_add_repVars {α : Type} (q : Pattern α) :
    (singleBlockHeads q).length + (singleBlockTails q).length + (repVars q).length = numVars q := by
  rw [length_singleBlockHeads_add_tails, length_singleVars_add_repVars]

theorem mem_singleBlockHeads_or_tails {α : Type} {q : Pattern α} {v : Nat}
    (hv : v ∈ singleVars q) : v ∈ singleBlockHeads q ∨ v ∈ singleBlockTails q := by
  by_cases hh : v ∈ singleBlockHeads q
  · exact Or.inl hh
  · right
    simp only [singleBlockTails, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
    exact ⟨hv, hh⟩

theorem exists_block_normalized_subst_aux {α : Type} (q : Pattern α) :
    ∀ (suf : Pattern α) (τ : GroundSubst α),
      NonErasing τ →
      (∀ v, Token.var v ∈ suf → varOcc v q = 1 → varOcc v suf = 1) →
      ∃ τ' : GroundSubst α, NonErasing τ' ∧
        applyGround τ' suf = applyGround τ suf ∧
        (∀ x, Token.var x ∉ suf → τ' x = τ x) ∧
        (∀ x, varOcc x q ≠ 1 → τ' x = τ x) ∧
        (∀ x, x ∈ singleVars q → Token.var x ∈ suf →
          x ∉ singleBlockHeadsAux q false suf → (τ' x).length = 1)
  | [], τ, hτ, _ => ⟨τ, hτ, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ h _ => by cases h⟩
  | Token.const c :: ps, τ, hτ, huniq => by
      have huniq_ps : ∀ v, Token.var v ∈ ps → varOcc v q = 1 → varOcc v ps = 1 := by
        intro v hv hvq
        have h1 := huniq v (List.mem_cons_of_mem _ hv) hvq
        simpa [varOcc] using h1
      obtain ⟨τ', hτ', heq_ps, hout, hnsing, hlen1⟩ := exists_block_normalized_subst_aux q ps τ hτ huniq_ps
      refine ⟨τ', hτ', by simp [applyGround, heq_ps], ?_, hnsing, ?_⟩
      · intro x hx
        exact hout x (fun h => hx (List.mem_cons_of_mem _ h))
      · intro x hxs hxm hnh
        simp only [singleBlockHeadsAux] at hnh
        have hxps : Token.var x ∈ ps := by cases hxm with | tail _ h => exact h
        exact hlen1 x hxs hxps hnh
  | Token.var v :: ps, τ, hτ, huniq => by
      have huniq_ps : ∀ u, Token.var u ∈ ps → varOcc u q = 1 → varOcc u ps = 1 := by
        intro u hu huq
        have h1 := huniq u (List.mem_cons_of_mem _ hu) huq
        by_cases hvu : v = u
        · subst hvu
          have hps := one_le_varOcc_of_mem hu
          simp only [varOcc, ite_true] at h1
          omega
        · simp only [varOcc, hvu, ite_false, Nat.zero_add] at h1
          exact h1
      obtain ⟨τ₁, hτ₁, heq_ps, hout₁, hnsing₁, hlen₁⟩ := exists_block_normalized_subst_aux q ps τ hτ huniq_ps
      by_cases hv : varOcc v q = 1
      · have hv_not_ps : Token.var v ∉ ps := by
          intro hmem
          have h1 := huniq v (List.mem_cons_self ..) hv
          have hps := one_le_varOcc_of_mem hmem
          simp only [varOcc, ite_true] at h1
          omega
        cases ps with
        | nil =>
            refine ⟨τ₁, hτ₁, ?_, ?_, hnsing₁, ?_⟩
            · simp [applyGround, hout₁ v hv_not_ps]
            · intro x hx; exact hout₁ x (fun h => hx (List.mem_cons_of_mem _ h))
            · intro x _ hxm hnh
              simp only [singleBlockHeadsAux, hv, ite_true, Bool.false_eq_true, ite_false] at hnh
              cases hxm with
              | head => exact absurd (List.mem_cons_self ..) hnh
              | tail _ hm => cases hm
        | cons t rest =>
            cases t with
            | const c =>
                refine ⟨τ₁, hτ₁, ?_, ?_, hnsing₁, ?_⟩
                · change τ₁ v ++ applyGround τ₁ (Token.const c :: rest) = τ v ++ applyGround τ (Token.const c :: rest)
                  rw [hout₁ v hv_not_ps, heq_ps]
                · intro x hx; exact hout₁ x (fun h => hx (List.mem_cons_of_mem _ h))
                · intro x hxs hxm hnh
                  simp only [singleBlockHeadsAux, hv, ite_true, Bool.false_eq_true, ite_false] at hnh
                  cases hxm with
                  | head => exact absurd (List.mem_cons_self ..) hnh
                  | tail _ hm =>
                      exact hlen₁ x hxs hm (by simpa [singleBlockHeadsAux] using fun h => hnh (List.mem_cons_of_mem _ h))
            | var w =>
                by_cases hw : varOcc w q = 1
                · have hvw : v ≠ w := by
                    intro e; subst e; exact hv_not_ps (List.mem_cons_self ..)
                  let W := τ₁ v ++ τ₁ w
                  have hW_len : 2 ≤ W.length := by
                    have h1 := len_pos_of_ne_nil (hτ₁ v)
                    have h2 := len_pos_of_ne_nil (hτ₁ w)
                    simp [W]; omega
                  let pref := W.take (W.length - 1)
                  let last := W.drop (W.length - 1)
                  have hpref_len : pref.length = W.length - 1 := by
                    dsimp [pref]; rw [List.length_take]; omega
                  have hlast_len : last.length = 1 := by
                    dsimp [last]; rw [List.length_drop]; omega
                  have hpref_ne : pref ≠ [] := by
                    intro h; rw [h] at hpref_len; simp at hpref_len; omega
                  have hlast_ne : last ≠ [] := by
                    intro h; rw [h] at hlast_len; simp at hlast_len
                  let τ' : GroundSubst α := fun x =>
                    if x = v then pref else if x = w then last else τ₁ x
                  have hτ' : NonErasing τ' := by
                    intro x; dsimp [τ']
                    by_cases hxv : x = v
                    · simp [hxv, hpref_ne]
                    · by_cases hxw : x = w
                      · subst hxw; simp [hvw.symm, hlast_ne]
                      · simp [hxv, hxw, hτ₁ x]
                  have hw_not_rest : Token.var w ∉ rest := by
                    intro hmem
                    have h1 := huniq_ps w (List.mem_cons_self ..) hw
                    have hps := one_le_varOcc_of_mem hmem
                    simp only [varOcc, ite_true] at h1
                    omega
                  have hv_not_rest : Token.var v ∉ rest := fun h => hv_not_ps (List.mem_cons_of_mem _ h)
                  have hrest_eq : applyGround τ' rest = applyGround τ₁ rest := by
                    apply applyGround_congr
                    intro x hx
                    have hxv : x ≠ v := fun e => hv_not_rest (e ▸ hx)
                    have hxw : x ≠ w := fun e => hw_not_rest (e ▸ hx)
                    simp [τ', hxv, hxw]
                  refine ⟨τ', hτ', ?_, ?_, ?_, ?_⟩
                  · have happ : pref ++ last = τ₁ v ++ τ₁ w := List.take_append_drop _ _
                    have hτ'v : τ' v = pref := by simp [τ']
                    have hτ'w : τ' w = last := by simp [τ', hvw.symm]
                    calc applyGround τ' (Token.var v :: Token.var w :: rest)
                        = τ' v ++ (τ' w ++ applyGround τ' rest) := rfl
                      _ = (τ' v ++ τ' w) ++ applyGround τ' rest := by simp [List.append_assoc]
                      _ = (pref ++ last) ++ applyGround τ₁ rest := by rw [hτ'v, hτ'w, hrest_eq]
                      _ = (τ₁ v ++ τ₁ w) ++ applyGround τ₁ rest := by rw [happ]
                      _ = τ v ++ applyGround τ₁ (Token.var w :: rest) := by
                          simp [applyGround, List.append_assoc, hout₁ v hv_not_ps]
                      _ = applyGround τ (Token.var v :: Token.var w :: rest) := by
                          rw [heq_ps]; rfl
                  · intro x hx
                    have hxv : x ≠ v := fun e => hx (e ▸ List.mem_cons_self ..)
                    have hxw : x ≠ w := fun e => hx (e ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))
                    have hx_ps : Token.var x ∉ Token.var w :: rest := fun h => hx (List.mem_cons_of_mem _ h)
                    simp [τ', hxv, hxw, hout₁ x hx_ps]
                  · intro x hx1
                    have hxv : x ≠ v := fun e => hx1 (e ▸ hv)
                    have hxw : x ≠ w := fun e => hx1 (e ▸ hw)
                    simp [τ', hxv, hxw, hnsing₁ x hx1]
                  · intro x hxs hxm hnh
                    simp only [singleBlockHeadsAux, hv, hw, ite_true, Bool.false_eq_true, ite_false] at hnh
                    cases hxm with
                    | head => exact absurd (List.mem_cons_self ..) hnh
                    | tail _ hm =>
                        by_cases hxw : x = w
                        · subst hxw; simp [τ', hvw.symm, hlast_len]
                        · have hx_rest : Token.var x ∈ rest := by
                            cases hm with
                            | head => exact absurd rfl hxw
                            | tail _ hr => exact hr
                          have hx_not_ps : x ∉ singleBlockHeadsAux q false (Token.var w :: rest) := by
                            simp only [singleBlockHeadsAux, hw, ite_true, Bool.false_eq_true, ite_false,
                              List.mem_cons, not_or]
                            exact ⟨hxw, fun h => hnh (List.mem_cons_of_mem _ h)⟩
                          have h1 := hlen₁ x hxs hm hx_not_ps
                          have hxv : x ≠ v := fun e => hv_not_ps (e ▸ hm)
                          simpa [τ', hxv, hxw] using h1
                · refine ⟨τ₁, hτ₁, ?_, ?_, hnsing₁, ?_⟩
                  · change τ₁ v ++ applyGround τ₁ (Token.var w :: rest) = τ v ++ applyGround τ (Token.var w :: rest)
                    rw [hout₁ v hv_not_ps, heq_ps]
                  · intro x hx; exact hout₁ x (fun h => hx (List.mem_cons_of_mem _ h))
                  · intro x hxs hxm hnh
                    simp only [singleBlockHeadsAux, hv, hw, ite_true, Bool.false_eq_true, ite_false] at hnh
                    cases hxm with
                    | head => exact absurd (List.mem_cons_self ..) hnh
                    | tail _ hm =>
                        have hx_not_ps : x ∉ singleBlockHeadsAux q false (Token.var w :: rest) := by
                          simpa [singleBlockHeadsAux, hw] using fun h => hnh (List.mem_cons_of_mem _ h)
                        exact hlen₁ x hxs hm hx_not_ps
      · refine ⟨τ₁, hτ₁, ?_, ?_, hnsing₁, ?_⟩
        · simp only [applyGround, hnsing₁ v hv, heq_ps]
        · intro x hx; exact hout₁ x (fun h => hx (List.mem_cons_of_mem _ h))
        · intro x hxs hxm hnh
          simp only [singleBlockHeadsAux, hv, ite_false] at hnh
          cases hxm with
          | head => exact absurd (mem_singleVars_iff.mp hxs).2 hv
          | tail _ hm => exact hlen₁ x hxs hm hnh

theorem exists_block_normalized_subst {α : Type} (q : Pattern α) (τ : GroundSubst α) (hτ : NonErasing τ) :
    ∃ τ' : GroundSubst α, NonErasing τ' ∧
      applyGround τ' q = applyGround τ q ∧
      (∀ v, varOcc v q ≠ 1 → τ' v = τ v) ∧
      (∀ v ∈ singleBlockTails q, (τ' v).length = 1) := by
  obtain ⟨τ', hτ', heq, _, hnsing, hlen1⟩ :=
    exists_block_normalized_subst_aux q q τ hτ (fun _ _ h => h)
  refine ⟨τ', hτ', heq, hnsing, ?_⟩
  intro v hv
  simp only [singleBlockTails, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hv
  have hvm := mem_singleVars_iff.mp hv.1
  exact hlen1 v hv.1 hvm.1 hv.2

theorem length_plus_one_from_expandVar1_block {α : Type} (a₀ : α) {q : Pattern α} {τ : GroundSubst α}
    (hτ : NonErasing τ) (hlen : (applyGround τ q).length = q.length + 1)
    (htails : ∀ v ∈ singleBlockTails q, (τ v).length = 1) :
    ∃ u : Nat, u ∈ singleBlockHeads q ∧ Token.var u ∈ q ∧ varOcc u q = 1 ∧
      ∃ σ : GroundSubst α, (∀ x, (σ x).length = 1) ∧
        applyGround σ (expandVar1 u (maxVar q) q) = applyGround τ q := by
  obtain ⟨u, hu, hocc, hτu, hall⟩ := exists_unique_len2_of_len_plus_one hτ hlen
  have hu_sing : u ∈ singleVars q := mem_singleVars_iff.mpr ⟨hu, hocc⟩
  have hu_head : u ∈ singleBlockHeads q := by
    cases mem_singleBlockHeads_or_tails hu_sing with
    | inl hh => exact hh
    | inr ht => have h1 := htails u ht; omega
  let z := maxVar q
  have hz_not : Token.var z ∉ q := maxVar_not_mem (Nat.le_refl _)
  match htu : τ u with
  | [a, b] =>
      let σ : GroundSubst α := fun x =>
        if x = z then [b]
        else if x = u then [a]
        else if x ∈ vars q then τ x else [a₀]
      have hσ1 : ∀ x, (σ x).length = 1 := by
        intro x; dsimp [σ]
        by_cases hxz : x = z
        · simp [hxz]
        · by_cases hxu : x = u
          · simp only [hxz, ite_false]; simp [hxu]
          · by_cases hxq : x ∈ vars q
            · simp only [hxz, hxu, ite_false, hxq, ite_true]; exact hall x (mem_vars_iff.mp hxq) hxu
            · simp only [hxz, hxu, ite_false, hxq]; rfl
      refine ⟨u, hu_head, hu, hocc, σ, hσ1, ?_⟩
      have heq_gen : ∀ r : Pattern α, (∀ x, Token.var x ∈ r → Token.var x ∈ q) →
          (∀ x, Token.var x ∈ r → x ≠ u → σ x = τ x) →
          Token.var z ∉ r →
          applyGround σ (expandVar1 u z r) = applyGround τ r := by
        intro r hr hagree hzr
        induction r with
        | nil => rfl
        | cons t rs ih =>
            cases t with
            | const _ =>
                simp only [expandVar1, applyGround]
                congr 1
                exact ih (fun x hx => hr x (List.mem_cons_of_mem _ hx))
                  (fun x hx hxu => hagree x (List.mem_cons_of_mem _ hx) hxu)
                  (fun h => hzr (List.mem_cons_of_mem _ h))
            | var v =>
                have hih := ih (fun x hx => hr x (List.mem_cons_of_mem _ hx))
                  (fun x hx hxu => hagree x (List.mem_cons_of_mem _ hx) hxu)
                  (fun h => hzr (List.mem_cons_of_mem _ h))
                dsimp [expandVar1]
                by_cases hvu : v = u
                · subst hvu
                  simp only [ite_true, applyGround]
                  have huz : v ≠ z := fun h => hz_not (h ▸ hu)
                  have hσu : σ v = [a] := by simp [σ, huz]
                  have hσz : σ z = [b] := by simp [σ]
                  rw [hσu, hσz, htu]
                  simp [hih]
                · simp only [hvu, ite_false, applyGround]
                  rw [hagree v (List.mem_cons_self ..) hvu, hih]
      refine heq_gen q (fun _ h => h) ?_ hz_not
      intro x hxq hxu
      have hxz : x ≠ z := fun h => hz_not (h ▸ hxq)
      have hxv : x ∈ vars q := mem_vars_iff.mpr hxq
      dsimp [σ]
      simp [hxz, hxu, hxv]
  | [] => simp [htu] at hτu
  | [_] => simp [htu] at hτu
  | _ :: _ :: _ :: _ => simp [htu] at hτu

/-- Upgraded `d = 1` pigeonhole theorem using maximal single-variable blocks `#singleBlockHeads(q) ≤ |α|`
    (strictly generalizing `conjecture1_of_singleVars_le_alpha_diff_one`). -/
theorem conjecture1_of_singleBlocks_le_alpha_diff_one {α : Type} [DecidableEq α]
    (alpha : List α) (hnd : alpha.Nodup) (ha2 : 2 ≤ alpha.length)
    {p q : Pattern α} (hstrict : LangStrict p q) (hd1 : p.length = q.length + 1)
    (_hnot : ¬ IsRegular q) (hblk : (singleBlockHeads q).length ≤ alpha.length) : phi q < phi p := by
  match alpha with
  | [] => simp at ha2
  | [_] => simp at ha2
  | a₀ :: a₁ :: al =>
      have hnd' := List.nodup_cons.mp hnd
      have h01 : a₀ ≠ a₁ := fun h => hnd'.1 (h ▸ List.mem_cons_self ..)
      have ha0 : a₀ ∈ (a₀ :: a₁ :: al) := List.mem_cons_self ..
      have ha1 : a₁ ∈ (a₀ :: a₁ :: al) := List.mem_cons_of_mem _ (List.mem_cons_self ..)
      let alph := a₀ :: a₁ :: al
      let A := alph.length
      have hA2 : 2 ≤ A := ha2
      by_cases hphi : phi q < phi p
      · exact hphi
      exfalso
      have hvq_pos := numVars_pos_of_langStrict a₀ a₁ h01 hstrict
      have hnv_p_le := numVars_le_length p
      have hnv_q_le := numVars_le_length q
      have hdiff : numVars q + 2 ≤ numVars p := by unfold phi at hphi; omega
      let chP : Nat → List (List α) := fun _ => alph.map (fun a => [a])
      have hchP_u : ∀ v ∈ vars p, ∀ w ∈ chP v, w.length = 1 := fun _ _ w hw => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hw; rfl
      have hchP_len : ∀ v, (chP v).length = A := fun _ => by simp [chP, A]
      let vpWords := (choicesSubsts (vars p) chP a₀).map (fun σ => applyGround σ p)
      have hvp_nd : vpWords.Nodup := alphaWords_nodup alph hnd a₀ p
      have hvp_len : vpWords.length = A ^ numVars p := by
        dsimp [vpWords, numVars]; rw [List.length_map, choicesSubsts_length_eq (vars p) chP a₀ A hchP_len]
      let wordsFor : Nat → List (List α) := fun u =>
        let pat := expandVar1 u (maxVar q) q
        (choicesSubsts (vars pat) (alphaChoicesForVar p pat alph) a₀).map (fun σ => applyGround σ pat)
      let allCandWords := (singleBlockHeads q).flatMap wordsFor
      have hall_sub : ∀ w ∈ vpWords, w ∈ allCandWords := by
        intro w hw
        obtain ⟨σp, hσp, rfl⟩ := List.mem_map.mp hw
        have hσp1 := choicesSubsts_unit (vars p) chP a₀ hchP_u σp hσp
        have hσp_ne : NonErasing σp := fun z e => by have h := hσp1 z; rw [e] at h; simp at h
        obtain ⟨τ, hτ, hτeq⟩ := hstrict.1 (applyGround σp p) ⟨σp, hσp_ne, rfl⟩
        obtain ⟨τ', hτ', hτ'_eq, _, hτ'_tails⟩ := exists_block_normalized_subst q τ hτ
        have hτ'q_eq : applyGround τ' q = applyGround σp p := hτ'_eq.trans hτeq
        have hlen_τ : (applyGround τ' q).length = q.length + 1 := by
          rw [hτ'q_eq, length_applyGround_unit hσp1 p, hd1]
        obtain ⟨u, hu_head, _, hocc, σq, hσq1, hσq_eq⟩ :=
          length_plus_one_from_expandVar1_block a₀ hτ' hlen_τ hτ'_tails
        have hpat_len : (expandVar1 u (maxVar q) q).length = p.length := by rw [expandVar1_length, hocc, hd1]
        have hmatch := hσq_eq.trans hτ'q_eq
        obtain ⟨τ'', hτ''_mem, hτ''_eq⟩ := alpha_pat_match_in_choicesSubsts alph a₀ ha0 hpat_len hσp hσq1 hmatch
        exact List.mem_flatMap.mpr ⟨u, hu_head, List.mem_map.mpr ⟨τ'', hτ''_mem, hτ''_eq⟩⟩
      have hwordsFor_len : ∀ u, (wordsFor u).length ≤ A ^ (numVars q + 1) := by
        intro u
        dsimp [wordsFor]; rw [List.length_map]
        have h1 := choicesSubsts_length_le_of (vars (expandVar1 u (maxVar q) q))
          (alphaChoicesForVar p (expandVar1 u (maxVar q) q) alph) a₀ A
          (alphaChoicesForVar_length_le p (expandVar1 u (maxVar q) q) alph (by omega))
        have h2 := expandVar1_vars_le u (maxVar q) q
        unfold numVars at h2 ⊢
        exact Nat.le_trans h1 (Nat.pow_le_pow_right (by omega : 0 < A) h2)
      have hall_len : allCandWords.length ≤ (singleBlockHeads q).length * A ^ (numVars q + 1) := by
        dsimp [allCandWords]; rw [List.length_flatMap]
        exact sum_map_const_le (singleBlockHeads q) (A ^ (numVars q + 1)) (fun u => (wordsFor u).length)
          (fun u _ => hwordsFor_len u)
      have hle_vp := nodup_length_le_of_subset hvp_nd hall_sub
      rw [hvp_len] at hle_vp
      have hpow_ge : A ^ (numVars q + 2) ≤ A ^ numVars p :=
        Nat.pow_le_pow_right (by omega : 0 < A) hdiff
      have hA_pos : 0 < A := by omega
      have hblk_leA : (singleBlockHeads q).length ≤ A := hblk
      have hblk_eqA : (singleBlockHeads q).length = A := by
        apply Classical.byContradiction
        intro hneA
        have hs_lt : (singleBlockHeads q).length ≤ A - 1 := by omega
        have hmul := Nat.mul_le_mul_right (A ^ (numVars q + 1)) hs_lt
        have hpow_strict : (A - 1) * A ^ (numVars q + 1) < A ^ (numVars q + 2) := by
          rw [show numVars q + 2 = (numVars q + 1) + 1 by omega, Nat.pow_succ A (numVars q + 1), Nat.mul_comm _ A]
          exact Nat.mul_lt_mul_of_pos_right (by omega : A - 1 < A) (Nat.pow_pos (by omega))
        exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_trans hpow_ge hle_vp) (Nat.le_trans hall_len hmul)) hpow_strict) (Nat.lt_irrefl _)
      have hvp_eq : numVars p = numVars q + 2 := by
        apply Classical.byContradiction
        intro hne
        have hvp_ge3 : numVars q + 3 ≤ numVars p := by omega
        have hpow3 : A ^ (numVars q + 3) ≤ A ^ numVars p := Nat.pow_le_pow_right (by omega : 0 < A) hvp_ge3
        have hAmul : A * A ^ (numVars q + 1) = A ^ (numVars q + 2) := by
          rw [show numVars q + 2 = (numVars q + 1) + 1 by omega, Nat.pow_succ A (numVars q + 1), Nat.mul_comm]
        have hpow_strict : A ^ (numVars q + 2) < A ^ (numVars q + 3) :=
          Nat.pow_lt_pow_right (by omega : 1 < A) (by omega)
        rw [hblk_eqA, hAmul] at hall_len
        exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans hpow3 (Nat.le_trans hle_vp hall_len)) hpow_strict) (Nat.lt_irrefl _)
      match hsq : singleBlockHeads q with
      | [] =>
          have h0 : (singleBlockHeads q).length = 0 := by rw [hsq]; rfl
          rw [h0] at hblk_eqA; dsimp [A] at hblk_eqA; omega
      | [_] =>
          have h1 : (singleBlockHeads q).length = 1 := by rw [hsq]; rfl
          rw [h1] at hblk_eqA; dsimp [A] at hblk_eqA; omega
      | u₁ :: u₂ :: rest =>
          have hAmul : A * A ^ (numVars q + 1) = A ^ (numVars q + 2) := by
            rw [show numVars q + 2 = (numVars q + 1) + 1 by omega, Nat.pow_succ A (numVars q + 1), Nat.mul_comm]
          have hrest_len : (rest.flatMap wordsFor).length ≤ rest.length * A ^ (numVars q + 1) := by
            rw [List.length_flatMap]
            exact sum_map_const_le rest (A ^ (numVars q + 1)) (fun u => (wordsFor u).length)
              (fun u _ => hwordsFor_len u)
          have hlen_sq : rest.length + 2 = A := by
            have := congrArg List.length hsq
            simp only [List.length_cons] at this
            omega
          have hall_eq : allCandWords = wordsFor u₁ ++ wordsFor u₂ ++ rest.flatMap wordsFor := by
            simp [allCandWords, hsq, List.append_assoc]
          have hvp_sz : vpWords.length = A ^ (numVars q + 2) := by rw [hvp_len, hvp_eq]
          have hsub_all : ∀ w ∈ vpWords, w ∈ wordsFor u₁ ++ wordsFor u₂ ++ rest.flatMap wordsFor :=
            fun w hw => hall_eq ▸ hall_sub w hw
          have hall_le_sz : (wordsFor u₁ ++ wordsFor u₂ ++ rest.flatMap wordsFor).length ≤ A ^ (numVars q + 2) := by
            rw [← hall_eq]; rw [hblk_eqA, hAmul] at hall_len; exact hall_len
          have hlen_ge := nodup_length_le_of_subset hvp_nd hsub_all
          have hlen_eq : vpWords.length = (wordsFor u₁ ++ wordsFor u₂ ++ rest.flatMap wordsFor).length := by omega
          have hpig := nodup_pigeonhole vpWords (wordsFor u₁ ++ wordsFor u₂ ++ rest.flatMap wordsFor)
            hvp_nd hlen_eq hsub_all
          have hall_in_vp := hpig.1
          have hnd_all := hpig.2
          have hs1_len : (wordsFor u₁).length ≤ A ^ (numVars q + 1) := hwordsFor_len u₁
          have hs2_len : (wordsFor u₂).length ≤ A ^ (numVars q + 1) := hwordsFor_len u₂
          have hA_split : A ^ (numVars q + 1) + A ^ (numVars q + 1) + rest.length * A ^ (numVars q + 1) =
              A ^ (numVars q + 2) := by
            calc A ^ (numVars q + 1) + A ^ (numVars q + 1) + rest.length * A ^ (numVars q + 1)
                = 2 * A ^ (numVars q + 1) + rest.length * A ^ (numVars q + 1) := by omega
              _ = (2 + rest.length) * A ^ (numVars q + 1) := (Nat.add_mul 2 rest.length _).symm
              _ = A * A ^ (numVars q + 1) := by rw [show 2 + rest.length = A by omega]
              _ = A ^ (numVars q + 2) := hAmul
          have ha := @List.length_append _ (wordsFor u₁ ++ wordsFor u₂) (rest.flatMap wordsFor)
          have hb := @List.length_append _ (wordsFor u₁) (wordsFor u₂)
          have hs1_eq : (wordsFor u₁).length = A ^ (numVars q + 1) := by omega
          have hs2_eq : (wordsFor u₂).length = A ^ (numVars q + 1) := by omega
          have hnd_12 : (wordsFor u₁ ++ wordsFor u₂).Nodup := (List.nodup_append.mp hnd_all).1
          have hconst_agree : ∀ (u : Nat), u ∈ singleVars q → (wordsFor u).length = A ^ (numVars q + 1) →
              (∀ w ∈ wordsFor u, w ∈ vpWords) →
              applyGround (fun _ => [a₀]) p ∈ wordsFor u := by
            intro u hu_sing hulen hu_in_vp
            let pat := expandVar1 u (maxVar q) q
            have hu_occ : varOcc u q = 1 := (mem_singleVars_iff.mp hu_sing).2
            have hpat_len : pat.length = p.length := by dsimp [pat]; rw [expandVar1_length, hu_occ, hd1]
            have hch_all : ∀ v ∈ vars pat, ∀ w ∈ alphaChoicesForVar p pat alph v, w.length = 1 :=
              fun v _ => alphaChoicesForVar_unit p pat alph v
            have hch_len_full : ∀ v ∈ vars pat, (alphaChoicesForVar p pat alph v).length = A := by
              intro v hv
              apply Classical.byContradiction
              intro hne_A
              have hlen1 : (alphaChoicesForVar p pat alph v).length ≤ 1 := by
                dsimp [alphaChoicesForVar] at hne_A ⊢
                cases hfp : (List.zip pat p).find? (fun pr => match pr.1 with | Token.var w => w == v | _ => false) with
                | none => rw [hfp] at hne_A; simp [alph, A] at hne_A
                | some pr =>
                    rw [hfp] at hne_A; obtain ⟨_, t₂⟩ := pr
                    cases t₂ with | const _ => simp | var _ => simp [alph, A] at hne_A
              have hle_sub : (choicesSubsts (vars pat) (alphaChoicesForVar p pat alph) a₀).length ≤
                  A ^ ((vars pat).length - 1) := by
                have hgen : ∀ vs : List Nat, vs.Nodup → v ∈ vs →
                    (choicesSubsts vs (alphaChoicesForVar p pat alph) a₀).length ≤ A ^ (vs.length - 1) := by
                  intro vs hnd_vs hv_in
                  induction vs with
                  | nil => cases hv_in
                  | cons a as ih =>
                      have hnd_vs' := List.nodup_cons.mp hnd_vs
                      simp only [choicesSubsts, List.length_flatMap]
                      have hmap_len : ∀ l : List (List α),
                          (l.map (fun val => ((choicesSubsts as (alphaChoicesForVar p pat alph) a₀).map
                            (fun σ x => if x = a then val else σ x)).length)).sum =
                          l.length * (choicesSubsts as (alphaChoicesForVar p pat alph) a₀).length := by
                        intro l; induction l with
                        | nil => simp
                        | cons _ xs ihx =>
                            simp only [List.length_map] at ihx
                            simp only [List.map_cons, List.sum_cons, List.length_map, List.length_cons]
                            rw [ihx, Nat.add_mul, Nat.one_mul]; omega
                      rw [hmap_len]
                      cases List.mem_cons.mp hv_in with
                      | inl hva =>
                          subst hva
                          have hrest := choicesSubsts_length_le_of as (alphaChoicesForVar p pat alph) a₀ A
                            (alphaChoicesForVar_length_le p pat alph (by omega))
                          have hmul := Nat.mul_le_mul hlen1 hrest
                          simp only [List.length_cons, Nat.add_sub_cancel, Nat.one_mul] at hmul ⊢
                          exact hmul
                      | inr hvas =>
                          have hrest := ih hnd_vs'.2 hvas
                          have haA := alphaChoicesForVar_length_le p pat alph (by omega) a
                          have has_pos : 1 ≤ as.length := len_pos_of_ne_nil (fun h => by rw [h] at hvas; cases hvas)
                          have hmul := Nat.mul_le_mul haA hrest
                          simp only [List.length_cons, Nat.add_sub_cancel]
                          have hpow : A * A ^ (as.length - 1) = A ^ as.length := by
                            have heq_as : as.length = (as.length - 1) + 1 := by omega
                            calc A * A ^ (as.length - 1) = A ^ (as.length - 1) * A := Nat.mul_comm _ _
                              _ = A ^ ((as.length - 1) + 1) := (Nat.pow_succ _ _).symm
                              _ = A ^ as.length := by rw [← heq_as]
                          exact Nat.le_trans hmul (Nat.le_of_eq hpow)
                exact hgen (vars pat) (vars_nodup pat) hv
              have hpat_vars : (vars pat).length ≤ numVars q + 1 := expandVar1_vars_le u (maxVar q) q
              have hpow_le : A ^ ((vars pat).length - 1) ≤ A ^ numVars q :=
                Nat.pow_le_pow_right (by omega : 0 < A) (by omega)
              have hpow_lt : A ^ numVars q < A ^ (numVars q + 1) := by
                have hA_gt1 : 1 < A := by omega
                calc A ^ numVars q = A ^ numVars q * 1 := (Nat.mul_one _).symm
                  _ < A ^ numVars q * A := Nat.mul_lt_mul_of_pos_left hA_gt1 (Nat.pow_pos hA_pos)
                  _ = A ^ (numVars q + 1) := (Nat.pow_succ _ _).symm
              have hlen_w : (wordsFor u).length ≤ (choicesSubsts (vars pat) (alphaChoicesForVar p pat alph) a₀).length := by
                dsimp [wordsFor]; rw [List.length_map]; exact Nat.le_refl _
              exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_of_eq hulen.symm) (Nat.le_trans hlen_w (Nat.le_trans hle_sub hpow_le))) hpow_lt) (Nat.lt_irrefl _)
            have hch_eq_alph : ∀ v ∈ vars pat, alphaChoicesForVar p pat alph v = alph.map (fun a => [a]) := by
              intro v hv
              have hlen_v := hch_len_full v hv
              dsimp [alphaChoicesForVar] at hlen_v ⊢
              cases hfp : (List.zip pat p).find? (fun pr => match pr.1 with | Token.var w => w == v | _ => false) with
              | none => rfl
              | some pr =>
                  rw [hfp] at hlen_v; obtain ⟨_, t₂⟩ := pr
                  cases t₂ with
                  | const c => simp at hlen_v; omega
                  | var _ => rfl
            obtain ⟨σ₀, hσ₀_mem, hσ₀_eq⟩ := mem_choicesSubsts_of_agree (a₀ := a₀) (σ := fun _ => [a₀])
              (vs := vars pat) (ch := alphaChoicesForVar p pat alph)
              (fun v hv => by rw [hch_eq_alph v hv]; exact List.mem_map.mpr ⟨a₀, ha0, rfl⟩)
            have hw₀_in : applyGround (fun _ => [a₀]) pat ∈ wordsFor u := by
              have heq_ag : applyGround σ₀ pat = applyGround (fun _ => [a₀]) pat :=
                applyGround_congr (fun v hv => hσ₀_eq v (mem_vars_iff.mpr hv))
              rw [← heq_ag]; exact List.mem_map.mpr ⟨σ₀, hσ₀_mem, rfl⟩
            have hpt : ∀ i (hi : i < p.length) c,
                p[i]'hi = Token.const c → pat[i]'(hpat_len ▸ hi) = Token.const c := by
              intro i hi c hpi
              have hforce : ∀ σ ∈ choicesSubsts (vars pat) (alphaChoicesForVar p pat alph) a₀,
                  ∀ (hσ1 : ∀ x, (σ x).length = 1),
                  (applyGround σ pat)[i]'(by rw [length_applyGround_unit hσ1 pat, hpat_len]; exact hi) = c := by
                intro σ hσ hσ1
                have hw_vp : applyGround σ pat ∈ vpWords := hu_in_vp _ (List.mem_map.mpr ⟨σ, hσ, rfl⟩)
                obtain ⟨σp, hσp, hσp_eq⟩ := List.mem_map.mp hw_vp
                have hσp1 := choicesSubsts_unit (vars p) chP a₀ hchP_u σp hσp
                have hi_pat_w : i < (applyGround σ pat).length := by rw [length_applyGround_unit hσ1 pat, hpat_len]; exact hi
                have hi_p_w : i < (applyGround σp p).length := by rw [length_applyGround_unit hσp1 p]; exact hi
                have h1 : (applyGround σ pat)[i]'hi_pat_w = (applyGround σp p)[i]'hi_p_w := by simp only [hσp_eq]
                rw [getElem_applyGround_unit hσp1 p i hi hi_p_w, hpi] at h1
                exact h1
              cases hpati : pat[i]'(hpat_len ▸ hi) with
              | const d =>
                  obtain ⟨σ₀', hσ₀'_mem, _⟩ := mem_choicesSubsts_of_agree (a₀ := a₀) (σ := fun _ => [a₀])
                    (vs := vars pat) (ch := alphaChoicesForVar p pat alph)
                    (fun v hv => by rw [hch_eq_alph v hv]; exact List.mem_map.mpr ⟨a₀, ha0, rfl⟩)
                  have hσ₀'1 := choicesSubsts_unit (vars pat) (alphaChoicesForVar p pat alph) a₀ hch_all σ₀' hσ₀'_mem
                  have hi_w : i < (applyGround σ₀' pat).length := by rw [length_applyGround_unit hσ₀'1 pat, hpat_len]; exact hi
                  have hf := hforce σ₀' hσ₀'_mem hσ₀'1
                  rw [getElem_applyGround_unit hσ₀'1 pat i (hpat_len ▸ hi) hi_w, hpati] at hf
                  dsimp at hf; rw [hf]
              | var v =>
                  exfalso
                  have hv_pat : v ∈ vars pat := by rw [mem_vars_iff, ← hpati]; exact List.getElem_mem (hpat_len ▸ hi)
                  obtain ⟨τ₀, hτ₀_mem, hτ₀_eq⟩ := mem_choicesSubsts_of_agree (a₀ := a₀)
                    (σ := fun _ => [a₀]) (vs := vars pat) (ch := alphaChoicesForVar p pat alph)
                    (fun w hw => by rw [hch_eq_alph w hw]; exact List.mem_map.mpr ⟨a₀, ha0, rfl⟩)
                  obtain ⟨τ₁, hτ₁_mem, hτ₁_eq⟩ := mem_choicesSubsts_of_agree (a₀ := a₀)
                    (σ := fun x => if x = v then [a₁] else [a₀]) (vs := vars pat) (ch := alphaChoicesForVar p pat alph)
                    (fun w hw => by
                      rw [hch_eq_alph w hw]; by_cases hwv : w = v
                      · simp only [hwv, ite_true]; exact List.mem_map.mpr ⟨a₁, ha1, rfl⟩
                      · simp only [hwv, ite_false]; exact List.mem_map.mpr ⟨a₀, ha0, rfl⟩)
                  have hτ₀1 := choicesSubsts_unit (vars pat) (alphaChoicesForVar p pat alph) a₀ hch_all τ₀ hτ₀_mem
                  have hτ₁1 := choicesSubsts_unit (vars pat) (alphaChoicesForVar p pat alph) a₀ hch_all τ₁ hτ₁_mem
                  have hi_0 : i < (applyGround τ₀ pat).length := by rw [length_applyGround_unit hτ₀1 pat, hpat_len]; exact hi
                  have hi_1 : i < (applyGround τ₁ pat).length := by rw [length_applyGround_unit hτ₁1 pat, hpat_len]; exact hi
                  have hf0 := hforce τ₀ hτ₀_mem hτ₀1
                  have hf1 := hforce τ₁ hτ₁_mem hτ₁1
                  rw [getElem_applyGround_unit hτ₀1 pat i (hpat_len ▸ hi) hi_0, hpati] at hf0
                  rw [getElem_applyGround_unit hτ₁1 pat i (hpat_len ▸ hi) hi_1, hpati] at hf1
                  dsimp at hf0 hf1
                  have h0v : τ₀ v = [a₀] := hτ₀_eq v hv_pat
                  have h1v : τ₁ v = [a₁] := by simpa using hτ₁_eq v hv_pat
                  simp [h0v] at hf0; simp [h1v] at hf1
                  exact h01 (hf0.trans hf1.symm)
            have htc_pat : totalConsts pat ≤ totalConsts p := by
              dsimp [pat]; rw [expandVar1_totalConsts]
              exact totalConsts_le_of_langSub a₀ a₁ h01 hstrict.1
            have hag_eq := const_agree_of_totalConsts_le a₀ pat p hpat_len hpt htc_pat
            rw [← hag_eq]; exact hw₀_in
          have hu1_sing : u₁ ∈ singleVars q := singleBlockHeads_sub_singleVars (by rw [hsq]; simp)
          have hu2_sing : u₂ ∈ singleVars q := singleBlockHeads_sub_singleVars (by rw [hsq]; simp)
          have hw1 := hconst_agree u₁ hu1_sing hs1_eq (fun w hw => hall_in_vp w (List.mem_append_left _ (List.mem_append_left _ hw)))
          have hw2 := hconst_agree u₂ hu2_sing hs2_eq (fun w hw => hall_in_vp w (List.mem_append_left _ (List.mem_append_right _ hw)))
          exact (List.nodup_append.mp hnd_12).2.2 _ hw1 _ hw2 rfl

/-- General-alphabet Two-Block weighted-composition counting bound using `repVars q` and `singleBlockHeads q`. -/
theorem alphaWords_card_le_twoBlockBound {α : Type} [DecidableEq α]
    (alpha : List α) (hnd : alpha.Nodup) (ha2 : 2 ≤ alpha.length)
    {p q : Pattern α} (hsub : LangSub p q) (hnot : ¬ IsRegular q) (hd : 1 ≤ p.length - q.length) :
    (singleBlockHeads q = [] →
      alpha.length ^ numVars p ≤
        ((List.range ((p.length - q.length) / 2)).map (fun i =>
          let tr := i + 1
          binChoose (tr + ((repVars q).length - 1)) ((repVars q).length - 1) *
            alpha.length ^ (numVars q + tr))).sum) ∧
    (1 ≤ (singleBlockHeads q).length →
      alpha.length ^ numVars p ≤
        ((List.range ((p.length - q.length) / 2 + 1)).map (fun tr =>
          binChoose (tr + ((repVars q).length - 1)) ((repVars q).length - 1) *
            binChoose ((p.length - q.length) - 2 * tr + ((singleBlockHeads q).length - 1))
              ((singleBlockHeads q).length - 1) *
            alpha.length ^ (numVars q + (p.length - q.length) - tr))).sum) := by
  have hlen_le := length_le_of_langSub (by
    match alpha with | [] => simp at ha2 | a₀ :: _ => exact a₀) hsub
  match alpha with
  | [] => simp at ha2
  | a₀ :: rest_a =>
      have ha0 : a₀ ∈ (a₀ :: rest_a) := List.mem_cons_self ..
      let alph := a₀ :: rest_a
      let A := alph.length
      have hA_pos : 1 ≤ A := by simp [A, alph]
      let d := p.length - q.length
      let rs := repVars q
      let hs := singleBlockHeads q
      let tls := singleBlockTails q
      have hrs_nd : rs.Nodup := repVars_nodup q
      have hhs_nd : hs.Nodup := singleBlockHeads_nodup q
      have htls_nd : tls.Nodup := singleBlockTails_nodup q
      have hrs_pos : 1 ≤ rs.length := by
        obtain ⟨rv, hrv_in, hrv_occ⟩ := exists_repeated_var_of_not_regular hnot
        have hrm : rv ∈ rs := mem_repVars_iff.mpr ⟨mem_vars_iff.mp hrv_in, hrv_occ⟩
        cases hrs : rs with
        | nil => rw [hrs] at hrm; cases hrm
        | cons _ _ => simp
      let qs := rs ++ hs ++ tls
      have hqs_nd : qs.Nodup := by
        have hrh : (rs ++ hs).Nodup := List.nodup_append.mpr ⟨hrs_nd, hhs_nd, fun a har b hbh e =>
          singleBlockHeads_disjoint_repVars q (e ▸ hbh) har⟩
        exact List.nodup_append.mpr ⟨hrh, htls_nd, fun a harh b hbt e => by
          subst e
          cases List.mem_append.mp harh with
          | inl har => exact singleBlockTails_disjoint_repVars q hbt har
          | inr hah => exact singleBlockHeads_disjoint_tails q hah hbt⟩
      have hqs_mem : ∀ v, Token.var v ∈ q → v ∈ qs := by
        intro v hv
        have hv1 := one_le_varOcc_of_mem hv
        by_cases hocc1 : varOcc v q = 1
        · cases mem_singleBlockHeads_or_tails (mem_singleVars_iff.mpr ⟨hv, hocc1⟩) with
          | inl hh => exact List.mem_append_left _ (List.mem_append_right _ hh)
          | inr ht => exact List.mem_append_right _ ht
        · exact List.mem_append_left _ (List.mem_append_left _ (mem_repVars_iff.mpr ⟨hv, by omega⟩))
      have hqs_sub : ∀ v ∈ qs, Token.var v ∈ q := by
        intro v hv
        cases List.mem_append.mp hv with
        | inl hrh =>
            cases List.mem_append.mp hrh with
            | inl hr => exact (mem_repVars_iff.mp hr).1
            | inr hh => exact (mem_singleVars_iff.mp (singleBlockHeads_sub_singleVars hh)).1
        | inr ht =>
            simp only [tls, singleBlockTails, List.mem_filter] at ht
            exact (mem_singleVars_iff.mp ht.1).1
      have hocc2 : ∀ v ∈ rs, 2 ≤ varOcc v q := fun v hv => (mem_repVars_iff.mp hv).2
      have hqs_len : rs.length + hs.length + tls.length = numVars q := by
        have htot := length_singleBlockHeads_add_tails_add_repVars q
        dsimp [rs, hs, tls]; omega
      let chP : Nat → List (List α) := fun _ => alph.map (fun a => [a])
      have hchP_u : ∀ v ∈ vars p, ∀ w ∈ chP v, w.length = 1 := fun _ _ w hw => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hw; rfl
      have hchP_len : ∀ v, (chP v).length = A := fun _ => by simp [chP, A]
      let vpWords := (choicesSubsts (vars p) chP a₀).map (fun σ => applyGround σ p)
      have hvp_nd : vpWords.Nodup := alphaWords_nodup alph hnd a₀ p
      have hvp_len : vpWords.length = A ^ numVars p := by
        dsimp [vpWords, numVars]; rw [List.length_map, choicesSubsts_length_eq (vars p) chP a₀ A hchP_len]
      have hwords_cov : ∀ (lenFn : Nat → Nat) (τ : GroundSubst α) (σp : GroundSubst α),
          σp ∈ choicesSubsts (vars p) chP a₀ →
          (∀ v, Token.var v ∈ q → (τ v).length = lenFn v) →
          applyGround τ q = applyGround σp p →
          applyGround σp p ∈
            (choicesSubsts qs (fun v => alphaPosStrings p alph (firstOffset lenFn q 0 v) (lenFn v)) a₀).map
              (fun σ => applyGround σ q) := by
        intro lenFn τ σp hσp hτlen hτeq
        have hσp1 := choicesSubsts_unit (vars p) chP a₀ hchP_u σp hσp
        have hσp_v := alphaSubsts_vals alph a₀ ha0 (vars p) hσp
        have hw_char : ∀ k c, tokAt (applyGround σp p) k = some c → c ∈ alphaCharChoices p alph k :=
          fun k c hc => tokAt_applyGround_alpha_mem alph hσp1 hσp_v p k c hc
        have hch_mem : ∀ v ∈ qs, τ v ∈ alphaPosStrings p alph (firstOffset lenFn q 0 v) (lenFn v) := by
          intro v hv
          have hvq : Token.var v ∈ q := hqs_sub v hv
          obtain ⟨htake, hbound⟩ := drop_take_firstOffset τ lenFn q [] [] v hτlen hvq
          simp only [List.nil_append, List.append_nil, List.length_nil] at htake hbound
          have hbound_w : firstOffset lenFn q 0 v + lenFn v ≤ (applyGround σp p).length := by
            rw [← hτeq]; exact hbound
          have hmem_s := slice_mem_alphaPosStrings p alph (applyGround σp p) hw_char (lenFn v)
            (firstOffset lenFn q 0 v) hbound_w
          rw [← hτeq, htake] at hmem_s
          exact hmem_s
        obtain ⟨σ, hσ_mem, hσ_eq⟩ := mem_choicesSubsts_of_agree (a₀ := a₀) hch_mem
        refine List.mem_map.mpr ⟨σ, hσ_mem, ?_⟩
        rw [← hτeq]
        apply applyGround_congr
        intro v hv_q
        exact hσ_eq v (hqs_mem v hv_q)
      constructor
      · intro hnil
        have hsv0 : singleVars q = [] := (singleBlockHeads_nil_iff q).mp hnil
        have hhs0 : hs = [] := hnil
        have htls0 : tls = [] := by simp [tls, singleBlockTails, hsv0]
        let m := rs.length - 1
        have hm_eq : rs.length = m + 1 := by dsimp [m]; omega
        let words0 : List Nat → List (List α) := fun ts =>
          let lenFn : Nat → Nat := fun v => lookupExact (rs.zip ts) v + 1
          (choicesSubsts qs (fun v => alphaPosStrings p alph (firstOffset lenFn q 0 v) (lenFn v)) a₀).map
            (fun σ => applyGround σ q)
        let cand0 : Nat → List (List α) := fun i => (compsExact (m + 1) (i + 1)).flatMap words0
        let allCand0 := (List.range (d / 2)).flatMap cand0
        have hwords0_len : ∀ tr ts, ts.length = rs.length → ts.sum = tr →
            (words0 ts).length ≤ A ^ (numVars q + tr) := by
          intro tr ts hlen_ts hsum_ts
          dsimp [words0]; rw [List.length_map]
          let lenFn : Nat → Nat := fun v => lookupExact (rs.zip ts) v + 1
          have hch : ∀ v ∈ qs, (alphaPosStrings p alph (firstOffset lenFn q 0 v) (lenFn v)).length ≤ A ^ lenFn v :=
            fun v _ => alphaPosStrings_length_le p alph hA_pos (lenFn v) (firstOffset lenFn q 0 v)
          have hcs := choicesSubsts_length_pow_le_base A qs
            (fun v => alphaPosStrings p alph (firstOffset lenFn q 0 v) (lenFn v)) a₀ lenFn hch
          have hqs_rs : qs = rs := by simp [qs, hhs0, htls0]
          have hsum_lf : (qs.map lenFn).sum = ts.sum + rs.length := by
            rw [hqs_rs]; dsimp [lenFn]
            rw [list_sum_map_lookup_add_one rs (fun v => lookupExact (rs.zip ts) v)]
            rw [(lookupExact_zip_mem rs ts hrs_nd hlen_ts).1]
          have hnv : rs.length = numVars q := by rw [← hqs_len, hhs0, htls0]; simp
          rw [hsum_lf, hsum_ts, hnv, Nat.add_comm] at hcs
          exact hcs
        have hsub0 : ∀ w ∈ vpWords, w ∈ allCand0 := by
          intro w hw
          obtain ⟨σp, hσp, rfl⟩ := List.mem_map.mp hw
          have hσp1 := choicesSubsts_unit (vars p) chP a₀ hchP_u σp hσp
          have hσp_ne : NonErasing σp := fun z e => by have h := hσp1 z; rw [e] at h; simp at h
          obtain ⟨τ, hτ, hτeq⟩ := hsub (applyGround σp p) ⟨σp, hσp_ne, rfl⟩
          have hw_len : (applyGround τ q).length = q.length + d := by
            rw [hτeq, length_applyGround_unit hσp1 p]; dsimp [d]; omega
          have hex_sum := applyGround_excess_sum τ hτ q qs hqs_nd hqs_mem
          have hqs_rs : qs = rs := by simp [qs, hhs0, htls0]
          rw [hqs_rs] at hex_sum
          have hsum_occ : (rs.map (fun v => varOcc v q * ((τ v).length - 1))).sum = d := by omega
          let ts := rs.map (fun v => (τ v).length - 1)
          have hts_len : ts.length = rs.length := by simp [ts]
          have h2_le_d : 2 * ts.sum ≤ d := by
            have h1 := two_mul_sum_le_sum_occ q rs ts hocc2 hts_len
            have hmap_occ := zip_map_occ_eq q τ rs
            change (rs.zip ts).map (fun pr => varOcc pr.1 q * pr.2) =
                rs.map (fun v => varOcc v q * ((τ v).length - 1)) at hmap_occ
            rw [hmap_occ, hsum_occ] at h1
            exact h1
          have hts_pos : 1 ≤ ts.sum := by
            apply Classical.byContradiction
            intro hlt
            have hsum0 : ts.sum = 0 := by omega
            have hall0 : ∀ v ∈ rs, (τ v).length - 1 = 0 := fun v hv =>
              mem_eq_zero_of_sum_eq_zero ts hsum0 _ (List.mem_map.mpr ⟨v, hv, rfl⟩)
            have hmap_z : rs.map (fun v => varOcc v q * ((τ v).length - 1)) = rs.map (fun _ => 0) :=
              List.map_congr_left (fun v hv => by rw [hall0 v hv, Nat.mul_zero])
            have hsum_z : (rs.map (fun _ => 0)).sum = 0 := by
              clear hlt h2_le_d hsum_occ hmap_z hall0; induction rs with | nil => rfl | cons _ _ ih => simp [ih]
            rw [hmap_z, hsum_z] at hsum_occ
            omega
          let tr := ts.sum
          have hi_lt : tr - 1 < d / 2 := by
            have htr_div : tr ≤ d / 2 := (Nat.le_div_iff_mul_le (by omega : 0 < 2)).mpr (by omega)
            omega
          simp only [allCand0, List.mem_flatMap, List.mem_range]
          refine ⟨tr - 1, hi_lt, ?_⟩
          dsimp [cand0]; rw [show tr - 1 + 1 = tr by omega]
          refine List.mem_flatMap.mpr ⟨ts, mem_compsExact (m + 1) tr ts (by omega) rfl, ?_⟩
          dsimp [words0]
          apply hwords_cov (fun v => lookupExact (rs.zip ts) v + 1) τ σp hσp _ hτeq
          intro v hv
          have hvm : v ∈ rs := by
            have := hqs_mem v hv; rw [hqs_rs] at this; exact this
          have htv := len_pos_of_ne_nil (hτ v)
          have hlk := (lookupExact_zip_mem rs ts hrs_nd hts_len).2.2 (fun x => (τ x).length - 1) rfl v hvm
          change (τ v).length = lookupExact (rs.zip ts) v + 1
          rw [hlk]; omega
        have hle := nodup_length_le_of_subset hvp_nd hsub0
        have hall_len : allCand0.length ≤ ((List.range (d / 2)).map (fun i =>
            let tr := i + 1
            binChoose (tr + (rs.length - 1)) (rs.length - 1) * A ^ (numVars q + tr))).sum := by
          dsimp [allCand0]; rw [List.length_flatMap]
          apply sum_map_le
          intro i _
          dsimp [cand0]; rw [List.length_flatMap]
          have hbound_ts := sum_map_const_le (compsExact (m + 1) (i + 1)) (A ^ (numVars q + (i + 1)))
            (fun ts => (words0 ts).length)
            (fun ts hts => by
              have hsp := compsExact_mem_spec (m + 1) (i + 1) hts
              exact hwords0_len (i + 1) ts (by omega) hsp.2)
          have hcl := compsExact_length m (i + 1)
          have hm_rs : m = rs.length - 1 := rfl
          rw [hcl, hm_rs] at hbound_ts
          exact hbound_ts
        rw [hvp_len] at hle
        exact Nat.le_trans hle hall_len
      · intro hhs_pos
        let mr := rs.length - 1
        let mb := hs.length - 1
        have hmr_eq : rs.length = mr + 1 := by dsimp [mr]; exact (Nat.sub_add_cancel hrs_pos).symm
        have hmb_eq : hs.length = mb + 1 := by dsimp [mb]; exact (Nat.sub_add_cancel hhs_pos).symm
        let sumOcc : List Nat → Nat := fun tsr =>
          (rs.map (fun x => varOcc x q * lookupExact (rs.zip tsr) x)).sum
        let lenFnOf : List Nat → List Nat → Nat → Nat := fun tsr tsh v =>
          if v ∈ rs then lookupExact (rs.zip tsr) v + 1
          else if v ∈ hs then lookupExact (hs.zip tsh) v + 1
          else 1
        let words1 : List Nat → List Nat → List (List α) := fun tsr tsh =>
          (choicesSubsts qs (fun v => alphaPosStrings p alph (firstOffset (lenFnOf tsr tsh) q 0 v)
            (lenFnOf tsr tsh v)) a₀).map (fun σ => applyGround σ q)
        let candForPair : Nat → List Nat → List (List α) := fun _ tsr =>
          (compsExact (mb + 1) (d - sumOcc tsr)).flatMap (fun tsh => words1 tsr tsh)
        let candForTr : Nat → List (List α) := fun tr =>
          (compsExact (mr + 1) tr).flatMap (fun tsr => candForPair tr tsr)
        let allCand1 := (List.range (d / 2 + 1)).flatMap candForTr
        have hwords1_len : ∀ tr tsr tsh, tr ≤ d / 2 →
            tsr.length = rs.length → tsr.sum = tr →
            tsh.length = hs.length → tsh.sum = d - sumOcc tsr →
            (words1 tsr tsh).length ≤ A ^ (numVars q + d - tr) := by
          intro tr tsr tsh htr_div hlen_r hsum_r hlen_h hsum_h
          dsimp [words1]; rw [List.length_map]
          have hch : ∀ v ∈ qs, (alphaPosStrings p alph (firstOffset (lenFnOf tsr tsh) q 0 v)
              (lenFnOf tsr tsh v)).length ≤ A ^ lenFnOf tsr tsh v :=
            fun v _ => alphaPosStrings_length_le p alph hA_pos (lenFnOf tsr tsh v) (firstOffset (lenFnOf tsr tsh) q 0 v)
          have hcs := choicesSubsts_length_pow_le_base A qs
            (fun v => alphaPosStrings p alph (firstOffset (lenFnOf tsr tsh) q 0 v) (lenFnOf tsr tsh v))
            a₀ (lenFnOf tsr tsh) hch
          have hrs_map : rs.map (lenFnOf tsr tsh) = rs.map (fun v => lookupExact (rs.zip tsr) v + 1) := by
            apply List.map_congr_left
            intro v hv
            simp [lenFnOf, hv]
          have hhs_map : hs.map (lenFnOf tsr tsh) = hs.map (fun v => lookupExact (hs.zip tsh) v + 1) := by
            apply List.map_congr_left
            intro v hv
            have hnr : v ∉ rs := fun hm => singleBlockHeads_disjoint_repVars q hv hm
            simp [lenFnOf, hnr, hv]
          have htls_map : tls.map (lenFnOf tsr tsh) = tls.map (fun _ => 1) := by
            apply List.map_congr_left
            intro v hv
            have hnr : v ∉ rs := fun hm => singleBlockTails_disjoint_repVars q hv hm
            have hnh : v ∉ hs := fun hm => singleBlockHeads_disjoint_tails q hm hv
            simp [lenFnOf, hnr, hnh]
          have hsum_one : (tls.map (fun _ : Nat => 1)).sum = tls.length := by
            clear hcs hch hqs_len; induction tls with | nil => rfl | cons _ _ ih => simp [ih]; omega
          have hmap_sum : (qs.map (lenFnOf tsr tsh)).sum = numVars q + tr + tsh.sum := by
            simp only [qs, List.map_append, List.sum_append, hrs_map, hhs_map, htls_map, hsum_one]
            rw [list_sum_map_lookup_add_one rs (fun v => lookupExact (rs.zip tsr) v),
                list_sum_map_lookup_add_one hs (fun v => lookupExact (hs.zip tsh) v),
                (lookupExact_zip_mem rs tsr hrs_nd hlen_r).1,
                (lookupExact_zip_mem hs tsh hhs_nd hlen_h).1]
            omega
          have h2tr : 2 * tr ≤ sumOcc tsr := by
            dsimp [sumOcc]
            rw [(lookupExact_zip_mem rs tsr hrs_nd hlen_r).2.1 (fun x => varOcc x q)]
            rw [← hsum_r]
            exact two_mul_sum_le_sum_occ q rs tsr hocc2 hlen_r
          have h2d : 2 * tr ≤ d := by
            have := (Nat.le_div_iff_mul_le (by omega : 0 < 2)).mp htr_div
            omega
          have hexp_le : numVars q + tr + tsh.sum ≤ numVars q + d - tr := by omega
          rw [hmap_sum] at hcs
          exact Nat.le_trans hcs (Nat.pow_le_pow_right hA_pos hexp_le)
        have hsub1 : ∀ w ∈ vpWords, w ∈ allCand1 := by
          intro w hw
          obtain ⟨σp, hσp, rfl⟩ := List.mem_map.mp hw
          have hσp1 := choicesSubsts_unit (vars p) chP a₀ hchP_u σp hσp
          have hσp_ne : NonErasing σp := fun z e => by have h := hσp1 z; rw [e] at h; simp at h
          obtain ⟨τ, hτ, hτeq⟩ := hsub (applyGround σp p) ⟨σp, hσp_ne, rfl⟩
          obtain ⟨τ', hτ', hτ'_eq, _, hτ'_tails⟩ := exists_block_normalized_subst q τ hτ
          have hτ'q_eq : applyGround τ' q = applyGround σp p := hτ'_eq.trans hτeq
          have hw_len : (applyGround τ' q).length = q.length + d := by
            rw [hτ'q_eq, length_applyGround_unit hσp1 p]; dsimp [d]; omega
          have hex_sum := applyGround_excess_sum τ' hτ' q qs hqs_nd hqs_mem
          have htls_z : (tls.map (fun v => varOcc v q * ((τ' v).length - 1))).sum = 0 := by
            apply sum_map_zero_of_forall
            intro v hv
            have hv1 := hτ'_tails v hv
            rw [hv1]; simp
          have hhs_one : (hs.map (fun v => varOcc v q * ((τ' v).length - 1))).sum =
              (hs.map (fun v => (τ' v).length - 1)).sum := by
            congr 1; apply List.map_congr_left
            intro v hv
            have hv1 := (mem_singleVars_iff.mp (singleBlockHeads_sub_singleVars hv)).2
            rw [hv1, Nat.one_mul]
          let tsr := rs.map (fun v => (τ' v).length - 1)
          let tsh := hs.map (fun v => (τ' v).length - 1)
          have htsr_len : tsr.length = rs.length := by simp [tsr]
          have htsh_len : tsh.length = hs.length := by simp [tsh]
          have hocc_tsr : sumOcc tsr = (rs.map (fun v => varOcc v q * ((τ' v).length - 1))).sum := by
            dsimp [sumOcc]; congr 1; apply List.map_congr_left
            intro v hv
            rw [(lookupExact_zip_mem rs tsr hrs_nd htsr_len).2.2 (fun x => (τ' x).length - 1) rfl v hv]
          have hsum_all : sumOcc tsr + tsh.sum = d := by
            simp only [qs, List.map_append, List.sum_append, htls_z, Nat.add_zero, hhs_one] at hex_sum
            rw [← hocc_tsr] at hex_sum
            change (applyGround τ' q).length = q.length + (sumOcc tsr + tsh.sum) at hex_sum
            rw [hw_len] at hex_sum
            dsimp [d]; omega
          let tr := tsr.sum
          have h2tr : 2 * tr ≤ d := by
            have h1 := two_mul_sum_le_sum_occ q rs tsr hocc2 htsr_len
            have hmap_occ := zip_map_occ_eq q τ' rs
            change (rs.zip tsr).map (fun pr => varOcc pr.1 q * pr.2) =
                rs.map (fun v => varOcc v q * ((τ' v).length - 1)) at hmap_occ
            rw [hmap_occ, ← hocc_tsr] at h1
            omega
          have htr_div : tr ≤ d / 2 := (Nat.le_div_iff_mul_le (by omega : 0 < 2)).mpr (by omega)
          simp only [allCand1, List.mem_flatMap, List.mem_range]
          refine ⟨tr, by omega, ?_⟩
          dsimp [candForTr]
          refine List.mem_flatMap.mpr ⟨tsr, mem_compsExact (mr + 1) tr tsr (by omega) rfl, ?_⟩
          dsimp [candForPair]
          refine List.mem_flatMap.mpr ⟨tsh, mem_compsExact (mb + 1) (d - sumOcc tsr) tsh (by omega) (by omega), ?_⟩
          dsimp [words1]
          rw [← hτ'_eq] at hτeq
          apply hwords_cov (lenFnOf tsr tsh) τ' σp hσp _ hτeq
          intro v hv
          have htv := len_pos_of_ne_nil (hτ' v)
          have hvm := hqs_mem v hv
          cases List.mem_append.mp hvm with
          | inl hrh =>
              cases List.mem_append.mp hrh with
              | inl hr =>
                  have hlk := (lookupExact_zip_mem rs tsr hrs_nd htsr_len).2.2 (fun x => (τ' x).length - 1) rfl v hr
                  simp only [lenFnOf, hr, ite_true, hlk]; omega
              | inr hh =>
                  have hnr : v ∉ rs := fun hm => singleBlockHeads_disjoint_repVars q hh hm
                  have hlk := (lookupExact_zip_mem hs tsh hhs_nd htsh_len).2.2 (fun x => (τ' x).length - 1) rfl v hh
                  simp only [lenFnOf, hnr, ite_false, hh, ite_true, hlk]; omega
          | inr ht =>
              have hnr : v ∉ rs := fun hm => singleBlockTails_disjoint_repVars q ht hm
              have hnh : v ∉ hs := fun hm => singleBlockHeads_disjoint_tails q hm ht
              simp only [lenFnOf, hnr, hnh, ite_false]
              exact hτ'_tails v ht
        have hle := nodup_length_le_of_subset hvp_nd hsub1
        have hall_len : allCand1.length ≤ ((List.range (d / 2 + 1)).map (fun tr =>
            binChoose (tr + (rs.length - 1)) (rs.length - 1) *
              binChoose (d - 2 * tr + (hs.length - 1)) (hs.length - 1) *
              A ^ (numVars q + d - tr))).sum := by
          dsimp [allCand1]; rw [List.length_flatMap]
          apply sum_map_le
          intro tr htr
          have htr_lt : tr < d / 2 + 1 := List.mem_range.mp htr
          have htr_div : tr ≤ d / 2 := by omega
          dsimp [candForTr]; rw [List.length_flatMap]
          have hbound_r := sum_map_const_le (compsExact (mr + 1) tr)
            (binChoose (d - 2 * tr + (hs.length - 1)) (hs.length - 1) * A ^ (numVars q + d - tr))
            (fun tsr => (candForPair tr tsr).length)
            (fun tsr htsr => by
              have hspr := compsExact_mem_spec (mr + 1) tr htsr
              dsimp [candForPair]; rw [List.length_flatMap]
              have hbound_h := sum_map_const_le (compsExact (mb + 1) (d - sumOcc tsr))
                (A ^ (numVars q + d - tr))
                (fun tsh => (words1 tsr tsh).length)
                (fun tsh htsh => by
                  have hsph := compsExact_mem_spec (mb + 1) (d - sumOcc tsr) htsh
                  exact hwords1_len tr tsr tsh htr_div (by omega) hspr.2 (by omega) hsph.2)
              have hclh := compsExact_length mb (d - sumOcc tsr)
              have hmb_hs : mb = hs.length - 1 := rfl
              rw [hclh, hmb_hs] at hbound_h
              have h2tr_r : 2 * tr ≤ sumOcc tsr := by
                dsimp [sumOcc]
                rw [(lookupExact_zip_mem rs tsr hrs_nd (by omega)).2.1 (fun x => varOcc x q)]
                rw [← hspr.2]
                exact two_mul_sum_le_sum_occ q rs tsr hocc2 (by omega)
              have hbin_le : binChoose ((d - sumOcc tsr) + (hs.length - 1)) (hs.length - 1) ≤
                  binChoose (d - 2 * tr + (hs.length - 1)) (hs.length - 1) :=
                binChoose_mono_left (hs.length - 1) (by omega)
              exact Nat.le_trans hbound_h (Nat.mul_le_mul_right _ hbin_le))
          have hclr := compsExact_length mr tr
          have hmr_rs : mr = rs.length - 1 := rfl
          rw [hclr, hmr_rs] at hbound_r
          simpa [Nat.mul_assoc] using hbound_r
        rw [hvp_len] at hle
        exact Nat.le_trans hle hall_len

/-! ## Section 19: Negative-Binomial Telescoping Master Bound & Unbounded Frontier Theorems -/

def negBinomSum (A r M : Nat) : Nat :=
  ((List.range (M + 1)).map (fun t => binChoose (t + (r - 1)) (r - 1) * A ^ (M - t))).sum

theorem negBinomSum_zero (A r : Nat) (_hr : 1 ≤ r) : negBinomSum A r 0 = 1 := by
  simp [negBinomSum, List.range_succ, binChoose_self_add (r - 1)]

theorem negBinomSum_succ (A r M : Nat) (hr : 1 ≤ r) :
    negBinomSum A r (M + 1) = A * negBinomSum A r M + binChoose (M + r) (r - 1) := by
  have hr1 : M + 1 + (r - 1) = M + r := by omega
  have hpref : (List.range (M + 1)).map (fun t => binChoose (t + (r - 1)) (r - 1) * A ^ (M + 1 - t)) =
      (List.range (M + 1)).map (fun t => A * (binChoose (t + (r - 1)) (r - 1) * A ^ (M - t))) := by
    refine List.map_congr_left (fun t ht => ?_)
    have htm : t ≤ M := Nat.lt_succ_iff.mp (List.mem_range.mp ht)
    have hexp : M + 1 - t = (M - t) + 1 := by omega
    rw [hexp, Nat.pow_succ]; ac_rfl
  have hsum_mul : ∀ (l : List Nat), (l.map (fun x => A * x)).sum = A * l.sum := by
    intro l; induction l with
    | nil => simp
    | cons a as ih => simp [ih, Nat.mul_add]
  have hmap_comp : (List.range (M + 1)).map (fun t => A * (binChoose (t + (r - 1)) (r - 1) * A ^ (M - t))) =
      ((List.range (M + 1)).map (fun t => binChoose (t + (r - 1)) (r - 1) * A ^ (M - t))).map (fun x => A * x) := by
    rw [List.map_map]; rfl
  dsimp [negBinomSum]
  rw [show M + 1 + 1 = Nat.succ (M + 1) by omega, List.range_succ, List.map_append, List.sum_append,
    List.map_singleton, List.sum_singleton, Nat.sub_self, Nat.pow_zero, Nat.mul_one, hr1]
  rw [hpref, hmap_comp, hsum_mul]

theorem negBinomSum_rec (A r M : Nat) (hA : 1 ≤ A) (hr : 1 ≤ r) :
    (A - 1) * negBinomSum A (r + 1) M + binChoose (M + r) r = A * negBinomSum A r M := by
  induction M with
  | zero =>
      rw [negBinomSum_zero A (r + 1) (by omega), negBinomSum_zero A r hr, Nat.zero_add, binChoose_self_add r]
      omega
  | succ M ih =>
      rw [negBinomSum_succ A (r + 1) M (by omega), negBinomSum_succ A r M hr]
      have hsr : M + (r + 1) = M + r + 1 := by omega
      have hsr2 : r + 1 - 1 = r := by omega
      have hsr3 : M + 1 + r = M + r + 1 := by omega
      have hpas : binChoose (M + r + 1) r = binChoose (M + r) r + binChoose (M + r) (r - 1) := by
        obtain ⟨k, hk⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
        rw [hk, show M + (k + 1) + 1 = (M + (k + 1)) + 1 by omega, show k + 1 - 1 = k by omega]
        simp only [binChoose]; omega
      rw [hsr, hsr2, hsr3]
      calc (A - 1) * (A * negBinomSum A (r + 1) M + binChoose (M + r + 1) r) + binChoose (M + r + 1) r
          = A * ((A - 1) * negBinomSum A (r + 1) M) + ((A - 1) * binChoose (M + r + 1) r + binChoose (M + r + 1) r) := by
              rw [Nat.mul_add]; ac_rfl
        _ = A * ((A - 1) * negBinomSum A (r + 1) M) + A * binChoose (M + r + 1) r := by
              have hc : (A - 1) * binChoose (M + r + 1) r + 1 * binChoose (M + r + 1) r = A * binChoose (M + r + 1) r := by
                rw [← Nat.add_mul, show (A - 1) + 1 = A by omega]
              simpa [Nat.one_mul] using congrArg (fun z => A * ((A - 1) * negBinomSum A (r + 1) M) + z) hc
        _ = A * ((A - 1) * negBinomSum A (r + 1) M + binChoose (M + r + 1) r) := by rw [← Nat.mul_add]
        _ = A * ((A - 1) * negBinomSum A (r + 1) M + binChoose (M + r) r + binChoose (M + r) (r - 1)) := by
              rw [hpas, Nat.add_assoc]
        _ = A * (A * negBinomSum A r M + binChoose (M + r) (r - 1)) := by rw [ih]

theorem negBinomSum_lt (A : Nat) (hA : 2 ≤ A) :
    ∀ (r M : Nat), 1 ≤ r → (A - 1) ^ r * negBinomSum A r M < A ^ (M + r)
  | 0, _, hr => by omega
  | 1, M, _ => by
      simp only [Nat.pow_one, negBinomSum, Nat.sub_self, Nat.add_zero]
      have hmap : (List.range (M + 1)).map (fun t => binChoose t 0 * A ^ (M - t)) =
          (List.range (M + 1)).map (fun t => A ^ (M - t)) := by
        refine List.map_congr_left (fun t _ => by simp [binChoose])
      rw [hmap]
      have hgeo := geo_sum_base_lt A M hA M (Nat.le_refl M)
      rw [Nat.sub_self, Nat.pow_zero] at hgeo
      omega
  | r + 2, M, _ => by
      have ih := negBinomSum_lt A hA (r + 1) M (by omega)
      have hrec := negBinomSum_rec A (r + 1) M (by omega) (by omega)
      have hbin_pos : 1 ≤ binChoose (M + (r + 1)) (r + 1) := binChoose_pos _ _ (by omega)
      have hlt_inner : (A - 1) * negBinomSum A (r + 2) M < A * negBinomSum A (r + 1) M := by
        rw [show r + 1 + 1 = r + 2 by omega] at hrec; omega
      have hpow_pos : 0 < (A - 1) ^ (r + 1) := Nat.pow_pos (by omega)
      have h1 := Nat.mul_lt_mul_of_pos_left hlt_inner hpow_pos
      have h2 := Nat.mul_lt_mul_of_pos_left ih (by omega : 0 < A)
      calc (A - 1) ^ (r + 2) * negBinomSum A (r + 2) M
          = (A - 1) ^ (r + 1) * ((A - 1) * negBinomSum A (r + 2) M) := by rw [Nat.pow_succ]; ac_rfl
        _ < (A - 1) ^ (r + 1) * (A * negBinomSum A (r + 1) M) := h1
        _ = A * ((A - 1) ^ (r + 1) * negBinomSum A (r + 1) M) := by ac_rfl
        _ < A * A ^ (M + (r + 1)) := h2
        _ = A ^ (M + (r + 2)) := by
            rw [← Nat.pow_succ', show Nat.succ (M + (r + 1)) = M + (r + 2) by omega]

theorem negBinomSum_shift_lt (A N M r : Nat) (hA : 2 ≤ A) (hMN : M ≤ N) (hr : 1 ≤ r) :
    (A - 1) ^ r * ((List.range (M + 1)).map (fun t => binChoose (t + (r - 1)) (r - 1) * A ^ (N - t))).sum <
      A ^ (N + r) := by
  have hsum_eq : (List.range (M + 1)).map (fun t => binChoose (t + (r - 1)) (r - 1) * A ^ (N - t)) =
      ((List.range (M + 1)).map (fun t => binChoose (t + (r - 1)) (r - 1) * A ^ (M - t))).map (fun x => A ^ (N - M) * x) := by
    rw [List.map_map]
    refine List.map_congr_left (fun t ht => ?_)
    have htm : t ≤ M := Nat.lt_succ_iff.mp (List.mem_range.mp ht)
    have hexp : N - t = (N - M) + (M - t) := by omega
    dsimp [Function.comp]
    rw [hexp, Nat.pow_add]; ac_rfl
  have hsum_mul : ∀ (l : List Nat), (l.map (fun x => A ^ (N - M) * x)).sum = A ^ (N - M) * l.sum := by
    intro l; induction l with
    | nil => simp
    | cons a as ih => simp [ih, Nat.mul_add]
  rw [hsum_eq, hsum_mul]
  have hpow_pos : 0 < A ^ (N - M) := Nat.pow_pos (by omega)
  have hlt := Nat.mul_lt_mul_of_pos_left (negBinomSum_lt A hA r M hr) hpow_pos
  have hrhs : A ^ (N - M) * A ^ (M + r) = A ^ (N + r) := by
    rw [← Nat.pow_add, show (N - M) + (M + r) = N + r by omega]
  rw [hrhs] at hlt
  calc (A - 1) ^ r * (A ^ (N - M) * negBinomSum A r M)
      = A ^ (N - M) * ((A - 1) ^ r * negBinomSum A r M) := by ac_rfl
    _ < A ^ (N + r) := hlt

/-- Master Negative-Binomial contradiction inequality for `b := #singleBlockHeads(q) ≥ 1`. -/
theorem negBinom_twoBlock_contra {α : Type} [DecidableEq α]
    (alpha : List α) (hnd : alpha.Nodup) (ha2 : 2 ≤ alpha.length)
    {p q : Pattern α} (hstrict : LangStrict p q) (hnot : ¬ IsRegular q)
    (hb1 : 1 ≤ (singleBlockHeads q).length) (hd1 : 1 ≤ p.length - q.length)
    (hphi : ¬ phi q < phi p) :
    (alpha.length - 1) ^ (repVars q).length * alpha.length ^ (p.length - q.length) <
      binChoose ((p.length - q.length) + ((singleBlockHeads q).length - 1)) ((singleBlockHeads q).length - 1) *
        alpha.length ^ (repVars q).length := by
  let A := alpha.length
  let d := p.length - q.length
  let r := (repVars q).length
  let b := (singleBlockHeads q).length
  have hA_pos : 0 < A := by omega
  have hr_pos : 1 ≤ r := by
    obtain ⟨rv, hrv_in, hrv_occ⟩ := exists_repeated_var_of_not_regular hnot
    have hrm : rv ∈ repVars q := mem_repVars_iff.mpr ⟨mem_vars_iff.mp hrv_in, hrv_occ⟩
    cases hrs : repVars q with
    | nil => rw [hrs] at hrm; cases hrm
    | cons _ _ => dsimp [r]; rw [hrs]; simp
  have hnv_p_le := numVars_le_length p
  have hnv_q_le := numVars_le_length q
  have hdiff_vp : numVars q + 2 * d ≤ numVars p := by unfold phi at hphi; dsimp [d]; omega
  have hAp_ge : A ^ (numVars q + 2 * d) ≤ A ^ numVars p := Nat.pow_le_pow_right hA_pos hdiff_vp
  have hcb := (alphaWords_card_le_twoBlockBound alpha hnd ha2 hstrict.1 hnot hd1).2 hb1
  let B := binChoose (d + (b - 1)) (b - 1)
  have hB_pos : 0 < B := binChoose_pos _ _ (by omega)
  have hbin_le : ∀ tr ∈ List.range (d / 2 + 1),
      binChoose (tr + (r - 1)) (r - 1) * binChoose (d - 2 * tr + (b - 1)) (b - 1) * A ^ (numVars q + d - tr) ≤
      B * (binChoose (tr + (r - 1)) (r - 1) * A ^ (numVars q + d - tr)) := by
    intro tr _
    have hm := binChoose_mono_left (b - 1) (by omega : d - 2 * tr + (b - 1) ≤ d + (b - 1))
    calc binChoose (tr + (r - 1)) (r - 1) * binChoose (d - 2 * tr + (b - 1)) (b - 1) * A ^ (numVars q + d - tr)
        ≤ binChoose (tr + (r - 1)) (r - 1) * B * A ^ (numVars q + d - tr) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hm)
      _ = B * (binChoose (tr + (r - 1)) (r - 1) * A ^ (numVars q + d - tr)) := by ac_rfl
  have hsum_le1 : ((List.range (d / 2 + 1)).map (fun tr =>
      binChoose (tr + (r - 1)) (r - 1) * binChoose (d - 2 * tr + (b - 1)) (b - 1) *
        A ^ (numVars q + d - tr))).sum ≤
      B * ((List.range (d / 2 + 1)).map (fun tr =>
        binChoose (tr + (r - 1)) (r - 1) * A ^ (numVars q + d - tr))).sum := by
    have h1 : ((List.range (d / 2 + 1)).map (fun tr =>
        binChoose (tr + (r - 1)) (r - 1) * binChoose (d - 2 * tr + (b - 1)) (b - 1) *
          A ^ (numVars q + d - tr))).sum ≤
        ((List.range (d / 2 + 1)).map (fun tr =>
          B * (binChoose (tr + (r - 1)) (r - 1) * A ^ (numVars q + d - tr)))).sum := by
      apply sum_map_le; exact hbin_le
    have hsum_mul : ∀ (l : List Nat), (l.map (fun x => B * x)).sum = B * l.sum := by
      intro l; induction l with | nil => simp | cons x xs ih => simp [ih, Nat.mul_add]
    have h2 : ((List.range (d / 2 + 1)).map (fun tr =>
        B * (binChoose (tr + (r - 1)) (r - 1) * A ^ (numVars q + d - tr)))).sum =
        B * ((List.range (d / 2 + 1)).map (fun tr =>
          binChoose (tr + (r - 1)) (r - 1) * A ^ (numVars q + d - tr))).sum := by
      have hm := hsum_mul ((List.range (d / 2 + 1)).map (fun tr =>
        binChoose (tr + (r - 1)) (r - 1) * A ^ (numVars q + d - tr)))
      rw [List.map_map] at hm
      exact hm
    exact h2 ▸ h1
  have hshift := negBinomSum_shift_lt A (numVars q + d) (d / 2) r ha2 (by omega) hr_pos
  have htot : (A - 1) ^ r * A ^ (numVars q + 2 * d) < B * A ^ (numVars q + d + r) := by
    calc (A - 1) ^ r * A ^ (numVars q + 2 * d)
        ≤ (A - 1) ^ r * A ^ numVars p := Nat.mul_le_mul_left _ hAp_ge
      _ ≤ (A - 1) ^ r * (B * ((List.range (d / 2 + 1)).map (fun tr =>
            binChoose (tr + (r - 1)) (r - 1) * A ^ (numVars q + d - tr))).sum) :=
          Nat.mul_le_mul_left _ (Nat.le_trans hcb hsum_le1)
      _ = B * ((A - 1) ^ r * ((List.range (d / 2 + 1)).map (fun tr =>
            binChoose (tr + (r - 1)) (r - 1) * A ^ (numVars q + d - tr))).sum) := by ac_rfl
      _ < B * A ^ (numVars q + d + r) := Nat.mul_lt_mul_of_pos_left hshift hB_pos
  have hlhs_eq : (A - 1) ^ r * A ^ (numVars q + 2 * d) =
      ((A - 1) ^ r * A ^ d) * A ^ (numVars q + d) := by
    rw [show numVars q + 2 * d = d + (numVars q + d) by omega, Nat.pow_add]; ac_rfl
  have hrhs_eq : B * A ^ (numVars q + d + r) = (B * A ^ r) * A ^ (numVars q + d) := by
    rw [show numVars q + d + r = r + (numVars q + d) by omega, Nat.pow_add]; ac_rfl
  rw [hlhs_eq, hrhs_eq] at htot
  exact Nat.lt_of_mul_lt_mul_right htot

/-- Monotonicity of the two-block `b ≥ 1` inequality in the alphabet size `A₀ ≤ A`. -/
theorem twoBlock_mono_base (A₀ A r b d : Nat) (hA₀ : 2 ≤ A₀) (hAA : A₀ ≤ A) :
    ((List.range (d / 2 + 1)).map (fun tr =>
      binChoose (tr + (r - 1)) (r - 1) * binChoose (d - 2 * tr + (b - 1)) (b - 1) * A₀ ^ (d - tr))).sum <
      A₀ ^ (2 * d) →
    ((List.range (d / 2 + 1)).map (fun tr =>
      binChoose (tr + (r - 1)) (r - 1) * binChoose (d - 2 * tr + (b - 1)) (b - 1) * A ^ (d - tr))).sum <
      A ^ (2 * d) := by
  intro hlt
  have hscale_r : A₀ ^ (2 * d) * ((List.range (d / 2 + 1)).map (fun tr =>
      binChoose (tr + (r - 1)) (r - 1) * binChoose (d - 2 * tr + (b - 1)) (b - 1) * A ^ (d - tr))).sum ≤
      A ^ (2 * d) * ((List.range (d / 2 + 1)).map (fun tr =>
        binChoose (tr + (r - 1)) (r - 1) * binChoose (d - 2 * tr + (b - 1)) (b - 1) * A₀ ^ (d - tr))).sum := by
    have hmul_sum : ∀ (K : Nat) (l : List Nat), K * l.sum = (l.map (fun x => K * x)).sum := by
      intro K l; induction l with | nil => simp | cons x xs ih => simp [ih, Nat.mul_add]
    rw [hmul_sum, hmul_sum, List.map_map, List.map_map]
    apply sum_map_le
    intro tr htr
    have htr_lt : tr < d / 2 + 1 := List.mem_range.mp htr
    have htr_d : tr ≤ d := by omega
    have hpow_le : A₀ ^ (d + tr) ≤ A ^ (d + tr) := Nat.pow_le_pow_left hAA (d + tr)
    have h1 : A₀ ^ (2 * d) * A ^ (d - tr) ≤ A ^ (2 * d) * A₀ ^ (d - tr) := by
      have hmul_c := Nat.mul_le_mul_right (A₀ ^ (d - tr) * A ^ (d - tr)) hpow_le
      have hl : (A₀ ^ (d + tr)) * (A₀ ^ (d - tr) * A ^ (d - tr)) = A₀ ^ (2 * d) * A ^ (d - tr) := by
        calc (A₀ ^ (d + tr)) * (A₀ ^ (d - tr) * A ^ (d - tr))
            = (A₀ ^ (d + tr) * A₀ ^ (d - tr)) * A ^ (d - tr) := by ac_rfl
          _ = A₀ ^ (2 * d) * A ^ (d - tr) := by
              rw [← Nat.pow_add, show d + tr + (d - tr) = 2 * d by omega]
      have hr : (A ^ (d + tr)) * (A₀ ^ (d - tr) * A ^ (d - tr)) = A ^ (2 * d) * A₀ ^ (d - tr) := by
        calc (A ^ (d + tr)) * (A₀ ^ (d - tr) * A ^ (d - tr))
            = (A ^ (d + tr) * A ^ (d - tr)) * A₀ ^ (d - tr) := by ac_rfl
          _ = A ^ (2 * d) * A₀ ^ (d - tr) := by
              rw [← Nat.pow_add, show d + tr + (d - tr) = 2 * d by omega]
      rwa [hl, hr] at hmul_c
    let c := binChoose (tr + (r - 1)) (r - 1) * binChoose (d - 2 * tr + (b - 1)) (b - 1)
    change A₀ ^ (2 * d) * (c * A ^ (d - tr)) ≤ A ^ (2 * d) * (c * A₀ ^ (d - tr))
    calc A₀ ^ (2 * d) * (c * A ^ (d - tr)) = c * (A₀ ^ (2 * d) * A ^ (d - tr)) := by ac_rfl
      _ ≤ c * (A ^ (2 * d) * A₀ ^ (d - tr)) := Nat.mul_le_mul_left c h1
      _ = A ^ (2 * d) * (c * A₀ ^ (d - tr)) := by ac_rfl
  have hA_pos : 0 < A ^ (2 * d) := Nat.pow_pos (by omega)
  have htot := Nat.lt_of_le_of_lt hscale_r (Nat.mul_lt_mul_of_pos_left hlt hA_pos)
  rw [Nat.mul_comm (A ^ (2 * d)) (A₀ ^ (2 * d))] at htot
  exact Nat.lt_of_mul_lt_mul_left htot

theorem twoBlock_factor_k_d (A r b k d : Nat) :
    ((List.range (d / 2 + 1)).map (fun tr =>
      binChoose (tr + (r - 1)) (r - 1) * binChoose (d - 2 * tr + (b - 1)) (b - 1) * A ^ (k + d - tr))).sum =
    A ^ k * ((List.range (d / 2 + 1)).map (fun tr =>
      binChoose (tr + (r - 1)) (r - 1) * binChoose (d - 2 * tr + (b - 1)) (b - 1) * A ^ (d - tr))).sum := by
  have hmul_sum : ∀ (K : Nat) (l : List Nat), (l.map (fun x => K * x)).sum = K * l.sum := by
    intro K l; induction l with | nil => simp | cons x xs ih => simp [ih, Nat.mul_add]
  have heq : (List.range (d / 2 + 1)).map (fun tr =>
      binChoose (tr + (r - 1)) (r - 1) * binChoose (d - 2 * tr + (b - 1)) (b - 1) * A ^ (k + d - tr)) =
      ((List.range (d / 2 + 1)).map (fun tr =>
        binChoose (tr + (r - 1)) (r - 1) * binChoose (d - 2 * tr + (b - 1)) (b - 1) * A ^ (d - tr))).map
        (fun x => A ^ k * x) := by
    rw [List.map_map]; apply List.map_congr_left
    intro tr htr
    have htr_lt : tr < d / 2 + 1 := List.mem_range.mp htr
    have htr_d : tr ≤ d := by omega
    dsimp [Function.comp]
    rw [show k + d - tr = k + (d - tr) by omega, Nat.pow_add]; ac_rfl
  rw [heq, hmul_sum]

/-- Monotonicity of the `b = 0` bound in the alphabet size `A₀ ≤ A`. -/
theorem twoBlock0_mono_base (A₀ A r d : Nat) (hA₀ : 2 ≤ A₀) (hAA : A₀ ≤ A) :
    ((List.range (d / 2)).map (fun i => binChoose (i + 1 + (r - 1)) (r - 1) * A₀ ^ (i + 1))).sum < A₀ ^ (2 * d) →
    ((List.range (d / 2)).map (fun i => binChoose (i + 1 + (r - 1)) (r - 1) * A ^ (i + 1))).sum < A ^ (2 * d) := by
  intro hlt
  have hscale_r : A₀ ^ (2 * d) * ((List.range (d / 2)).map (fun i =>
      binChoose (i + 1 + (r - 1)) (r - 1) * A ^ (i + 1))).sum ≤
      A ^ (2 * d) * ((List.range (d / 2)).map (fun i =>
        binChoose (i + 1 + (r - 1)) (r - 1) * A₀ ^ (i + 1))).sum := by
    have hmul_sum : ∀ (K : Nat) (l : List Nat), K * l.sum = (l.map (fun x => K * x)).sum := by
      intro K l; induction l with | nil => simp | cons x xs ih => simp [ih, Nat.mul_add]
    rw [hmul_sum, hmul_sum, List.map_map, List.map_map]
    apply sum_map_le
    intro i hi
    have hi_lt : i < d / 2 := List.mem_range.mp hi
    have hi_le : i + 1 ≤ 2 * d := by omega
    have hpow_le : A₀ ^ (2 * d - (i + 1)) ≤ A ^ (2 * d - (i + 1)) := Nat.pow_le_pow_left hAA _
    have h1 : A₀ ^ (2 * d) * A ^ (i + 1) ≤ A ^ (2 * d) * A₀ ^ (i + 1) := by
      have hmul_c := Nat.mul_le_mul_right (A₀ ^ (i + 1) * A ^ (i + 1)) hpow_le
      have hl : (A₀ ^ (2 * d - (i + 1))) * (A₀ ^ (i + 1) * A ^ (i + 1)) = A₀ ^ (2 * d) * A ^ (i + 1) := by
        calc (A₀ ^ (2 * d - (i + 1))) * (A₀ ^ (i + 1) * A ^ (i + 1))
            = (A₀ ^ (2 * d - (i + 1)) * A₀ ^ (i + 1)) * A ^ (i + 1) := by ac_rfl
          _ = A₀ ^ (2 * d) * A ^ (i + 1) := by
              rw [← Nat.pow_add, show 2 * d - (i + 1) + (i + 1) = 2 * d by omega]
      have hr : (A ^ (2 * d - (i + 1))) * (A₀ ^ (i + 1) * A ^ (i + 1)) = A ^ (2 * d) * A₀ ^ (i + 1) := by
        calc (A ^ (2 * d - (i + 1))) * (A₀ ^ (i + 1) * A ^ (i + 1))
            = (A ^ (2 * d - (i + 1)) * A ^ (i + 1)) * A₀ ^ (i + 1) := by ac_rfl
          _ = A ^ (2 * d) * A₀ ^ (i + 1) := by
              rw [← Nat.pow_add, show 2 * d - (i + 1) + (i + 1) = 2 * d by omega]
      rwa [hl, hr] at hmul_c
    let c := binChoose (i + 1 + (r - 1)) (r - 1)
    change A₀ ^ (2 * d) * (c * A ^ (i + 1)) ≤ A ^ (2 * d) * (c * A₀ ^ (i + 1))
    calc A₀ ^ (2 * d) * (c * A ^ (i + 1)) = c * (A₀ ^ (2 * d) * A ^ (i + 1)) := by ac_rfl
      _ ≤ c * (A ^ (2 * d) * A₀ ^ (i + 1)) := Nat.mul_le_mul_left c h1
      _ = A ^ (2 * d) * (c * A₀ ^ (i + 1)) := by ac_rfl
  have hA_pos : 0 < A ^ (2 * d) := Nat.pow_pos (by omega)
  have htot := Nat.lt_of_le_of_lt hscale_r (Nat.mul_lt_mul_of_pos_left hlt hA_pos)
  rw [Nat.mul_comm (A ^ (2 * d)) (A₀ ^ (2 * d))] at htot
  exact Nat.lt_of_mul_lt_mul_left htot

theorem repVars_pos_of_not_regular {α : Type} {q : Pattern α} (hreg : ¬ IsRegular q) :
    1 ≤ (repVars q).length := by
  obtain ⟨rv, hrv_in, hrv_occ⟩ := exists_repeated_var_of_not_regular hreg
  have hrm : rv ∈ repVars q := mem_repVars_iff.mpr ⟨mem_vars_iff.mp hrv_in, hrv_occ⟩
  cases hrs : repVars q with
  | nil => rw [hrs] at hrm; cases hrm
  | cons _ _ => simp

theorem binChoose_two_sub_three_base : ∀ k : Nat, binChoose (5 * k) k ≤ 2 ^ (4 * k)
  | 0 => by decide
  | 1 => by decide
  | k + 2 => by
      have ih := binChoose_two_sub_three_base (k + 1)
      have h1 := (binChoose_absorp (5 * k + 9) (k + 1)).1
      have h2 := (binChoose_absorp (5 * k + 8) (k + 1)).2 (by omega)
      have h3 := (binChoose_absorp (5 * k + 7) (k + 1)).2 (by omega)
      have h4 := (binChoose_absorp (5 * k + 6) (k + 1)).2 (by omega)
      have h5 := (binChoose_absorp (5 * k + 5) (k + 1)).2 (by omega)
      simp only [show 5 * (k + 2) = 5 * k + 10 by omega,
                 show 5 * (k + 1) = 5 * k + 5 by omega,
                 show 5 * k + 9 - (k + 1) = 4 * k + 8 by omega,
                 show 5 * k + 8 - (k + 1) = 4 * k + 7 by omega,
                 show 5 * k + 7 - (k + 1) = 4 * k + 6 by omega,
                 show 5 * k + 6 - (k + 1) = 4 * k + 5 by omega] at ih h1 h2 h3 h4 h5 ⊢
      let a0 := k + 2
      let a1 := 4 * k + 8
      let a2 := 4 * k + 7
      let a3 := 4 * k + 6
      let a4 := 4 * k + 5
      let b0 := 5 * k + 10
      let b1 := 5 * k + 9
      let b2 := 5 * k + 8
      let b3 := 5 * k + 7
      let b4 := 5 * k + 6
      let den := a0 * a1 * a2 * a3 * a4
      let num := b0 * b1 * b2 * b3 * b4
      have hden_pos : 0 < den := by
        dsimp [den, a0, a1, a2, a3, a4]
        exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)) (by omega)
      have hchain : den * binChoose (5 * k + 10) (k + 2) = num * binChoose (5 * k + 5) (k + 1) := by
        calc (a0 * a1 * a2 * a3 * a4) * binChoose (5 * k + 10) (k + 2)
            = (a1 * a2 * a3 * a4) * (a0 * binChoose (5 * k + 10) (k + 2)) := by ac_rfl
          _ = (a1 * a2 * a3 * a4) * (b0 * binChoose (5 * k + 9) (k + 1)) := by rw [h1]
          _ = b0 * (a2 * a3 * a4) * (a1 * binChoose (5 * k + 9) (k + 1)) := by ac_rfl
          _ = b0 * (a2 * a3 * a4) * (b1 * binChoose (5 * k + 8) (k + 1)) := by rw [h2]
          _ = (b0 * b1) * (a3 * a4) * (a2 * binChoose (5 * k + 8) (k + 1)) := by ac_rfl
          _ = (b0 * b1) * (a3 * a4) * (b2 * binChoose (5 * k + 7) (k + 1)) := by rw [h3]
          _ = (b0 * b1 * b2) * a4 * (a3 * binChoose (5 * k + 7) (k + 1)) := by ac_rfl
          _ = (b0 * b1 * b2) * a4 * (b3 * binChoose (5 * k + 6) (k + 1)) := by rw [h4]
          _ = (b0 * b1 * b2 * b3) * (a4 * binChoose (5 * k + 6) (k + 1)) := by ac_rfl
          _ = (b0 * b1 * b2 * b3) * (b4 * binChoose (5 * k + 5) (k + 1)) := by rw [h5]
          _ = (b0 * b1 * b2 * b3 * b4) * binChoose (5 * k + 5) (k + 1) := by ac_rfl
      have hf0 : b0 ≤ 5 * a0 := by dsimp [b0, a0]; omega
      have hf1 : 4 * b1 ≤ 5 * a1 := by dsimp [b1, a1]; omega
      have hf2 : 4 * b2 ≤ 5 * a2 := by dsimp [b2, a2]; omega
      have hf3 : 4 * b3 ≤ 5 * a3 := by dsimp [b3, a3]; omega
      have hf4 : 4 * b4 ≤ 5 * a4 := by dsimp [b4, a4]; omega
      have hmul_f := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hf0 hf1) hf2) hf3) hf4
      have e1 : 256 * num = b0 * (4 * b1) * (4 * b2) * (4 * b3) * (4 * b4) := by
        dsimp [num]; simp only [show (256 : Nat) = 4 * 4 * 4 * 4 by rfl]; ac_rfl
      have e2 : 3125 * den = (5 * a0) * (5 * a1) * (5 * a2) * (5 * a3) * (5 * a4) := by
        dsimp [den]; simp only [show (3125 : Nat) = 5 * 5 * 5 * 5 * 5 by rfl]; ac_rfl
      have hnum_le : num ≤ 16 * den := by
        have h1' : 256 * num ≤ 3125 * den := by rw [e1, e2]; exact hmul_f
        have h2' : 3125 * den ≤ 256 * (16 * den) := by
          have : 3125 ≤ 4096 := by decide
          calc 3125 * den ≤ 4096 * den := Nat.mul_le_mul_right den this
            _ = 256 * (16 * den) := by ac_rfl
        exact Nat.le_of_mul_le_mul_left (Nat.le_trans h1' h2') (by omega)
      have hpow : 16 * 2 ^ (4 * (k + 1)) = 2 ^ (4 * (k + 2)) := by
        rw [show 4 * (k + 2) = 4 + 4 * (k + 1) by omega, Nat.pow_add, show (2 ^ 4 : Nat) = 16 by decide]
      have htot : den * binChoose (5 * k + 10) (k + 2) ≤ den * 2 ^ (4 * (k + 2)) := by
        calc den * binChoose (5 * k + 10) (k + 2)
            = num * binChoose (5 * k + 5) (k + 1) := hchain
          _ ≤ (16 * den) * 2 ^ (4 * (k + 1)) := Nat.mul_le_mul hnum_le ih
          _ = den * (16 * 2 ^ (4 * (k + 1))) := by ac_rfl
          _ = den * 2 ^ (4 * (k + 2)) := by rw [hpow]
      exact Nat.le_of_mul_le_mul_left htot hden_pos

theorem binChoose_two_sub_three_le_pow : ∀ k u : Nat,
    4 * k ≤ u → binChoose (2 * u - 3 * k) k ≤ 2 ^ u := by
  intro k u hu
  obtain ⟨m, rfl⟩ : ∃ m, u = 4 * k + m := ⟨u - 4 * k, by omega⟩
  induction m with
  | zero =>
      simp only [Nat.add_zero, show 2 * (4 * k) - 3 * k = 5 * k by omega]
      exact binChoose_two_sub_three_base k
  | succ m ih =>
      let u' := 4 * k + m
      let n := 2 * u' - 3 * k
      have hn5k : 5 * k ≤ n := by dsimp [n, u']; omega
      have hnsucc : 2 * (4 * k + (m + 1)) - 3 * k = n + 2 := by dsimp [n, u']; omega
      have ih' : binChoose n k ≤ 2 ^ u' := ih (by omega)
      rw [hnsucc]
      have h1 := (binChoose_absorp (n + 1) k).2 (by omega)
      have h2 := (binChoose_absorp n k).2 (by omega)
      have hden_pos : 0 < (n + 2 - k) * (n + 1 - k) := Nat.mul_pos (by omega) (by omega)
      have hchain : (n + 2 - k) * (n + 1 - k) * binChoose (n + 2) k =
          (n + 2) * (n + 1) * binChoose n k := by
        calc (n + 2 - k) * (n + 1 - k) * binChoose (n + 2) k
            = (n + 1 - k) * ((n + 2 - k) * binChoose (n + 2) k) := by ac_rfl
          _ = (n + 1 - k) * ((n + 2) * binChoose (n + 1) k) := by rw [h1]
          _ = (n + 2) * ((n + 1 - k) * binChoose (n + 1) k) := by ac_rfl
          _ = (n + 2) * ((n + 1) * binChoose n k) := by rw [h2]
          _ = (n + 2) * (n + 1) * binChoose n k := by ac_rfl
      have hf1 : 4 * (n + 2) ≤ 5 * (n + 2 - k) := by omega
      have hf2 : 4 * (n + 1) ≤ 5 * (n + 1 - k) := by omega
      have hmul_f := Nat.mul_le_mul hf1 hf2
      have hnum_le : (n + 2) * (n + 1) ≤ 2 * ((n + 2 - k) * (n + 1 - k)) := by
        have e1 : 16 * ((n + 2) * (n + 1)) = (4 * (n + 2)) * (4 * (n + 1)) := by
          rw [show (16 : Nat) = 4 * 4 by decide]; ac_rfl
        have e2 : 25 * ((n + 2 - k) * (n + 1 - k)) = (5 * (n + 2 - k)) * (5 * (n + 1 - k)) := by
          rw [show (25 : Nat) = 5 * 5 by decide]; ac_rfl
        have h16 : 16 * ((n + 2) * (n + 1)) ≤ 25 * ((n + 2 - k) * (n + 1 - k)) := by
          rw [e1, e2]; exact hmul_f
        have h32 : 25 * ((n + 2 - k) * (n + 1 - k)) ≤ 16 * (2 * ((n + 2 - k) * (n + 1 - k))) := by
          have : 25 ≤ 32 := by decide
          calc 25 * ((n + 2 - k) * (n + 1 - k))
              ≤ 32 * ((n + 2 - k) * (n + 1 - k)) := Nat.mul_le_mul_right _ this
            _ = 16 * (2 * ((n + 2 - k) * (n + 1 - k))) := by
                rw [show (32 : Nat) = 16 * 2 by decide]; ac_rfl
        exact Nat.le_of_mul_le_mul_left (Nat.le_trans h16 h32) (by omega)
      have hpow : 2 * 2 ^ u' = 2 ^ (4 * k + (m + 1)) := by
        rw [show 4 * k + (m + 1) = u' + 1 by dsimp [u']; omega, Nat.pow_succ]; ac_rfl
      have htot : (n + 2 - k) * (n + 1 - k) * binChoose (n + 2) k ≤
          (n + 2 - k) * (n + 1 - k) * 2 ^ (4 * k + (m + 1)) := by
        calc (n + 2 - k) * (n + 1 - k) * binChoose (n + 2) k
            = (n + 2) * (n + 1) * binChoose n k := hchain
          _ ≤ (2 * ((n + 2 - k) * (n + 1 - k))) * 2 ^ u' := Nat.mul_le_mul hnum_le ih'
          _ = (n + 2 - k) * (n + 1 - k) * (2 * 2 ^ u') := by ac_rfl
          _ = (n + 2 - k) * (n + 1 - k) * 2 ^ (4 * k + (m + 1)) := by rw [hpow]
      exact Nat.le_of_mul_le_mul_left htot hden_pos

theorem binChoose_add_le_two_pow_mul_three_pow : ∀ k u r : Nat,
    2 * k ≤ u → binChoose (u + r + k) k ≤ 2 ^ r * 3 ^ u := by
  intro k u r hk
  have hbase_u : ∀ u' : Nat, 2 * k ≤ u' → binChoose (u' + k) k ≤ 3 ^ u' := by
    intro u' hu'
    obtain ⟨m, rfl⟩ : ∃ m, u' = 2 * k + m := ⟨u' - 2 * k, by omega⟩
    induction m with
    | zero =>
        simp only [Nat.add_zero, show 2 * k + k = 3 * k by omega]
        have h2 := binChoose_le_two_pow (3 * k) k
        have h23 : 2 ^ (3 * k) = 8 ^ k := by rw [Nat.pow_mul, show (2 ^ 3 : Nat) = 8 by decide]
        have h32 : 3 ^ (2 * k) = 9 ^ k := by rw [Nat.pow_mul, show (3 ^ 2 : Nat) = 9 by decide]
        rw [h23] at h2; rw [h32]
        exact Nat.le_trans h2 (Nat.pow_le_pow_left (by decide : 8 ≤ 9) k)
    | succ m ih =>
        let w := 2 * k + m
        have ih' : binChoose (w + k) k ≤ 3 ^ w := ih (by omega)
        have h1 := (binChoose_absorp (w + k) k).2 (by omega)
        have h1' : (w + 1) * binChoose ((2 * k + (m + 1)) + k) k = (w + k + 1) * binChoose (w + k) k := by
          rw [show w + k + 1 - k = w + 1 by omega] at h1
          rw [show (2 * k + (m + 1)) + k = w + k + 1 by dsimp [w]; omega]
          exact h1
        have hle : w + k + 1 ≤ 3 * (w + 1) := by dsimp [w]; omega
        have hpow : 3 * (w + 1) * 3 ^ w = (w + 1) * 3 ^ (2 * k + (m + 1)) := by
          rw [show 2 * k + (m + 1) = w + 1 by dsimp [w]; omega, Nat.pow_succ]; ac_rfl
        have htot : (w + 1) * binChoose ((2 * k + (m + 1)) + k) k ≤ (w + 1) * 3 ^ (2 * k + (m + 1)) := by
          calc (w + 1) * binChoose ((2 * k + (m + 1)) + k) k
              = (w + k + 1) * binChoose (w + k) k := h1'
            _ ≤ (3 * (w + 1)) * 3 ^ w := Nat.mul_le_mul hle ih'
            _ = (w + 1) * 3 ^ (2 * k + (m + 1)) := hpow
        exact Nat.le_of_mul_le_mul_left htot (by omega)
  induction r with
  | zero => simpa using hbase_u u hk
  | succ r ih =>
      have h1 := (binChoose_absorp (u + r + k) k).2 (by omega)
      have h1' : (u + r + 1) * binChoose (u + (r + 1) + k) k = (u + r + k + 1) * binChoose (u + r + k) k := by
        rw [show u + r + k + 1 - k = u + r + 1 by omega] at h1
        rw [show u + (r + 1) + k = u + r + k + 1 by omega]
        exact h1
      have hle : u + r + k + 1 ≤ 2 * (u + r + 1) := by omega
      have hpow : 2 * (u + r + 1) * (2 ^ r * 3 ^ u) = (u + r + 1) * (2 ^ (r + 1) * 3 ^ u) := by
        rw [Nat.pow_succ]; ac_rfl
      have htot : (u + r + 1) * binChoose (u + (r + 1) + k) k ≤
          (u + r + 1) * (2 ^ (r + 1) * 3 ^ u) := by
        calc (u + r + 1) * binChoose (u + (r + 1) + k) k
            = (u + r + k + 1) * binChoose (u + r + k) k := h1'
          _ ≤ (2 * (u + r + 1)) * (2 ^ r * 3 ^ u) := Nat.mul_le_mul hle ih
          _ = (u + r + 1) * (2 ^ (r + 1) * 3 ^ u) := hpow
      exact Nat.le_of_mul_le_mul_left htot (by omega)

theorem nat_le_of_sq_le {a b : Nat} (h : a * a ≤ b * b) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · exfalso
    have hlt : b < a := by omega
    have hsq : b * b < a * a := Nat.mul_lt_mul_of_lt_of_lt hlt hlt
    omega

theorem binChoose_mul_four_pow_le (d k r : Nat) (_hd : 1 ≤ d) (hkr : 2 * k + r ≤ 2 * d) :
    binChoose (d + k) k * 4 ^ r ≤ 3 ^ r * 4 ^ d := by
  have hbin := Nat.mul_le_mul_right (4 ^ r) (binChoose_le_two_pow (d + k) k)
  have hpow : 2 ^ (d + k) * 4 ^ r ≤ 3 ^ r * 4 ^ d := by
    apply nat_le_of_sq_le
    have h4r : 4 ^ r = 2 ^ (2 * r) := by rw [Nat.pow_mul, show (2 ^ 2 : Nat) = 4 by decide]
    have h4d : 4 ^ d = 2 ^ (2 * d) := by rw [Nat.pow_mul, show (2 ^ 2 : Nat) = 4 by decide]
    have hlhs : (2 ^ (d + k) * 4 ^ r) * (2 ^ (d + k) * 4 ^ r) = 2 ^ (2 * d + 2 * k + 4 * r) := by
      calc (2 ^ (d + k) * 4 ^ r) * (2 ^ (d + k) * 4 ^ r)
          = (2 ^ (d + k) * 2 ^ (d + k)) * (2 ^ (2 * r) * 2 ^ (2 * r)) := by rw [h4r]; ac_rfl
        _ = 2 ^ (d + k + (d + k)) * 2 ^ (2 * r + 2 * r) := by rw [← Nat.pow_add, ← Nat.pow_add]
        _ = 2 ^ (d + k + (d + k) + (2 * r + 2 * r)) := (Nat.pow_add _ _ _).symm
        _ = 2 ^ (2 * d + 2 * k + 4 * r) := by congr 1; omega
    have hrhs : (3 ^ r * 4 ^ d) * (3 ^ r * 4 ^ d) = 9 ^ r * 2 ^ (4 * d) := by
      have h9 : 3 ^ r * 3 ^ r = 9 ^ r := by
        rw [← Nat.pow_add, show r + r = 2 * r by omega, Nat.pow_mul, show (3 ^ 2 : Nat) = 9 by decide]
      calc (3 ^ r * 4 ^ d) * (3 ^ r * 4 ^ d)
          = (3 ^ r * 3 ^ r) * (2 ^ (2 * d) * 2 ^ (2 * d)) := by rw [h4d]; ac_rfl
        _ = 9 ^ r * 2 ^ (2 * d + 2 * d) := by rw [h9, ← Nat.pow_add]
        _ = 9 ^ r * 2 ^ (4 * d) := by rw [show 2 * d + 2 * d = 4 * d by omega]
    rw [hlhs, hrhs]
    have hle1 : 2 ^ (2 * d + 2 * k + 4 * r) ≤ 2 ^ (4 * d + 3 * r) :=
      Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)
    have hle2 : 2 ^ (4 * d + 3 * r) = 8 ^ r * 2 ^ (4 * d) := by
      rw [Nat.pow_add, show 2 ^ (3 * r) = 8 ^ r by rw [Nat.pow_mul, show (2 ^ 3 : Nat) = 8 by decide], Nat.mul_comm]
    have hle3 : 8 ^ r * 2 ^ (4 * d) ≤ 9 ^ r * 2 ^ (4 * d) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 8 ≤ 9) r)
    exact Nat.le_trans hle1 (hle2 ▸ hle3)
  exact Nat.le_trans hbin hpow

theorem twoBlock0_ge_of_r_le_diff_base2 (r d : Nat) (_hr : 1 ≤ r) (hd : 2 ≤ d) (hrd : r ≤ d) :
    ((List.range (d / 2)).map (fun i => binChoose (i + 1 + (r - 1)) (r - 1) * 2 ^ (i + 1))).sum < 2 ^ (2 * d) := by
  have hsum_le : ((List.range (d / 2)).map (fun i => binChoose (i + 1 + (r - 1)) (r - 1) * 2 ^ (i + 1))).sum <
      binChoose (d / 2 + r - 1) (r - 1) * 2 ^ (d / 2 + 1) := by
    have hbin_le : ∀ i ∈ List.range (d / 2),
        binChoose (i + 1 + (r - 1)) (r - 1) * 2 ^ (i + 1) ≤
        binChoose (d / 2 + r - 1) (r - 1) * 2 ^ (i + 1) := by
      intro i hi
      have hilt : i < d / 2 := List.mem_range.mp hi
      exact Nat.mul_le_mul_right _ (binChoose_mono_left (r - 1) (by omega))
    have h1 : ((List.range (d / 2)).map (fun i => binChoose (i + 1 + (r - 1)) (r - 1) * 2 ^ (i + 1))).sum ≤
        ((List.range (d / 2)).map (fun i => binChoose (d / 2 + r - 1) (r - 1) * 2 ^ (i + 1))).sum := by
      apply sum_map_le; exact hbin_le
    have hmul_sum : ∀ (l : List Nat),
        (l.map (fun i => binChoose (d / 2 + r - 1) (r - 1) * 2 ^ (i + 1))).sum =
        binChoose (d / 2 + r - 1) (r - 1) * (l.map (fun i => 2 ^ (i + 1))).sum := by
      intro l; induction l with | nil => simp | cons x xs ih => simp [ih, Nat.mul_add]
    have hgeo : ((List.range (d / 2)).map (fun i => 2 ^ (i + 1))).sum < 2 ^ (d / 2 + 1) := by
      clear h1 hbin_le
      induction (d / 2) with
      | zero => decide
      | succ n ihn =>
          rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
          rw [show n + 1 + 1 = (n + 1) + 1 by rfl, Nat.pow_succ]
          omega
    have hbin_pos : 0 < binChoose (d / 2 + r - 1) (r - 1) := binChoose_pos _ _ (by omega)
    rw [hmul_sum] at h1
    exact Nat.lt_of_le_of_lt h1 (Nat.mul_lt_mul_of_pos_left hgeo hbin_pos)
  have hbin_le : binChoose (d / 2 + r - 1) (r - 1) ≤ 2 ^ (2 * d - (d / 2 + 1)) := by
    have h2pow := binChoose_le_two_pow (d / 2 + r - 1) (r - 1)
    have hexp : d / 2 + r - 1 ≤ 2 * d - (d / 2 + 1) := by omega
    exact Nat.le_trans h2pow (Nat.pow_le_pow_right (by omega : 0 < 2) hexp)
  have hpow_tot : binChoose (d / 2 + r - 1) (r - 1) * 2 ^ (d / 2 + 1) ≤ 2 ^ (2 * d) := by
    have h2 : 2 ^ (2 * d - (d / 2 + 1)) * 2 ^ (d / 2 + 1) = 2 ^ (2 * d) := by
      rw [← Nat.pow_add, show (2 * d - (d / 2 + 1)) + (d / 2 + 1) = 2 * d by omega]
    exact Nat.le_trans (Nat.mul_le_mul_right _ hbin_le) (Nat.le_of_eq h2)
  exact Nat.lt_of_lt_of_le hsum_le hpow_tot

/-- T2: Zero single-occurrence variables (`singleVars q = []`) with `#var(q) ≤ |p| - |q|` over any `|α| ≥ 2`. -/
theorem conjecture1_of_no_singleVars_repVars_le_diff {α : Type} [DecidableEq α]
    (a₀ a₁ : α) (h01 : a₀ ≠ a₁) {p q : Pattern α} (_hp : p ≠ []) (_hq : q ≠ [])
    (hs0 : singleVars q = []) (hdiff : numVars q ≤ p.length - q.length) (hstrict : LangStrict p q) :
    phi q < phi p := by
  by_cases hreg : IsRegular q
  · exact conjecture1_of_regular a₀ a₁ h01 hreg hstrict
  have hlen := length_le_of_langSub a₀ hstrict.1
  by_cases hlen_eq : p.length = q.length
  · exact (conjecture1_of_equal_length a₀ a₁ h01 hlen_eq hstrict).2
  by_cases hd1 : p.length - q.length = 1
  · exact conjecture1_of_singleVars_le_two_diff_one a₀ a₁ h01 hstrict (by omega) hreg (by rw [hs0]; simp)
  by_cases hphi : phi q < phi p
  · exact hphi
  exfalso
  have hd2 : 2 ≤ p.length - q.length := by omega
  have hrs_eq : (repVars q).length = numVars q := by
    have h1 := length_singleVars_add_repVars q
    rw [hs0] at h1; simpa using h1
  have hr_pos : 1 ≤ (repVars q).length := repVars_pos_of_not_regular hreg
  have hnodup : ([a₀, a₁] : List α).Nodup :=
    List.nodup_cons.mpr ⟨by simp [h01], List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩
  have hnil : singleBlockHeads q = [] := (singleBlockHeads_nil_iff q).mpr hs0
  have hcb := (alphaWords_card_le_twoBlockBound [a₀, a₁] hnodup (by simp) hstrict.1 hreg (by omega)).1 hnil
  simp only [List.length_cons, List.length_nil] at hcb
  rw [show (0 : Nat) + 1 + 1 = 2 by rfl] at hcb
  let d := p.length - q.length
  have hnv_p_le := numVars_le_length p
  have hnv_q_le := numVars_le_length q
  have hvp_ge : numVars q + 2 * d ≤ numVars p := by unfold phi at hphi; dsimp [d]; omega
  have hpow_ge : 2 ^ (numVars q + 2 * d) ≤ 2 ^ numVars p := Nat.pow_le_pow_right (by omega) hvp_ge
  have hmul_sum : ∀ (K : Nat) (l : List Nat), (l.map (fun x => K * x)).sum = K * l.sum := by
    intro K l; induction l with | nil => simp | cons x xs ih => simp [ih, Nat.mul_add]
  have hfac : ((List.range (d / 2)).map (fun i =>
      binChoose (i + 1 + ((repVars q).length - 1)) ((repVars q).length - 1) * 2 ^ (numVars q + (i + 1)))).sum =
      2 ^ numVars q * ((List.range (d / 2)).map (fun i =>
        binChoose (i + 1 + ((repVars q).length - 1)) ((repVars q).length - 1) * 2 ^ (i + 1))).sum := by
    have heq : (List.range (d / 2)).map (fun i =>
        binChoose (i + 1 + ((repVars q).length - 1)) ((repVars q).length - 1) * 2 ^ (numVars q + (i + 1))) =
        ((List.range (d / 2)).map (fun i =>
          binChoose (i + 1 + ((repVars q).length - 1)) ((repVars q).length - 1) * 2 ^ (i + 1))).map
          (fun x => 2 ^ numVars q * x) := by
      rw [List.map_map]; apply List.map_congr_left
      intro i _; dsimp [Function.comp]; rw [Nat.pow_add]; ac_rfl
    rw [heq, hmul_sum]
  have hlt := Nat.mul_lt_mul_of_pos_left
    (twoBlock0_ge_of_r_le_diff_base2 (repVars q).length d hr_pos hd2 (hrs_eq ▸ hdiff))
    (Nat.pow_pos (by omega : 0 < 2) : 0 < 2 ^ numVars q)
  have hpow_tot : 2 ^ numVars q * 2 ^ (2 * d) = 2 ^ (numVars q + 2 * d) := (Nat.pow_add 2 _ _).symm
  rw [hpow_tot] at hlt
  change 2 ^ numVars p ≤ _ at hcb
  dsimp [d] at hfac hpow_ge hlt
  rw [hfac] at hcb
  exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans hpow_ge hcb) hlt) (Nat.lt_irrefl _)

/-- T5: Binary linear-ratio improvement `4 · (#singleBlockHeads(q) - 1) + 2 · #repVars(q) ≤ |p| - |q|` (`2 ≤ |p| - |q|`). -/
theorem conjecture1_of_diff_ge_four_blocks_two_repVars {α : Type} [DecidableEq α]
    (a₀ a₁ : α) (h01 : a₀ ≠ a₁) {p q : Pattern α} (hp : p ≠ []) (hq : q ≠ [])
    (hd2 : 2 ≤ p.length - q.length)
    (hlin : 4 * ((singleBlockHeads q).length - 1) + 2 * (repVars q).length ≤ p.length - q.length)
    (hstrict : LangStrict p q) : phi q < phi p := by
  by_cases hreg : IsRegular q
  · exact conjecture1_of_regular a₀ a₁ h01 hreg hstrict
  by_cases hphi : phi q < phi p
  · exact hphi
  cases hsh : singleBlockHeads q with
  | nil =>
      have hs0 : singleVars q = [] := (singleBlockHeads_nil_iff q).mp hsh
      have hrs_eq : (repVars q).length = numVars q := by
        have h1 := length_singleVars_add_repVars q
        rw [hs0] at h1; simpa using h1
      rw [hsh] at hlin
      simp only [List.length_nil, Nat.zero_sub, Nat.mul_zero, Nat.zero_add] at hlin
      exact conjecture1_of_no_singleVars_repVars_le_diff a₀ a₁ h01 hp hq hs0 (by omega) hstrict
  | cons u us =>
      exfalso
      have hnodup : ([a₀, a₁] : List α).Nodup :=
        List.nodup_cons.mpr ⟨by simp [h01], List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩
      have hb1 : 1 ≤ (singleBlockHeads q).length := by rw [hsh]; simp
      have hnb := negBinom_twoBlock_contra [a₀, a₁] hnodup (by simp) hstrict hreg hb1 (by omega) hphi
      simp only [List.length_cons, List.length_nil] at hnb
      rw [show (0 : Nat) + 1 + 1 = 2 by rfl] at hnb
      let d := p.length - q.length
      let r := (repVars q).length
      let k := (singleBlockHeads q).length - 1
      have hk_lin : 4 * k + 2 * r ≤ d := by dsimp [k, r, d]; omega
      let u_eff := d - r
      have hu4k : 4 * k ≤ u_eff := by dsimp [u_eff]; omega
      have hdk_le : d + k ≤ 2 * u_eff - 3 * k := by dsimp [u_eff]; omega
      have hbin_le : binChoose (d + k) k ≤ 2 ^ u_eff :=
        Nat.le_trans (binChoose_mono_left k hdk_le) (binChoose_two_sub_three_le_pow k u_eff hu4k)
      have hmul_r : binChoose (d + k) k * 2 ^ r ≤ 2 ^ d := by
        have h1 := Nat.mul_le_mul_right (2 ^ r) hbin_le
        have h2 : 2 ^ u_eff * 2 ^ r = 2 ^ d := by
          rw [← Nat.pow_add]; congr 1; dsimp [u_eff]; omega
        exact h2 ▸ h1
      have hlhs1 : (2 - 1) ^ r * 2 ^ d = 2 ^ d := by simp
      change (2 - 1) ^ r * 2 ^ d < binChoose (d + k) k * 2 ^ r at hnb
      rw [hlhs1] at hnb
      exact absurd (Nat.lt_of_lt_of_le hnb hmul_r) (Nat.lt_irrefl _)

/-- T3a: At most one maximal single-variable block (`#singleBlockHeads(q) ≤ 1`) and `#repVars(q) ≤ |p| - |q|` over `|α| ≥ 2`. -/
theorem conjecture1_of_singleBlocks_le_one_repVars_le_diff {α : Type} [DecidableEq α]
    (a₀ a₁ : α) (h01 : a₀ ≠ a₁) {p q : Pattern α} (hp : p ≠ []) (hq : q ≠ [])
    (hb1 : (singleBlockHeads q).length ≤ 1) (hrd : (repVars q).length ≤ p.length - q.length)
    (hstrict : LangStrict p q) : phi q < phi p := by
  by_cases hreg : IsRegular q
  · exact conjecture1_of_regular a₀ a₁ h01 hreg hstrict
  have hlen := length_le_of_langSub a₀ hstrict.1
  by_cases hlen_eq : p.length = q.length
  · exact (conjecture1_of_equal_length a₀ a₁ h01 hlen_eq hstrict).2
  have hnodup : ([a₀, a₁] : List α).Nodup :=
    List.nodup_cons.mpr ⟨by simp [h01], List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩
  by_cases hd1 : p.length - q.length = 1
  · exact conjecture1_of_singleBlocks_le_alpha_diff_one [a₀, a₁] hnodup (by simp) hstrict (by omega) hreg (by simp; omega)
  cases hsh : singleBlockHeads q with
  | nil =>
      have hs0 : singleVars q = [] := (singleBlockHeads_nil_iff q).mp hsh
      have hrs_eq : (repVars q).length = numVars q := by
        have h1 := length_singleVars_add_repVars q
        rw [hs0] at h1; simpa using h1
      exact conjecture1_of_no_singleVars_repVars_le_diff a₀ a₁ h01 hp hq hs0 (by omega) hstrict
  | cons u us =>
      have hus : us = [] := by
        have hl : (u :: us).length ≤ 1 := hsh ▸ hb1
        cases us with | nil => rfl | cons _ _ => simp at hl
      subst hus
      by_cases hphi : phi q < phi p
      · exact hphi
      exfalso
      have hb_eq1 : (singleBlockHeads q).length = 1 := by rw [hsh]; rfl
      have hnb := negBinom_twoBlock_contra [a₀, a₁] hnodup (by simp) hstrict hreg (by omega) (by omega) hphi
      simp only [List.length_cons, List.length_nil, hb_eq1, Nat.sub_self, Nat.add_zero] at hnb
      rw [show (0 : Nat) + 1 + 1 = 2 by rfl] at hnb
      have hbin0 : binChoose (p.length - q.length) 0 = 1 := by simp [binChoose]
      rw [hbin0, Nat.one_mul] at hnb
      have hlhs1 : (2 - 1) ^ (repVars q).length * 2 ^ (p.length - q.length) = 2 ^ (p.length - q.length) := by simp
      rw [hlhs1] at hnb
      have hle_pow : 2 ^ (repVars q).length ≤ 2 ^ (p.length - q.length) := Nat.pow_le_pow_right (by omega) hrd
      exact absurd (Nat.lt_of_lt_of_le hnb hle_pow) (Nat.lt_irrefl _)

theorem finite_twoBlock_A2_b1 : ∀ r ∈ [1, 2, 3, 4, 5], ∀ d ∈ [2, 3, 4],
    ((List.range (d / 2 + 1)).map (fun tr =>
      binChoose (tr + (r - 1)) (r - 1) * binChoose (d - 2 * tr) 0 * 2 ^ (d - tr))).sum < 2 ^ (2 * d) := by
  have hall : ([1, 2, 3, 4, 5].all (fun r => [2, 3, 4].all (fun d => decide (
      ((List.range (d / 2 + 1)).map (fun tr =>
        binChoose (tr + (r - 1)) (r - 1) * binChoose (d - 2 * tr) 0 * 2 ^ (d - tr))).sum < 2 ^ (2 * d))))) = true := by
    decide
  intro r hr d hd
  have hr' := List.all_eq_true.mp hall r hr
  exact decide_eq_true_eq.mp (List.all_eq_true.mp hr' d hd)

theorem finite_twoBlock_A2_b2 : ∀ d ∈ [2, 3, 4, 5],
    ((List.range (d / 2 + 1)).map (fun tr =>
      binChoose tr 0 * binChoose (d - 2 * tr + 1) 1 * 2 ^ (d - tr))).sum < 2 ^ (2 * d) := by
  have hall : ([2, 3, 4, 5].all (fun d => decide (
      ((List.range (d / 2 + 1)).map (fun tr =>
        binChoose tr 0 * binChoose (d - 2 * tr + 1) 1 * 2 ^ (d - tr))).sum < 2 ^ (2 * d)))) = true := by
    decide
  intro d hd
  exact decide_eq_true_eq.mp (List.all_eq_true.mp hall d hd)

/-- T3b: At most one single-variable block (`#singleBlockHeads(q) ≤ 1`) and `#repVars(q) ≤ 5` for ALL `(p, q)` over `|α| ≥ 2`. -/
theorem conjecture1_of_singleBlocks_le_one_repVars_le_five {α : Type} [DecidableEq α]
    (a₀ a₁ : α) (h01 : a₀ ≠ a₁) {p q : Pattern α} (hp : p ≠ []) (hq : q ≠ [])
    (hb1 : (singleBlockHeads q).length ≤ 1) (hr5 : (repVars q).length ≤ 5)
    (hstrict : LangStrict p q) : phi q < phi p := by
  by_cases hreg : IsRegular q
  · exact conjecture1_of_regular a₀ a₁ h01 hreg hstrict
  have hlen := length_le_of_langSub a₀ hstrict.1
  by_cases hlen_eq : p.length = q.length
  · exact (conjecture1_of_equal_length a₀ a₁ h01 hlen_eq hstrict).2
  have hnodup : ([a₀, a₁] : List α).Nodup :=
    List.nodup_cons.mpr ⟨by simp [h01], List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩
  by_cases hd1 : p.length - q.length = 1
  · exact conjecture1_of_singleBlocks_le_alpha_diff_one [a₀, a₁] hnodup (by simp) hstrict (by omega) hreg (by simp; omega)
  by_cases hd5 : 5 ≤ p.length - q.length
  · exact conjecture1_of_singleBlocks_le_one_repVars_le_diff a₀ a₁ h01 hp hq hb1 (by omega) hstrict
  cases hsh : singleBlockHeads q with
  | nil =>
      have hs0 : singleVars q = [] := (singleBlockHeads_nil_iff q).mp hsh
      have hrs_eq : (repVars q).length = numVars q := by
        have h1 := length_singleVars_add_repVars q
        rw [hs0] at h1; simpa using h1
      exact conjecture1_of_no_singleVars_numVars_q_le_seven a₀ a₁ h01 hp hq hs0 (by omega) hstrict
  | cons u us =>
      have hus : us = [] := by
        have hl : (u :: us).length ≤ 1 := hsh ▸ hb1
        cases us with | nil => rfl | cons _ _ => simp at hl
      subst hus
      by_cases hphi : phi q < phi p
      · exact hphi
      exfalso
      have hb_eq1 : (singleBlockHeads q).length = 1 := by rw [hsh]; rfl
      have hr_pos : 1 ≤ (repVars q).length := repVars_pos_of_not_regular hreg
      have hcb := (alphaWords_card_le_twoBlockBound [a₀, a₁] hnodup (by simp) hstrict.1 hreg (by omega)).2 (by omega)
      simp only [List.length_cons, List.length_nil, hb_eq1, Nat.sub_self, Nat.add_zero] at hcb
      rw [show (0 : Nat) + 1 + 1 = 2 by rfl] at hcb
      let d := p.length - q.length
      have hnv_p_le := numVars_le_length p
      have hnv_q_le := numVars_le_length q
      have hvp_ge : numVars q + 2 * d ≤ numVars p := by unfold phi at hphi; dsimp [d]; omega
      have hpow_ge : 2 ^ (numVars q + 2 * d) ≤ 2 ^ numVars p := Nat.pow_le_pow_right (by omega) hvp_ge
      have hfac := twoBlock_factor_k_d 2 (repVars q).length 1 (numVars q) d
      simp only [Nat.sub_self, Nat.add_zero] at hfac
      have hr_mem : (repVars q).length ∈ [1, 2, 3, 4, 5] := by simp; omega
      have hd_mem : d ∈ [2, 3, 4] := by dsimp [d]; simp; omega
      have hfin := finite_twoBlock_A2_b1 (repVars q).length hr_mem d hd_mem
      have hlt := Nat.mul_lt_mul_of_pos_left hfin (Nat.pow_pos (by omega : 0 < 2) : 0 < 2 ^ numVars q)
      have hpow_tot : 2 ^ numVars q * 2 ^ (2 * d) = 2 ^ (numVars q + 2 * d) := (Nat.pow_add 2 _ _).symm
      rw [hpow_tot] at hlt
      change 2 ^ numVars p ≤ _ at hcb
      dsimp [d] at hfac hpow_ge hlt
      rw [hfac] at hcb
      exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans hpow_ge hcb) hlt) (Nat.lt_irrefl _)

/-- T4: Binary `#singleBlockHeads(q) ≤ 2` and `#repVars(q) ≤ 1` for ALL `(p, q)` over `|α| ≥ 2`. -/
theorem conjecture1_of_singleBlocks_le_two_one_repVar {α : Type} [DecidableEq α]
    (a₀ a₁ : α) (h01 : a₀ ≠ a₁) {p q : Pattern α} (hp : p ≠ []) (hq : q ≠ [])
    (hb2 : (singleBlockHeads q).length ≤ 2) (hr1 : (repVars q).length ≤ 1)
    (hstrict : LangStrict p q) : phi q < phi p := by
  by_cases hreg : IsRegular q
  · exact conjecture1_of_regular a₀ a₁ h01 hreg hstrict
  have hlen := length_le_of_langSub a₀ hstrict.1
  by_cases hlen_eq : p.length = q.length
  · exact (conjecture1_of_equal_length a₀ a₁ h01 hlen_eq hstrict).2
  have hnodup : ([a₀, a₁] : List α).Nodup :=
    List.nodup_cons.mpr ⟨by simp [h01], List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩
  by_cases hd1 : p.length - q.length = 1
  · exact conjecture1_of_singleBlocks_le_alpha_diff_one [a₀, a₁] hnodup (by simp) hstrict (by omega) hreg (by simp; omega)
  by_cases hd6 : 6 ≤ p.length - q.length
  · exact conjecture1_of_diff_ge_four_blocks_two_repVars a₀ a₁ h01 hp hq (by omega) (by omega) hstrict
  by_cases hb1 : (singleBlockHeads q).length ≤ 1
  · exact conjecture1_of_singleBlocks_le_one_repVars_le_five a₀ a₁ h01 hp hq hb1 (by omega) hstrict
  by_cases hphi : phi q < phi p
  · exact hphi
  exfalso
  have hb_eq2 : (singleBlockHeads q).length = 2 := by omega
  have hr_pos : 1 ≤ (repVars q).length := repVars_pos_of_not_regular hreg
  have hr_eq1 : (repVars q).length = 1 := by omega
  have hcb := (alphaWords_card_le_twoBlockBound [a₀, a₁] hnodup (by simp) hstrict.1 hreg (by omega)).2 (by omega)
  simp only [List.length_cons, List.length_nil, hb_eq2, hr_eq1, Nat.sub_self, Nat.add_zero] at hcb
  rw [show (0 : Nat) + 1 + 1 = 2 by rfl] at hcb
  let d := p.length - q.length
  have hnv_p_le := numVars_le_length p
  have hnv_q_le := numVars_le_length q
  have hvp_ge : numVars q + 2 * d ≤ numVars p := by unfold phi at hphi; dsimp [d]; omega
  have hpow_ge : 2 ^ (numVars q + 2 * d) ≤ 2 ^ numVars p := Nat.pow_le_pow_right (by omega) hvp_ge
  have hfac := twoBlock_factor_k_d 2 1 2 (numVars q) d
  simp only [Nat.sub_self, Nat.add_zero, show (2 : Nat) - 1 = 1 by decide] at hfac
  have hd_mem : d ∈ [2, 3, 4, 5] := by dsimp [d]; simp; omega
  have hfin := finite_twoBlock_A2_b2 d hd_mem
  have hlt := Nat.mul_lt_mul_of_pos_left hfin (Nat.pow_pos (by omega : 0 < 2) : 0 < 2 ^ numVars q)
  have hpow_tot : 2 ^ numVars q * 2 ^ (2 * d) = 2 ^ (numVars q + 2 * d) := (Nat.pow_add 2 _ _).symm
  rw [hpow_tot] at hlt
  change 2 ^ numVars p ≤ _ at hcb
  simp only [show (2 : Nat) - 1 = 1 by decide] at hcb
  dsimp [d] at hfac hpow_ge hlt
  rw [hfac] at hcb
  exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans hpow_ge hcb) hlt) (Nat.lt_irrefl _)

/-- T6a: Ternary (`|α| ≥ 3`) linear-ratio theorem `2 · (#singleBlockHeads(q) - 1) + #repVars(q) ≤ |p| - |q|` (`2 ≤ |p| - |q|`). -/
theorem conjecture1_of_diff_ge_two_blocks_add_repVars_of_alpha_ge_three {α : Type} [DecidableEq α]
    (alpha : List α) (hnd : alpha.Nodup) (ha3 : 3 ≤ alpha.length)
    {p q : Pattern α} (hp : p ≠ []) (hq : q ≠ [])
    (hd2 : 2 ≤ p.length - q.length)
    (hlin : 2 * ((singleBlockHeads q).length - 1) + (repVars q).length ≤ p.length - q.length)
    (hstrict : LangStrict p q) : phi q < phi p := by
  match alpha with
  | [] => simp at ha3
  | [_] => simp at ha3
  | a₀ :: a₁ :: al =>
      have h01 : a₀ ≠ a₁ := fun h => (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self ..)
      let alph := a₀ :: a₁ :: al
      have hnd_a : alph.Nodup := hnd
      have ha3_a : 3 ≤ alph.length := ha3
      by_cases hreg : IsRegular q
      · exact conjecture1_of_regular a₀ a₁ h01 hreg hstrict
      by_cases hphi : phi q < phi p
      · exact hphi
      cases hsh : singleBlockHeads q with
      | nil =>
          have hs0 : singleVars q = [] := (singleBlockHeads_nil_iff q).mp hsh
          have hrs_eq : (repVars q).length = numVars q := by
            have h1 := length_singleVars_add_repVars q
            rw [hs0] at h1; simpa using h1
          rw [hsh] at hlin
          simp only [List.length_nil, Nat.zero_sub, Nat.mul_zero, Nat.zero_add] at hlin
          exact conjecture1_of_no_singleVars_repVars_le_diff a₀ a₁ h01 hp hq hs0 (by omega) hstrict
      | cons _ _ =>
          exfalso
          have hb1 : 1 ≤ (singleBlockHeads q).length := by rw [hsh]; simp
          have hnb := negBinom_twoBlock_contra alph hnd_a (by omega) hstrict hreg hb1 (by omega) hphi
          let A := alph.length
          let d := p.length - q.length
          let r := (repVars q).length
          let k := (singleBlockHeads q).length - 1
          let u := d - r
          have hk2 : 2 * k ≤ u := by dsimp [u, k, r, d]; omega
          have hdk_eq : d + k = u + r + k := by dsimp [u]; omega
          have hbin := binChoose_add_le_two_pow_mul_three_pow k u r hk2
          rw [← hdk_eq] at hbin
          have h2A : 2 ^ r ≤ (A - 1) ^ r := Nat.pow_le_pow_left (by dsimp [A]; omega) r
          have h3A : 3 ^ u ≤ A ^ u := Nat.pow_le_pow_left ha3_a u
          have hmul1 : binChoose (d + k) k * A ^ r ≤ (2 ^ r * 3 ^ u) * A ^ r := Nat.mul_le_mul_right _ hbin
          have hmul2 : (2 ^ r * 3 ^ u) * A ^ r ≤ ((A - 1) ^ r * A ^ u) * A ^ r :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul h2A h3A)
          have hrhs_eq : ((A - 1) ^ r * A ^ u) * A ^ r = (A - 1) ^ r * A ^ d := by
            have hur : u + r = d := by dsimp [u, r, d]; omega
            calc ((A - 1) ^ r * A ^ u) * A ^ r = (A - 1) ^ r * (A ^ u * A ^ r) := by ac_rfl
              _ = (A - 1) ^ r * A ^ d := by rw [← Nat.pow_add, hur]
          have htot := Nat.le_trans (Nat.le_trans hmul1 hmul2) (Nat.le_of_eq hrhs_eq)
          change (A - 1) ^ r * A ^ d < binChoose (d + k) k * A ^ r at hnb
          exact absurd (Nat.lt_of_lt_of_le hnb htot) (Nat.lt_irrefl _)

theorem finite_twoBlock0_A3_r8 : ∀ r ∈ [1, 2, 3, 4, 5, 6, 7, 8], ∀ d ∈ [2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
    ((List.range (d / 2)).map (fun i => binChoose (i + 1 + (r - 1)) (r - 1) * 3 ^ (i + 1))).sum < 3 ^ (2 * d) := by
  have hall : ([1, 2, 3, 4, 5, 6, 7, 8].all (fun r =>
      [2, 3, 4, 5, 6, 7, 8, 9, 10, 11].all (fun d => decide (
        ((List.range (d / 2)).map (fun i => binChoose (i + 1 + (r - 1)) (r - 1) * 3 ^ (i + 1))).sum < 3 ^ (2 * d))))) = true := by
    decide
  intro r hr d hd
  exact decide_eq_true_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hall r hr) d hd)

theorem finite_twoBlock_A3_b123 : ∀ b ∈ [1, 2, 3], ∀ r ∈ [1, 2, 3, 4, 5, 6, 7, 8],
    ∀ d ∈ [2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
    ((List.range (d / 2 + 1)).map (fun tr =>
      binChoose (tr + (r - 1)) (r - 1) * binChoose (d - 2 * tr + (b - 1)) (b - 1) * 3 ^ (d - tr))).sum <
      3 ^ (2 * d) := by
  have hall : ([1, 2, 3].all (fun b => [1, 2, 3, 4, 5, 6, 7, 8].all (fun r =>
      [2, 3, 4, 5, 6, 7, 8, 9, 10, 11].all (fun d => decide (
        ((List.range (d / 2 + 1)).map (fun tr =>
          binChoose (tr + (r - 1)) (r - 1) * binChoose (d - 2 * tr + (b - 1)) (b - 1) * 3 ^ (d - tr))).sum <
          3 ^ (2 * d)))))) = true := by
    decide
  intro b hb r hr d hd
  exact decide_eq_true_eq.mp
    (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hall b hb) r hr) d hd)

/-- T6b: Complete ternary (`|α| ≥ 3`) bound for `#singleBlockHeads(q) ≤ 3` and `#repVars(q) ≤ 8`. -/
theorem conjecture1_of_singleBlocks_le_three_repVars_le_eight_of_alpha_ge_three {α : Type} [DecidableEq α]
    (alpha : List α) (hnd : alpha.Nodup) (ha3 : 3 ≤ alpha.length)
    {p q : Pattern α} (hp : p ≠ []) (hq : q ≠ [])
    (hb3 : (singleBlockHeads q).length ≤ 3) (hr8 : (repVars q).length ≤ 8)
    (hstrict : LangStrict p q) : phi q < phi p := by
  match alpha with
  | [] => simp at ha3
  | [_] => simp at ha3
  | a₀ :: a₁ :: al =>
      have h01 : a₀ ≠ a₁ := fun h => (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self ..)
      let alph := a₀ :: a₁ :: al
      let A := alph.length
      have hnd_a : alph.Nodup := hnd
      have ha3_a : 3 ≤ A := ha3
      by_cases hreg : IsRegular q
      · exact conjecture1_of_regular a₀ a₁ h01 hreg hstrict
      have hlen := length_le_of_langSub a₀ hstrict.1
      by_cases hlen_eq : p.length = q.length
      · exact (conjecture1_of_equal_length a₀ a₁ h01 hlen_eq hstrict).2
      by_cases hd1 : p.length - q.length = 1
      · exact conjecture1_of_singleBlocks_le_alpha_diff_one alph hnd_a (by dsimp [alph]; omega) hstrict (by omega) hreg
          (by change (singleBlockHeads q).length ≤ A; omega)
      by_cases hd12 : 12 ≤ p.length - q.length
      · exact conjecture1_of_diff_ge_two_blocks_add_repVars_of_alpha_ge_three alph hnd_a ha3_a hp hq (by omega) (by omega) hstrict
      by_cases hphi : phi q < phi p
      · exact hphi
      exfalso
      have hA_pos : 0 < A := by omega
      have hnv_p_le := numVars_le_length p
      have hnv_q_le := numVars_le_length q
      let d := p.length - q.length
      have hvp_ge : numVars q + 2 * d ≤ numVars p := by unfold phi at hphi; dsimp [d]; omega
      have hpow_ge : A ^ (numVars q + 2 * d) ≤ A ^ numVars p := Nat.pow_le_pow_right hA_pos hvp_ge
      have hr_pos : 1 ≤ (repVars q).length := repVars_pos_of_not_regular hreg
      have hr_mem : (repVars q).length ∈ [1, 2, 3, 4, 5, 6, 7, 8] := by simp; omega
      have hd_mem : d ∈ [2, 3, 4, 5, 6, 7, 8, 9, 10, 11] := by dsimp [d]; simp; omega
      cases hsh : singleBlockHeads q with
      | nil =>
          have hcb := (alphaWords_card_le_twoBlockBound alph hnd_a (by dsimp [alph]; omega) hstrict.1 hreg (by omega)).1 hsh
          have hmul_sum : ∀ (K : Nat) (l : List Nat), (l.map (fun x => K * x)).sum = K * l.sum := by
            intro K l; induction l with | nil => simp | cons x xs ih => simp [ih, Nat.mul_add]
          have hfac : ((List.range (d / 2)).map (fun i =>
              binChoose (i + 1 + ((repVars q).length - 1)) ((repVars q).length - 1) * A ^ (numVars q + (i + 1)))).sum =
              A ^ numVars q * ((List.range (d / 2)).map (fun i =>
                binChoose (i + 1 + ((repVars q).length - 1)) ((repVars q).length - 1) * A ^ (i + 1))).sum := by
            have heq : (List.range (d / 2)).map (fun i =>
                binChoose (i + 1 + ((repVars q).length - 1)) ((repVars q).length - 1) * A ^ (numVars q + (i + 1))) =
                ((List.range (d / 2)).map (fun i =>
                  binChoose (i + 1 + ((repVars q).length - 1)) ((repVars q).length - 1) * A ^ (i + 1))).map
                  (fun x => A ^ numVars q * x) := by
              rw [List.map_map]; apply List.map_congr_left
              intro i _; dsimp [Function.comp]; rw [Nat.pow_add]; ac_rfl
            rw [heq, hmul_sum]
          have hfin3 := finite_twoBlock0_A3_r8 (repVars q).length hr_mem d hd_mem
          have hmono := twoBlock0_mono_base 3 A (repVars q).length d (by omega) ha3_a hfin3
          have hlt := Nat.mul_lt_mul_of_pos_left hmono (Nat.pow_pos hA_pos : 0 < A ^ numVars q)
          have hpow_tot : A ^ numVars q * A ^ (2 * d) = A ^ (numVars q + 2 * d) := (Nat.pow_add A _ _).symm
          rw [hpow_tot] at hlt
          change A ^ numVars p ≤ _ at hcb
          dsimp [A, d] at hfac hpow_ge hlt
          dsimp [alph, A, d] at hcb hfac hpow_ge hlt
          rw [hfac] at hcb
          exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans hpow_ge hcb) hlt) (Nat.lt_irrefl _)
      | cons _ _ =>
          have hcb := (alphaWords_card_le_twoBlockBound alph hnd_a (by dsimp [alph]; omega) hstrict.1 hreg (by omega)).2
            (by rw [hsh]; simp)
          have hfac := twoBlock_factor_k_d A (repVars q).length (singleBlockHeads q).length (numVars q) d
          have hb_pos : 1 ≤ (singleBlockHeads q).length := by rw [hsh]; simp
          have hb_mem : (singleBlockHeads q).length ∈ [1, 2, 3] := by simp; omega
          have hfin3 := finite_twoBlock_A3_b123 (singleBlockHeads q).length hb_mem (repVars q).length hr_mem d hd_mem
          have hmono := twoBlock_mono_base 3 A (repVars q).length (singleBlockHeads q).length d (by omega) ha3_a hfin3
          have hlt := Nat.mul_lt_mul_of_pos_left hmono (Nat.pow_pos hA_pos : 0 < A ^ numVars q)
          have hpow_tot : A ^ numVars q * A ^ (2 * d) = A ^ (numVars q + 2 * d) := (Nat.pow_add A _ _).symm
          rw [hpow_tot] at hlt
          change A ^ numVars p ≤ _ at hcb
          rw [hsh] at hfac hcb hmono hlt
          dsimp [alph, A, d] at hcb hfac hpow_ge hlt
          rw [hfac] at hcb
          exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans hpow_ge hcb) hlt) (Nat.lt_irrefl _)

theorem twoBlock0_ge_of_r_le_two_diff_alpha_ge_four (A r d : Nat)
    (hA : 4 ≤ A) (hr : 1 ≤ r) (hd : 2 ≤ d) (hrd : r ≤ 2 * d) :
    ((List.range (d / 2)).map (fun i =>
      binChoose (i + 1 + (r - 1)) (r - 1) * A ^ (i + 1))).sum < A ^ (2 * d) := by
  have hgeo : ∀ m : Nat, (A - 1) * ((List.range m).map (fun i => A ^ (i + 1))).sum < A ^ (m + 1) := by
    intro m
    induction m with
    | zero => simp; omega
    | succ m ih =>
        rw [@List.range_succ m, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
          Nat.mul_add]
        have h1 : (A - 1) * A ^ (m + 1) + A ^ (m + 1) = A ^ (m + 1 + 1) := by
          have hA1 : (A - 1) + 1 = A := by omega
          calc (A - 1) * A ^ (m + 1) + A ^ (m + 1)
              = ((A - 1) + 1) * A ^ (m + 1) := by rw [Nat.add_mul, Nat.one_mul]
            _ = A * A ^ (m + 1) := by rw [hA1]
            _ = A ^ (m + 1 + 1) := by rw [Nat.pow_succ]; exact Nat.mul_comm _ _
        omega
  let n := d / 2
  have hterm_le : ∀ i ∈ List.range n,
      binChoose (i + 1 + (r - 1)) (r - 1) * A ^ (i + 1) ≤ 2 ^ (n + r - 1) * A ^ (i + 1) := by
    intro i hi
    have hi_lt : i < n := List.mem_range.mp hi
    have hb1 : binChoose (i + 1 + (r - 1)) (r - 1) ≤ 2 ^ (i + 1 + (r - 1)) := binChoose_le_two_pow _ _
    have hb2 : 2 ^ (i + 1 + (r - 1)) ≤ 2 ^ (n + r - 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    exact Nat.mul_le_mul_right _ (Nat.le_trans hb1 hb2)
  have hsum_le : ∀ (l : List Nat), (∀ i ∈ l,
      binChoose (i + 1 + (r - 1)) (r - 1) * A ^ (i + 1) ≤ 2 ^ (n + r - 1) * A ^ (i + 1)) →
      (l.map (fun i => binChoose (i + 1 + (r - 1)) (r - 1) * A ^ (i + 1))).sum ≤
      2 ^ (n + r - 1) * (l.map (fun i => A ^ (i + 1))).sum := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons x xs ih =>
        intro hx
        have h1 := hx x (List.mem_cons_self ..)
        have h2 := ih (fun y hy => hx y (List.mem_cons_of_mem _ hy))
        simp only [List.map_cons, List.sum_cons]
        rw [Nat.mul_add]
        exact Nat.add_le_add h1 h2
  have hle1 := hsum_le (List.range n) hterm_le
  have hmul_A1 : (A - 1) * ((List.range n).map (fun i =>
      binChoose (i + 1 + (r - 1)) (r - 1) * A ^ (i + 1))).sum ≤
      2 ^ (n + r - 1) * ((A - 1) * ((List.range n).map (fun i => A ^ (i + 1))).sum) := by
    calc (A - 1) * ((List.range n).map (fun i =>
          binChoose (i + 1 + (r - 1)) (r - 1) * A ^ (i + 1))).sum
        ≤ (A - 1) * (2 ^ (n + r - 1) * ((List.range n).map (fun i => A ^ (i + 1))).sum) :=
          Nat.mul_le_mul_left (A - 1) hle1
      _ = 2 ^ (n + r - 1) * ((A - 1) * ((List.range n).map (fun i => A ^ (i + 1))).sum) := by ac_rfl
  have h2pos : 0 < 2 ^ (n + r - 1) := Nat.pow_pos (by omega)
  have hlt1 : 2 ^ (n + r - 1) * ((A - 1) * ((List.range n).map (fun i => A ^ (i + 1))).sum) <
      2 ^ (n + r - 1) * A ^ (n + 1) :=
    Nat.mul_lt_mul_of_pos_left (hgeo n) h2pos
  have hexp_le : n + r - 1 ≤ 2 * (2 * d - (n + 1)) := by dsimp [n]; omega
  have hexp_sum : (n + 1) + (2 * d - (n + 1)) = 2 * d := by dsimp [n]; omega
  have hpow2 : 2 ^ (n + r - 1) ≤ A ^ (2 * d - (n + 1)) := by
    have h1 : 2 ^ (n + r - 1) ≤ 2 ^ (2 * (2 * d - (n + 1))) :=
      Nat.pow_le_pow_right (by omega) hexp_le
    have h2 : 2 ^ (2 * (2 * d - (n + 1))) = 4 ^ (2 * d - (n + 1)) := by
      rw [Nat.pow_mul]
    have h3 : 4 ^ (2 * d - (n + 1)) ≤ A ^ (2 * d - (n + 1)) :=
      Nat.pow_le_pow_left hA _
    omega
  have hpow_tot : 2 ^ (n + r - 1) * A ^ (n + 1) ≤ A ^ (2 * d) := by
    calc 2 ^ (n + r - 1) * A ^ (n + 1)
        ≤ A ^ (2 * d - (n + 1)) * A ^ (n + 1) := Nat.mul_le_mul_right _ hpow2
      _ = A ^ (n + 1) * A ^ (2 * d - (n + 1)) := Nat.mul_comm _ _
      _ = A ^ ((n + 1) + (2 * d - (n + 1))) := (Nat.pow_add A _ _).symm
      _ = A ^ (2 * d) := by rw [hexp_sum]
  have hsum_le_mul : ((List.range n).map (fun i =>
      binChoose (i + 1 + (r - 1)) (r - 1) * A ^ (i + 1))).sum ≤
      (A - 1) * ((List.range n).map (fun i =>
        binChoose (i + 1 + (r - 1)) (r - 1) * A ^ (i + 1))).sum :=
    Nat.le_mul_of_pos_left _ (by omega : 0 < A - 1)
  exact Nat.lt_of_le_of_lt (Nat.le_trans hsum_le_mul hmul_A1) (Nat.lt_of_lt_of_le hlt1 hpow_tot)

/-- T7a: Quaternary (`|α| ≥ 4`) linear-ratio theorem `2 · (#singleBlockHeads(q) - 1) + #repVars(q) ≤ 2 · (|p| - |q|)` (`2 ≤ |p| - |q|`). -/
theorem conjecture1_of_two_blocks_add_repVars_le_two_diff_of_alpha_ge_four {α : Type} [DecidableEq α]
    (alpha : List α) (hnd : alpha.Nodup) (ha4 : 4 ≤ alpha.length)
    {p q : Pattern α} (_hp : p ≠ []) (_hq : q ≠ [])
    (hd2 : 2 ≤ p.length - q.length)
    (hlin : 2 * ((singleBlockHeads q).length - 1) + (repVars q).length ≤ 2 * (p.length - q.length))
    (hstrict : LangStrict p q) : phi q < phi p := by
  match alpha with
  | [] => simp at ha4
  | [_] => simp at ha4
  | a₀ :: a₁ :: al =>
      have h01 : a₀ ≠ a₁ := fun h => (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self ..)
      let alph := a₀ :: a₁ :: al
      let A := alph.length
      have hnd_a : alph.Nodup := hnd
      have ha4_a : 4 ≤ A := ha4
      by_cases hreg : IsRegular q
      · exact conjecture1_of_regular a₀ a₁ h01 hreg hstrict
      by_cases hphi : phi q < phi p
      · exact hphi
      cases hsh : singleBlockHeads q with
      | nil =>
          exfalso
          have hA_pos : 0 < A := by omega
          have hnv_p_le := numVars_le_length p
          have hnv_q_le := numVars_le_length q
          let d := p.length - q.length
          have hvp_ge : numVars q + 2 * d ≤ numVars p := by unfold phi at hphi; dsimp [d]; omega
          have hpow_ge : A ^ (numVars q + 2 * d) ≤ A ^ numVars p := Nat.pow_le_pow_right hA_pos hvp_ge
          have hr_pos : 1 ≤ (repVars q).length := repVars_pos_of_not_regular hreg
          rw [hsh] at hlin
          simp only [List.length_nil, Nat.zero_sub, Nat.mul_zero, Nat.zero_add] at hlin
          have hcb := (alphaWords_card_le_twoBlockBound alph hnd_a (by dsimp [alph]; omega) hstrict.1 hreg (by omega)).1 hsh
          have hmul_sum : ∀ (K : Nat) (l : List Nat), (l.map (fun x => K * x)).sum = K * l.sum := by
            intro K l; induction l with | nil => simp | cons x xs ih => simp [ih, Nat.mul_add]
          have hfac : ((List.range (d / 2)).map (fun i =>
              binChoose (i + 1 + ((repVars q).length - 1)) ((repVars q).length - 1) * A ^ (numVars q + (i + 1)))).sum =
              A ^ numVars q * ((List.range (d / 2)).map (fun i =>
                binChoose (i + 1 + ((repVars q).length - 1)) ((repVars q).length - 1) * A ^ (i + 1))).sum := by
            have heq : (List.range (d / 2)).map (fun i =>
                binChoose (i + 1 + ((repVars q).length - 1)) ((repVars q).length - 1) * A ^ (numVars q + (i + 1))) =
                ((List.range (d / 2)).map (fun i =>
                  binChoose (i + 1 + ((repVars q).length - 1)) ((repVars q).length - 1) * A ^ (i + 1))).map
                  (fun x => A ^ numVars q * x) := by
              rw [List.map_map]; apply List.map_congr_left
              intro i _; dsimp [Function.comp]; rw [Nat.pow_add]; ac_rfl
            rw [heq, hmul_sum]
          have hfin4 := twoBlock0_ge_of_r_le_two_diff_alpha_ge_four A (repVars q).length d ha4_a hr_pos hd2 hlin
          have hlt := Nat.mul_lt_mul_of_pos_left hfin4 (Nat.pow_pos hA_pos : 0 < A ^ numVars q)
          have hpow_tot : A ^ numVars q * A ^ (2 * d) = A ^ (numVars q + 2 * d) := (Nat.pow_add A _ _).symm
          rw [hpow_tot] at hlt
          change A ^ numVars p ≤ _ at hcb
          dsimp [alph, A, d] at hcb hfac hpow_ge hlt
          rw [hfac] at hcb
          exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans hpow_ge hcb) hlt) (Nat.lt_irrefl _)
      | cons _ _ =>
          exfalso
          have hb1 : 1 ≤ (singleBlockHeads q).length := by rw [hsh]; simp
          have hnb := negBinom_twoBlock_contra alph hnd_a (by dsimp [alph]; omega) hstrict hreg hb1 (by omega) hphi
          let A := alph.length
          let d := p.length - q.length
          let r := (repVars q).length
          let k := (singleBlockHeads q).length - 1
          have hkr : 2 * k + r ≤ 2 * d := hlin
          have hbm := binChoose_mul_four_pow_le d k r (by omega) hkr
          have hmul_Ar := Nat.mul_le_mul_right (A ^ r) hbm
          have hlhs_eq : (binChoose (d + k) k * 4 ^ r) * A ^ r = (binChoose (d + k) k * A ^ r) * 4 ^ r := by ac_rfl
          have h34 : 3 * A ≤ 4 * (A - 1) := by dsimp [A]; omega
          have h3A_pow : (3 * A) ^ r ≤ (4 * (A - 1)) ^ r := Nat.pow_le_pow_left h34 r
          have h4d_pow : 4 ^ d ≤ A ^ d := Nat.pow_le_pow_left ha4_a d
          have hmul_d : 3 ^ r * 4 ^ d * A ^ r ≤ (A - 1) ^ r * A ^ d * 4 ^ r := by
            have h3Ar : 3 ^ r * 4 ^ d * A ^ r = 4 ^ d * (3 * A) ^ r := by rw [Nat.mul_pow]; ac_rfl
            have h4Ar : (A - 1) ^ r * A ^ d * 4 ^ r = A ^ d * (4 * (A - 1)) ^ r := by rw [Nat.mul_pow]; ac_rfl
            rw [h3Ar, h4Ar]
            exact Nat.mul_le_mul h4d_pow h3A_pow
          have hle_tot : (binChoose (d + k) k * A ^ r) * 4 ^ r ≤ ((A - 1) ^ r * A ^ d) * 4 ^ r := by
            rw [← hlhs_eq]
            exact Nat.le_trans hmul_Ar hmul_d
          have h4pos : 0 < 4 ^ r := Nat.pow_pos (by omega)
          have hle_final := Nat.le_of_mul_le_mul_right hle_tot h4pos
          change (A - 1) ^ r * A ^ d < binChoose (d + k) k * A ^ r at hnb
          exact absurd (Nat.lt_of_lt_of_le hnb hle_final) (Nat.lt_irrefl _)

theorem finite_twoBlock0_A4_r23 :
    ∀ r ∈ [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23],
    ∀ d ∈ [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14],
    ((List.range (d / 2)).map (fun i => binChoose (i + 1 + (r - 1)) (r - 1) * 4 ^ (i + 1))).sum < 4 ^ (2 * d) := by
  have hall : ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23].all (fun r =>
      [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14].all (fun d => decide (
        ((List.range (d / 2)).map (fun i => binChoose (i + 1 + (r - 1)) (r - 1) * 4 ^ (i + 1))).sum < 4 ^ (2 * d))))) = true := by
    decide
  intro r hr d hd
  exact decide_eq_true_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hall r hr) d hd)

theorem finite_twoBlock_A4_of_b (b : Nat) (hb : b ∈ [1, 2, 3, 4]) :
    ∀ r ∈ [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23],
    ∀ d ∈ [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14],
    ((List.range (d / 2 + 1)).map (fun tr =>
      binChoose (tr + (r - 1)) (r - 1) * binChoose (d - 2 * tr + (b - 1)) (b - 1) * 4 ^ (d - tr))).sum <
      4 ^ (2 * d) := by
  have hall : ([1, 2, 3, 4].all (fun b =>
      [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23].all (fun r =>
      [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14].all (fun d => decide (
        ((List.range (d / 2 + 1)).map (fun tr =>
          binChoose (tr + (r - 1)) (r - 1) * binChoose (d - 2 * tr + (b - 1)) (b - 1) * 4 ^ (d - tr))).sum <
          4 ^ (2 * d)))))) = true := by
    decide
  intro r hr d hd
  exact decide_eq_true_eq.mp
    (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hall b hb) r hr) d hd)

theorem finite_twoBlock_A4_b5_r1 : ∀ d ∈ [2, 3, 4],
    ((List.range (d / 2 + 1)).map (fun tr =>
      binChoose tr 0 * binChoose (d - 2 * tr + 4) 4 * 4 ^ (d - tr))).sum < 4 ^ (2 * d) := by
  have hall : ([2, 3, 4].all (fun d => decide (
      ((List.range (d / 2 + 1)).map (fun tr =>
        binChoose tr 0 * binChoose (d - 2 * tr + 4) 4 * 4 ^ (d - tr))).sum < 4 ^ (2 * d)))) = true := by
    decide
  intro d hd
  exact decide_eq_true_eq.mp (List.all_eq_true.mp hall d hd)

/-- T7b: Complete quaternary (`|α| ≥ 4`) bound for `#singleBlockHeads(q) ≤ 4` and `#repVars(q) ≤ 23`. -/
theorem conjecture1_of_singleBlocks_le_four_repVars_le_23_of_alpha_ge_four {α : Type} [DecidableEq α]
    (alpha : List α) (hnd : alpha.Nodup) (ha4 : 4 ≤ alpha.length)
    {p q : Pattern α} (hp : p ≠ []) (hq : q ≠ [])
    (hb4 : (singleBlockHeads q).length ≤ 4) (hr23 : (repVars q).length ≤ 23)
    (hstrict : LangStrict p q) : phi q < phi p := by
  match alpha with
  | [] => simp at ha4
  | [_] => simp at ha4
  | a₀ :: a₁ :: al =>
      have h01 : a₀ ≠ a₁ := fun h => (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self ..)
      let alph := a₀ :: a₁ :: al
      let A := alph.length
      have hnd_a : alph.Nodup := hnd
      have ha4_a : 4 ≤ A := ha4
      by_cases hreg : IsRegular q
      · exact conjecture1_of_regular a₀ a₁ h01 hreg hstrict
      have hlen := length_le_of_langSub a₀ hstrict.1
      by_cases hlen_eq : p.length = q.length
      · exact (conjecture1_of_equal_length a₀ a₁ h01 hlen_eq hstrict).2
      by_cases hd1 : p.length - q.length = 1
      · exact conjecture1_of_singleBlocks_le_alpha_diff_one alph hnd_a (by dsimp [alph]; omega) hstrict (by omega) hreg
          (by change (singleBlockHeads q).length ≤ A; omega)
      by_cases hd15 : 15 ≤ p.length - q.length
      · exact conjecture1_of_two_blocks_add_repVars_le_two_diff_of_alpha_ge_four alph hnd_a ha4_a hp hq
          (by omega) (by omega) hstrict
      by_cases hphi : phi q < phi p
      · exact hphi
      exfalso
      have hA_pos : 0 < A := by omega
      have hnv_p_le := numVars_le_length p
      have hnv_q_le := numVars_le_length q
      let d := p.length - q.length
      have hvp_ge : numVars q + 2 * d ≤ numVars p := by unfold phi at hphi; dsimp [d]; omega
      have hpow_ge : A ^ (numVars q + 2 * d) ≤ A ^ numVars p := Nat.pow_le_pow_right hA_pos hvp_ge
      have hr_pos : 1 ≤ (repVars q).length := repVars_pos_of_not_regular hreg
      have hr_mem : (repVars q).length ∈
          [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23] := by
        simp; omega
      have hd_mem : d ∈ [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] := by dsimp [d]; simp; omega
      cases hsh : singleBlockHeads q with
      | nil =>
          have hcb := (alphaWords_card_le_twoBlockBound alph hnd_a (by dsimp [alph]; omega) hstrict.1 hreg (by omega)).1 hsh
          have hmul_sum : ∀ (K : Nat) (l : List Nat), (l.map (fun x => K * x)).sum = K * l.sum := by
            intro K l; induction l with | nil => simp | cons x xs ih => simp [ih, Nat.mul_add]
          have hfac : ((List.range (d / 2)).map (fun i =>
              binChoose (i + 1 + ((repVars q).length - 1)) ((repVars q).length - 1) * A ^ (numVars q + (i + 1)))).sum =
              A ^ numVars q * ((List.range (d / 2)).map (fun i =>
                binChoose (i + 1 + ((repVars q).length - 1)) ((repVars q).length - 1) * A ^ (i + 1))).sum := by
            have heq : (List.range (d / 2)).map (fun i =>
                binChoose (i + 1 + ((repVars q).length - 1)) ((repVars q).length - 1) * A ^ (numVars q + (i + 1))) =
                ((List.range (d / 2)).map (fun i =>
                  binChoose (i + 1 + ((repVars q).length - 1)) ((repVars q).length - 1) * A ^ (i + 1))).map
                  (fun x => A ^ numVars q * x) := by
              rw [List.map_map]; apply List.map_congr_left
              intro i _; dsimp [Function.comp]; rw [Nat.pow_add]; ac_rfl
            rw [heq, hmul_sum]
          have hfin4 := finite_twoBlock0_A4_r23 (repVars q).length hr_mem d hd_mem
          have hmono := twoBlock0_mono_base 4 A (repVars q).length d (by omega) ha4_a hfin4
          have hlt := Nat.mul_lt_mul_of_pos_left hmono (Nat.pow_pos hA_pos : 0 < A ^ numVars q)
          have hpow_tot : A ^ numVars q * A ^ (2 * d) = A ^ (numVars q + 2 * d) := (Nat.pow_add A _ _).symm
          rw [hpow_tot] at hlt
          change A ^ numVars p ≤ _ at hcb
          dsimp [alph, A, d] at hcb hfac hpow_ge hlt
          rw [hfac] at hcb
          exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans hpow_ge hcb) hlt) (Nat.lt_irrefl _)
      | cons _ _ =>
          have hcb := (alphaWords_card_le_twoBlockBound alph hnd_a (by dsimp [alph]; omega) hstrict.1 hreg (by omega)).2
            (by rw [hsh]; simp)
          have hfac := twoBlock_factor_k_d A (repVars q).length (singleBlockHeads q).length (numVars q) d
          have hb_pos : 1 ≤ (singleBlockHeads q).length := by rw [hsh]; simp
          have hb_mem : (singleBlockHeads q).length ∈ [1, 2, 3, 4] := by simp; omega
          have hfin4 := finite_twoBlock_A4_of_b (singleBlockHeads q).length hb_mem (repVars q).length hr_mem d hd_mem
          have hmono := twoBlock_mono_base 4 A (repVars q).length (singleBlockHeads q).length d (by omega) ha4_a hfin4
          have hlt := Nat.mul_lt_mul_of_pos_left hmono (Nat.pow_pos hA_pos : 0 < A ^ numVars q)
          have hpow_tot : A ^ numVars q * A ^ (2 * d) = A ^ (numVars q + 2 * d) := (Nat.pow_add A _ _).symm
          rw [hpow_tot] at hlt
          change A ^ numVars p ≤ _ at hcb
          rw [hsh] at hfac hcb hmono hlt
          dsimp [alph, A, d] at hcb hfac hpow_ge hlt
          rw [hfac] at hcb
          exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans hpow_ge hcb) hlt) (Nat.lt_irrefl _)

/-- T7c: Complete `#singleBlockHeads(q) + #repVars(q) ≤ 6` theorem for all `2 ≤ |p| - |q|` over `|α| ≥ 4`. -/
theorem conjecture1_of_blocks_add_repVars_le_six_diff_ge_two_of_alpha_ge_four {α : Type} [DecidableEq α]
    (alpha : List α) (hnd : alpha.Nodup) (ha4 : 4 ≤ alpha.length)
    {p q : Pattern α} (hp : p ≠ []) (hq : q ≠ [])
    (hd2 : 2 ≤ p.length - q.length)
    (hsum6 : (singleBlockHeads q).length + (repVars q).length ≤ 6)
    (hstrict : LangStrict p q) : phi q < phi p := by
  by_cases hreg : IsRegular q
  · match alpha with
    | [] => simp at ha4
    | [_] => simp at ha4
    | a₀ :: a₁ :: _ =>
        have h01 : a₀ ≠ a₁ := fun h => (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self ..)
        exact conjecture1_of_regular a₀ a₁ h01 hreg hstrict
  by_cases hb4 : (singleBlockHeads q).length ≤ 4
  · exact conjecture1_of_singleBlocks_le_four_repVars_le_23_of_alpha_ge_four alpha hnd ha4 hp hq hb4 (by omega) hstrict
  have hr_pos : 1 ≤ (repVars q).length := repVars_pos_of_not_regular hreg
  have hb5 : (singleBlockHeads q).length = 5 := by omega
  have hr1 : (repVars q).length = 1 := by omega
  by_cases hd5 : 5 ≤ p.length - q.length
  · exact conjecture1_of_two_blocks_add_repVars_le_two_diff_of_alpha_ge_four alpha hnd ha4 hp hq hd2 (by omega) hstrict
  by_cases hphi : phi q < phi p
  · exact hphi
  exfalso
  match alpha with
  | [] => simp at ha4
  | [_] => simp at ha4
  | a₀ :: a₁ :: al =>
      let alph := a₀ :: a₁ :: al
      let A := alph.length
      have hnd_a : alph.Nodup := hnd
      have ha4_a : 4 ≤ A := ha4
      have hA_pos : 0 < A := by omega
      have hnv_p_le := numVars_le_length p
      have hnv_q_le := numVars_le_length q
      let d := p.length - q.length
      have hvp_ge : numVars q + 2 * d ≤ numVars p := by unfold phi at hphi; dsimp [d]; omega
      have hpow_ge : A ^ (numVars q + 2 * d) ≤ A ^ numVars p := Nat.pow_le_pow_right hA_pos hvp_ge
      have hcb := (alphaWords_card_le_twoBlockBound alph hnd_a (by dsimp [alph]; omega) hstrict.1 hreg (by omega)).2 (by omega)
      have hfac := twoBlock_factor_k_d A 1 5 (numVars q) d
      simp only [show (1 : Nat) - 1 = 0 by decide, show (5 : Nat) - 1 = 4 by decide] at hfac
      have hd_mem : d ∈ [2, 3, 4] := by dsimp [d]; simp; omega
      have hfin4 := finite_twoBlock_A4_b5_r1 d hd_mem
      have hmono := twoBlock_mono_base 4 A 1 5 d (by omega) ha4_a hfin4
      have hlt := Nat.mul_lt_mul_of_pos_left hmono (Nat.pow_pos hA_pos : 0 < A ^ numVars q)
      have hpow_tot : A ^ numVars q * A ^ (2 * d) = A ^ (numVars q + 2 * d) := (Nat.pow_add A _ _).symm
      rw [hpow_tot] at hlt
      change A ^ numVars p ≤ _ at hcb
      rw [hb5, hr1] at hcb
      simp only [show (1 : Nat) - 1 = 0 by decide, show (5 : Nat) - 1 = 4 by decide, Nat.add_zero] at hcb
      dsimp [alph, A, d] at hcb hfac hpow_ge hlt
      rw [hfac] at hcb
      exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans hpow_ge hcb) hlt) (Nat.lt_irrefl _)

/-! ## Section 20: Disjoint-Item 2-Coloring at `|p| = |q| + 1` (`#repVars(q) = 1`, `totalConsts q = 0`) -/

def yRunItemsAux {α : Type} (y : Nat) : Pattern α → Nat → Option Nat → List (List Nat)
  | [], _pos, none => []
  | [], pos, some s => [[s, pos]]
  | Token.var v :: rest, pos, st =>
      if v = y then
        match st with
        | none => yRunItemsAux y rest (pos + 1) (some pos)
        | some s => [pos] :: yRunItemsAux y rest (pos + 1) (some s)
      else
        match st with
        | none => yRunItemsAux y rest (pos + 1) none
        | some s => [s, pos] :: yRunItemsAux y rest (pos + 1) none
  | Token.const _ :: rest, pos, st =>
      match st with
      | none => yRunItemsAux y rest (pos + 1) none
      | some s => [s, pos] :: yRunItemsAux y rest (pos + 1) none

def yRunItems {α : Type} (y : Nat) (q : Pattern α) : List (List Nat) :=
  yRunItemsAux y q 0 none

theorem yRunItemsAux_length {α : Type} (y : Nat) :
    ∀ (suf : Pattern α) (pos : Nat) (st : Option Nat),
      (yRunItemsAux y suf pos st).length = varOcc y suf + (if st.isSome then 1 else 0)
  | [], _, none => by simp [yRunItemsAux, varOcc]
  | [], _, some _ => by simp [yRunItemsAux, varOcc]
  | Token.const _ :: rest, pos, none => by
      simpa [yRunItemsAux, varOcc] using yRunItemsAux_length y rest (pos + 1) none
  | Token.const _ :: rest, pos, some s => by
      simp only [yRunItemsAux, varOcc, List.length_cons, Option.isSome_some, ite_true]
      rw [yRunItemsAux_length y rest (pos + 1) none]
      simp
  | Token.var v :: rest, pos, st => by
      by_cases hvy : v = y
      · cases st with
        | none =>
            simp only [yRunItemsAux, hvy, ite_true, varOcc, Option.isSome_none, Bool.false_eq_true, ite_false]
            rw [yRunItemsAux_length y rest (pos + 1) (some pos)]
            simp <;> omega
        | some s =>
            simp only [yRunItemsAux, hvy, ite_true, varOcc, List.length_cons, Option.isSome_some]
            rw [yRunItemsAux_length y rest (pos + 1) (some s)]
            simp <;> omega
      · cases st with
        | none =>
            simp only [yRunItemsAux, hvy, ite_false, varOcc, Nat.zero_add,
              Option.isSome_none, Bool.false_eq_true]
            exact yRunItemsAux_length y rest (pos + 1) none
        | some s =>
            simp only [yRunItemsAux, hvy, ite_false, varOcc, Nat.zero_add,
              List.length_cons, Option.isSome_some, ite_true]
            rw [yRunItemsAux_length y rest (pos + 1) none]
            simp <;> omega

theorem yRunItemsAux_nonempty_le2 {α : Type} (y : Nat) :
    ∀ (suf : Pattern α) (pos : Nat) (st : Option Nat) (I : List Nat),
      I ∈ yRunItemsAux y suf pos st → 1 ≤ I.length ∧ I.length ≤ 2
  | [], _, none, _, h => by simp [yRunItemsAux] at h
  | [], _, some _, _, h => by simp [yRunItemsAux] at h; subst h; simp
  | Token.const _ :: rest, pos, none, I, h =>
      yRunItemsAux_nonempty_le2 y rest (pos + 1) none I h
  | Token.const _ :: rest, pos, some s, I, h => by
      simp only [yRunItemsAux, List.mem_cons] at h
      cases h with
      | inl hI => subst hI; simp
      | inr hr => exact yRunItemsAux_nonempty_le2 y rest (pos + 1) none I hr
  | Token.var v :: rest, pos, st, I, h => by
      by_cases hvy : v = y
      · cases st with
        | none =>
            simp only [yRunItemsAux, hvy, ite_true] at h
            exact yRunItemsAux_nonempty_le2 y rest (pos + 1) (some pos) I h
        | some s =>
            simp only [yRunItemsAux, hvy, ite_true, List.mem_cons] at h
            cases h with
            | inl hI => subst hI; simp
            | inr hr => exact yRunItemsAux_nonempty_le2 y rest (pos + 1) (some s) I hr
      · cases st with
        | none =>
            simp only [yRunItemsAux, hvy, ite_false] at h
            exact yRunItemsAux_nonempty_le2 y rest (pos + 1) none I h
        | some s =>
            simp only [yRunItemsAux, hvy, ite_false, List.mem_cons] at h
            cases h with
            | inl hI => subst hI; simp
            | inr hr => exact yRunItemsAux_nonempty_le2 y rest (pos + 1) none I hr

theorem yRunItemsAux_flatten_spec {α : Type} (y : Nat) :
    ∀ (suf : Pattern α) (pos : Nat) (st : Option Nat),
      (∀ s, st = some s → s < pos) →
      (yRunItemsAux y suf pos st).flatten.Nodup ∧
        (∀ k ∈ (yRunItemsAux y suf pos st).flatten,
          (match st with | none => pos ≤ k | some s => k = s ∨ pos ≤ k) ∧ k ≤ pos + suf.length)
  | [], pos, none, _ => ⟨List.nodup_nil, fun _ h => by simp [yRunItemsAux] at h⟩
  | [], pos, some s, hlt => by
      have hsp : s < pos := hlt s rfl
      refine ⟨?_, ?_⟩
      · simp only [yRunItemsAux, List.flatten_cons, List.flatten_nil, List.append_nil]
        exact List.nodup_cons.mpr ⟨by simp; omega, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩
      · intro k hk
        simp only [yRunItemsAux, List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl <;> omega
  | Token.const _ :: rest, pos, none, _ => by
      have ih := yRunItemsAux_flatten_spec y rest (pos + 1) none (fun _ h => by cases h)
      refine ⟨ih.1, ?_⟩
      intro k hk
      have h := ih.2 k hk
      simp only [List.length_cons] at h ⊢
      omega
  | Token.const _ :: rest, pos, some s, hlt => by
      have hsp : s < pos := hlt s rfl
      have ih := yRunItemsAux_flatten_spec y rest (pos + 1) none (fun _ h => by cases h)
      simp only [yRunItemsAux, List.flatten_cons, List.cons_append, List.nil_append]
      have hs_not : s ∉ (yRunItemsAux y rest (pos + 1) none).flatten := fun h => by
        have hk := (ih.2 s h).1; omega
      have hp_not : pos ∉ (yRunItemsAux y rest (pos + 1) none).flatten := fun h => by
        have hk := (ih.2 pos h).1; omega
      have hnd : (s :: pos :: (yRunItemsAux y rest (pos + 1) none).flatten).Nodup :=
        List.nodup_cons.mpr ⟨by simp only [List.mem_cons, not_or]; exact ⟨by omega, hs_not⟩,
          List.nodup_cons.mpr ⟨hp_not, ih.1⟩⟩
      refine ⟨hnd, ?_⟩
      intro k hk
      simp only [List.mem_cons] at hk
      simp only [List.length_cons]
      rcases hk with rfl | rfl | hr
      · omega
      · omega
      · have h := ih.2 k hr; omega
  | Token.var v :: rest, pos, st, hlt => by
      by_cases hvy : v = y
      · cases st with
        | none =>
            have ih := yRunItemsAux_flatten_spec y rest (pos + 1) (some pos) (fun s hs => by cases hs; omega)
            simp only [yRunItemsAux, hvy, ite_true]
            refine ⟨ih.1, ?_⟩
            intro k hk
            have h := ih.2 k hk
            simp only [List.length_cons] at h ⊢
            omega
        | some s =>
            have hsp : s < pos := hlt s rfl
            have ih := yRunItemsAux_flatten_spec y rest (pos + 1) (some s) (fun s' hs => by cases hs; omega)
            simp only [yRunItemsAux, hvy, ite_true, List.flatten_cons, List.singleton_append]
            have hp_not : pos ∉ (yRunItemsAux y rest (pos + 1) (some s)).flatten := fun h => by
              have hk := (ih.2 pos h).1; omega
            refine ⟨List.nodup_cons.mpr ⟨hp_not, ih.1⟩, ?_⟩
            intro k hk
            simp only [List.mem_cons, List.length_cons] at hk ⊢
            rcases hk with rfl | hr
            · omega
            · have h := ih.2 k hr; omega
      · cases st with
        | none =>
            have ih := yRunItemsAux_flatten_spec y rest (pos + 1) none (fun _ h => by cases h)
            simp only [yRunItemsAux, hvy, ite_false]
            refine ⟨ih.1, ?_⟩
            intro k hk
            have h := ih.2 k hk
            simp only [List.length_cons] at h ⊢
            omega
        | some s =>
            have hsp : s < pos := hlt s rfl
            have ih := yRunItemsAux_flatten_spec y rest (pos + 1) none (fun _ h => by cases h)
            simp only [yRunItemsAux, hvy, ite_false, List.flatten_cons, List.cons_append, List.nil_append]
            have hs_not : s ∉ (yRunItemsAux y rest (pos + 1) none).flatten := fun h => by
              have hk := (ih.2 s h).1; omega
            have hp_not : pos ∉ (yRunItemsAux y rest (pos + 1) none).flatten := fun h => by
              have hk := (ih.2 pos h).1; omega
            have hnd : (s :: pos :: (yRunItemsAux y rest (pos + 1) none).flatten).Nodup :=
              List.nodup_cons.mpr ⟨by simp only [List.mem_cons, not_or]; exact ⟨by omega, hs_not⟩,
                List.nodup_cons.mpr ⟨hp_not, ih.1⟩⟩
            refine ⟨hnd, ?_⟩
            intro k hk
            simp only [List.mem_cons, List.length_cons] at hk ⊢
            rcases hk with rfl | rfl | hr
            · omega
            · omega
            · have h := ih.2 k hr; omega

theorem yRunItemsAux_covers {α : Type} (y : Nat) (c : α) (τ : GroundSubst α) (hτ : NonErasing τ)
    (hτy : τ y = [c]) :
    ∀ (suf : Pattern α) (pre : List α) (pos : Nat) (st : Option Nat),
      (pre.length = pos ∨ pre.length = pos + 1) →
      pre.length + (applyGround τ suf).length = pos + suf.length + 1 →
      (∀ s, st = some s → s < pos ∧
        ∀ k, s ≤ k → k < pos → tokAt pre (k + (pre.length - pos)) = some c) →
      ∀ I ∈ yRunItemsAux y suf pos st,
        ∃ idx ∈ I, tokAt (pre ++ applyGround τ suf) idx = some c := by
  intro suf
  induction suf with
  | nil =>
      intro pre pos st hlen htot hst I hI
      cases st with
      | none => simp [yRunItemsAux] at hI
      | some s =>
          simp only [yRunItemsAux, List.mem_cons, List.not_mem_nil, or_false] at hI
          subst hI
          obtain ⟨hsp, htok⟩ := hst s rfl
          simp only [applyGround, List.append_nil]
          rcases hlen with h0 | h1
          · refine ⟨s, List.mem_cons_self .., ?_⟩
            have h1' := htok s (Nat.le_refl s) hsp
            rw [h0, Nat.sub_self, Nat.add_zero] at h1'
            exact h1'
          · refine ⟨pos, List.mem_cons_of_mem _ (List.mem_cons_self ..), ?_⟩
            have h1' := htok (pos - 1) (by omega) (by omega)
            rw [h1, show pos + 1 - pos = 1 by omega, show pos - 1 + 1 = pos by omega] at h1'
            exact h1'
  | cons t rest ih =>
      intro pre pos st hlen htot hst I hI
      cases t with
      | const d =>
          have hge_rest : rest.length ≤ (applyGround τ rest).length := length_le_applyGround hτ rest
          have hpre_eq : pre ++ applyGround τ (Token.const d :: rest) = (pre ++ [d]) ++ applyGround τ rest := by
            simp [applyGround, List.append_assoc]
          have hlen' : (pre ++ [d]).length = pos + 1 ∨ (pre ++ [d]).length = (pos + 1) + 1 := by
            simp only [List.length_append, List.length_cons, List.length_nil]
            cases hlen with
            | inl h => left; omega
            | inr h => right; omega
          have htot' : (pre ++ [d]).length + (applyGround τ rest).length = (pos + 1) + rest.length + 1 := by
            simp only [applyGround, List.length_cons] at htot; simp; omega
          rw [hpre_eq]
          cases st with
          | none =>
              exact ih (pre ++ [d]) (pos + 1) none hlen' htot' (fun _ h => by cases h) I hI
          | some s =>
              simp only [yRunItemsAux, List.mem_cons] at hI
              rcases hI with rfl | hr
              · obtain ⟨hsp, htok⟩ := hst s rfl
                rcases hlen with h0 | h1
                · refine ⟨s, List.mem_cons_self .., ?_⟩
                  have hs_lt_pre : s < pre.length := by omega
                  have h1' := htok s (Nat.le_refl s) hsp
                  rw [h0, Nat.sub_self, Nat.add_zero] at h1'
                  rw [List.append_assoc, tokAt_append_left pre _ s hs_lt_pre]
                  exact h1'
                · refine ⟨pos, List.mem_cons_of_mem _ (List.mem_cons_self ..), ?_⟩
                  have hp_lt_pre : pos < pre.length := by omega
                  have h1' := htok (pos - 1) (by omega) (by omega)
                  rw [h1, show pos + 1 - pos = 1 by omega, show pos - 1 + 1 = pos by omega] at h1'
                  rw [List.append_assoc, tokAt_append_left pre _ pos hp_lt_pre]
                  exact h1'
              · exact ih (pre ++ [d]) (pos + 1) none hlen' htot' (fun _ h => by cases h) I hr
      | var v =>
          have hge_rest : rest.length ≤ (applyGround τ rest).length := length_le_applyGround hτ rest
          have hv_pos : 1 ≤ (τ v).length := len_pos_of_ne_nil (hτ v)
          have htot_sum : pre.length + (τ v).length + (applyGround τ rest).length = pos + 1 + rest.length + 1 := by
            simp only [applyGround, List.length_append, List.length_cons] at htot; omega
          have hpre_eq : pre ++ applyGround τ (Token.var v :: rest) = (pre ++ τ v) ++ applyGround τ rest := by
            simp [applyGround, List.append_assoc]
          rw [hpre_eq]
          by_cases hvy : v = y
          · have hτv_len : (τ v).length = 1 := by rw [hvy, hτy]; rfl
            have hpre'_len : (pre ++ τ v).length = pos + 1 ∨ (pre ++ τ v).length = (pos + 1) + 1 := by
              simp only [List.length_append, hτv_len]
              cases hlen with
              | inl h => left; omega
              | inr h => right; omega
            have htot' : (pre ++ τ v).length + (applyGround τ rest).length = (pos + 1) + rest.length + 1 := by
              simp only [List.length_append] at *; omega
            have htok_new : tokAt (pre ++ τ v) pre.length = some c := by
              have h := tokAt_append_right pre (τ v) 0
              simp only [Nat.add_zero] at h
              rw [h, hvy, hτy]; rfl
            have hinv_next : ∀ s' ≤ pos,
                (∀ k, s' ≤ k → k < pos → tokAt pre (k + (pre.length - pos)) = some c) →
                ∀ k, s' ≤ k → k < pos + 1 →
                  tokAt (pre ++ τ v) (k + ((pre ++ τ v).length - (pos + 1))) = some c := by
              intro s' hs'_le hprev k hsk hk_lt
              have heq_off : (pre ++ τ v).length - (pos + 1) = pre.length - pos := by
                simp only [List.length_append, hτv_len]
                rcases hlen with h | h <;> omega
              rw [heq_off]
              by_cases hk_pos : k = pos
              · subst hk_pos
                have hidx : k + (pre.length - k) = pre.length := by rcases hlen with h | h <;> omega
                rw [hidx]; exact htok_new
              · have hk_lt' : k < pos := by omega
                have h1' := hprev k hsk hk_lt'
                have hidx_lt : k + (pre.length - pos) < pre.length := by rcases hlen with h | h <;> omega
                rw [tokAt_append_left pre _ _ hidx_lt]
                exact h1'
            cases st with
            | none =>
                simp only [yRunItemsAux, hvy, ite_true] at hI
                apply ih (pre ++ τ v) (pos + 1) (some pos) hpre'_len htot' _ I hI
                intro s hs; cases hs
                refine ⟨by omega, hinv_next pos (Nat.le_refl pos) (fun _ h1 h2 => by omega)⟩
            | some s =>
                simp only [yRunItemsAux, hvy, ite_true, List.mem_cons] at hI
                obtain ⟨hsp, htok⟩ := hst s rfl
                rcases hI with rfl | hr
                · refine ⟨pos, List.mem_cons_self .., ?_⟩
                  rcases hlen with h0 | h1
                  · have hlt : pos < (pre ++ τ v).length := by simp [h0, hτv_len]
                    rw [tokAt_append_left (pre ++ τ v) _ pos hlt]
                    rw [← h0]; exact htok_new
                  · have hlt : pos < (pre ++ τ v).length := by simp [h1, hτv_len]; omega
                    have hp_lt_pre : pos < pre.length := by omega
                    have h1' := htok (pos - 1) (by omega) (by omega)
                    rw [h1, show pos + 1 - pos = 1 by omega, show pos - 1 + 1 = pos by omega] at h1'
                    rw [List.append_assoc, tokAt_append_left pre _ pos hp_lt_pre]
                    exact h1'
                · apply ih (pre ++ τ v) (pos + 1) (some s) hpre'_len htot' _ I hr
                  intro s' hs'; cases hs'
                  exact ⟨by omega, hinv_next s (by omega) htok⟩
          · have hpre'_len : (pre ++ τ v).length = pos + 1 ∨ (pre ++ τ v).length = (pos + 1) + 1 := by
              simp only [List.length_append]
              rcases hlen with h | h <;> omega
            have htot' : (pre ++ τ v).length + (applyGround τ rest).length = (pos + 1) + rest.length + 1 := by
              simp only [List.length_append]; omega
            cases st with
            | none =>
                simp only [yRunItemsAux, hvy, ite_false] at hI
                exact ih (pre ++ τ v) (pos + 1) none hpre'_len htot' (fun _ h => by cases h) I hI
            | some s =>
                simp only [yRunItemsAux, hvy, ite_false, List.mem_cons] at hI
                obtain ⟨hsp, htok⟩ := hst s rfl
                rcases hI with rfl | hr
                · rcases hlen with h0 | h1
                  · refine ⟨s, List.mem_cons_self .., ?_⟩
                    have hs_lt_pre : s < pre.length := by omega
                    have h1' := htok s (Nat.le_refl s) hsp
                    rw [h0, Nat.sub_self, Nat.add_zero] at h1'
                    rw [List.append_assoc, tokAt_append_left pre _ s hs_lt_pre]
                    exact h1'
                  · refine ⟨pos, List.mem_cons_of_mem _ (List.mem_cons_self ..), ?_⟩
                    have hp_lt_pre : pos < pre.length := by omega
                    have h1' := htok (pos - 1) (by omega) (by omega)
                    rw [h1, show pos + 1 - pos = 1 by omega, show pos - 1 + 1 = pos by omega] at h1'
                    rw [List.append_assoc, tokAt_append_left pre _ pos hp_lt_pre]
                    exact h1'
                · exact ih (pre ++ τ v) (pos + 1) none hpre'_len htot' (fun _ h => by cases h) I hr

def varsAtPos {α : Type} (p : Pattern α) (pos : Nat) : List Nat :=
  match tokAt p pos with
  | some (Token.var v) => [v]
  | _ => []

def varsOfPos {α : Type} (p : Pattern α) (L : List Nat) : List Nat :=
  (vars p).filter (fun v => L.any (fun pos => match tokAt p pos with | some (Token.var w) => w == v | _ => false))

def varPositions {α : Type} (p : Pattern α) : List Nat :=
  (List.range p.length).filter (fun pos => match tokAt p pos with | some (Token.var _) => true | _ => false)

def constPositions {α : Type} (p : Pattern α) : List Nat :=
  (List.range p.length).filter (fun pos => match tokAt p pos with | some (Token.const _) => true | _ => false)

theorem range_succ_zero (n : Nat) : List.range (n + 1) = 0 :: (List.range n).map Nat.succ := by
  induction n with
  | zero => rfl
  | succ n ih =>
      have hl : List.range (n + 1 + 1) = 0 :: ((List.range n).map Nat.succ ++ [n + 1]) := by
        rw [@List.range_succ (n + 1), ih, List.cons_append]
      have hr : (0 :: (List.range (n + 1)).map Nat.succ) = 0 :: ((List.range n).map Nat.succ ++ [n + 1]) := by
        rw [@List.range_succ n, List.map_append, List.map_singleton]
      exact hl.trans hr.symm

theorem varPositions_add_constPositions_length {α : Type} (p : Pattern α) :
    (varPositions p).length + (constPositions p).length = p.length ∧
    (constPositions p).length = totalConsts p := by
  induction p with
  | nil => simp [varPositions, constPositions, totalConsts]
  | cons t ps ih =>
      have hvp : varPositions (t :: ps) =
          (if match t with | Token.var _ => true | _ => false then [0] else []) ++
          (varPositions ps).map Nat.succ := by
        unfold varPositions
        rw [List.length_cons, range_succ_zero, List.filter_cons, List.filter_map]
        have htok : tokAt (t :: ps) 0 = some t := rfl
        have hsucc : (fun pos => match tokAt (t :: ps) pos with | some (Token.var _) => true | _ => false) ∘ Nat.succ =
            (fun pos => match tokAt ps pos with | some (Token.var _) => true | _ => false) := by
          funext pos; simp [tokAt]
        rw [htok, hsucc]
        cases t <;> simp
      have hcp : constPositions (t :: ps) =
          (if match t with | Token.const _ => true | _ => false then [0] else []) ++
          (constPositions ps).map Nat.succ := by
        unfold constPositions
        rw [List.length_cons, range_succ_zero, List.filter_cons, List.filter_map]
        have htok : tokAt (t :: ps) 0 = some t := rfl
        have hsucc : (fun pos => match tokAt (t :: ps) pos with | some (Token.const _) => true | _ => false) ∘ Nat.succ =
            (fun pos => match tokAt ps pos with | some (Token.const _) => true | _ => false) := by
          funext pos; simp [tokAt]
        rw [htok, hsucc]
        cases t <;> simp
      rw [hvp, hcp]
      cases t <;> simp [totalConsts, ih.2] <;> omega

theorem tokAt_pos_of_mem_range {α : Type} :
    ∀ (p : Pattern α) (i : Nat), i < p.length → ∃ t, tokAt p i = some t
  | [], _, h => by simp at h
  | t :: _, 0, _ => ⟨t, rfl⟩
  | _ :: ps, i + 1, h => by
      simp only [List.length_cons] at h
      exact tokAt_pos_of_mem_range ps i (by omega)

theorem exists_tokAt_of_mem {α : Type} :
    ∀ (p : Pattern α) (t : Token α), t ∈ p → ∃ i, i < p.length ∧ tokAt p i = some t
  | [], _, h => by cases h
  | a :: ps, t, h => by
      cases List.mem_cons.mp h with
      | inl hta => subst hta; exact ⟨0, by simp, rfl⟩
      | inr hps =>
          obtain ⟨i, hi, htok⟩ := exists_tokAt_of_mem ps t hps
          exact ⟨i + 1, by simp; omega, htok⟩

theorem hitting_set_le_length (C : List Nat) :
    ∀ (l : List (List Nat)), l.flatten.Nodup → (∀ I ∈ l, ∃ pos ∈ I, pos ∈ C) → l.length ≤ C.length := by
  intro l
  induction l generalizing C with
  | nil => intro _ _; simp
  | cons I rest ih =>
      intro hnd hhit
      obtain ⟨pos, hpos_I, hpos_C⟩ := hhit I (List.mem_cons_self ..)
      have hnd_app := List.nodup_append.mp (by simpa [List.flatten_cons] using hnd)
      have hpos_not_rest : pos ∉ rest.flatten := fun hm => hnd_app.2.2 pos hpos_I pos hm rfl
      have hhit_rest : ∀ J ∈ rest, ∃ pos' ∈ J, pos' ∈ C.erase pos := by
        intro J hJ
        obtain ⟨pos', hpos'_J, hpos'_C⟩ := hhit J (List.mem_cons_of_mem _ hJ)
        have hne : pos' ≠ pos := fun e => by
          subst e; exact hpos_not_rest (List.mem_flatten.mpr ⟨J, hJ, hpos'_J⟩)
        exact ⟨pos', hpos'_J, mem_erase_of_mem_ne hpos'_C hne⟩
      have ih_r := ih (C.erase pos) hnd_app.2.1 hhit_rest
      have her := erase_length_of_mem hpos_C
      simp only [List.length_cons]
      omega

theorem nodup_flatten_implies_nodup_lists :
    ∀ (l : List (List Nat)), (∀ I ∈ l, I ≠ []) → l.flatten.Nodup → l.Nodup
  | [], _, _ => List.nodup_nil
  | I :: rest, hne, hnd => by
      have hnd_app := List.nodup_append.mp (by simpa [List.flatten_cons] using hnd)
      refine List.nodup_cons.mpr ⟨?_, nodup_flatten_implies_nodup_lists rest (fun J hJ => hne J (List.mem_cons_of_mem _ hJ)) hnd_app.2.1⟩
      intro hI_rest
      obtain ⟨x, hx⟩ : ∃ x, x ∈ I := by
        cases hI : I with
        | nil => exact absurd hI (hne I (List.mem_cons_self ..))
        | cons x _ => exact ⟨x, List.mem_cons_self ..⟩
      exact hnd_app.2.2 x hx x (List.mem_flatten.mpr ⟨I, hI_rest, hx⟩) rfl

theorem mem_varsOfPos_iff {α : Type} {p : Pattern α} {L : List Nat} {v : Nat} :
    v ∈ varsOfPos p L ↔ Token.var v ∈ p ∧ ∃ pos ∈ L, tokAt p pos = some (Token.var v) := by
  simp only [varsOfPos, List.mem_filter, mem_vars_iff, List.any_eq_true]
  constructor
  · rintro ⟨hv, pos, hpos, htok⟩
    refine ⟨hv, pos, hpos, ?_⟩
    cases ht : tokAt p pos with
    | none => simp [ht] at htok
    | some t =>
        cases t with
        | const _ => simp [ht] at htok
        | var w => simp [ht] at htok; subst htok; rfl
  · rintro ⟨hv, pos, hpos, htok⟩
    exact ⟨hv, pos, hpos, by simp [htok]⟩

theorem varsOfPos_nodup {α : Type} (p : Pattern α) (L : List Nat) : (varsOfPos p L).Nodup :=
  nodup_filter _ (vars_nodup p)

theorem pos_var_surplus_le {α : Type} (p : Pattern α) (P : List Nat)
    (hnd : P.Nodup) (hsub : ∀ pos ∈ P, pos ∈ varPositions p) :
    P.length - (varsOfPos p P).length ≤ (p.length - totalConsts p) - numVars p := by
  let V := varPositions p
  have hV_nd : V.Nodup := nodup_filter _ List.nodup_range
  let Q := V.filter (fun i => !(decide (i ∈ P)))
  let inP := V.filter (fun i => decide (i ∈ P))
  have hpart_V : inP.length + Q.length = V.length := by
    dsimp [inP, Q]
    clear hnd hsub
    induction V with
    | nil => rfl
    | cons a as ih =>
        simp only [List.filter_cons, List.length_cons]
        cases decide (a ∈ P) <;> simp <;> omega
  have hinP_eq : inP.length = P.length := by
    apply Nat.le_antisymm
    · exact nodup_length_le_of_subset (nodup_filter _ hV_nd) (fun i hi => by
        simp only [inP, List.mem_filter, decide_eq_true_eq] at hi; exact hi.2)
    · exact nodup_length_le_of_subset hnd (fun i hi => by
        simp only [inP, List.mem_filter, decide_eq_true_eq]; exact ⟨hsub i hi, hi⟩)
  let varsOut := (vars p).filter (fun v => !(decide (v ∈ varsOfPos p P)))
  have hpart_v : ((vars p).filter (fun v => decide (v ∈ varsOfPos p P))).length + varsOut.length = numVars p := by
    dsimp [varsOut, numVars]
    induction vars p with
    | nil => rfl
    | cons a as ih =>
        simp only [List.filter_cons, List.length_cons]
        cases decide (a ∈ varsOfPos p P) <;> simp <;> omega
  have hvo_eq : ((vars p).filter (fun v => decide (v ∈ varsOfPos p P))).length = (varsOfPos p P).length := by
    apply Nat.le_antisymm
    · exact nodup_length_le_of_subset (nodup_filter _ (vars_nodup p)) (fun v hv => by
        simp only [List.mem_filter, decide_eq_true_eq] at hv; exact hv.2)
    · exact nodup_length_le_of_subset (varsOfPos_nodup p P) (fun v hv => by
        simp only [List.mem_filter, decide_eq_true_eq]
        exact ⟨mem_vars_iff.mpr (mem_varsOfPos_iff.mp hv).1, hv⟩)
  let varOfIdx : Nat → Nat := fun i => match tokAt p i with | some (Token.var v) => v | _ => 0
  have hsurj : ∀ v ∈ varsOut, v ∈ Q.map varOfIdx := by
    intro v hv
    simp only [varsOut, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not, mem_vars_iff] at hv
    obtain ⟨i, hi_len, hi_tok⟩ := exists_tokAt_of_mem p (Token.var v) hv.1
    have hi_V : i ∈ V := by
      simp only [V, varPositions, List.mem_filter, List.mem_range]
      exact ⟨hi_len, by simp [hi_tok]⟩
    have hi_nP : i ∉ P := fun hP => hv.2 (mem_varsOfPos_iff.mpr ⟨hv.1, i, hP, hi_tok⟩)
    have hi_Q : i ∈ Q := by
      simp only [Q, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
      exact ⟨hi_V, hi_nP⟩
    exact List.mem_map.mpr ⟨i, hi_Q, by simp [varOfIdx, hi_tok]⟩
  have hle_out : varsOut.length ≤ Q.length := by
    have h1 := nodup_length_le_of_subset (nodup_filter _ (vars_nodup p)) hsurj
    simpa [List.length_map] using h1
  have hVc := varPositions_add_constPositions_length p
  have hV_eq : V.length = p.length - totalConsts p := by
    dsimp [V]
    omega
  omega

def closeStep {α : Type} (p : Pattern α) (cfItems S : List (List Nat)) : Option (List Nat) :=
  cfItems.find? (fun I =>
    !(decide (I ∈ S)) &&
      I.any (fun pos => match tokAt p pos with
        | some (Token.var v) => decide (v ∈ varsOfPos p S.flatten)
        | _ => false))

def closeComp {α : Type} (p : Pattern α) (cfItems : List (List Nat)) :
    Nat → List (List Nat) → List (List Nat)
  | 0, S => S
  | fuel + 1, S =>
      match closeStep p cfItems S with
      | none => S
      | some I => closeComp p cfItems fuel (I :: S)

theorem varsOfPos_step_le {α : Type} (p : Pattern α) (I : List Nat) (L : List Nat)
    (hI_pos : ∀ pos ∈ I, pos ∈ varPositions p)
    (hI_len : 1 ≤ I.length ∧ I.length ≤ 2)
    (hshare : ∃ pos ∈ I, ∃ v, tokAt p pos = some (Token.var v) ∧ v ∈ varsOfPos p L) :
    (varsOfPos p (I ++ L)).length ≤ (varsOfPos p L).length + (I.length - 1) := by
  obtain ⟨pos₀, hpos₀_I, v₀, htok₀, hv₀_L⟩ := hshare
  cases hI : I with
  | nil => rw [hI] at hI_len; simp at hI_len
  | cons a rest =>
      cases rest with
      | nil =>
          have ha_eq : pos₀ = a := by
            rw [hI] at hpos₀_I; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpos₀_I; exact hpos₀_I
          subst ha_eq
          have hsub : ∀ w ∈ varsOfPos p ([pos₀] ++ L), w ∈ varsOfPos p L := by
            intro w hw
            obtain ⟨hw_p, p_w, hp_mem, hptok⟩ := mem_varsOfPos_iff.mp hw
            simp only [List.singleton_append, List.mem_cons] at hp_mem
            cases hp_mem with
            | inl hpa => subst hpa; rw [htok₀] at hptok; cases hptok; exact hv₀_L
            | inr hpL => exact mem_varsOfPos_iff.mpr ⟨hw_p, p_w, hpL, hptok⟩
          have hle := nodup_length_le_of_subset (varsOfPos_nodup p _) hsub
          omega
      | cons b tail =>
          cases tail with
          | nil =>
              have hlen_I : I.length = 2 := by rw [hI]; rfl
              rw [hI] at hpos₀_I
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hpos₀_I
              have hex_extra : ∃ w, ∀ z ∈ varsOfPos p ([a, b] ++ L), z = w ∨ z ∈ varsOfPos p L := by
                rcases hpos₀_I with rfl | rfl
                · have hb_V := hI_pos b (by rw [hI]; simp)
                  simp only [varPositions, List.mem_filter] at hb_V
                  cases hbt : tokAt p b with
                  | none => simp [hbt] at hb_V
                  | some t =>
                      cases t with
                      | const _ => simp [hbt] at hb_V
                      | var wb =>
                          refine ⟨wb, fun z hz => ?_⟩
                          obtain ⟨hz_p, p_z, hp_mem, hptok⟩ := mem_varsOfPos_iff.mp hz
                          simp only [List.cons_append, List.nil_append, List.mem_cons] at hp_mem
                          rcases hp_mem with rfl | rfl | hpL
                          · rw [htok₀] at hptok; cases hptok; exact Or.inr hv₀_L
                          · rw [hbt] at hptok; cases hptok; exact Or.inl rfl
                          · exact Or.inr (mem_varsOfPos_iff.mpr ⟨hz_p, p_z, hpL, hptok⟩)
                · have ha_V := hI_pos a (by rw [hI]; simp)
                  simp only [varPositions, List.mem_filter] at ha_V
                  cases hat : tokAt p a with
                  | none => simp [hat] at ha_V
                  | some t =>
                      cases t with
                      | const _ => simp [hat] at ha_V
                      | var wa =>
                          refine ⟨wa, fun z hz => ?_⟩
                          obtain ⟨hz_p, p_z, hp_mem, hptok⟩ := mem_varsOfPos_iff.mp hz
                          simp only [List.cons_append, List.nil_append, List.mem_cons] at hp_mem
                          rcases hp_mem with rfl | rfl | hpL
                          · rw [hat] at hptok; cases hptok; exact Or.inl rfl
                          · rw [htok₀] at hptok; cases hptok; exact Or.inr hv₀_L
                          · exact Or.inr (mem_varsOfPos_iff.mpr ⟨hz_p, p_z, hpL, hptok⟩)
              obtain ⟨w, hw_cov⟩ := hex_extra
              by_cases hw_L : w ∈ varsOfPos p L
              · have hsub : ∀ z ∈ varsOfPos p ([a, b] ++ L), z ∈ varsOfPos p L := fun z hz => by
                  cases hw_cov z hz with | inl e => subst e; exact hw_L | inr h => exact h
                have hle := nodup_length_le_of_subset (varsOfPos_nodup p _) hsub
                simp only [List.length_cons, List.length_nil] at hlen_I ⊢; omega
              · have hsub : ∀ z ∈ varsOfPos p ([a, b] ++ L), z ∈ w :: varsOfPos p L := fun z hz => by
                  cases hw_cov z hz with
                  | inl e => subst e; exact List.mem_cons_self ..
                  | inr h => exact List.mem_cons_of_mem _ h
                have hle := nodup_length_le_of_subset (varsOfPos_nodup p _) hsub
                simp only [List.length_cons, List.length_nil] at hle hlen_I ⊢
                omega
          | cons _ _ => rw [hI] at hI_len; simp at hI_len

theorem mem_split_core {γ : Type} :
    ∀ {x : γ} {l : List γ}, x ∈ l → ∃ l₁ l₂ : List γ, l = l₁ ++ x :: l₂
  | _, [], h => by cases h
  | x, a :: as, h => by
      cases List.mem_cons.mp h with
      | inl hxa => subst hxa; exact ⟨[], as, rfl⟩
      | inr hxs =>
          obtain ⟨l₁, l₂, hl⟩ := mem_split_core hxs
          exact ⟨a :: l₁, l₂, by simp [hl]⟩

theorem nodup_flatten_of_sub_lists {β : Type} (U : List (List β)) (hU : U.flatten.Nodup) :
    ∀ (S : List (List β)), S.Nodup → (∀ I ∈ S, I ∈ U) → S.flatten.Nodup
  | [], _, _ => List.nodup_nil
  | J :: rest, hS_nd, hS_sub => by
      have hJ_nd := List.nodup_cons.mp hS_nd
      have hJ_flat : J.Nodup := by
        obtain ⟨l₁, l₂, hl⟩ := mem_split_core (hS_sub J (List.mem_cons_self ..))
        rw [hl, List.flatten_append, List.flatten_cons] at hU
        exact ((List.nodup_append.mp hU).2.1 |> List.nodup_append.mp).1
      have ih_r := nodup_flatten_of_sub_lists U hU rest hJ_nd.2 (fun K hK => hS_sub K (List.mem_cons_of_mem _ hK))
      simp only [List.flatten_cons]
      refine List.nodup_append.mpr ⟨hJ_flat, ih_r, fun x hxJ y hyR e => ?_⟩
      subst e
      obtain ⟨K, hKR, hxK⟩ := List.mem_flatten.mp hyR
      have hJK : J ≠ K := fun e' => hJ_nd.1 (e' ▸ hKR)
      obtain ⟨a₁, a₂, ha⟩ := mem_split_core (hS_sub J (List.mem_cons_self ..))
      have hK_a : K ∈ a₁ ++ a₂ := by
        have hm : K ∈ a₁ ++ J :: a₂ := ha ▸ hS_sub K (List.mem_cons_of_mem _ hKR)
        cases List.mem_append.mp hm with
        | inl h1 => exact List.mem_append_left _ h1
        | inr h2 =>
            cases List.mem_cons.mp h2 with
            | inl hkj => exact absurd hkj.symm hJK
            | inr h3 => exact List.mem_append_right _ h3
      rw [ha, List.flatten_append, List.flatten_cons] at hU
      have hd1 := List.nodup_append.mp hU
      have hd2 := List.nodup_append.mp hd1.2.1
      cases List.mem_append.mp hK_a with
      | inl hka1 =>
          exact hd1.2.2 x (List.mem_flatten.mpr ⟨K, hka1, hxK⟩) x (List.mem_append_left _ hxJ) rfl
      | inr hka2 =>
          exact hd2.2.2 x hxJ x (List.mem_flatten.mpr ⟨K, hka2, hxK⟩) rfl

theorem find?_none_forall_core {β : Type} (f : β → Bool) :
    ∀ (l : List β), l.find? f = none → ∀ x ∈ l, f x = false
  | [], _ => fun _ h => by cases h
  | a :: as, hf => by
      simp only [List.find?_cons] at hf
      cases ha : f a with
      | true => rw [ha] at hf; simp at hf
      | false =>
          rw [ha] at hf
          intro x hx
          cases List.mem_cons.mp hx with
          | inl hxa => subst hxa; exact ha
          | inr hxs => exact find?_none_forall_core f as hf x hxs

theorem closeComp_closed {α : Type} (p : Pattern α) (cfItems : List (List Nat))
    (hcf_pos : ∀ I ∈ cfItems, ∀ pos ∈ I, pos ∈ varPositions p)
    (hcf_len : ∀ I ∈ cfItems, 1 ≤ I.length ∧ I.length ≤ 2)
    (hcf_flat_nd : cfItems.flatten.Nodup)
    (hbound : (p.length - totalConsts p) - numVars p + 1 ≤ cfItems.length - 1)
    (hcf_ge2 : 2 ≤ cfItems.length)
    (I₀ : List Nat) (_hI₀ : I₀ ∈ cfItems) :
    ∀ (fuel : Nat) (S : List (List Nat)),
      S.Nodup → (∀ I ∈ S, I ∈ cfItems) → I₀ ∈ S →
      cfItems.length ≤ S.length + fuel →
      S.length - 1 ≤ S.flatten.length - (varsOfPos p S.flatten).length →
      ∃ S' : List (List Nat), S'.Nodup ∧ (∀ I ∈ S', I ∈ cfItems) ∧ I₀ ∈ S' ∧
        S'.length ≤ cfItems.length - 1 ∧
        ∀ I ∈ cfItems, I ∉ S' → ∀ pos ∈ I, ∀ v, tokAt p pos = some (Token.var v) →
          v ∉ varsOfPos p S'.flatten := by
  intro fuel
  induction fuel with
  | zero =>
      intro S hS_nd hS_sub _ hlen_ge hsur
      exfalso
      have hS_flat_nd := nodup_flatten_of_sub_lists cfItems hcf_flat_nd S hS_nd hS_sub
      have hpos_v : ∀ pos ∈ S.flatten, pos ∈ varPositions p := fun pos hpos => by
        obtain ⟨I, hI, hposI⟩ := List.mem_flatten.mp hpos
        exact hcf_pos I (hS_sub I hI) pos hposI
      have hps := pos_var_surplus_le p S.flatten hS_flat_nd hpos_v
      omega
  | succ fuel ih =>
      intro S hS_nd hS_sub hI₀_S hlen_ge hsur
      have hS_flat_nd := nodup_flatten_of_sub_lists cfItems hcf_flat_nd S hS_nd hS_sub
      have hpos_v : ∀ pos ∈ S.flatten, pos ∈ varPositions p := fun pos hpos => by
        obtain ⟨I, hI, hposI⟩ := List.mem_flatten.mp hpos
        exact hcf_pos I (hS_sub I hI) pos hposI
      have hps := pos_var_surplus_le p S.flatten hS_flat_nd hpos_v
      cases hf : closeStep p cfItems S with
      | none =>
          refine ⟨S, hS_nd, hS_sub, hI₀_S, by omega, ?_⟩
          intro I hI hI_nS pos hpos v htok hv
          have hfalse := find?_none_forall_core _ cfItems hf I hI
          have hmem_false : decide (I ∈ S) = false := decide_eq_false hI_nS
          have hany : I.any (fun qpos => match tokAt p qpos with
              | some (Token.var w) => decide (w ∈ varsOfPos p S.flatten)
              | _ => false) = true := by
            apply List.any_eq_true.mpr
            refine ⟨pos, hpos, ?_⟩
            rw [htok]
            exact decide_eq_true hv
          simp [hmem_false, hany] at hfalse
      | some I =>
          have hI_mem : I ∈ cfItems := List.mem_of_find?_eq_some hf
          have hI_pred := List.find?_some hf
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.any_eq_true] at hI_pred
          have hI_nS : I ∉ S := hI_pred.1
          obtain ⟨pos₀, hpos₀_I, hmatch⟩ := hI_pred.2
          have hshare : ∃ pos ∈ I, ∃ v, tokAt p pos = some (Token.var v) ∧ v ∈ varsOfPos p S.flatten := by
            cases ht : tokAt p pos₀ with
            | none => simp [ht] at hmatch
            | some t =>
                cases t with
                | const _ => simp [ht] at hmatch
                | var v =>
                    simp only [ht, decide_eq_true_eq] at hmatch
                    exact ⟨pos₀, hpos₀_I, v, ht, hmatch⟩
          have hvars_step := varsOfPos_step_le p I S.flatten (hcf_pos I hI_mem) (hcf_len I hI_mem) hshare
          have hlen_I := (hcf_len I hI_mem).1
          have hvo_le_len : (varsOfPos p S.flatten).length ≤ S.flatten.length := by
            clear hvars_step hshare hI_pred hI_mem hf hps
            let f : Nat → Nat := fun pos => match tokAt p pos with | some (Token.var v) => v | _ => 0
            have hle_map : (varsOfPos p S.flatten).length ≤ (S.flatten.map f).length := by
              apply nodup_length_le_of_subset (varsOfPos_nodup p S.flatten)
              intro v hv
              obtain ⟨_, pos, hpos, htok⟩ := mem_varsOfPos_iff.mp hv
              exact List.mem_map.mpr ⟨pos, hpos, by simp [f, htok]⟩
            rw [List.length_map] at hle_map
            exact hle_map
          have hsur_next : (I :: S).length - 1 ≤
              (I :: S).flatten.length - (varsOfPos p (I :: S).flatten).length := by
            simp only [List.length_cons, List.flatten_cons, List.length_append] at hsur hvars_step hvo_le_len ⊢
            omega
          apply ih (I :: S) (List.nodup_cons.mpr ⟨hI_nS, hS_nd⟩)
            (fun J hJ => by cases List.mem_cons.mp hJ with | inl e => subst e; exact hI_mem | inr hm => exact hS_sub J hm)
            (List.mem_cons_of_mem _ hI₀_S)
            (by simp only [List.length_cons]; omega)
            hsur_next

/-- T8: Unbounded `#singleVars(q)` theorem at `d = 1` (`|p| = |q| + 1`) for all constant-free `q` with `#repVars(q) = 1` over `|α| ≥ 2`. -/
theorem conjecture1_of_one_repVar_constFree_diff_one {α : Type} [DecidableEq α]
    (a₀ a₁ : α) (h01 : a₀ ≠ a₁) {p q : Pattern α}
    (hd1 : p.length = q.length + 1) (hcq : totalConsts q = 0)
    (hr1 : (repVars q).length = 1) (hstrict : LangStrict p q) : phi q < phi p := by
  by_cases hphi : phi q < phi p
  · exact hphi
  exfalso
  obtain ⟨y, hry⟩ : ∃ y, repVars q = [y] := by
    cases hr : repVars q with
    | nil => rw [hr] at hr1; simp at hr1
    | cons y rest =>
        rw [hr] at hr1; simp at hr1
        cases rest with | nil => exact ⟨y, rfl⟩ | cons _ _ => simp at hr1
  have hy_mem : y ∈ repVars q := by rw [hry]; exact List.mem_cons_self ..
  have hy_occ : 2 ≤ varOcc y q := (mem_repVars_iff.mp hy_mem).2
  have hys_nd : (y :: singleVars q).Nodup :=
    List.nodup_cons.mpr ⟨fun h => singleVars_disjoint_repVars h hy_mem, singleVars_nodup q⟩
  have hys_all : ∀ v, Token.var v ∈ q → v ∈ y :: singleVars q := by
    intro v hv
    have hv1 := one_le_varOcc_of_mem hv
    by_cases hv_occ : varOcc v q = 1
    · exact List.mem_cons_of_mem _ (mem_singleVars_iff.mpr ⟨hv, hv_occ⟩)
    · have hvr : v ∈ repVars q := mem_repVars_iff.mpr ⟨hv, by omega⟩
      rw [hry] at hvr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hvr
      subst hvr; exact List.mem_cons_self ..
  have hsum_q := sum_varOcc_eq (y :: singleVars q) hys_nd hys_all
  have hsingle_sum : ((singleVars q).map (fun v => varOcc v q)).sum = (singleVars q).length := by
    have hcongr : (singleVars q).map (fun v => varOcc v q) = (singleVars q).map (fun _ => 1) := by
      apply List.map_congr_left
      intro v hv
      exact (mem_singleVars_iff.mp hv).2
    rw [hcongr]
    induction singleVars q with | nil => rfl | cons _ _ ih => simp [ih]; omega
  simp only [List.map_cons, List.sum_cons, hsingle_sum, hcq, Nat.add_zero] at hsum_q
  have hsing_add : (singleVars q).length + 1 = numVars q := by
    have h1 := length_singleVars_add_repVars q
    omega
  have hq_rel : varOcc y q + numVars q = q.length + 1 := by omega
  have hnv_p_le := numVars_le_length p
  have hnv_q_le := numVars_le_length q
  have hvp_ge : numVars q + 2 ≤ numVars p := by unfold phi at hphi; omega
  have hpc := totalConsts_add_numVars_le p
  have hocc_ge_cp : totalConsts p + 2 ≤ varOcc y q := by omega
  let items := yRunItems y q
  have hitems_len : items.length = varOcc y q := by
    dsimp [items, yRunItems]; rw [yRunItemsAux_length y q 0 none]; simp
  have hitems_bounds : ∀ I ∈ items, 1 ≤ I.length ∧ I.length ≤ 2 :=
    fun I hI => yRunItemsAux_nonempty_le2 y q 0 none I hI
  have hitems_flat := yRunItemsAux_flatten_spec y q 0 none (fun _ h => by cases h)
  have hitems_flat_nd : items.flatten.Nodup := hitems_flat.1
  have hitems_pos_lt : ∀ pos ∈ items.flatten, pos < p.length := by
    intro pos hpos
    have h1 := (hitems_flat.2 pos hpos).2
    omega
  let isCF : List Nat → Bool := fun I =>
    I.all (fun pos => match tokAt p pos with | some (Token.var _) => true | _ => false)
  let cfItems := items.filter isCF
  let badItems := items.filter (fun I => !isCF I)
  have hpart_items : cfItems.length + badItems.length = items.length := by
    dsimp [cfItems, badItems]
    clear hitems_bounds hitems_flat hitems_flat_nd hitems_pos_lt
    induction items with
    | nil => rfl
    | cons _ _ ih => simp only [List.filter_cons, List.length_cons]; cases isCF _ <;> simp <;> omega
  have hbad_hit : ∀ I ∈ badItems, ∃ pos ∈ I, pos ∈ constPositions p := by
    intro I hI
    obtain ⟨hI_mem, hex⟩ := List.mem_filter.mp hI
    simp only [isCF, Bool.not_eq_true', List.all_eq_false] at hex
    obtain ⟨pos, hpos_I, hnotv⟩ := hex
    have hpos_lt : pos < p.length := hitems_pos_lt pos (List.mem_flatten.mpr ⟨I, hI_mem, hpos_I⟩)
    obtain ⟨t, htok⟩ := tokAt_pos_of_mem_range p pos hpos_lt
    cases t with
    | var _ => simp [htok] at hnotv
    | const c =>
        refine ⟨pos, hpos_I, ?_⟩
        simp only [constPositions, List.mem_filter, List.mem_range]
        exact ⟨hpos_lt, by simp [htok]⟩
  have hbad_nd : badItems.flatten.Nodup :=
    nodup_flatten_of_sub_lists items hitems_flat_nd badItems
      (nodup_filter _ (nodup_flatten_implies_nodup_lists items (fun I hI => by
        have := (hitems_bounds I hI).1; intro e; rw [e] at this; simp at this) hitems_flat_nd))
      (fun I hI => (List.mem_filter.mp hI).1)
  have hbad_le : badItems.length ≤ totalConsts p := by
    have h1 := hitting_set_le_length (constPositions p) badItems hbad_nd hbad_hit
    have h2 := (varPositions_add_constPositions_length p).2
    omega
  have hcf_ge_sub : varOcc y q - totalConsts p ≤ cfItems.length := by omega
  have hcf_ge2 : 2 ≤ cfItems.length := by omega
  have hcf_pos : ∀ I ∈ cfItems, ∀ pos ∈ I, pos ∈ varPositions p := by
    intro I hI pos hpos
    have hI' := List.mem_filter.mp hI
    have hpos_lt := hitems_pos_lt pos (List.mem_flatten.mpr ⟨I, hI'.1, hpos⟩)
    have his := List.all_eq_true.mp hI'.2 pos hpos
    simp only [varPositions, List.mem_filter, List.mem_range]
    exact ⟨hpos_lt, his⟩
  have hcf_len : ∀ I ∈ cfItems, 1 ≤ I.length ∧ I.length ≤ 2 :=
    fun I hI => hitems_bounds I (List.mem_filter.mp hI).1
  have hcf_flat_nd : cfItems.flatten.Nodup :=
    nodup_flatten_of_sub_lists items hitems_flat_nd cfItems
      (nodup_filter _ (nodup_flatten_implies_nodup_lists items (fun I hI => by
        have := (hitems_bounds I hI).1; intro e; rw [e] at this; simp at this) hitems_flat_nd))
      (fun I hI => (List.mem_filter.mp hI).1)
  have hbound_sur : (p.length - totalConsts p) - numVars p + 1 ≤ cfItems.length - 1 := by omega
  obtain ⟨I₀, hI₀, _⟩ : ∃ I₀ ∈ cfItems, True := by
    cases hcf : cfItems with
    | nil => rw [hcf] at hcf_ge2; simp at hcf_ge2
    | cons a _ => exact ⟨a, List.mem_cons_self .., trivial⟩
  have hI₀_nd : ([I₀] : List (List Nat)).Nodup := List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩
  have hI₀_sur : ([I₀] : List (List Nat)).length - 1 ≤
      ([I₀] : List (List Nat)).flatten.length - (varsOfPos p ([I₀] : List (List Nat)).flatten).length := by
    simp
  obtain ⟨S, _, _, hI₀_S, hS_le, hS_closed⟩ := closeComp_closed p cfItems hcf_pos hcf_len hcf_flat_nd
    hbound_sur hcf_ge2 I₀ hI₀ cfItems.length [I₀] hI₀_nd
    (fun J hJ => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hJ; subst hJ; exact hI₀)
    (List.mem_cons_self ..) (by simp) hI₀_sur
  have hex_I₁ : ∃ I₁ ∈ cfItems, I₁ ∉ S := by
    apply Classical.byContradiction
    intro hno
    have hsub : ∀ I ∈ cfItems, I ∈ S := fun I hI => Classical.byContradiction (fun h => hno ⟨I, hI, h⟩)
    have hcf_nd : cfItems.Nodup :=
      nodup_flatten_implies_nodup_lists cfItems (fun I hI => by
        have := (hcf_len I hI).1; intro e; rw [e] at this; simp at this) hcf_flat_nd
    have hle := nodup_length_le_of_subset hcf_nd hsub
    omega
  obtain ⟨I₁, hI₁_cf, hI₁_nS⟩ := hex_I₁
  let σ : GroundSubst α := fun x => if x ∈ varsOfPos p S.flatten then [a₀] else [a₁]
  have hσ1 : ∀ x, (σ x).length = 1 := by
    intro x; dsimp [σ]; split <;> rfl
  have hσ_ne : NonErasing σ := fun x => by have h := hσ1 x; intro e; rw [e] at h; simp at h
  obtain ⟨τ, hτ, hτeq⟩ := hstrict.1 (applyGround σ p) ⟨σ, hσ_ne, rfl⟩
  have hw_len : (applyGround τ q).length = q.length + 1 := by
    rw [hτeq, length_applyGround_unit hσ1 p, hd1]
  have hτ_y1 : (τ y).length = 1 := by
    have hex := applyGround_excess_sum τ hτ q (y :: singleVars q) hys_nd hys_all
    have hmap_sum : ((y :: singleVars q).map (fun v => varOcc v q * ((τ v).length - 1))).sum =
        varOcc y q * ((τ y).length - 1) +
        ((singleVars q).map (fun v => varOcc v q * ((τ v).length - 1))).sum := by simp
    have hy_eq : (τ y).length - 1 = 0 := by
      by_cases hy0 : (τ y).length - 1 = 0
      · exact hy0
      · exfalso
        have hy1 : 1 ≤ (τ y).length - 1 := by omega
        have hm := Nat.mul_le_mul_left (varOcc y q) hy1
        omega
    have hτ_pos := len_pos_of_ne_nil (hτ y)
    omega
  obtain ⟨c_y, hcy⟩ := eq_singleton_of_len_one hτ_y1
  have hcov := yRunItemsAux_covers y c_y τ hτ hcy q [] 0 none (Or.inl rfl)
    (by simp [hw_len]) (fun _ h => by cases h)
  have hI₀_cov := hcov I₀ (List.mem_filter.mp hI₀).1
  have hI₁_cov := hcov I₁ (List.mem_filter.mp hI₁_cf).1
  obtain ⟨idx₀, hidx₀_I, hidx₀_tok⟩ := hI₀_cov
  obtain ⟨idx₁, hidx₁_I, hidx₁_tok⟩ := hI₁_cov
  simp only [List.nil_append] at hidx₀_tok hidx₁_tok
  rw [hτeq] at hidx₀_tok hidx₁_tok
  have hpos₀_V := hcf_pos I₀ hI₀ idx₀ hidx₀_I
  have htok₀ : ∃ v₀, tokAt p idx₀ = some (Token.var v₀) := by
    have hfilt := (List.mem_filter.mp hpos₀_V).2
    cases ht : tokAt p idx₀ with
    | none => simp [ht] at hfilt
    | some t => cases t with | const _ => simp [ht] at hfilt | var v₀ => exact ⟨v₀, rfl⟩
  obtain ⟨v₀, hv₀_tok⟩ := htok₀
  have hpos₁_V := hcf_pos I₁ hI₁_cf idx₁ hidx₁_I
  have htok₁ : ∃ v₁, tokAt p idx₁ = some (Token.var v₁) := by
    have hfilt := (List.mem_filter.mp hpos₁_V).2
    cases ht : tokAt p idx₁ with
    | none => simp [ht] at hfilt
    | some t => cases t with | const _ => simp [ht] at hfilt | var v₁ => exact ⟨v₁, rfl⟩
  obtain ⟨v₁, hv₁_tok⟩ := htok₁
  have hv₀_in_S : v₀ ∈ varsOfPos p S.flatten :=
    mem_varsOfPos_iff.mpr ⟨mem_of_tokAt hv₀_tok, idx₀, List.mem_flatten.mpr ⟨I₀, hI₀_S, hidx₀_I⟩, hv₀_tok⟩
  have hv₁_not_S : v₁ ∉ varsOfPos p S.flatten :=
    hS_closed I₁ hI₁_cf hI₁_nS idx₁ hidx₁_I v₁ hv₁_tok
  have ha₀_tok := tokAt_applyGround_len_eq σ p idx₀ (fun x _ => hσ1 x) hv₀_tok
  have ha₁_tok := tokAt_applyGround_len_eq σ p idx₁ (fun x _ => hσ1 x) hv₁_tok
  have hσv₀ : σ v₀ = [a₀] := by simp [σ, hv₀_in_S]
  have hσv₁ : σ v₁ = [a₁] := by simp [σ, hv₁_not_S]
  rw [hσv₀] at ha₀_tok
  rw [hσv₁] at ha₁_tok
  have hcy0 : tokAt (applyGround σ p) idx₀ = some a₀ := ha₀_tok
  have hcy1 : tokAt (applyGround σ p) idx₁ = some a₁ := ha₁_tok
  rw [hidx₀_tok] at hcy0
  rw [hidx₁_tok] at hcy1
  cases hcy0; cases hcy1
  exact h01 rfl

/-- T8b: Complete `#singleBlockHeads(q) + #repVars(q) ≤ 6` theorem for ALL `d ≥ 1` (constant-free `q`, `|α| ≥ 4`). -/
theorem conjecture1_of_blocks_add_repVars_le_six_constFree_of_alpha_ge_four {α : Type} [DecidableEq α]
    (alpha : List α) (hnd : alpha.Nodup) (ha4 : 4 ≤ alpha.length)
    {p q : Pattern α} (hp : p ≠ []) (hq : q ≠ [])
    (hcq : totalConsts q = 0)
    (hsum6 : (singleBlockHeads q).length + (repVars q).length ≤ 6)
    (hstrict : LangStrict p q) : phi q < phi p := by
  match alpha with
  | [] => simp at ha4
  | [_] => simp at ha4
  | a₀ :: a₁ :: al =>
      have h01 : a₀ ≠ a₁ := fun h => (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self ..)
      by_cases hreg : IsRegular q
      · exact conjecture1_of_regular a₀ a₁ h01 hreg hstrict
      have hlen := length_le_of_langSub a₀ hstrict.1
      by_cases hlen_eq : p.length = q.length
      · exact (conjecture1_of_equal_length a₀ a₁ h01 hlen_eq hstrict).2
      by_cases hd1 : p.length = q.length + 1
      · have hr_pos := repVars_pos_of_not_regular hreg
        by_cases hb4 : (singleBlockHeads q).length ≤ 4
        · exact conjecture1_of_singleBlocks_le_alpha_diff_one (a₀ :: a₁ :: al) hnd (by omega)
            hstrict hd1 hreg (by omega)
        · have hr1 : (repVars q).length = 1 := by omega
          exact conjecture1_of_one_repVar_constFree_diff_one a₀ a₁ h01 hd1 hcq hr1 hstrict
      · exact conjecture1_of_blocks_add_repVars_le_six_diff_ge_two_of_alpha_ge_four (a₀ :: a₁ :: al) hnd ha4
          hp hq (by omega) hsum6 hstrict
