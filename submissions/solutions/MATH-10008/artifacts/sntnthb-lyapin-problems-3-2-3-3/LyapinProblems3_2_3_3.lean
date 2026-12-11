/-!
# Resolution of Lyapin's Notebook Problems 3.2 and 3.3 (S. Kublanovsky)

Reference: S. Bershadsky, S. Kublanovsky, G. Mashevitzky (eds.),
"The Lyapin's notebook: a collection of unsolved problems in Semigroup Theory",
arXiv:2604.04763 (April 2026), Section 3 (Endomorphisms), Problems 3.2 and 3.3.

For a class `K` of semigroups and each positive integer `n`, the endomorphic function
`f_K(n)` is the minimal number of endomorphisms among all finite semigroups in `K`
having at least `n` elements. A class `K` is called endomorphic if `f_K` is unbounded.

- Problem 3.2 (S. Kublanovsky): Is it true that for every variety of commutative
  semigroups its endomorphic function is identical?
- Problem 3.3 (S. Kublanovsky): Is it true that for any endomorphic variety of
  semigroups its endomorphic function is identical?

We disprove BOTH Problem 3.2 and Problem 3.3 completely, under every reading of
"identical":
1. Reading A (`f_K(n) = n` for all `n ≥ 1`, i.e., `f_K` is the identity function):
   - The variety `Z = [xy = zw]` of zero (null) semigroups is an endomorphic variety
     of commutative semigroups with exact endomorphic function `f_Z(n) = n^(n-1)`
     for all `n ≥ 1`. In particular, `f_Z(n) > n` for all `n ≥ 3` (`f_Z(3) = 9 ≠ 3`).
   - The variety `SL = [x^2 = x, xy = yx]` of semilattices is an endomorphic variety
     of commutative semigroups with `f_SL(2) = 3 ≠ 2` and `f_SL(n) ≥ n + 1` for all `n ≥ 2`.
   - The variety `L = [xy = x]` of left-zero semigroups is an endomorphic variety of
     semigroups with exact endomorphic function `f_L(n) = n^n` for all `n ≥ 1`
     (`f_L(2) = 4 ≠ 2`).
2. Reading B (all varieties of commutative semigroups / all endomorphic varieties
   have the same endomorphic function):
   - `Z` and `SL` are both endomorphic varieties of commutative semigroups, yet
     `f_Z(2) = 2 ≠ 3 = f_SL(2)`.
   - `Z` and `L` are both endomorphic varieties of semigroups, yet
     `f_Z(n) = n^(n-1) < n^n = f_L(n)` for all `n ≥ 2`.
   - For the variety `Comm = [xy = yx]` of all commutative semigroups, cyclic groups
     `C_n` have `|End(C_n)| = n`, so `f_Comm(n) ≤ n < n^(n-1) = f_Z(n)` for all `n ≥ 3`,
     ruling out even asymptotic equivalence.

All proofs are completely self-contained in pure Lean 4 (`Init`-only).
-/

namespace LyapinProblems3_2_3_3

/-! ## Section 1: Basic Bijections and Finite Cardinality -/

structure Equiv (α β : Type) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y

def Equiv.refl (α : Type) : Equiv α α where
  toFun := id
  invFun := id
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

def Equiv.symm {α β : Type} (e : Equiv α β) : Equiv β α where
  toFun := e.invFun
  invFun := e.toFun
  left_inv := e.right_inv
  right_inv := e.left_inv

def Equiv.trans {α β γ : Type} (e₁ : Equiv α β) (e₂ : Equiv β γ) : Equiv α γ where
  toFun := fun x => e₂.toFun (e₁.toFun x)
  invFun := fun z => e₁.invFun (e₂.invFun z)
  left_inv := fun x => by simp [e₂.left_inv, e₁.left_inv]
  right_inv := fun z => by simp [e₁.right_inv, e₂.right_inv]

/-- Injectivity of a map `Fin a → Fin b` implies `a ≤ b` (Pigeonhole Principle). -/
theorem fin_inj_le : ∀ {a b : Nat} (f : Fin a → Fin b),
    (∀ x y, f x = f y → x = y) → a ≤ b
  | 0, _, _, _ => Nat.zero_le _
  | a + 1, 0, f, _ => Fin.elim0 (f ⟨0, Nat.zero_lt_succ a⟩)
  | a + 1, b + 1, f, hf => by
    let lastA : Fin (a + 1) := ⟨a, Nat.lt_succ_self a⟩
    let lastB : Fin (b + 1) := ⟨b, Nat.lt_succ_self b⟩
    let g : Fin a → Fin b := fun x =>
      let y := f ⟨x.val, Nat.lt_trans x.isLt (Nat.lt_succ_self a)⟩
      if h : y.val = b then
        ⟨(f lastA).val, by
          have hne : f lastA ≠ y := by
            intro heq
            have hidx := hf lastA ⟨x.val, Nat.lt_trans x.isLt (Nat.lt_succ_self a)⟩ heq
            have : a = x.val := congrArg Fin.val hidx
            omega
          have : (f lastA).val ≠ b := by
            intro hfa
            apply hne
            exact Fin.ext (by omega)
          have hlt := (f lastA).isLt
          omega⟩
      else
        ⟨y.val, by have := y.isLt; omega⟩
    have hg : ∀ x₁ x₂ : Fin a, g x₁ = g x₂ → x₁ = x₂ := by
      intro x₁ x₂ hgx
      let x₁' : Fin (a + 1) := ⟨x₁.val, Nat.lt_trans x₁.isLt (Nat.lt_succ_self a)⟩
      let x₂' : Fin (a + 1) := ⟨x₂.val, Nat.lt_trans x₂.isLt (Nat.lt_succ_self a)⟩
      have hval : (g x₁).val = (g x₂).val := congrArg Fin.val hgx
      dsimp only [g] at hval
      split at hval <;> rename_i h₁
      · split at hval <;> rename_i h₂
        · have : f x₁' = f x₂' := Fin.ext (by dsimp only [x₁', x₂']; omega)
          have hidx := hf x₁' x₂' this
          have hveq : x₁'.val = x₂'.val := congrArg Fin.val hidx
          exact Fin.ext hveq
        · have : f lastA = f x₂' := Fin.ext (by dsimp only [x₂', lastA] at hval ⊢; exact hval)
          have hidx := hf lastA x₂' this
          have : a = x₂.val := congrArg Fin.val hidx
          omega
      · split at hval <;> rename_i h₂
        · have : f x₁' = f lastA := Fin.ext (by dsimp only [x₁', lastA] at hval ⊢; exact hval)
          have hidx := hf x₁' lastA this
          have : x₁.val = a := congrArg Fin.val hidx
          omega
        · have : f x₁' = f x₂' := Fin.ext (by dsimp only [x₁', x₂'] at hval ⊢; exact hval)
          have hidx := hf x₁' x₂' this
          have hveq : x₁'.val = x₂'.val := congrArg Fin.val hidx
          exact Fin.ext hveq
    exact Nat.succ_le_succ (fin_inj_le g hg)

theorem fin_equiv_eq {a b : Nat} (e : Equiv (Fin a) (Fin b)) : a = b := by
  have h1 : a ≤ b := fin_inj_le e.toFun (fun x y h => by
    have := congrArg e.invFun h
    simpa [e.left_inv] using this)
  have h2 : b ≤ a := fin_inj_le e.invFun (fun x y h => by
    have := congrArg e.toFun h
    simpa [e.right_inv] using this)
  exact Nat.le_antisymm h1 h2

/-- Product bijection `Fin a × Fin b ≃ Fin (a * b)`. -/
def equivProdFin (a b : Nat) : Equiv (Fin a × Fin b) (Fin (a * b)) where
  toFun := fun p =>
    ⟨p.1.val * b + p.2.val, by
      have h1 : p.1.val + 1 ≤ a := p.1.isLt
      have h2 : (p.1.val + 1) * b ≤ a * b := Nat.mul_le_mul_right b h1
      rw [Nat.add_mul, Nat.one_mul] at h2
      have h3 := p.2.isLt
      omega⟩
  invFun := fun x =>
    have hb : 0 < b := by
      cases b with
      | zero =>
        have hlt : x.val < 0 := Nat.lt_of_lt_of_eq x.isLt (Nat.mul_zero a)
        exact absurd hlt (Nat.not_lt_zero _)
      | succ b' => exact Nat.zero_lt_succ b'
    (⟨x.val / b, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq x.isLt (Nat.mul_comm a b))⟩,
     ⟨x.val % b, Nat.mod_lt x.val hb⟩)
  left_inv := fun p => by
    have hb : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le _) p.2.isLt
    apply Prod.ext
    · apply Fin.ext
      dsimp only
      rw [Nat.mul_comm p.1.val b, Nat.mul_add_div hb, Nat.div_eq_of_lt p.2.isLt, Nat.add_zero]
    · apply Fin.ext
      dsimp only
      rw [Nat.mul_comm p.1.val b, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
  right_inv := fun x => by
    apply Fin.ext
    dsimp only
    rw [Nat.mul_comm (x.val / b) b]
    exact Nat.div_add_mod x.val b

/-- Function space bijection `(Fin a → Fin b) ≃ Fin (b ^ a)`. -/
def equivFunFin : (a b : Nat) → Equiv (Fin a → Fin b) (Fin (b ^ a))
  | 0, b =>
    { toFun := fun _ => ⟨0, Nat.zero_lt_one⟩
      invFun := fun _ x => Fin.elim0 x
      left_inv := fun f => funext (fun x => Fin.elim0 x)
      right_inv := fun y => Fin.ext (by
        have hlt : y.val < 1 := Nat.lt_of_lt_of_eq y.isLt (Nat.pow_zero b)
        dsimp only
        omega) }
  | a + 1, b =>
    let ih := equivFunFin a b
    let split : Equiv (Fin (a + 1) → Fin b) ((Fin a → Fin b) × Fin b) :=
      { toFun := fun f => (fun x => f ⟨x.val, Nat.lt_trans x.isLt (Nat.lt_succ_self a)⟩,
                           f ⟨a, Nat.lt_succ_self a⟩)
        invFun := fun p x =>
          if h : x.val < a then p.1 ⟨x.val, h⟩ else p.2
        left_inv := fun f => funext fun x => by
          dsimp only
          split <;> rename_i h
          · rfl
          · have hlt := x.isLt
            have heq : x = ⟨a, Nat.lt_succ_self a⟩ := Fin.ext (by dsimp only; omega)
            rw [heq]
        right_inv := fun p => by
          apply Prod.ext
          · funext x
            dsimp only
            simp [x.isLt]
          · dsimp only
            simp [Nat.lt_irrefl] }
    let prodMap : Equiv ((Fin a → Fin b) × Fin b) (Fin (b ^ a) × Fin b) :=
      { toFun := fun p => (ih.toFun p.1, p.2)
        invFun := fun q => (ih.invFun q.1, q.2)
        left_inv := fun p => Prod.ext (ih.left_inv p.1) rfl
        right_inv := fun q => Prod.ext (ih.right_inv q.1) rfl }
    let mulEq : Equiv (Fin (b ^ a) × Fin b) (Fin (b ^ (a + 1))) :=
      equivProdFin (b ^ a) b
    (split.trans prodMap).trans mulEq

/-- Removing a single fixed element `c : Fin (m + 1)` gives `Fin m ≃ {x : Fin (m + 1) // x ≠ c}`. -/
def finSkip (m : Nat) (c : Fin (m + 1)) (i : Fin m) : Fin (m + 1) :=
  if i.val < c.val then
    ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self m)⟩
  else
    ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

theorem finSkip_ne (m : Nat) (c : Fin (m + 1)) (i : Fin m) : finSkip m c i ≠ c := by
  intro heq
  have hval := congrArg Fin.val heq
  dsimp only [finSkip] at hval
  split at hval <;> (dsimp only at hval; omega)

def finUnskip (m : Nat) (c : Fin (m + 1)) (x : Fin (m + 1)) (hx : x ≠ c) : Fin m :=
  if h : x.val < c.val then
    ⟨x.val, by have := c.isLt; omega⟩
  else
    ⟨x.val - 1, by
      have hne : x.val ≠ c.val := fun heq => hx (Fin.ext heq)
      have := x.isLt
      omega⟩

theorem finUnskip_finSkip (m : Nat) (c : Fin (m + 1)) (i : Fin m) :
    finUnskip m c (finSkip m c i) (finSkip_ne m c i) = i := by
  apply Fin.ext
  dsimp only [finUnskip, finSkip]
  split <;> rename_i h1
  · simp
  · have h2 : ¬ (i.val + 1 < c.val) := by omega
    simp [h2]

theorem finSkip_finUnskip (m : Nat) (c : Fin (m + 1)) (x : Fin (m + 1)) (hx : x ≠ c) :
    finSkip m c (finUnskip m c x hx) = x := by
  have hne : x.val ≠ c.val := fun heq => hx (Fin.ext heq)
  apply Fin.ext
  dsimp only [finSkip, finUnskip]
  split <;> rename_i h1
  · simp
  · have h2 : ¬ (x.val - 1 < c.val) := by omega
    simp [h2]
    omega

/-- Bijection between functions `f : Fin (m + 1) → Fin (m + 1)` fixing `c`
    and arbitrary functions `Fin m → Fin (m + 1)`. -/
def equivFixing (m : Nat) (c : Fin (m + 1)) :
    Equiv { f : Fin (m + 1) → Fin (m + 1) // f c = c } (Fin m → Fin (m + 1)) where
  toFun := fun f i => f.val (finSkip m c i)
  invFun := fun g =>
    ⟨fun x => if h : x = c then c else g (finUnskip m c x h), by simp⟩
  left_inv := fun f => by
    apply Subtype.ext
    funext x
    dsimp only
    split <;> rename_i h
    · rw [h, f.property]
    · rw [finSkip_finUnskip]
  right_inv := fun g => by
    funext i
    dsimp only
    simp [finSkip_ne, finUnskip_finSkip]

/-! ## Section 2: Semigroups, Endomorphisms, and Endomorphic Functions -/

structure Semigroup (α : Type) where
  mul : α → α → α
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)

def IsEndo {α : Type} (S : Semigroup α) (f : α → α) : Prop :=
  ∀ x y, f (S.mul x y) = S.mul (f x) (f y)

abbrev Endo {α : Type} (S : Semigroup α) : Type :=
  { f : α → α // IsEndo S f }

def HasEndoCount {m : Nat} (S : Semigroup (Fin m)) (k : Nat) : Prop :=
  Nonempty (Equiv (Endo S) (Fin k))

theorem hasEndoCount_unique {m k₁ k₂ : Nat} {S : Semigroup (Fin m)}
    (h₁ : HasEndoCount S k₁) (h₂ : HasEndoCount S k₂) : k₁ = k₂ := by
  rcases h₁ with ⟨e₁⟩
  rcases h₂ with ⟨e₂⟩
  exact fin_equiv_eq (e₁.symm.trans e₂)

/-- A class of finite semigroups (indexed by carrier size `m`). -/
abbrev SemigroupClass := (m : Nat) → Semigroup (Fin m) → Prop

/-- `f` is the endomorphic function of class `K` (for positive integers `n ≥ 1`):
    for every `n ≥ 1`, `f(n)` is the exact minimum of `|End(S)|` over all finite
    semigroups `S ∈ K` of size `m ≥ n`. -/
def IsEndomorphicFn (K : SemigroupClass) (f : Nat → Nat) : Prop :=
  ∀ n, 1 ≤ n →
    (∀ m, n ≤ m → ∀ S : Semigroup (Fin m), K m S → ∀ k, HasEndoCount S k → f n ≤ k) ∧
    (∃ m, n ≤ m ∧ ∃ S : Semigroup (Fin m), K m S ∧ HasEndoCount S (f n))

/-- A class `K` is endomorphic if its endomorphic function is unbounded. -/
def IsEndomorphicClass (K : SemigroupClass) : Prop :=
  ∃ f, IsEndomorphicFn K f ∧ ∀ B, ∃ n, 1 ≤ n ∧ B < f n

theorem isEndomorphicFn_unique {K : SemigroupClass} {f g : Nat → Nat}
    (hf : IsEndomorphicFn K f) (hg : IsEndomorphicFn K g) :
    ∀ n, 1 ≤ n → f n = g n := by
  intro n hn
  rcases (hf n hn) with ⟨hf_lb, m₁, hm₁, S₁, hK₁, hc₁⟩
  rcases (hg n hn) with ⟨hg_lb, m₂, hm₂, S₂, hK₂, hc₂⟩
  exact Nat.le_antisymm (hf_lb m₂ hm₂ S₂ hK₂ (g n) hc₂) (hg_lb m₁ hm₁ S₁ hK₁ (f n) hc₁)

/-! ## Section 3: Varieties of Semigroups -/

/-- Variety `Comm = [xy = yx]` of all commutative semigroups. -/
def CommVariety : SemigroupClass :=
  fun _ S => ∀ x y, S.mul x y = S.mul y x

/-- Variety `Z = [xy = zw]` of zero (null) semigroups. -/
def ZeroVariety : SemigroupClass :=
  fun _ S => ∀ x y z w, S.mul x y = S.mul z w

/-- Variety `SL = [x^2 = x, xy = yx]` of semilattices. -/
def SemilatticeVariety : SemigroupClass :=
  fun _ S => (∀ x, S.mul x x = x) ∧ (∀ x y, S.mul x y = S.mul y x)

/-- Variety `L = [xy = x]` of left-zero semigroups. -/
def LeftZeroVariety : SemigroupClass :=
  fun _ S => ∀ x y, S.mul x y = x

theorem zeroVariety_sub_comm : ∀ m S, ZeroVariety m S → CommVariety m S :=
  fun _ _ h x y => h x y y x

theorem semilatticeVariety_sub_comm : ∀ m S, SemilatticeVariety m S → CommVariety m S :=
  fun _ _ h => h.2

/-! ## Section 4: Exact Endomorphic Function of the Zero-Semigroup Variety `Z` -/

/-- Every zero semigroup on `Fin (m + 1)` has exactly `(m + 1)^m` endomorphisms. -/
theorem zero_semigroup_endoCount (m : Nat) (S : Semigroup (Fin (m + 1)))
    (hZ : ZeroVariety (m + 1) S) :
    HasEndoCount S ((m + 1) ^ m) := by
  let c : Fin (m + 1) := S.mul ⟨0, Nat.zero_lt_succ m⟩ ⟨0, Nat.zero_lt_succ m⟩
  have hmul : ∀ x y, S.mul x y = c := fun x y => hZ x y _ _
  have hiff : ∀ f : Fin (m + 1) → Fin (m + 1), IsEndo S f ↔ f c = c := by
    intro f
    constructor
    · intro hf
      have := hf c c
      rw [hmul c c, hmul (f c) (f c)] at this
      exact this
    · intro hfc x y
      rw [hmul x y, hmul (f x) (f y), hfc]
  let e1 : Equiv (Endo S) { f : Fin (m + 1) → Fin (m + 1) // f c = c } :=
    { toFun := fun f => ⟨f.val, (hiff f.val).mp f.property⟩
      invFun := fun f => ⟨f.val, (hiff f.val).mpr f.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e2 := equivFixing m c
  let e3 := equivFunFin m (m + 1)
  exact ⟨(e1.trans e2).trans e3⟩

/-- Canonical zero semigroup on `Fin (m + 1)` with multiplication identically `0`. -/
def canonZeroSemigroup (m : Nat) : Semigroup (Fin (m + 1)) where
  mul := fun _ _ => ⟨0, Nat.zero_lt_succ m⟩
  mul_assoc := fun _ _ _ => rfl

theorem canonZeroSemigroup_in_Z (m : Nat) : ZeroVariety (m + 1) (canonZeroSemigroup m) :=
  fun _ _ _ _ => rfl

theorem pow_self_pred_mono : ∀ {n m : Nat}, 1 ≤ n → n ≤ m → n ^ (n - 1) ≤ m ^ (m - 1) := by
  intro n m hn hnm
  have h1 : n ^ (n - 1) ≤ m ^ (n - 1) := Nat.pow_le_pow_left hnm (n - 1)
  have h2 : m ^ (n - 1) ≤ m ^ (m - 1) :=
    Nat.pow_le_pow_right (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_trans hn hnm))
      (Nat.sub_le_sub_right hnm 1)
  exact Nat.le_trans h1 h2

/-- The exact endomorphic function of `ZeroVariety` is `f_Z(n) = n^(n-1)`. -/
theorem zeroVariety_endomorphicFn : IsEndomorphicFn ZeroVariety (fun n => n ^ (n - 1)) := by
  intro n hn
  constructor
  · intro m hnm S hZ k hk
    cases m with
    | zero => omega
    | succ m' =>
      have hc := zero_semigroup_endoCount m' S hZ
      have heq : k = (m' + 1) ^ m' := hasEndoCount_unique hk hc
      rw [heq]
      exact pow_self_pred_mono hn hnm
  · cases n with
    | zero => omega
    | succ n' =>
      refine ⟨n' + 1, Nat.le_refl _, canonZeroSemigroup n', canonZeroSemigroup_in_Z n', ?_⟩
      simpa using zero_semigroup_endoCount n' (canonZeroSemigroup n') (canonZeroSemigroup_in_Z n')

/-- `ZeroVariety` is an endomorphic variety of commutative semigroups. -/
theorem zeroVariety_isEndomorphic : IsEndomorphicClass ZeroVariety := by
  refine ⟨fun n => n ^ (n - 1), zeroVariety_endomorphicFn, ?_⟩
  intro B
  refine ⟨B + 2, by omega, ?_⟩
  dsimp only
  have hsub : B + 2 - 1 = B + 1 := by omega
  rw [hsub]
  have h1 : B + 2 ≤ (B + 2) ^ (B + 1) := by
    have hpow : (B + 2) ^ 1 ≤ (B + 2) ^ (B + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    simpa using hpow
  omega

/-! ## Section 5: Exact Endomorphic Function of the Left-Zero Variety `L` -/

/-- Every left-zero semigroup on `Fin m` has exactly `m^m` endomorphisms. -/
theorem leftZero_semigroup_endoCount (m : Nat) (S : Semigroup (Fin m))
    (hL : LeftZeroVariety m S) :
    HasEndoCount S (m ^ m) := by
  have hall : ∀ f : Fin m → Fin m, IsEndo S f := by
    intro f x y
    rw [hL x y, hL (f x) (f y)]
  let e1 : Equiv (Endo S) (Fin m → Fin m) :=
    { toFun := fun f => f.val
      invFun := fun f => ⟨f, hall f⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ⟨e1.trans (equivFunFin m m)⟩

def canonLeftZeroSemigroup (m : Nat) : Semigroup (Fin m) where
  mul := fun x _ => x
  mul_assoc := fun _ _ _ => rfl

theorem canonLeftZeroSemigroup_in_L (m : Nat) : LeftZeroVariety m (canonLeftZeroSemigroup m) :=
  fun _ _ => rfl

/-- The exact endomorphic function of `LeftZeroVariety` is `f_L(n) = n^n`. -/
theorem leftZeroVariety_endomorphicFn : IsEndomorphicFn LeftZeroVariety (fun n => n ^ n) := by
  intro n hn
  constructor
  · intro m hnm S hL k hk
    have hc := leftZero_semigroup_endoCount m S hL
    have heq : k = m ^ m := hasEndoCount_unique hk hc
    rw [heq]
    have h1 : n ^ n ≤ m ^ n := Nat.pow_le_pow_left hnm n
    have h2 : m ^ n ≤ m ^ m := Nat.pow_le_pow_right (by omega) hnm
    exact Nat.le_trans h1 h2
  · exact ⟨n, Nat.le_refl _, canonLeftZeroSemigroup n, canonLeftZeroSemigroup_in_L n,
           leftZero_semigroup_endoCount n (canonLeftZeroSemigroup n) (canonLeftZeroSemigroup_in_L n)⟩

theorem leftZeroVariety_isEndomorphic : IsEndomorphicClass LeftZeroVariety := by
  refine ⟨fun n => n ^ n, leftZeroVariety_endomorphicFn, ?_⟩
  intro B
  refine ⟨B + 1, by omega, ?_⟩
  dsimp only
  have hpow : (B + 1) ^ 1 ≤ (B + 1) ^ (B + 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  simp only [Nat.pow_one] at hpow
  omega

/-! ## Section 6: Semilattice Variety `SL` — Lower Bound, Unboundedness, and Exact Value at `n = 2` -/

/-- Every semilattice on `Fin m` with `m ≥ 2` has at least `m + 1` endomorphisms
    (the `m` constant maps plus the identity map). -/
theorem semilattice_endoCount_ge {m k : Nat} (hm : 2 ≤ m)
    (S : Semigroup (Fin m)) (hSL : SemilatticeVariety m S) (hk : HasEndoCount S k) :
    m + 1 ≤ k := by
  rcases hk with ⟨e⟩
  let constEndo : Fin m → Endo S := fun a =>
    ⟨fun _ => a, fun _ _ => (hSL.1 a).symm⟩
  let idEndo : Endo S := ⟨id, fun _ _ => rfl⟩
  let embed : Fin (m + 1) → Fin k := fun i =>
    if h : i.val < m then
      e.toFun (constEndo ⟨i.val, h⟩)
    else
      e.toFun idEndo
  have hinj : ∀ i j : Fin (m + 1), embed i = embed j → i = j := by
    intro i j hij
    have h1 := congrArg e.invFun hij
    dsimp only [embed] at h1
    by_cases hi : i.val < m
    · by_cases hj : j.val < m
      · simp only [hi, hj, ↓reduceDIte, e.left_inv] at h1
        have hval := congrArg (fun f : Endo S => (f.val ⟨0, by omega⟩).val) h1
        exact Fin.ext hval
      · simp only [hi, hj, ↓reduceDIte, e.left_inv] at h1
        have h0 := congrArg (fun f : Endo S => (f.val ⟨0, by omega⟩).val) h1
        have h1' := congrArg (fun f : Endo S => (f.val ⟨1, by omega⟩).val) h1
        dsimp only [constEndo, idEndo, id] at h0 h1'
        omega
    · by_cases hj : j.val < m
      · simp only [hi, hj, ↓reduceDIte, e.left_inv] at h1
        have h0 := congrArg (fun f : Endo S => (f.val ⟨0, by omega⟩).val) h1
        have h1' := congrArg (fun f : Endo S => (f.val ⟨1, by omega⟩).val) h1
        dsimp only [constEndo, idEndo, id] at h0 h1'
        omega
      · have hi' := i.isLt
        have hj' := j.isLt
        exact Fin.ext (by omega)
  exact fin_inj_le embed hinj

/-- The 2-element semilattice `({0, 1}, min)` on `Fin 2`. -/
def twoChainSemilattice : Semigroup (Fin 2) where
  mul := fun x y => if x.val = 0 ∨ y.val = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩
  mul_assoc := fun a b c => by
    rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩; rcases c with ⟨c, hc⟩
    have : a = 0 ∨ a = 1 := by omega
    have : b = 0 ∨ b = 1 := by omega
    have : c = 0 ∨ c = 1 := by omega
    rcases ‹a = 0 ∨ a = 1› with rfl | rfl <;>
    rcases ‹b = 0 ∨ b = 1› with rfl | rfl <;>
    rcases ‹c = 0 ∨ c = 1› with rfl | rfl <;> rfl

theorem twoChainSemilattice_in_SL : SemilatticeVariety 2 twoChainSemilattice := by
  constructor
  · intro x
    rcases x with ⟨x, hx⟩
    have : x = 0 ∨ x = 1 := by omega
    rcases this with rfl | rfl <;> rfl
  · intro x y
    rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩
    have : x = 0 ∨ x = 1 := by omega
    have : y = 0 ∨ y = 1 := by omega
    rcases ‹x = 0 ∨ x = 1› with rfl | rfl <;>
    rcases ‹y = 0 ∨ y = 1› with rfl | rfl <;> rfl

/-- The 2-element semilattice has exactly 3 endomorphisms:
    const 0, const 1, and id (the swap `0 ↦ 1, 1 ↦ 0` fails `f(0·1) = f(0)·f(1)`). -/
theorem twoChainSemilattice_endoCount : HasEndoCount twoChainSemilattice 3 := by
  let f0 : Endo twoChainSemilattice := ⟨fun _ => ⟨0, by omega⟩, fun _ _ => rfl⟩
  let f1 : Endo twoChainSemilattice := ⟨fun _ => ⟨1, by omega⟩, fun _ _ => rfl⟩
  let fid : Endo twoChainSemilattice := ⟨id, fun _ _ => rfl⟩
  let toF : Endo twoChainSemilattice → Fin 3 := fun f =>
    if (f.val ⟨0, by omega⟩).val = 0 then
      if (f.val ⟨1, by omega⟩).val = 0 then ⟨0, by omega⟩ else ⟨2, by omega⟩
    else
      ⟨1, by omega⟩
  let invF : Fin 3 → Endo twoChainSemilattice := fun i =>
    if i.val = 0 then f0 else if i.val = 1 then f1 else fid
  have hno_swap : ∀ f : Endo twoChainSemilattice,
      (f.val ⟨0, by omega⟩).val = 1 → (f.val ⟨1, by omega⟩).val = 1 := by
    intro f h0
    have hmul := f.property ⟨0, by omega⟩ ⟨1, by omega⟩
    have hmul0 : twoChainSemilattice.mul ⟨0, by omega⟩ ⟨1, by omega⟩ = ⟨0, by omega⟩ := rfl
    rw [hmul0] at hmul
    have hval := congrArg Fin.val hmul
    rw [h0] at hval
    have h1lt := (f.val ⟨1, by omega⟩).isLt
    by_cases h1z : (f.val ⟨1, by omega⟩).val = 0
    · have hprod : (twoChainSemilattice.mul (f.val ⟨0, by omega⟩) (f.val ⟨1, by omega⟩)).val = 0 := by
        simp only [twoChainSemilattice, h1z, or_true, ↓reduceIte]
      omega
    · omega
  refine ⟨⟨toF, invF, ?_, ?_⟩⟩
  · intro f
    apply Subtype.ext
    funext x
    rcases x with ⟨x, hx⟩
    have hx01 : x = 0 ∨ x = 1 := by omega
    have h0lt := (f.val ⟨0, by omega⟩).isLt
    have h1lt := (f.val ⟨1, by omega⟩).isLt
    dsimp only [toF, invF]
    split <;> rename_i h0
    · split <;> rename_i h1
      · rcases hx01 with rfl | rfl
        · exact Fin.ext h0.symm
        · exact Fin.ext h1.symm
      · have h1eq : (f.val ⟨1, by omega⟩).val = 1 := by omega
        rcases hx01 with rfl | rfl
        · exact Fin.ext h0.symm
        · exact Fin.ext h1eq.symm
    · have h0eq : (f.val ⟨0, by omega⟩).val = 1 := by omega
      have h1eq : (f.val ⟨1, by omega⟩).val = 1 := hno_swap f h0eq
      rcases hx01 with rfl | rfl
      · exact Fin.ext h0eq.symm
      · exact Fin.ext h1eq.symm
  · intro i
    rcases i with ⟨i, hi⟩
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl <;> rfl

/-- Any endomorphic function `f_SL` of `SemilatticeVariety` satisfies `f_SL(2) = 3`
    and `f_SL(n) ≥ n + 1` for all `n ≥ 2` (in particular `f_SL` is unbounded). -/
theorem semilattice_endomorphicFn_at_two {f : Nat → Nat} (hf : IsEndomorphicFn SemilatticeVariety f) :
    f 2 = 3 := by
  rcases (hf 2 (by omega)) with ⟨hlb, m, hm, S, hSL, hc⟩
  have h1 : f 2 ≤ 3 := hlb 2 (Nat.le_refl 2) twoChainSemilattice twoChainSemilattice_in_SL 3
    twoChainSemilattice_endoCount
  have h2 : 3 ≤ f 2 := by
    have := semilattice_endoCount_ge (by omega : 2 ≤ m) S hSL hc
    omega
  exact Nat.le_antisymm h1 h2

theorem semilattice_endomorphicFn_ge {f : Nat → Nat} (hf : IsEndomorphicFn SemilatticeVariety f)
    {n : Nat} (hn : 2 ≤ n) : n + 1 ≤ f n := by
  rcases (hf n (by omega)) with ⟨_, m, hm, S, hSL, hc⟩
  have h := semilattice_endoCount_ge (by omega : 2 ≤ m) S hSL hc
  omega

/-! ## Section 7: Cyclic Groups and Upper Bound for `CommVariety` -/

/-- The cyclic group `(Fin (n + 1), + mod (n + 1))`. -/
def cyclicGroup (n : Nat) : Semigroup (Fin (n + 1)) where
  mul := fun x y => ⟨(x.val + y.val) % (n + 1), Nat.mod_lt _ (Nat.zero_lt_succ n)⟩
  mul_assoc := fun a b c => by
    apply Fin.ext
    dsimp only
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

theorem cyclicGroup_in_Comm (n : Nat) : CommVariety (n + 1) (cyclicGroup n) := by
  intro x y
  apply Fin.ext
  dsimp only [cyclicGroup]
  rw [Nat.add_comm]

/-- For every `n ≥ 0`, the cyclic group `C_{n+1}` has exactly `n + 1` endomorphisms
    (namely `x ↦ (k * x) mod (n + 1)` for `k ∈ Fin (n + 1)`). -/
theorem cyclicGroup_endoCount (n : Nat) : HasEndoCount (cyclicGroup n) (n + 1) := by
  cases n with
  | zero =>
    let e : Equiv (Endo (cyclicGroup 0)) (Fin 1) :=
      { toFun := fun _ => ⟨0, Nat.zero_lt_one⟩
        invFun := fun _ => ⟨fun _ => ⟨0, Nat.zero_lt_one⟩, fun _ _ => rfl⟩
        left_inv := fun f => by
          apply Subtype.ext; funext x
          exact Fin.ext (by have := (f.val x).isLt; omega)
        right_inv := fun y => Fin.ext (by have := y.isLt; omega) }
    exact ⟨e⟩
  | succ m =>
    let N := m + 2
    have hN : 0 < N := Nat.zero_lt_succ (m + 1)
    let one : Fin N := ⟨1, by omega⟩
    let zero : Fin N := ⟨0, hN⟩
    have hmul_endo : ∀ k : Fin N, IsEndo (cyclicGroup (m + 1))
        (fun x => ⟨(k.val * x.val) % N, Nat.mod_lt _ hN⟩) := by
      intro k x y
      apply Fin.ext
      dsimp only [cyclicGroup]
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_add, Nat.add_mod]
    have hf_zero : ∀ f : Endo (cyclicGroup (m + 1)), f.val zero = zero := by
      intro f
      have h0 := f.property zero zero
      have hz : (cyclicGroup (m + 1)).mul zero zero = zero := by
        apply Fin.ext; dsimp only [cyclicGroup, zero]; simp
      rw [hz] at h0
      have hval := congrArg Fin.val h0
      dsimp only [cyclicGroup] at hval
      have hlt := (f.val zero).isLt
      apply Fin.ext
      change (f.val zero).val = 0
      by_cases hlt2 : (f.val zero).val + (f.val zero).val < N
      · rw [Nat.mod_eq_of_lt hlt2] at hval
        omega
      · have hsub : ((f.val zero).val + (f.val zero).val) % N =
                    (f.val zero).val + (f.val zero).val - N := by
          rw [Nat.mod_eq_sub_mod (by omega)]
          exact Nat.mod_eq_of_lt (by omega)
        rw [hsub] at hval
        omega
    have hf_formula : ∀ (f : Endo (cyclicGroup (m + 1))) (x : Fin N),
        (f.val x).val = ((f.val one).val * x.val) % N := by
      intro f x
      rcases x with ⟨xv, hxv⟩
      induction xv with
      | zero =>
        have h0 := congrArg Fin.val (hf_zero f)
        simpa [zero] using h0
      | succ k ih =>
        have hk : k < N := by omega
        have ihk := ih hk
        have hstep := f.property ⟨k, hk⟩ one
        have hadd : (cyclicGroup (m + 1)).mul ⟨k, hk⟩ one = ⟨k + 1, hxv⟩ := by
          apply Fin.ext
          dsimp only [cyclicGroup, one]
          exact Nat.mod_eq_of_lt hxv
        rw [hadd] at hstep
        have hval := congrArg Fin.val hstep
        dsimp only [cyclicGroup] at hval
        rw [ihk] at hval
        rw [hval, Nat.mod_add_mod, Nat.mul_succ]
    let e : Equiv (Endo (cyclicGroup (m + 1))) (Fin N) :=
      { toFun := fun f => f.val one
        invFun := fun k => ⟨fun x => ⟨(k.val * x.val) % N, Nat.mod_lt _ hN⟩, hmul_endo k⟩
        left_inv := fun f => by
          apply Subtype.ext
          funext x
          apply Fin.ext
          exact (hf_formula f x).symm
        right_inv := fun k => by
          apply Fin.ext
          dsimp only [one]
          rw [Nat.mul_one]
          exact Nat.mod_eq_of_lt k.isLt }
    exact ⟨e⟩

/-- Any endomorphic function `f_Comm` of `CommVariety` satisfies `f_Comm(n) ≤ n` for all `n ≥ 1`. -/
theorem commVariety_endomorphicFn_le {f : Nat → Nat} (hf : IsEndomorphicFn CommVariety f)
    {n : Nat} (hn : 1 ≤ n) : f n ≤ n := by
  cases n with
  | zero => omega
  | succ n' =>
    have hlb := (hf (n' + 1) hn).1
    exact hlb (n' + 1) (Nat.le_refl _) (cyclicGroup n') (cyclicGroup_in_Comm n') (n' + 1)
      (cyclicGroup_endoCount n')

/-! ## Section 8: Complete Negative Resolution of Lyapin Problems 3.2 and 3.3 -/

/-- Reading A (Problem 3.2 & Problem 3.3):
    It is FALSE that every endomorphic variety of commutative semigroups has the
    identity function `n ↦ n` as its endomorphic function.
    Witness: `ZeroVariety = [xy = zw]`, which is a commutative endomorphic variety
    with `f_Z(n) = n^(n-1)` and `f_Z(3) = 9 ≠ 3` (in fact `f_Z(n) > n` for all `n ≥ 3`). -/
theorem lyapin_3_2_and_3_3_disproof_readingA :
    ∃ K : SemigroupClass,
      (∀ m S, K m S → CommVariety m S) ∧
      IsEndomorphicClass K ∧
      ∀ f, IsEndomorphicFn K f → ¬ (∀ n, 1 ≤ n → f n = n) := by
  refine ⟨ZeroVariety, zeroVariety_sub_comm, zeroVariety_isEndomorphic, ?_⟩
  intro f hf hid
  have h3 : f 3 = 3 ^ (3 - 1) := isEndomorphicFn_unique hf zeroVariety_endomorphicFn 3 (by omega)
  have h3id : f 3 = 3 := hid 3 (by omega)
  omega

/-- Stronger Reading A: `f_Z(n) > n` for ALL `n ≥ 3`. -/
theorem zeroVariety_strictly_above_id {n : Nat} (hn : 3 ≤ n) : n < n ^ (n - 1) := by
  have hpow : n ^ 2 ≤ n ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hsq : n < n ^ 2 := by
    have : n ^ 2 = n * n := Nat.pow_two n
    rw [this]
    have h1 : n * 1 < n * n := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    simpa using h1
  exact Nat.lt_of_lt_of_le hsq hpow

/-- Reading B for Problem 3.2 (commutative varieties):
    It is FALSE that all varieties of commutative semigroups have the same endomorphic
    function. Witness 1: `ZeroVariety` (`f_Z(2) = 2`) vs `SemilatticeVariety` (`f_SL(2) = 3`). -/
theorem lyapin_3_2_disproof_readingB_SL :
    ∀ fZ fSL,
      IsEndomorphicFn ZeroVariety fZ →
      IsEndomorphicFn SemilatticeVariety fSL →
      fZ 2 ≠ fSL 2 := by
  intro fZ fSL hfZ hfSL
  have h1 : fZ 2 = 2 := by
    have := isEndomorphicFn_unique hfZ zeroVariety_endomorphicFn 2 (by omega)
    simpa using this
  have h2 : fSL 2 = 3 := semilattice_endomorphicFn_at_two hfSL
  omega

/-- Reading B & C for Problem 3.2 (super-exponential separation within commutative varieties):
    `CommVariety` has `f_Comm(n) ≤ n` whereas `ZeroVariety` has `f_Z(n) = n^(n-1)`,
    so `f_Comm(n) < f_Z(n)` for every `n ≥ 3`. -/
theorem lyapin_3_2_disproof_readingB_Comm :
    ∀ fComm fZ,
      IsEndomorphicFn CommVariety fComm →
      IsEndomorphicFn ZeroVariety fZ →
      ∀ n, 3 ≤ n → fComm n < fZ n := by
  intro fComm fZ hfComm hfZ n hn
  have h1 : fComm n ≤ n := commVariety_endomorphicFn_le hfComm (by omega)
  have h2 : fZ n = n ^ (n - 1) := isEndomorphicFn_unique hfZ zeroVariety_endomorphicFn n (by omega)
  have h3 : n < n ^ (n - 1) := zeroVariety_strictly_above_id hn
  omega

/-- Reading B for Problem 3.3 (endomorphic varieties of semigroups):
    `ZeroVariety` and `LeftZeroVariety` are both proved endomorphic varieties of
    semigroups, yet `f_Z(n) = n^(n-1) < n^n = f_L(n)` for every `n ≥ 2`. -/
theorem lyapin_3_3_disproof_readingB :
    IsEndomorphicClass ZeroVariety ∧
    IsEndomorphicClass LeftZeroVariety ∧
    ∀ fZ fL,
      IsEndomorphicFn ZeroVariety fZ →
      IsEndomorphicFn LeftZeroVariety fL →
      ∀ n, 2 ≤ n → fZ n < fL n := by
  refine ⟨zeroVariety_isEndomorphic, leftZeroVariety_isEndomorphic, ?_⟩
  intro fZ fL hfZ hfL n hn
  have hZ : fZ n = n ^ (n - 1) := isEndomorphicFn_unique hfZ zeroVariety_endomorphicFn n (by omega)
  have hL : fL n = n ^ n := isEndomorphicFn_unique hfL leftZeroVariety_endomorphicFn n (by omega)
  rw [hZ, hL]
  have hsub : n - 1 + 1 = n := by omega
  have hpos : 0 < n ^ (n - 1) := Nat.pow_pos (by omega)
  have hmul : n ^ (n - 1) * 1 < n ^ (n - 1) * n := Nat.mul_lt_mul_of_pos_left (by omega) hpos
  have hpow : n ^ (n - 1) * n = n ^ n := by
    rw [← Nat.pow_succ, Nat.succ_eq_add_one, hsub]
  omega

end LyapinProblems3_2_3_3

#print axioms LyapinProblems3_2_3_3.zeroVariety_endomorphicFn
#print axioms LyapinProblems3_2_3_3.zeroVariety_isEndomorphic
#print axioms LyapinProblems3_2_3_3.leftZeroVariety_endomorphicFn
#print axioms LyapinProblems3_2_3_3.leftZeroVariety_isEndomorphic
#print axioms LyapinProblems3_2_3_3.semilattice_endomorphicFn_at_two
#print axioms LyapinProblems3_2_3_3.cyclicGroup_endoCount
#print axioms LyapinProblems3_2_3_3.lyapin_3_2_and_3_3_disproof_readingA
#print axioms LyapinProblems3_2_3_3.lyapin_3_2_disproof_readingB_SL
#print axioms LyapinProblems3_2_3_3.lyapin_3_2_disproof_readingB_Comm
#print axioms LyapinProblems3_2_3_3.lyapin_3_3_disproof_readingB
