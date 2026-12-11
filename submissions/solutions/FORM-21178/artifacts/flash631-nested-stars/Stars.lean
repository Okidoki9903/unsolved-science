import Std

/-! Cyclic development of ordered edges. For an undirected edge, include both
orientations in the base list. Repeated entries keep their multiplicities. -/

namespace Gion49

abbrev Point (q : Nat) := Option (Fin q)
abbrev Edge (q : Nat) := Point q × Point q

/-- The two directions at infinity are counted separately. -/
inductive Kind (q : Nat) where
  | finite (d : Fin q)
  | toInfinity
  | fromInfinity
  | fixedLoop
  deriving DecidableEq

variable {q : Nat}

def kind : Edge q → Kind q
  | (some a, some b) => .finite (b - a)
  | (some _, none) => .toInfinity
  | (none, some _) => .fromInfinity
  | (none, none) => .fixedLoop

def translate (e : Edge q) (s : Fin q) : Edge q :=
  (e.1.map (· + s), e.2.map (· + s))

/-- Each base entry contributes one translated edge for each residue. -/
def develop (base : List (Edge q)) : List (Edge q) :=
  base.flatMap fun e => (List.finRange q).map (translate e)

variable [NeZero q]

private def anchor : Edge q → Fin q
  | (some a, _) => a
  | (none, some b) => b
  | (none, none) => 0

private theorem shift_iff (a s x : Fin q) : a + s = x ↔ s = x - a := by
  grind

private theorem pair_iff (a b s x y : Fin q) :
    s = x - a ∧ s = y - b ↔ b - a = y - x ∧ s = x - a := by
  grind

private theorem translate_iff (e t : Edge q) (s : Fin q) (h : t.1 ≠ t.2) :
    translate e s = t ↔ kind e = kind t ∧ s = anchor t - anchor e := by
  rcases e with ⟨_ | a, _ | b⟩ <;> rcases t with ⟨_ | x, _ | y⟩ <;>
    simp_all [translate, kind, anchor, pair_iff, shift_iff]

private theorem count_orbit (e t : Edge q) (h : t.1 ≠ t.2) :
    ((List.finRange q).map (translate e)).count t = if kind e = kind t then 1 else 0 := by
  rw [List.count_eq_countP, List.countP_map]
  split
  next hk =>
    rw [← (List.nodup_finRange q).count_of_mem (List.mem_finRange (anchor t - anchor e)),
        List.count_eq_countP]
    apply List.countP_congr
    intro s _
    simp only [Function.comp_apply, beq_iff_eq, translate_iff e t s h, hk, true_and]
  next hk =>
    apply List.countP_eq_zero.mpr
    intro s _
    simp [translate_iff e t s h, hk]

/-- For any distinct endpoints, the multiplicity after development is exactly
the number of base entries with the target's difference or direction. -/
theorem count_develop (base : List (Edge q)) (t : Edge q) (h : t.1 ≠ t.2) :
    (develop base).count t = (base.map kind).count (kind t) := by
  induction base with
  | nil => simp [develop]
  | cons e es ih =>
    simp only [develop, List.flatMap_cons, List.count_append, count_orbit e t h,
      List.map_cons, List.count_cons, beq_iff_eq] at *
    rw [ih, Nat.add_comm]

theorem finite_coverage (base : List (Edge q)) (m : Nat)
    (hd : ∀ d : Fin q, d ≠ 0 → (base.map kind).count (.finite d) = m)
    (x y : Fin q) (h : x ≠ y) :
    (develop base).count (some x, some y) = m := by
  rw [count_develop base _ (by simpa using h)]
  exact hd (y - x) (by grind)

theorem coverage (base : List (Edge q)) (m : Nat)
    (hd : ∀ d : Fin q, d ≠ 0 → (base.map kind).count (.finite d) = m)
    (ht : (base.map kind).count .toInfinity = m)
    (hf : (base.map kind).count .fromInfinity = m)
    (x y : Point q) (h : x ≠ y) : (develop base).count (x, y) = m := by
  cases x <;> cases y
  · exact (h rfl).elim
  · rw [count_develop base _ h]
    exact hf
  · rw [count_develop base _ h]
    exact ht
  · exact finite_coverage base m hd _ _ (by simpa using h)

/-- A nested pair of stars. The small centre is a leaf of the larger star. -/
structure Row (α : Type) where
  small : α
  large : α
  r : α
  s : α
  t : α

def inner (w : Row (Point q)) : List (Edge q) :=
  [(w.small, w.r), (w.r, w.small), (w.small, w.s), (w.s, w.small),
   (w.small, w.t), (w.t, w.small)]

def outer (w : Row (Point q)) : List (Edge q) :=
  [(w.large, w.small), (w.small, w.large), (w.large, w.r), (w.r, w.large),
   (w.large, w.s), (w.s, w.large), (w.large, w.t), (w.t, w.large)]

def liftRow (w : Row (Fin q)) : Row (Point q) :=
  ⟨some w.small, some w.large, some w.r, some w.s, some w.t⟩

/-- The marked leaf h lies halfway from 0 to the large centre h + h. -/
structure Marked (q : Nat) where
  h : Fin q
  s : Fin q
  t : Fin q

def Marked.original (w : Marked q) : Row (Fin q) :=
  ⟨0, w.h + w.h, w.h, w.s, w.t⟩

def Marked.replace (w : Marked q) : Row (Point q) :=
  { liftRow w.original with r := none }

def before (a b c : Marked q) (rest : List (Row (Fin q))) :=
  (a.original :: b.original :: c.original :: rest).map liftRow

def after (a b c : Marked q) (rest : List (Row (Fin q))) : List (Row (Point q)) :=
  a.replace :: b.replace :: c.replace ::
  ⟨some 0, none, some a.h, some b.h, some c.h⟩ ::
  ⟨none, some 0, some (-a.h), some (-b.h), some (-c.h)⟩ :: rest.map liftRow

abbrev multiplicity (layer : Row (Point q) → List (Edge q))
    (rows : List (Row (Point q))) (k : Kind q) : Nat :=
  ((rows.flatMap layer).map kind).count k

def extra (m : Nat) (k : Kind q) : Nat :=
  m * ((if Kind.toInfinity = k then 1 else 0) + (if Kind.fromInfinity = k then 1 else 0))

variable (a b c : Marked q) (rest : List (Row (Fin q)))

theorem inner_change (k : Kind q) :
    multiplicity inner (after a b c rest) k =
      multiplicity inner (before a b c rest) k + extra 6 k := by
  simp only [multiplicity, after, before, Marked.replace, Marked.original, liftRow, extra,
    List.map_cons, List.flatMap_cons, List.map_append, List.count_append, inner,
    List.map_nil, List.count_cons, List.count_nil, beq_iff_eq, kind]
  omega

theorem outer_change (k : Kind q) :
    multiplicity outer (after a b c rest) k =
      multiplicity outer (before a b c rest) k + extra 8 k := by
  have left (x : Fin q) : x - (x + x) = -x - 0 := by grind
  have right (x : Fin q) : x + x - x = 0 - -x := by grind
  simp only [multiplicity, after, before, Marked.replace, Marked.original, liftRow, extra,
    List.map_cons, List.flatMap_cons, List.map_append, List.count_append, outer,
    List.map_nil, List.count_cons, List.count_nil, beq_iff_eq, kind, left, right]
  omega

omit [NeZero q] in
private theorem finite_rows (rows : List (Row (Fin q))) :
    multiplicity inner (rows.map liftRow) .toInfinity = 0 ∧
    multiplicity inner (rows.map liftRow) .fromInfinity = 0 ∧
    multiplicity outer (rows.map liftRow) .toInfinity = 0 ∧
    multiplicity outer (rows.map liftRow) .fromInfinity = 0 := by
  induction rows with
  | nil => simp [multiplicity]
  | cons w ws ih =>
    simpa [multiplicity, inner, outer, liftRow, kind, List.count_cons] using ih

/-- Three replacements and the two new rows preserve each finite difference.
The additional edges at infinity have the same indices as the finite pairs. -/
theorem extended_coverage
    (hi : ∀ d : Fin q, d ≠ 0 → multiplicity inner (before a b c rest) (.finite d) = 6)
    (ho : ∀ d : Fin q, d ≠ 0 → multiplicity outer (before a b c rest) (.finite d) = 8)
    (x y : Point q) (h : x ≠ y) :
    (develop ((after a b c rest).flatMap inner)).count (x, y) = 6 ∧
    (develop ((after a b c rest).flatMap outer)).count (x, y) = 8 := by
  obtain ⟨it, iff', ot, of'⟩ := finite_rows (a.original :: b.original :: c.original :: rest)
  simp only [List.map_cons] at it iff' ot of'
  constructor
  · refine coverage _ _ ?_ ?_ ?_ x y h
    · intro d hd
      simpa [extra, hi d hd] using inner_change a b c rest (.finite d)
    · simpa [extra, before, it] using inner_change a b c rest .toInfinity
    · simpa [extra, before, iff'] using inner_change a b c rest .fromInfinity
  · refine coverage _ _ ?_ ?_ ?_ x y h
    · intro d hd
      simpa [extra, ho d hd] using outer_change a b c rest (.finite d)
    · simpa [extra, before, ot] using outer_change a b c rest .toInfinity
    · simpa [extra, before, of'] using outer_change a b c rest .fromInfinity

end Gion49

/-! Signed differences in the two stars over an odd cyclic group. -/

namespace Gion49.Odd

variable {q : Nat}

def half (d : Fin q) : Fin q :=
  ⟨(d.val + (if d.val % 2 = 0 then 0 else q)) / 2, by split <;> omega⟩

private theorem double_val (x : Fin q) :
    (x + x).val = if x.val + x.val < q then x.val + x.val else x.val + x.val - q := by
  rw [Fin.val_add]
  split
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem double_half (odd : q % 2 = 1) (x : Fin q) : half x + half x = x := by
  apply Fin.ext
  rw [double_val]
  simp only [half]
  split <;> split <;> omega

theorem double_inj (odd : q % 2 = 1) (x y : Fin q) : x + x = y + y ↔ x = y := by
  refine ⟨fun h => Fin.ext ?_, fun h => h ▸ rfl⟩
  have hv := congrArg Fin.val h
  rw [double_val, double_val] at hv
  split at hv <;> split at hv <;> omega

variable [NeZero q]

def signed (z d : Fin q) : Nat :=
  (if d = z then 1 else 0) + (if -d = z then 1 else 0)

@[simp] theorem signed_neg (z d : Fin q) : signed z (-d) = signed z d := by
  unfold signed
  rw [show - -d = d by grind, Nat.add_comm]

theorem signed_double (odd : q % 2 = 1) (z d : Fin q) :
    signed (z + z) (d + d) = signed z d := by
  simp only [signed, show -(d + d) = -d + -d by grind, double_inj odd]

structure Row (q : Nat) where
  d : Fin q
  x : Fin q
  y : Fin q
  h : Fin q

def Row.Balanced (r : Row q) : Prop := r.x + r.y = r.d ∧ r.h + r.h = r.d

def Row.neg (r : Row q) : Row q := ⟨-r.d, -r.x, -r.y, -r.h⟩

def Row.pair (z : Fin q) (r : Row q) := signed z r.x + signed z r.y

def Row.inner (z : Fin q) (r : Row q) := r.pair z + signed z r.h

def Row.outer (z : Fin q) (r : Row q) :=
  signed z (-r.d) + signed z (r.x - r.d) + signed z (r.y - r.d) + signed z (r.h - r.d)

theorem outer_eq (r : Row q) (b : r.Balanced) (z : Fin q) :
    r.outer z = signed z r.d + r.inner z := by
  obtain ⟨hx, hh⟩ := b
  have a : r.x - r.d = -r.y := by grind
  have c : r.y - r.d = -r.x := by grind
  have e : r.h - r.d = -r.h := by grind
  simp only [Row.outer, Row.inner, Row.pair, a, c, e, signed_neg]
  omega

def count (l : List α) (f : α → Nat) := (l.map f).sum

def Reps (ds : List (Fin q)) : Prop :=
  ∀ z : Fin q, z ≠ 0 → count ds (signed z) = 1

private theorem signed_count (ds : List (Fin q)) (z : Fin q) :
    count ds (signed z) = ds.count z + ds.count (-z) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have e : -d = z ↔ d = -z := by grind
    simp only [count, List.map_cons, List.sum_cons, List.count_cons, beq_iff_eq, signed,
      e] at *
    omega

theorem Reps.perm {a b : List (Fin q)} (h : Reps a) (p : a.Perm b) : Reps b := by
  intro z nz
  rw [signed_count, ← p.count_eq, ← p.count_eq, ← signed_count]
  exact h z nz

/-- The usual list 1, …, (q−1)/2. -/
def initial (q : Nat) := (List.finRange q).filter fun d => 0 < d.val && d.val ≤ q / 2

theorem initial_reps (odd : q % 2 = 1) : Reps (initial q) := by
  intro z nz
  rw [signed_count]
  have nd : (initial q).Nodup := (List.nodup_finRange q).filter _
  have mem (x : Fin q) : x ∈ initial q ↔ 0 < x.val ∧ x.val ≤ q / 2 := by
    simp [initial, List.mem_finRange]
  have neg : (-z).val = q - z.val := by simp [Fin.val_neg, nz]
  have pos : 0 < z.val := Nat.pos_of_ne_zero (fun e => nz (Fin.ext e))
  by_cases h : z.val ≤ q / 2
  · rw [nd.count_of_mem ((mem z).mpr ⟨pos, h⟩),
        List.count_eq_zero_of_not_mem (show -z ∉ initial q by rw [mem]; omega)]
  · rw [nd.count_of_mem ((mem (-z)).mpr (by omega)),
        List.count_eq_zero_of_not_mem (show z ∉ initial q by rw [mem]; omega)]

def Ready (rs : List (Row q)) : Prop :=
  (∀ r ∈ rs, r.Balanced) ∧ Reps (rs.map Row.d) ∧
    ∀ z : Fin q, z ≠ 0 → count rs (Row.pair z) = 2

theorem halves (odd : q % 2 = 1) (rs : List (Row q)) (b : Ready rs)
    (z : Fin q) (nz : z ≠ 0) : count rs (fun r => signed z r.h) = 1 := by
  have nz₂ : z + z ≠ 0 := by
    simpa using (mt (double_inj odd z 0).mp nz)
  rw [← b.2.1 _ nz₂]
  unfold count
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro r hr
  change signed z r.h = signed (z + z) r.d
  rw [← (b.1 r hr).2, signed_double odd]

private theorem count_add (l : List α) (f g : α → Nat) :
    count l (fun r => f r + g r) = count l f + count l g := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [count, List.map_cons, List.sum_cons] at *
    omega

theorem coverage (odd : q % 2 = 1) (rs : List (Row q)) (b : Ready rs)
    (z : Fin q) (nz : z ≠ 0) :
    count rs (Row.inner z) = 3 ∧ count rs (Row.outer z) = 4 := by
  have hi : count rs (Row.inner z) = 3 := by
    unfold Row.inner
    rw [count_add, b.2.2 z nz, halves odd rs b z nz]
  refine ⟨hi, ?_⟩
  have he : rs.map (Row.outer z) = rs.map (fun r => signed z r.d + r.inner z) :=
    List.map_congr_left fun r hr => outer_eq r (b.1 r hr) z
  have hd := b.2.1 z nz
  simp only [count, List.map_map, Function.comp_def] at hd
  unfold count
  rw [he]
  change count rs (fun r => signed z r.d + r.inner z) = 4
  rw [count_add, hi]
  unfold count
  rw [hd]

theorem doubled_coverage (odd : q % 2 = 1) (rs : List (Row q)) (b : Ready rs)
    (z : Fin q) (nz : z ≠ 0) :
    let full := rs ++ rs.map Row.neg
    count full (Row.inner z) = 6 ∧ count full (Row.outer z) = 8 := by
  obtain ⟨hi, ho⟩ := coverage odd rs b z nz
  have ni : Row.inner z ∘ Row.neg = Row.inner z := by
    funext r
    simp [Row.neg, Row.inner, Row.pair]
  have no : Row.outer z ∘ Row.neg = Row.outer z := by
    funext r
    have h (x : Fin q) : -x - -r.d = -(x - r.d) := by grind
    simp [Row.neg, Row.outer, h]
  simp only [count, List.map_append, List.sum_append_nat, List.map_map, ni, no] at *
  omega

/-- Ordinary rows have common leaves -d, 2d and d/2. -/
def ordinary (d : Fin q) : Row q := ⟨d, -d, d + d, half d⟩

theorem ordinary_ready (odd : q % 2 = 1) (ds : List (Fin q)) (reps : Reps ds) :
    Ready (ds.map ordinary) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp hr
    exact ⟨show -d + (d + d) = d by grind, double_half odd d⟩
  · simpa [List.map_map, Function.comp_def, ordinary] using reps
  · intro z nz
    have hn : half z ≠ 0 := by
      intro h
      apply nz
      rw [← double_half odd z, h, Fin.add_zero]
    have hs (d : Fin q) : signed z (d + d) = signed (half z) d := by
      simpa only [double_half odd] using signed_double odd (half z) d
    have ht := count_add ds (signed z) (signed (half z))
    rw [reps _ nz, reps _ hn] at ht
    simpa only [count, List.map_map, Function.comp_def, Row.pair, ordinary, hs,
      signed_neg] using ht

/-- A local change that preserves pair counts may replace any prefix of ordinary rows. -/
theorem trade_ready (odd : q % 2 = 1) (rs : List (Row q))
    (bal : ∀ r ∈ rs, r.Balanced)
    (same : ∀ z, count rs (Row.pair z) = count ((rs.map Row.d).map ordinary) (Row.pair z))
    (rest : List (Fin q)) (reps : Reps (rs.map Row.d ++ rest)) :
    Ready (rs ++ rest.map ordinary) := by
  have b := ordinary_ready odd _ reps
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    rcases List.mem_append.mp hr with h | h
    · exact bal r h
    · apply b.1
      rw [List.map_append]
      exact List.mem_append.mpr (.inr h)
  · simpa [List.map_append, List.map_map, Function.comp_def, ordinary] using reps
  · intro z nz
    have c := same z
    have p := b.2.2 z nz
    simp only [count, List.map_append, List.sum_append_nat] at c p ⊢
    rw [c, p]

/-- The three-row change also works at any scale a when 3t = 0. -/
def three (a t : Fin q) : List (Row q) :=
  [⟨a, -t, t+a, half a⟩, ⟨t, a+a, t-(a+a), half t⟩, ⟨t+a, t, a, half (t+a)⟩]

theorem three_count (a t z : Fin q) (ht : t + t + t = 0) :
    count (three a t) (Row.pair z) =
      count ([a, t, t+a].map ordinary) (Row.pair z) := by
  have e : t + t = -t := by grind
  have f : t+a + (t+a) = -(t-(a+a)) := by grind
  simp only [three, count, ordinary, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Row.pair, signed_neg, e, f]
  omega

theorem three_ready (odd : q % 2 = 1) (a t : Fin q) (ht : t + t + t = 0)
    (rest : List (Fin q)) (reps : Reps (a :: t :: (t+a) :: rest)) :
    Ready (three a t ++ rest.map ordinary) := by
  apply trade_ready odd _ _ (fun z => three_count a t z ht) rest reps
  intro r h
  simp only [three, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> simp only [Row.Balanced, double_half odd] <;> grind

/-- The six-row change at any scale a when 5t = 0. -/
def five (a t : Fin q) : List (Row q) :=
  [⟨a, t, a-t, half a⟩,
   ⟨t-a, t+t, -t-a, half (t-a)⟩,
   ⟨t+t+a, t+t, a, half (t+t+a)⟩,
   ⟨t+a, -t, t+t+a, half (t+a)⟩,
   ⟨t+t, -(a+a), t+t+(a+a), half (t+t)⟩,
   ⟨t, t+t-(a+a), a+a-t, half t⟩]

theorem five_count (a t z : Fin q) (ht : t+t+t+t+t = 0) :
    count (five a t) (Row.pair z) =
      count ([a, t-a, t+t+a, t+a, t+t, t].map ordinary) (Row.pair z) := by
  have e₁ : a-t = -(t-a) := by grind
  have e₂ : -t-a = -(t+a) := by grind
  have e₃ : t-a + (t-a) = t+t-(a+a) := by grind
  have e₄ : t+t+a + (t+t+a) = a+a-t := by grind
  have e₅ : t+a + (t+a) = t+t+(a+a) := by grind
  have e₆ : t+t + (t+t) = -t := by grind
  simp only [five, count, ordinary, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Row.pair, signed_neg, e₁, e₂, e₃, e₄, e₅, e₆]
  omega

theorem five_ready (odd : q % 2 = 1) (a t : Fin q) (ht : t+t+t+t+t = 0)
    (rest : List (Fin q)) (reps : Reps ([a, t-a, t+t+a, t+a, t+t, t] ++ rest)) :
    Ready (five a t ++ rest.map ordinary) := by
  apply trade_ready odd _ _ (fun z => five_count a t z ht) rest reps
  intro r h
  simp only [five, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Row.Balanced, double_half odd] <;> grind

end Gion49.Odd

namespace Gion49.Odd

variable {q : Nat} [NeZero q]

/-- Both centres and the three common leaves are distinct. -/
def Row.Valid (r : Row q) : Prop := [0, r.d, r.h, r.x, r.y].Nodup

theorem Row.neg_valid {r : Row q} (h : r.Valid) : r.neg.Valid := by
  simp [Row.Valid, Row.neg] at h ⊢
  grind

private theorem valid_of_balanced {r : Row q} (b : r.Balanced)
    (hd : r.d ≠ 0) (hx : r.x ≠ 0) (hy : r.y ≠ 0) (hxy : r.x ≠ r.y) : r.Valid := by
  obtain ⟨_, _⟩ := b
  simp [Row.Valid]
  grind

omit [NeZero q] in
private theorem mem_initial_iff (d : Fin q) (odd : q % 2 = 1) :
    d ∈ initial q ↔ 0 < d.val ∧ 2 * d.val < q := by
  simp [initial, List.mem_finRange]
  omega

/-- Among the representatives only q/3 could have -d = 2d. -/
private theorem ordinary_valid (d : Fin q) (odd : q % 2 = 1) (hd : d ∈ initial q)
    (safe : 3 * d.val ≠ q) : (ordinary d).Valid := by
  obtain ⟨hp, hb⟩ := (mem_initial_iff d odd).mp hd
  have hz := Fin.val_zero q
  have nz : d ≠ 0 := by omega
  have hn : (-d).val = q - d.val := by simp [Fin.val_neg, nz]
  have hv : (d + d).val = d.val + d.val := by rw [double_val, ite_eq_left (by omega)]
  apply valid_of_balanced (r := ordinary d)
  · exact ⟨show -d + (d + d) = d by grind, double_half odd d⟩
  all_goals simp only [ordinary]; omega

private theorem three_valid (a t : Fin q) (ha : a.val = 1) (ht : 3 * t.val = q)
    (size : 5 ≤ q) (odd : q % 2 = 1) (r : Row q) (hr : r ∈ three a t)
    (b : r.Balanced) : r.Valid := by
  have hz := Fin.val_zero q
  have hn : (-t).val = q - t.val := by rw [Fin.val_neg, ite_eq_right (by omega)]
  have hs : (t + a).val = t.val + 1 := by
    rw [Fin.val_add, ha, Nat.mod_eq_of_lt (by omega)]
  have hd : (a + a).val = 2 := by rw [double_val, ite_eq_left (by omega), ha]
  have hm : (t - (a + a)).val = t.val - 2 := by
    rw [Fin.val_sub, hd, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  simp only [three, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl <;> apply valid_of_balanced b <;> dsimp <;> omega

omit [NeZero q] in
private theorem front_three (a t : Fin q) (ha : a.val = 1) (ht : 3 * t.val = q)
    (size : 5 ≤ q) (odd : q % 2 = 1) :
    ∃ rest, (initial q).Perm (a :: t :: (t+a) :: rest) := by
  have hs : (t + a).val = t.val + 1 := by
    rw [Fin.val_add, ha, Nat.mod_eq_of_lt (by omega)]
  have p := List.perm_cons_erase (show a ∈ initial q by rw [mem_initial_iff a odd]; omega)
  have u : t ∈ (initial q).erase a := by
    rw [List.mem_erase_of_ne (show t ≠ a by omega), mem_initial_iff t odd]
    omega
  have v : t+a ∈ ((initial q).erase a).erase t := by
    rw [List.mem_erase_of_ne (show t+a ≠ t by omega),
      List.mem_erase_of_ne (show t+a ≠ a by omega), mem_initial_iff _ odd]
    omega
  exact ⟨_, p.trans (.cons a ((List.perm_cons_erase u).trans (.cons t
    (List.perm_cons_erase v))))⟩

/-- Valid half-system for every odd order at least five. Blocks may repeat. -/
theorem exists_ready (odd : q % 2 = 1) (size : 5 ≤ q) :
    ∃ rs : List (Row q), Ready rs ∧ (∀ r ∈ rs, r.Valid) ∧
      ∀ d : Fin q, 0 < d.val → 2 * d.val < q → d ∈ rs.map Row.d := by
  by_cases div3 : q % 3 = 0
  · let a : Fin q := ⟨1, by omega⟩
    let t : Fin q := ⟨q / 3, by omega⟩
    have ht : 3 * t.val = q := by dsimp [t]; omega
    have h3 : t + t + t = 0 := by
      apply Fin.ext
      rw [Fin.val_add, double_val, ite_eq_left (by omega),
        show t.val + t.val + t.val = q by omega, Nat.mod_self, Fin.val_zero]
    obtain ⟨rest, p⟩ := front_three a t rfl ht size odd
    have b := three_ready odd a t h3 rest ((initial_reps odd).perm p)
    refine ⟨_, b, ?_, ?_⟩
    · intro r hr
      have bal := b.1 r hr
      rcases List.mem_append.mp hr with hm | hm
      · exact three_valid a t rfl ht size odd r hm bal
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hm
      have nd := p.nodup_iff.mp ((List.nodup_finRange q).filter _)
      have nt : t ∉ rest := fun h => (List.nodup_cons.mp
        (List.nodup_cons.mp nd).2).1 (List.mem_cons_of_mem _ h)
      have ne : d ≠ t := fun e => nt (e ▸ hd)
      exact ordinary_valid d odd (p.mem_iff.mpr (by simp [hd])) (by omega)
    · intro d hp hb
      have hd := p.mem_iff.mp ((mem_initial_iff d odd).mpr ⟨hp, hb⟩)
      simpa [three, List.map_map, Function.comp_def, ordinary] using hd
  · refine ⟨_, ordinary_ready odd _ (initial_reps odd), ?_, ?_⟩
    · intro r hr
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hr
      exact ordinary_valid d odd hd (by omega)
    · intro d hp hb
      simpa [List.map_map, Function.comp_def, ordinary] using
        (mem_initial_iff d odd).mpr ⟨hp, hb⟩

end Gion49.Odd

/-! From signed difference counts to valid nested base rows. -/

namespace Gion49

def Valid {α : Type} (w : Row α) : Prop :=
  [w.small, w.large, w.r, w.s, w.t].Nodup

variable {q : Nat} [NeZero q]

def toRow (r : Odd.Row q) : Row (Fin q) := ⟨0, r.d, r.h, r.x, r.y⟩

private theorem inner_link (rs : List (Odd.Row q)) (z : Fin q) :
    multiplicity inner ((rs.map toRow).map liftRow) (.finite z) =
      Odd.count rs (Odd.Row.inner z) := by
  have sub (x : Fin q) : x - 0 = x := by grind
  have neg (x : Fin q) : 0 - x = -x := by grind
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [multiplicity, List.map_cons, List.flatMap_cons, List.map_append,
      List.count_append, inner, liftRow, toRow, List.map_nil, List.count_cons, List.count_nil,
      beq_iff_eq, kind, Kind.finite.injEq, sub, neg, Odd.count, List.sum_cons,
      Odd.Row.inner, Odd.Row.pair, Odd.signed] at *
    omega

private theorem outer_link (rs : List (Odd.Row q)) (z : Fin q) :
    multiplicity outer ((rs.map toRow).map liftRow) (.finite z) =
      Odd.count rs (Odd.Row.outer z) := by
  have neg (x : Fin q) : 0 - x = -x := by grind
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have rev (x : Fin q) : r.d - x = -(x - r.d) := by grind
    simp only [multiplicity, List.map_cons, List.flatMap_cons, List.map_append,
      List.count_append, outer, liftRow, toRow, List.map_nil, List.count_cons, List.count_nil,
      beq_iff_eq, kind, Kind.finite.injEq, rev, neg, Odd.count, List.sum_cons,
      Odd.Row.outer, Odd.signed] at *
    omega

private theorem valid_neg (r : Odd.Row q) (v : Valid (toRow r)) :
    Valid (toRow r.neg) := by
  have eq (x y : Fin q) : -x = -y ↔ x = y := by grind
  have zero (x : Fin q) : 0 = -x ↔ 0 = x := by grind
  simpa [Valid, toRow, Odd.Row.neg, eq, zero] using v

private theorem valid_double (rs : List (Odd.Row q))
    (valid : ∀ r ∈ rs, [0, r.d, r.h, r.x, r.y].Nodup) :
    ∀ r ∈ rs ++ rs.map Odd.Row.neg, Valid (toRow r) := by
  intro r hr
  rcases List.mem_append.mp hr with h | h
  · exact valid r h
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h
    exact valid_neg s (valid s hs)

private theorem finite_base (rs : List (Odd.Row q)) (m n : Nat)
    (valid : ∀ r ∈ rs, Valid (toRow r))
    (counts : ∀ z : Fin q, z ≠ 0 →
      Odd.count rs (Odd.Row.inner z) = m ∧ Odd.count rs (Odd.Row.outer z) = n) :
    ∃ base : List (Row (Fin q)), (∀ w ∈ base, Valid w) ∧
      ∀ x y : Fin q, x ≠ y →
        (develop ((base.map liftRow).flatMap inner)).count (some x, some y) = m ∧
        (develop ((base.map liftRow).flatMap outer)).count (some x, some y) = n := by
  refine ⟨rs.map toRow, ?_, fun x y h => ⟨?_, ?_⟩⟩
  · intro w hw
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hw
    exact valid r hr
  · exact finite_coverage _ _ (fun z hz => (inner_link rs z).trans (counts z hz).1) x y h
  · exact finite_coverage _ _ (fun z hz => (outer_link rs z).trans (counts z hz).2) x y h

theorem odd_base (odd : q % 2 = 1) (rs : List (Odd.Row q)) (ready : Odd.Ready rs)
    (valid : ∀ r ∈ rs, [0, r.d, r.h, r.x, r.y].Nodup) :
    ∃ base : List (Row (Fin q)), (∀ w ∈ base, Valid w) ∧
      ∀ x y : Fin q, x ≠ y →
        (develop ((base.map liftRow).flatMap inner)).count (some x, some y) = 3 ∧
        (develop ((base.map liftRow).flatMap outer)).count (some x, some y) = 4 :=
  finite_base rs 3 4 valid (Odd.coverage odd rs ready)

theorem odd_double_base (odd : q % 2 = 1) (rs : List (Odd.Row q)) (ready : Odd.Ready rs)
    (valid : ∀ r ∈ rs, [0, r.d, r.h, r.x, r.y].Nodup) :
    ∃ base : List (Row (Fin q)), (∀ w ∈ base, Valid w) ∧
      ∀ x y : Fin q, x ≠ y →
        (develop ((base.map liftRow).flatMap inner)).count (some x, some y) = 6 ∧
        (develop ((base.map liftRow).flatMap outer)).count (some x, some y) = 8 :=
  finite_base _ 6 8 (valid_double rs valid) (Odd.doubled_coverage odd rs ready)

private theorem bring_forward {α : Type} {l : List α} {a b c : α}
    (ha : a ∈ l) (hb : b ∈ l) (hc : c ∈ l)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ∃ tail, l.Perm (a :: b :: c :: tail) := by
  classical
  have p := List.perm_cons_erase ha
  have pb := List.perm_cons_erase ((List.mem_cons.mp (p.mem_iff.mp hb)).resolve_left (Ne.symm ab))
  have mc := (List.mem_cons.mp (p.mem_iff.mp hc)).resolve_left (Ne.symm ac)
  have pc := List.perm_cons_erase ((List.mem_cons.mp (pb.mem_iff.mp mc)).resolve_left (Ne.symm bc))
  exact ⟨_, p.trans ((pb.trans (pc.cons b)).cons a)⟩

private def mark (r : Odd.Row q) : Marked q := ⟨r.h, r.x, r.y⟩

private theorem original_eq (r : Odd.Row q) (b : r.Balanced) :
    (mark r).original = toRow r := by
  simp [mark, Marked.original, toRow, b.2]

private theorem replacement_valid (r : Odd.Row q) (b : r.Balanced)
    (v : Valid (toRow r)) : Valid (mark r).replace := by
  rw [Marked.replace, original_eq r b]
  simp [Valid, liftRow, toRow] at v ⊢
  grind

private theorem after_valid (a b c : Odd.Row q) (tail : List (Odd.Row q))
    (ba : a.Balanced) (bb : b.Balanced) (bc : c.Balanced)
    (va : Valid (toRow a)) (vb : Valid (toRow b)) (vc : Valid (toRow c))
    (ab : a.d ≠ b.d) (ac : a.d ≠ c.d) (bc' : b.d ≠ c.d)
    (vt : ∀ r ∈ tail, Valid (toRow r)) :
    ∀ w ∈ after (mark a) (mark b) (mark c) (tail.map toRow), Valid w := by
  have diff (r s : Odd.Row q) (br : r.Balanced) (bs : s.Balanced)
      (ne : r.d ≠ s.d) : r.h ≠ s.h := by
    intro eq
    exact ne (by rw [← br.2, ← bs.2, eq])
  have nonzero (r : Odd.Row q) (v : Valid (toRow r)) : 0 ≠ r.h := by
    simp [Valid, toRow] at v
    grind
  have unique : [0, a.h, b.h, c.h].Nodup := by
    simp [nonzero a va, nonzero b vb, nonzero c vc, diff a b ba bb ab,
      diff a c ba bc ac, diff b c bb bc bc']
  intro w hw
  simp only [after, List.mem_cons] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | hw
  · exact replacement_valid a ba va
  · exact replacement_valid b bb vb
  · exact replacement_valid c bc vc
  · simpa [Valid, mark] using unique
  · have eq (x y : Fin q) : -x = -y ↔ x = y := by grind
    have zero (x : Fin q) : 0 = -x ↔ 0 = x := by grind
    simpa [Valid, mark, eq, zero] using unique
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hw
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hz
    simpa [Valid, liftRow] using vt r hr

private theorem balanced_neg (r : Odd.Row q) (b : r.Balanced) : r.neg.Balanced := by
  obtain ⟨hx, hh⟩ := b
  simp only [Odd.Row.Balanced, Odd.Row.neg]
  grind

/-- Mark the rows of large centres 1, 2 and −1. Their three half-points
are distinct, so the two rows with a centre at infinity are valid as well. -/
theorem even_base (odd : q % 2 = 1) (rs : List (Odd.Row q)) (ready : Odd.Ready rs)
    (valid : ∀ r ∈ rs, [0, r.d, r.h, r.x, r.y].Nodup)
    (size : 5 ≤ q) (has : ∀ d : Fin q, 0 < d.val → 2 * d.val < q → d ∈ rs.map Odd.Row.d) :
    ∃ base : List (Row (Point q)), (∀ w ∈ base, Valid w) ∧
      ∀ x y : Point q, x ≠ y →
        (develop (base.flatMap inner)).count (x, y) = 6 ∧
        (develop (base.flatMap outer)).count (x, y) = 8 := by
  have get (i : Nat) (hi : 0 < i) (hu : i ≤ 2) : ∃ r ∈ rs, r.d.val = i := by
    obtain ⟨r, hr, he⟩ := List.mem_map.mp (has ⟨i, by omega⟩ hi (by dsimp; omega))
    exact ⟨r, hr, congrArg Fin.val he⟩
  obtain ⟨a, ha, da⟩ := get 1 (by decide) (by decide)
  obtain ⟨b, hb, db⟩ := get 2 (by decide) (by decide)
  let c := a.neg
  have dc : c.d.val = q - 1 := by
    have nz : a.d ≠ 0 := by
      intro e
      simp [e] at da
    change (-a.d).val = q - 1
    simp [Fin.val_neg, nz, da]
  have ab : a.d ≠ b.d := by omega
  have ac : a.d ≠ c.d := by omega
  have bc : b.d ≠ c.d := by omega
  let full := rs ++ rs.map Odd.Row.neg
  have mem (r : Odd.Row q) (h : r ∈ rs) : r ∈ full := List.mem_append.mpr (.inl h)
  have hc : c ∈ full := List.mem_append.mpr (.inr (List.mem_map.mpr ⟨a, ha, rfl⟩))
  obtain ⟨tail, perm⟩ := bring_forward (mem a ha) (mem b hb) hc
    (fun e => ab (congrArg Odd.Row.d e)) (fun e => ac (congrArg Odd.Row.d e))
    (fun e => bc (congrArg Odd.Row.d e))
  have vt (r : Odd.Row q) (hr : r ∈ tail) : Valid (toRow r) :=
    valid_double rs valid r (perm.mem_iff.mpr (by simp [hr]))
  have ba := ready.1 a ha
  have bb := ready.1 b hb
  have bc₀ := balanced_neg a ba
  refine ⟨_, after_valid a b c tail ba bb bc₀ (valid a ha) (valid b hb) (valid_neg a (valid a ha))
    ab ac bc vt, extended_coverage _ _ _ _ ?_ ?_⟩
  · intro z hz
    have h := (Odd.doubled_coverage odd rs ready z hz).1
    have eq := (perm.map (Odd.Row.inner z)).sum_nat
    have link := (inner_link (a :: b :: c :: tail) z).trans (eq.symm.trans h)
    simpa only [before, original_eq a ba, original_eq b bb, original_eq c bc₀,
      List.map_cons] using link
  · intro z hz
    have h := (Odd.doubled_coverage odd rs ready z hz).2
    have eq := (perm.map (Odd.Row.outer z)).sum_nat
    have link := (outer_link (a :: b :: c :: tail) z).trans (eq.symm.trans h)
    simpa only [before, original_eq a ba, original_eq b bb, original_eq c bc₀,
      List.map_cons] using link

end Gion49

namespace Gion49

variable {q : Nat}

/-- One shared list of rows. The index in the list pairs the two block occurrences.
The point at infinity is disabled for the odd-order construction. -/
def Nested (active : Point q → Prop) (h : Nat) (rows : List (Row (Point q))) : Prop :=
  (∀ w ∈ rows, Valid w ∧ ∀ p ∈ [w.small, w.large, w.r, w.s, w.t], active p) ∧
    ∀ x y, active x → active y → x ≠ y →
      (rows.flatMap inner).count (x, y) = 3*h ∧
      (rows.flatMap outer).count (x, y) = 4*h

def shift (s : Fin q) (x : Point q) := x.map (· + s)

def move (w : Row (Point q)) (s : Fin q) : Row (Point q) :=
  ⟨shift s w.small, shift s w.large, shift s w.r, shift s w.s, shift s w.t⟩

def expand (base : List (Row (Point q))) :=
  base.flatMap fun w => (List.finRange q).map (move w)

private theorem shift_inj (s : Fin q) (x y : Point q) (e : shift s x = shift s y) :
    x = y := by
  haveI : NeZero q := ⟨by have := s.isLt; omega⟩
  cases x <;> cases y <;> simp_all [shift] <;> grind

private theorem valid_move (w : Row (Point q)) (hw : Valid w) (s : Fin q) :
    Valid (move w s) := by
  change ([w.small, w.large, w.r, w.s, w.t].map (shift s)).Nodup
  apply List.pairwise_map.mpr
  exact List.Pairwise.imp (fun ne eq => ne (shift_inj s _ _ eq)) hw

private theorem swap_count (es : List (Edge q)) (shifts : List (Fin q)) (a : Edge q) :
    (shifts.flatMap (fun s => es.map (fun e => translate e s))).count a =
    (es.flatMap (fun e => shifts.map (translate e))).count a := by
  induction es with
  | nil => induction shifts <;> simp_all
  | cons e es ih =>
    rw [List.flatMap_cons, List.count_append, ← ih]
    clear ih
    induction shifts with
    | nil => simp
    | cons s ss ih =>
      simp only [List.flatMap_cons, List.map_cons, List.count_append, List.count_cons] at *
      omega

private theorem expanded_count (base : List (Row (Point q)))
    (layer : Row (Point q) → List (Edge q))
    (commute : ∀ w s, layer (move w s) = (layer w).map (fun e => translate e s))
    (a : Edge q) :
    ((expand base).flatMap layer).count a = (develop (base.flatMap layer)).count a := by
  induction base with
  | nil => simp [expand, develop]
  | cons w ws ih =>
    unfold expand develop at *
    simp only [List.flatMap_cons, List.flatMap_append, List.count_append] at *
    rw [ih, List.flatMap_map]
    simp only [commute, swap_count]

theorem nested_expand (active : Point q → Prop) (h : Nat) (base : List (Row (Point q)))
    (closed : ∀ s p, active p → active (shift s p))
    (valid : ∀ w ∈ base, Valid w ∧ ∀ p ∈ [w.small, w.large, w.r, w.s, w.t], active p)
    (counts : ∀ x y, active x → active y → x ≠ y →
      (develop (base.flatMap inner)).count (x, y) = 3*h ∧
      (develop (base.flatMap outer)).count (x, y) = 4*h) :
    Nested active h (expand base) := by
  constructor
  · intro w hw
    obtain ⟨r, hr, h⟩ := List.mem_flatMap.mp hw
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp h
    refine ⟨valid_move r (valid r hr).1 s, ?_⟩
    intro p hp
    change p ∈ [r.small, r.large, r.r, r.s, r.t].map (shift s) at hp
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hp
    exact closed _ _ ((valid r hr).2 z hz)
  · intro x y hx hy ne
    rw [expanded_count base inner (fun _ _ => rfl),
        expanded_count base outer (fun _ _ => rfl)]
    exact counts x y hx hy ne

theorem Nested.repeat_rows {active : Point q → Prop} {h : Nat} {rows : List (Row (Point q))}
    (ok : Nested active h rows) (n : Nat) :
    Nested active (h*n) ((List.replicate n rows).flatten) := by
  induction n with
  | zero => simp [Nested]
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons]
    constructor
    · intro w hw
      rcases List.mem_append.mp hw with h | h
      · exact ok.1 _ h
      · exact ih.1 _ h
    · intro x y hx hy hne
      obtain ⟨p, q⟩ := ok.2 x y hx hy hne
      obtain ⟨u, v⟩ := ih.2 x y hx hy hne
      simp only [List.flatMap_append, List.count_append, p, q, u, v, Nat.mul_succ]
      omega


/-- All odd orders at least five, with no use of the extra point. -/
theorem odd_nesting (odd : q % 2 = 1) (size : 5 ≤ q) (h : Nat) :
    ∃ rows : List (Row (Point q)), Nested (fun x => x ≠ none) h rows := by
  haveI : NeZero q := ⟨by omega⟩
  obtain ⟨rs, ready, valid, _⟩ := Odd.exists_ready odd size
  obtain ⟨base, good, count⟩ := odd_base odd rs ready valid
  have ok : Nested (fun x => x ≠ none) 1 (expand (base.map liftRow)) := by
    apply nested_expand
    · intro s p hp
      cases p with
      | none => contradiction
      | some a => simp [shift]
    · intro w hw
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hw
      constructor
      · simpa [liftRow, Valid] using good r hr
      · simp [liftRow]
    · intro x y hx hy ne
      cases x with
      | none => contradiction
      | some a =>
        cases y with
        | none => contradiction
        | some b => exact count a b (by simpa using ne)
  exact ⟨_, by simpa only [Nat.one_mul] using ok.repeat_rows h⟩

/-- A point at infinity yields all even orders, including six. -/
theorem even_nesting (odd : q % 2 = 1) (size : 5 ≤ q) (k : Nat) :
    ∃ rows : List (Row (Point q)), Nested (fun _ => True) (2*k) rows := by
  haveI : NeZero q := ⟨by omega⟩
  obtain ⟨rs, ready, valid, has⟩ := Odd.exists_ready odd size
  obtain ⟨base, good, count⟩ := even_base odd rs ready valid size has
  have ok : Nested (fun _ => True) 2 (expand base) := by
    apply nested_expand
    · exact fun _ _ _ => trivial
    · exact fun w hw => ⟨good w hw, fun _ _ => trivial⟩
    · exact fun x y _ _ ne => count x y ne
  exact ⟨_, ok.repeat_rows k⟩

end Gion49

namespace Gion49

variable {q : Nat}

private theorem uniform_length {α : Type} [BEq α] [LawfulBEq α] (xs es : List α)
    (m : Nat) (nd : xs.Nodup) (incl : ∀ e ∈ es, e ∈ xs)
    (cover : ∀ e ∈ xs, es.count e = m) : es.length = m * xs.length := by
  have p : es.Perm (List.replicate m xs).flatten := by
    apply List.perm_iff_count.mpr
    intro e
    rw [List.count_flatten, List.map_replicate, List.sum_replicate_nat]
    by_cases he : e ∈ xs
    · rw [nd.count_of_mem he, cover e he, Nat.mul_one]
    · rw [List.count_eq_zero_of_not_mem he,
        List.count_eq_zero_of_not_mem (fun h => he (incl e h)), Nat.mul_zero]
  simpa only [List.length_flatten, List.map_replicate, List.sum_replicate_nat] using p.length_eq

private theorem degree_at (xs : List (Point q)) (nd : xs.Nodup) (es : List (Edge q))
    (m : Nat) (incl : ∀ e ∈ es, e.1 ∈ xs ∧ e.2 ∈ xs ∧ e.1 ≠ e.2)
    (cover : ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → es.count (x, y) = m) (x : Point q) (hx : x ∈ xs) :
    (es.map Prod.fst).count x = m * (xs.length - 1) := by
  rw [List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
  let ys := (xs.erase x).map fun y => (x, y)
  have n : ys.Nodup := List.pairwise_map.mpr
    (List.Pairwise.imp (fun ne eq => ne (congrArg Prod.snd eq)) (nd.erase x))
  have len : ys.length = xs.length - 1 := by
    simp only [ys, List.length_map, List.length_erase_of_mem hx]
  rw [← len]
  apply uniform_length _ _ _ n
  · intro e he
    obtain ⟨he, h⟩ := List.mem_filter.mp he
    have eq : e.1 = x := beq_iff_eq.mp h
    obtain ⟨_, hy, ne⟩ := incl _ he
    exact List.mem_map.mpr ⟨e.2, nd.mem_erase_iff.mpr ⟨by grind, hy⟩, by simp [← eq]⟩
  · intro e he
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp he
    obtain ⟨ne, hy⟩ := nd.mem_erase_iff.mp hy
    rw [List.count_filter (by simp), cover x hx y hy (Ne.symm ne)]

private theorem row_edges {active : Point q → Prop} {rows : List (Row (Point q))}
    (valid : ∀ w ∈ rows, Valid w ∧ ∀ p ∈ [w.small, w.large, w.r, w.s, w.t], active p)
    (e : Edge q) (he : e ∈ rows.flatMap inner ∨ e ∈ rows.flatMap outer) :
    active e.1 ∧ active e.2 ∧ e.1 ≠ e.2 := by
  simp only [List.mem_flatMap] at he
  rcases he with ⟨w, hw, h⟩ | ⟨w, hw, h⟩ <;>
    have ok := valid w hw <;>
    simp [Valid, inner, outer] at ok h <;> grind

private theorem degree_parity (rows : List (Row (Point q))) (x : Point q) :
    ((rows.flatMap inner).map Prod.fst).count x % 2 =
      ((rows.flatMap outer).map Prod.fst).count x % 2 := by
  induction rows with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.flatMap_cons, List.map_append, List.count_append, inner, outer,
      List.map_cons, List.map_nil, List.count_cons, List.count_nil]
    omega

/-- At a fixed point, the two degrees in each nested pair have the same parity. -/
theorem Nested.parity {active : Point q → Prop} {h : Nat} {rows : List (Row (Point q))}
    (ok : Nested active h rows) (xs : List (Point q)) (nd : xs.Nodup)
    (sites : ∀ x, active x ↔ x ∈ xs) (nonempty : xs ≠ []) :
    (h * (xs.length - 1)) % 2 = 0 := by
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil xs nonempty
  have inc (e : Edge q) (he : e ∈ rows.flatMap inner ∨ e ∈ rows.flatMap outer) :
      e.1 ∈ xs ∧ e.2 ∈ xs ∧ e.1 ≠ e.2 := by
    simpa only [sites] using row_edges ok.1 e he
  have cov (a) (ha : a ∈ xs) (b) (hb : b ∈ xs) (ne : a ≠ b) :=
    ok.2 a b ((sites _).mpr ha) ((sites _).mpr hb) ne
  have p := degree_parity rows x
  rw [degree_at xs nd _ (3*h) (fun e he => inc e (.inl he))
        (fun a ha b hb ne => (cov a ha b hb ne).1) x hx,
      degree_at xs nd _ (4*h) (fun e he => inc e (.inr he))
        (fun a ha b hb ne => (cov a ha b hb ne).2) x hx,
      Nat.mul_assoc, Nat.mul_assoc 4] at p
  omega

/-- Counting both orientations of every edge forces the ratio of the two indices. -/
theorem index_ratio (xs : List (Point q)) (nd : xs.Nodup) (size : 2 ≤ xs.length)
    (rows : List (Row (Point q))) (m n : Nat)
    (valid : ∀ w ∈ rows, Valid w ∧ ∀ p ∈ [w.small, w.large, w.r, w.s, w.t], p ∈ xs)
    (cover : ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y →
      (rows.flatMap inner).count (x, y) = m ∧ (rows.flatMap outer).count (x, y) = n) :
    4 * m = 3 * n := by
  have total (es : List (Edge q)) (k : Nat) (incl : ∀ e ∈ es, e.1 ∈ xs ∧ e.2 ∈ xs ∧ e.1 ≠ e.2)
      (cov : ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → es.count (x, y) = k) :
      es.length = k * (xs.length - 1) * xs.length := by
    rw [← List.length_map (f := Prod.fst) (as := es)]
    apply uniform_length _ _ _ nd _ (degree_at xs nd es k incl cov)
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    exact (incl e he).1
  have inc := row_edges (active := fun p => p ∈ xs) valid
  have a := total (rows.flatMap inner) m (fun e he => inc e (.inl he))
    (fun x hx y hy ne => (cover x hx y hy ne).1)
  have b := total (rows.flatMap outer) n (fun e he => inc e (.inr he))
    (fun x hx y hy ne => (cover x hx y hy ne).2)
  rw [List.length_flatMap, List.map_eq_replicate_iff.mpr
    (show ∀ w ∈ rows, (inner w).length = 6 from fun _ _ => rfl), List.sum_replicate_nat] at a
  rw [List.length_flatMap, List.map_eq_replicate_iff.mpr
    (show ∀ w ∈ rows, (outer w).length = 8 from fun _ _ => rfl), List.sum_replicate_nat] at b
  apply Nat.eq_of_mul_eq_mul_right (show 0 < xs.length - 1 by omega)
  apply Nat.eq_of_mul_eq_mul_right (show 0 < xs.length by omega)
  rw [Nat.mul_assoc 4, Nat.mul_assoc 3, Nat.mul_assoc 4, Nat.mul_assoc 3, ← a, ← b]
  omega

end Gion49

namespace Gion49

/-- The vertex set has q finite points and optionally one more point. -/
def points (q : Nat) (extraPoint : Bool) : List (Point q) :=
  let finite := (List.finRange q).map some
  if extraPoint then none :: finite else finite

/-- Each list index identifies a matched occurrence. Both orientations of an
edge are counted, so its multiplicity is read in either one direction. -/
def HasNesting {q : Nat} (xs : List (Point q)) (m n : Nat) : Prop :=
  ∃ rows : List (Row (Point q)),
    (∀ w ∈ rows, Valid w ∧ ∀ p ∈ [w.small, w.large, w.r, w.s, w.t], p ∈ xs) ∧
    ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y →
      (rows.flatMap inner).count (x, y) = m ∧
      (rows.flatMap outer).count (x, y) = n

/-- The two choices of extraPoint cover every order at least five. -/
theorem spectrum (q : Nat) (odd : q % 2 = 1) (size : 5 ≤ q)
    (extraPoint : Bool) (m n : Nat) :
    HasNesting (points q extraPoint) m n ↔
    ∃ h : Nat, m = 3*h ∧ n = 4*h ∧ (h * ((points q extraPoint).length - 1)) % 2 = 0 := by
  have nd : ((List.finRange q).map some).Nodup :=
    List.pairwise_map.mpr (List.Pairwise.imp
      (fun ne eq => ne (Option.some.inj eq)) (List.nodup_finRange q))
  have fresh : none ∉ (List.finRange q).map some := by simp
  have u : (points q extraPoint).Nodup := by
    cases extraPoint <;> simp [points, nd, fresh]
  have s : 2 ≤ (points q extraPoint).length := by
    cases extraPoint <;> simp [points] <;> omega
  constructor
  · rintro ⟨rows, good, cov⟩
    have ratio := index_ratio _ u s rows m n good cov
    have hm : m = 3 * (m/3) := by omega
    have hn : n = 4 * (m/3) := by omega
    refine ⟨m/3, hm, hn, ?_⟩
    have ok : Nested (fun p => p ∈ points q extraPoint) (m/3) rows := by
      refine ⟨good, ?_⟩
      intro x y hx hy ne
      obtain ⟨a, b⟩ := cov x hx y hy ne
      exact ⟨a.trans hm, b.trans hn⟩
    exact ok.parity _ u (fun _ => Iff.rfl) (by intro e; rw [e] at s; contradiction)
  · rintro ⟨h, rfl, rfl, par⟩
    cases extraPoint with
    | false =>
      obtain ⟨rows, ok⟩ := odd_nesting odd size h
      have mem (x : Point q) : x ∈ points q false ↔ x ≠ none := by
        cases x <;> simp [points, List.mem_finRange]
      refine ⟨rows, ?_, ?_⟩
      · simpa only [mem] using ok.1
      · exact fun x hx y hy ne => ok.2 x y ((mem x).mp hx) ((mem y).mp hy) ne
    | true =>
      simp only [points, ite_true, List.length_cons, List.length_map,
        List.length_finRange, Nat.add_sub_cancel] at par
      rw [Nat.mul_mod, odd] at par
      have eq : h = 2 * (h/2) := by omega
      obtain ⟨rows, ok⟩ := even_nesting odd size (h/2)
      rw [← eq] at ok
      have mem (x : Point q) : x ∈ points q true := by
        cases x <;> simp [points, List.mem_finRange]
      exact ⟨rows, fun w hw => ⟨(ok.1 w hw).1, fun p _ => mem p⟩,
        fun x _ y _ ne => ok.2 x y trivial trivial ne⟩

end Gion49
