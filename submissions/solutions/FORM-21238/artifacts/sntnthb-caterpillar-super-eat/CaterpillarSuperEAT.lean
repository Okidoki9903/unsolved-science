/-
  FORM-21238: Resolution of Problem 1.2 from
  S. Arumugam, M. Bača, D. Fronček, J. Ryan, and K. A. Sugeng,
  "Some open problems on graph labelings",
  AKCE International Journal of Graphs and Combinatorics,
  Vol. 10, No. 2 (2013), pp. 237–243, doi:10.1080/09728600.2013.12088740.

  Problem 1.2:
    "For the graph m S_{n_1, n_2, ..., n_r}, for n_1 = n_2 = ... = n_r = t,
     determine if there is a super (a, 3)-edge-antimagic total labeling,
     for every m >= 2, r >= 2 and t != 2."
-/

namespace CaterpillarSuperEAT

/-! ## Section 1: Finite Sums and Permutations on `Fin n` -/

def sumFin : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumFin n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩

theorem sumFin_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨n, Nat.lt_succ_self n⟩]

theorem sumFin_cast {n₁ n₂ : Nat} (heq : n₁ = n₂) (g₁ : Fin n₁ → Nat) (g₂ : Fin n₂ → Nat)
    (h : ∀ i : Fin n₁, g₁ i = g₂ ⟨i.val, Nat.lt_of_lt_of_eq i.isLt heq⟩) :
    sumFin n₁ g₁ = sumFin n₂ g₂ := by
  subst heq
  exact sumFin_congr h

theorem sumFin_add (n : Nat) (f g : Fin n → Nat) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin]
    rw [ih]
    omega

theorem sumFin_const (n c : Nat) :
    sumFin n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin, ih, Nat.succ_mul]

theorem sumFin_mul_left (n c : Nat) (f : Fin n → Nat) :
    sumFin n (fun i => c * f i) = c * sumFin n f := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin, ih, Nat.mul_add]

theorem sumFin_split (a b : Nat) (f : Fin (a + b) → Nat) :
    sumFin (a + b) f =
      sumFin a (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩) +
      sumFin b (fun j => f ⟨a + j.val, Nat.add_lt_add_left j.isLt _⟩) := by
  induction b with
  | zero => simp [sumFin]
  | succ b ih =>
    show sumFin (a + b) (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨a + b, Nat.lt_succ_self (a + b)⟩ =
         sumFin a (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩) +
         (sumFin b (fun j => f ⟨a + j.val, Nat.add_lt_add_left (Nat.lt_succ_of_lt j.isLt) a⟩) + f ⟨a + b, Nat.add_lt_add_left (Nat.lt_succ_self b) a⟩)
    rw [ih (fun k => f ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)]
    simp only
    omega

theorem two_mul_sumFin_id (n : Nat) :
    2 * sumFin n (fun i => i.val) = n * (n - 1) := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin, Nat.mul_add, ih]
    cases n with
    | zero => simp
    | succ k =>
      have h1 : (k + 1) * k + 2 * (k + 1) = (k + 2) * (k + 1) := by
        calc (k + 1) * k + 2 * (k + 1)
            = k * (k + 1) + 2 * (k + 1) := by rw [Nat.mul_comm]
          _ = (k + 2) * (k + 1) := by rw [← Nat.add_mul]
      simpa [Nat.succ_sub_one] using h1

theorem two_mul_sumFin_id_succ (n : Nat) :
    2 * sumFin n (fun i => i.val + 1) = n * (n + 1) := by
  have h1 : sumFin n (fun i => i.val + 1) = sumFin n (fun i => i.val) + sumFin n (fun _ => 1) :=
    sumFin_add n (fun i => i.val) (fun _ => 1)
  rw [h1, Nat.mul_add, two_mul_sumFin_id, sumFin_const]
  cases n with
  | zero => simp
  | succ k =>
    calc (k + 1) * k + 2 * ((k + 1) * 1)
        = (k + 1) * k + (k + 1) * 2 := by
            rw [Nat.mul_one, Nat.mul_comm 2 (k + 1)]
      _ = (k + 1) * (k + 2) := by rw [← Nat.mul_add]

/-- Swapping two indices in `Fin n`. -/
def finSwap {n : Nat} (a b : Fin n) (i : Fin n) : Fin n :=
  if i = a then b else if i = b then a else i

theorem finSwap_self {n : Nat} (a i : Fin n) : finSwap a a i = i := by
  unfold finSwap
  by_cases h : i = a
  · simp [h]
  · simp [h]

theorem finSwap_invol {n : Nat} (a b i : Fin n) : finSwap a b (finSwap a b i) = i := by
  unfold finSwap
  by_cases h1 : i = a
  · subst h1
    by_cases h2 : b = i
    · subst h2; simp
    · simp [h2]
  · by_cases h2 : i = b
    · subst h2; simp [h1]
    · simp [h1, h2]

theorem finSwap_inj {n : Nat} (a b : Fin n) : ∀ i j, finSwap a b i = finSwap a b j → i = j := by
  intro i j h
  have := congrArg (finSwap a b) h
  simpa [finSwap_invol] using this

theorem sumFin_update (n : Nat) (f : Fin n → Nat) (k : Fin n) (v : Nat) :
    sumFin n (fun i => if i = k then v else f i) + f k = sumFin n f + v := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    simp only [sumFin]
    by_cases hk : k.val = n
    · have hkeq : k = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hk
      subst hkeq
      have hne : ∀ i : Fin n, (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) ≠ ⟨n, Nat.lt_succ_self n⟩ := by
        intro i heq
        have : i.val = n := congrArg Fin.val heq
        omega
      have hcongr : sumFin n (fun i => if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) = ⟨n, Nat.lt_succ_self n⟩ then v else f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                  = sumFin n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) :=
        sumFin_congr (fun i => by simp [hne i])
      rw [hcongr]
      simp only [↓reduceIte]
      omega
    · have hklt : k.val < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp k.isLt) hk
      let k' : Fin n := ⟨k.val, hklt⟩
      have hne_last : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ k := by
        intro heq
        exact hk (congrArg Fin.val heq).symm
      have hcongr : sumFin n (fun i => if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) = k then v else f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                  = sumFin n (fun i => if i = k' then v else f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) :=
        sumFin_congr (fun i => by
          by_cases hi : i = k'
          · have hiv : i.val = k.val := congrArg Fin.val hi
            have hi' : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) = k := Fin.ext hiv
            simp only [hi, ↓reduceIte]
            split
            · rfl
            · contradiction
          · have hi' : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) ≠ k := by
              intro h
              have hv : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)).val = k.val := congrArg Fin.val h
              exact hi (Fin.ext hv)
            simp only [hi, hi', ↓reduceIte])
      rw [hcongr]
      simp only [hne_last, ↓reduceIte]
      have hih := ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) k'
      have hfk : f ⟨k'.val, Nat.lt_succ_of_lt k'.isLt⟩ = f k := rfl
      rw [hfk] at hih
      omega

theorem sumFin_swap {n : Nat} (a b : Fin n) (f : Fin n → Nat) :
    sumFin n (fun i => f (finSwap a b i)) = sumFin n f := by
  by_cases hab : a = b
  · subst hab
    exact sumFin_congr (fun i => by rw [finSwap_self])
  · let g : Fin n → Nat := fun i => if i = a then f b else f i
    have h1 : sumFin n g + f a = sumFin n f + f b := sumFin_update n f a (f b)
    have h2 : sumFin n (fun i => if i = b then f a else g i) + g b = sumFin n g + f a :=
      sumFin_update n g b (f a)
    have hgb : g b = f b := by
      dsimp only [g]
      have hba : b ≠ a := Ne.symm hab
      simp only [hba, ↓reduceIte]
    have hcongr : sumFin n (fun i => f (finSwap a b i)) = sumFin n (fun i => if i = b then f a else g i) := by
      apply sumFin_congr
      intro i
      unfold finSwap
      by_cases hia : i = a
      · subst hia; simp [g, hab]
      · by_cases hib : i = b
        · subst hib; simp [hia]
        · simp [g, hia, hib]
    rw [hcongr]
    rw [hgb] at h2
    omega

/-- Pigeonhole principle: an injective endomap on `Fin n` is surjective. -/
theorem fin_inj_surj : ∀ (n : Nat) (σ : Fin n → Fin n),
    (∀ i j, σ i = σ j → i = j) → ∀ y : Fin n, ∃ x : Fin n, σ x = y := by
  intro n
  induction n with
  | zero => intro _ _ y; exact Fin.elim0 y
  | succ n ih =>
    intro σ h_inj y
    let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    by_cases hy : σ last = y
    · exact ⟨last, hy⟩
    · let τ : Fin (n + 1) → Fin (n + 1) := fun i => finSwap (σ last) last (σ i)
      have hτ_inj : ∀ i j, τ i = τ j → i = j := by
        intro i j h
        exact h_inj i j (finSwap_inj (σ last) last _ _ h)
      have hτ_last : τ last = last := by
        simp [τ, finSwap]
      have hτ_lt : ∀ i : Fin n, (τ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val < n := by
        intro i
        have hne : τ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ≠ last := by
          intro heq
          have := hτ_inj ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ last (heq.trans hτ_last.symm)
          have : i.val = n := congrArg Fin.val this
          omega
        have hlt := (τ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).isLt
        have hne_val : (τ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val ≠ n := fun h => hne (Fin.ext h)
        omega
      let τ' : Fin n → Fin n := fun i => ⟨(τ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val, hτ_lt i⟩
      have hτ'_inj : ∀ i j, τ' i = τ' j → i = j := by
        intro i j h
        have hv : (τ' i).val = (τ' j).val := congrArg Fin.val h
        have h2 := hτ_inj ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ (Fin.ext hv)
        have hv2 : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)).val = (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (n + 1)).val :=
          congrArg Fin.val h2
        exact Fin.ext hv2
      let y' : Fin (n + 1) := finSwap (σ last) last y
      have hy'_ne : y' ≠ last := by
        intro heq
        have h1 := congrArg (finSwap (σ last) last) heq
        rw [finSwap_invol] at h1
        have hswap_last : finSwap (σ last) last last = σ last := by
          unfold finSwap
          split
          · exact ‹_›
          · split
            · rfl
            · contradiction
        rw [hswap_last] at h1
        exact hy h1.symm
      have hy'_lt : y'.val < n := by
        have hlt := y'.isLt
        have hne : y'.val ≠ n := fun h => hy'_ne (Fin.ext h)
        omega
      obtain ⟨x, hx⟩ := ih τ' hτ'_inj ⟨y'.val, hy'_lt⟩
      refine ⟨⟨x.val, Nat.lt_succ_of_lt x.isLt⟩, ?_⟩
      have hxv : (τ' x).val = y'.val := congrArg Fin.val hx
      have hτx : τ ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ = y' := Fin.ext hxv
      have hfin := congrArg (finSwap (σ last) last) hτx
      simpa [τ, y', finSwap_invol] using hfin

/-- Any injective endomap on `Fin n` preserves `sumFin`. -/
theorem sumFin_perm : ∀ (n : Nat) (σ : Fin n → Fin n),
    (∀ i j, σ i = σ j → i = j) → ∀ (f : Fin n → Nat),
    sumFin n (fun i => f (σ i)) = sumFin n f := by
  intro n
  induction n with
  | zero => intro _ _ _; rfl
  | succ n ih =>
    intro σ h_inj f
    let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    obtain ⟨k, hk⟩ := fin_inj_surj (n + 1) σ h_inj last
    let ρ : Fin (n + 1) → Fin (n + 1) := fun i => σ (finSwap k last i)
    have hsum_swap : sumFin (n + 1) (fun i => f (ρ i)) = sumFin (n + 1) (fun i => f (σ i)) :=
      sumFin_swap k last (fun i => f (σ i))
    rw [← hsum_swap]
    have hρ_inj : ∀ i j, ρ i = ρ j → i = j := by
      intro i j h
      exact finSwap_inj k last i j (h_inj _ _ h)
    have hρ_last : ρ last = last := by
      simp only [ρ, finSwap]
      by_cases h : last = k
      · subst h; simpa using hk
      · simp [h, hk]
    have hρ_lt : ∀ i : Fin n, (ρ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val < n := by
      intro i
      have hne : ρ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ≠ last := by
        intro heq
        have := hρ_inj ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ last (heq.trans hρ_last.symm)
        have : i.val = n := congrArg Fin.val this
        omega
      have hlt := (ρ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).isLt
      have hne_val : (ρ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val ≠ n := fun h => hne (Fin.ext h)
      omega
    let ρ' : Fin n → Fin n := fun i => ⟨(ρ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val, hρ_lt i⟩
    have hρ'_inj : ∀ i j, ρ' i = ρ' j → i = j := by
      intro i j h
      have hv : (ρ' i).val = (ρ' j).val := congrArg Fin.val h
      have h2 := hρ_inj ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ (Fin.ext hv)
      have hv2 : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)).val = (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (n + 1)).val :=
        congrArg Fin.val h2
      exact Fin.ext hv2
    simp only [sumFin]
    have hlast_eq : f (ρ ⟨n, Nat.lt_succ_self n⟩) = f ⟨n, Nat.lt_succ_self n⟩ :=
      congrArg f hρ_last
    rw [hlast_eq]
    have hih := ih ρ' hρ'_inj (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    have hcongr : sumFin n (fun i => f (ρ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                = sumFin n (fun i => f ⟨(ρ' i).val, Nat.lt_succ_of_lt (ρ' i).isLt⟩) :=
      sumFin_congr (fun _ => rfl)
    rw [hcongr, hih]

/-- Double-sum helper: sum over `Fin (a * b)` equals nested sum over `Fin a` and `Fin b`. -/
theorem sumFin_prod (a b : Nat) (f : Fin a → Fin b → Nat) :
    sumFin (a * b) (fun k =>
      f ⟨k.val / b, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.isLt (Nat.mul_comm a b))⟩
        ⟨k.val % b, Nat.mod_lt k.val (Nat.pos_of_ne_zero (fun hb =>
          Nat.not_lt_zero k.val (Nat.lt_of_lt_of_eq k.isLt (by rw [hb, Nat.mul_zero]))))⟩)
    = sumFin a (fun i => sumFin b (fun j => f i j)) := by
  induction a with
  | zero =>
    have h0 : 0 * b = 0 := Nat.zero_mul b
    rw [sumFin_cast h0 _ (fun i => (Fin.elim0 i)) (fun k => absurd (Nat.lt_of_lt_of_eq k.isLt h0) (Nat.not_lt_zero _))]
    rfl
  | succ a ih =>
    have hmul : (a + 1) * b = a * b + b := Nat.succ_mul a b
    let gfull : Fin (a * b + b) → Nat := fun k =>
      f ⟨k.val / b, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.isLt (by rw [← hmul, Nat.mul_comm]))⟩
        ⟨k.val % b, Nat.mod_lt k.val (Nat.pos_of_ne_zero (fun hb =>
          Nat.not_lt_zero k.val (Nat.lt_of_lt_of_eq k.isLt (by rw [hb, Nat.mul_zero]))))⟩
    rw [sumFin_cast hmul _ gfull (fun _ => rfl)]
    rw [sumFin_split (a * b) b gfull]
    simp only [sumFin]
    have h1 : sumFin (a * b) (fun i => gfull ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩)
            = sumFin a (fun i => sumFin b (fun j => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j)) := by
      rw [← ih (fun i j => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j)]
    have h2 : sumFin b (fun j => gfull ⟨a * b + j.val, Nat.add_lt_add_left j.isLt _⟩)
            = sumFin b (fun j => f ⟨a, Nat.lt_succ_self a⟩ j) := by
      apply sumFin_congr
      intro j
      have hbpos : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
      have hdiv : (a * b + j.val) / b = a := by
        rw [Nat.mul_comm, Nat.mul_add_div hbpos, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
      have hmod : (a * b + j.val) % b = j.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
      simp only [gfull, hdiv, hmod]
    rw [h1, h2]

/-! ## Section 2: Exact Graph Model of `m S_{t, t, ..., t}` -/

/-- Number of vertices in a single uniform caterpillar `S_{t,...,t}` (r spine vertices of degree t). -/
def catOrder (r t : Nat) : Nat := r * (t - 1) + 2

/-- Number of edges in a single uniform caterpillar `S_{t,...,t}`. -/
def catSize (r t : Nat) : Nat := r * (t - 1) + 1

/-- Explicit vertex set of a single uniform caterpillar `S_{t,...,t}`. -/
inductive CatVert (r t : Nat) where
  | spine    (i : Fin r)
  | leaf0    (s : Fin (t - 1))
  | leafMid  (i : Fin (r - 2)) (s : Fin (t - 2))
  | leafLast (s : Fin (t - 1))
  deriving DecidableEq

/-- Explicit edge set of a single uniform caterpillar `S_{t,...,t}`. -/
inductive CatEdge (r t : Nat) where
  | spineEdge    (i : Fin (r - 1))
  | leafEdge0    (s : Fin (t - 1))
  | leafEdgeMid  (i : Fin (r - 2)) (s : Fin (t - 2))
  | leafEdgeLast (s : Fin (t - 1))
  deriving DecidableEq

/-- First endpoint of an edge in `S_{t,...,t}`. -/
def catEdgeU {r t : Nat} (hr : 2 ≤ r) : CatEdge r t → CatVert r t
  | .spineEdge i      => .spine ⟨i.val, by omega⟩
  | .leafEdge0 _      => .spine ⟨0, by omega⟩
  | .leafEdgeMid i _  => .spine ⟨i.val + 1, by omega⟩
  | .leafEdgeLast _   => .spine ⟨r - 1, by omega⟩

/-- Second endpoint of an edge in `S_{t,...,t}`. -/
def catEdgeV {r t : Nat} (hr : 2 ≤ r) : CatEdge r t → CatVert r t
  | .spineEdge i      => .spine ⟨i.val + 1, by omega⟩
  | .leafEdge0 s      => .leaf0 s
  | .leafEdgeMid i s  => .leafMid i s
  | .leafEdgeLast s   => .leafLast s

/-- Every edge of `S_{t,...,t}` connects two distinct vertices. -/
theorem catEdge_ne {r t : Nat} (hr : 2 ≤ r) (e : CatEdge r t) :
    catEdgeU hr e ≠ catEdgeV hr e := by
  cases e with
  | spineEdge i =>
    intro h
    have : i.val = i.val + 1 := congrArg (fun x => match x with | .spine k => k.val | _ => 0) h
    omega
  | leafEdge0 _ => intro h; cases h
  | leafEdgeMid _ _ => intro h; cases h
  | leafEdgeLast _ => intro h; cases h

/-- Sum of a function over all vertices of `S_{t,...,t}`. -/
def sumCatVert (r t : Nat) (f : CatVert r t → Nat) : Nat :=
  sumFin r (fun i => f (.spine i))
  + sumFin (t - 1) (fun s => f (.leaf0 s))
  + sumFin (r - 2) (fun i => sumFin (t - 2) (fun s => f (.leafMid i s)))
  + sumFin (t - 1) (fun s => f (.leafLast s))

/-- Sum of a function over all edges of `S_{t,...,t}`. -/
def sumCatEdge (r t : Nat) (f : CatEdge r t → Nat) : Nat :=
  sumFin (r - 1) (fun i => f (.spineEdge i))
  + sumFin (t - 1) (fun s => f (.leafEdge0 s))
  + sumFin (r - 2) (fun i => sumFin (t - 2) (fun s => f (.leafEdgeMid i s)))
  + sumFin (t - 1) (fun s => f (.leafEdgeLast s))

/-- Telescoping sum of spine edge endpoints. -/
theorem sumFin_spine_telescope (r : Nat) (hr : 2 ≤ r) (g : Fin r → Nat) :
    sumFin (r - 1) (fun i => g ⟨i.val, by omega⟩ + g ⟨i.val + 1, by omega⟩)
    = g ⟨0, by omega⟩ + g ⟨r - 1, by omega⟩
      + 2 * sumFin (r - 2) (fun i => g ⟨i.val + 1, by omega⟩) := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
  induction k with
  | zero =>
    show sumFin 1 (fun i => g ⟨i.val, by omega⟩ + g ⟨i.val + 1, by omega⟩)
       = g ⟨0, by omega⟩ + g ⟨1, by omega⟩ + 2 * sumFin 0 (fun i => g ⟨i.val + 1, by omega⟩)
    simp [sumFin]
  | succ k ih =>
    have h1 : k + 1 + 2 - 1 = k + 2 := by omega
    have h2 : k + 1 + 2 - 2 = k + 1 := by omega
    rw [sumFin_cast h1 _ (fun i => g ⟨i.val, by omega⟩ + g ⟨i.val + 1, by omega⟩) (fun _ => rfl)]
    rw [sumFin_cast h2 _ (fun i => g ⟨i.val + 1, by omega⟩) (fun _ => rfl)]
    simp only [sumFin]
    have hih := ih (by omega) (fun i => g ⟨i.val, by omega⟩)
    have h1' : k + 2 - 1 = k + 1 := by omega
    have h2' : k + 2 - 2 = k := by omega
    rw [sumFin_cast h1' _ (fun i => g ⟨i.val, by omega⟩ + g ⟨i.val + 1, by omega⟩) (fun _ => rfl)] at hih
    rw [sumFin_cast h2' _ (fun i => g ⟨i.val + 1, by omega⟩) (fun _ => rfl)] at hih
    have hsub : sumFin (k + 1) (fun i => g ⟨i.val, by omega⟩ + g ⟨i.val + 1, by omega⟩)
              = g ⟨0, by omega⟩ + g ⟨k + 1, by omega⟩ + 2 * sumFin k (fun i => g ⟨i.val + 1, by omega⟩) := by
      have hk1 : (⟨k + 2 - 1, by omega⟩ : Fin (k + 1 + 2)) = ⟨k + 1, by omega⟩ := Fin.ext (show k + 2 - 1 = k + 1 by omega)
      simpa only [hk1] using hih
    have hlast : (⟨k + 1 + 2 - 1, by omega⟩ : Fin (k + 1 + 2)) = ⟨k + 2, by omega⟩ := Fin.ext (show k + 1 + 2 - 1 = k + 2 by omega)
    rw [hlast]
    have hstep : sumFin (k + 1) (fun i => g ⟨i.val, by omega⟩ + g ⟨i.val + 1, by omega⟩)
                 + (g ⟨k + 1, by omega⟩ + g ⟨k + 2, by omega⟩)
               = g ⟨0, by omega⟩ + g ⟨k + 2, by omega⟩
                 + 2 * (sumFin k (fun i => g ⟨i.val + 1, by omega⟩) + g ⟨k + 1, by omega⟩) := by
      rw [hsub]; omega
    exact hstep

/-- Splitting a spine sum into first, middle, and last vertices. -/
theorem sumFin_spine_split (r : Nat) (hr : 2 ≤ r) (g : Fin r → Nat) :
    sumFin r g = g ⟨0, by omega⟩ + sumFin (r - 2) (fun i => g ⟨i.val + 1, by omega⟩) + g ⟨r - 1, by omega⟩ := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
  induction k with
  | zero =>
    show sumFin 2 g = g ⟨0, by omega⟩ + sumFin 0 (fun i => g ⟨i.val + 1, by omega⟩) + g ⟨1, by omega⟩
    simp [sumFin]
  | succ k ih =>
    have h2 : k + 1 + 2 - 2 = k + 1 := by omega
    rw [sumFin_cast h2 _ (fun i => g ⟨i.val + 1, by omega⟩) (fun _ => rfl)]
    have hlast : (⟨k + 1 + 2 - 1, by omega⟩ : Fin (k + 1 + 2)) = ⟨k + 2, by omega⟩ :=
      Fin.ext (show k + 1 + 2 - 1 = k + 2 by omega)
    rw [hlast]
    show sumFin (k + 2) (fun i => g ⟨i.val, by omega⟩) + g ⟨k + 2, by omega⟩
       = g ⟨0, by omega⟩ + (sumFin k (fun i => g ⟨i.val + 1, by omega⟩) + g ⟨k + 1, by omega⟩) + g ⟨k + 2, by omega⟩
    have hih := ih (by omega) (fun i => g ⟨i.val, by omega⟩)
    have h2' : k + 2 - 2 = k := by omega
    rw [sumFin_cast h2' _ (fun i => g ⟨i.val + 1, by omega⟩) (fun _ => rfl)] at hih
    have hlast' : (⟨k + 2 - 1, by omega⟩ : Fin (k + 1 + 2)) = ⟨k + 1, by omega⟩ :=
      Fin.ext (show k + 2 - 1 = k + 1 by omega)
    dsimp only at hih
    rw [hlast'] at hih
    rw [hih]
    omega

/-- Exact degree-sum identity for a single uniform caterpillar `S_{t,...,t}`. -/
theorem sumCatEdge_endpoints (r t : Nat) (hr : 2 ≤ r) (ht : r = 2 ∨ 2 ≤ t) (f : CatVert r t → Nat) :
    sumCatEdge r t (fun e => f (catEdgeU hr e) + f (catEdgeV hr e))
    = sumCatVert r t f + (t - 1) * sumFin r (fun i => f (.spine i)) := by
  unfold sumCatEdge sumCatVert
  simp only [catEdgeU, catEdgeV]
  rw [sumFin_spine_telescope r hr (fun i => f (.spine i))]
  rw [sumFin_add (t - 1) (fun _ => f (.spine ⟨0, by omega⟩)) (fun s => f (.leaf0 s))]
  rw [sumFin_const (t - 1) (f (.spine ⟨0, by omega⟩))]
  rw [sumFin_add (t - 1) (fun _ => f (.spine ⟨r - 1, by omega⟩)) (fun s => f (.leafLast s))]
  rw [sumFin_const (t - 1) (f (.spine ⟨r - 1, by omega⟩))]
  have hmid : sumFin (r - 2) (fun i => sumFin (t - 2) (fun s => f (.spine ⟨i.val + 1, by omega⟩) + f (.leafMid i s)))
            = (t - 2) * sumFin (r - 2) (fun i => f (.spine ⟨i.val + 1, by omega⟩))
              + sumFin (r - 2) (fun i => sumFin (t - 2) (fun s => f (.leafMid i s))) := by
    have hstep : ∀ i : Fin (r - 2),
        sumFin (t - 2) (fun s => f (.spine ⟨i.val + 1, by omega⟩) + f (.leafMid i s))
        = (t - 2) * f (.spine ⟨i.val + 1, by omega⟩) + sumFin (t - 2) (fun s => f (.leafMid i s)) := by
      intro i
      rw [sumFin_add, sumFin_const]
    rw [sumFin_congr hstep, sumFin_add, sumFin_mul_left]
  rw [hmid]
  rw [sumFin_spine_split r hr (fun i => f (.spine i))]
  rcases ht with rfl | ht2
  · have h0 : sumFin (2 - 2) (fun i => f (.spine ⟨i.val + 1, by omega⟩)) = 0 := rfl
    have h0' : sumFin (2 - 2) (fun i => sumFin (t - 2) (fun s => f (.leafMid i s))) = 0 := rfl
    simp only [h0, h0', Nat.mul_zero, Nat.add_zero]
    rw [Nat.mul_add]
    omega
  · have hcoeff : ∀ x : Nat, 2 * x + (t - 2) * x = x + (t - 1) * x := by
      intro x
      have : 2 + (t - 2) = 1 + (t - 1) := by omega
      calc 2 * x + (t - 2) * x = (2 + (t - 2)) * x := by rw [← Nat.add_mul]
        _ = (1 + (t - 1)) * x := by rw [this]
        _ = 1 * x + (t - 1) * x := by rw [Nat.add_mul]
        _ = x + (t - 1) * x := by rw [Nat.one_mul]
    have hm := hcoeff (sumFin (r - 2) (fun i => f (.spine ⟨i.val + 1, by omega⟩)))
    have hmul3 : (t - 1) * (f (.spine ⟨0, by omega⟩) + sumFin (r - 2) (fun i => f (.spine ⟨i.val + 1, by omega⟩)) + f (.spine ⟨r - 1, by omega⟩))
               = (t - 1) * f (.spine ⟨0, by omega⟩) + (t - 1) * sumFin (r - 2) (fun i => f (.spine ⟨i.val + 1, by omega⟩)) + (t - 1) * f (.spine ⟨r - 1, by omega⟩) := by
      rw [Nat.mul_add, Nat.mul_add]
    rw [hmul3]
    omega

/-! ## Section 3: Explicit Bijections `CatVert r t ≃ Fin p₀` and `CatEdge r t ≃ Fin q₀` -/

theorem catOrder_eq (r t : Nat) (hr : 2 ≤ r) (ht : r = 2 ∨ 2 ≤ t) :
    r + (t - 1) + (r - 2) * (t - 2) + (t - 1) = catOrder r t := by
  unfold catOrder
  rcases ht with rfl | ht2
  · simp; omega
  · obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
    obtain ⟨u, rfl⟩ : ∃ u, t = u + 2 := ⟨t - 2, by omega⟩
    have h1 : (k + 2) * (u + 2 - 1) = (k + 2) * (u + 1) := by congr 1
    rw [h1]
    have h2 : (k + 2) * (u + 1) = k * u + k + 2 * u + 2 := by
      calc (k + 2) * (u + 1) = k * (u + 1) + 2 * (u + 1) := by rw [Nat.add_mul]
        _ = (k * u + k) + (2 * u + 2) := by rw [Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_one]
        _ = k * u + k + 2 * u + 2 := by omega
    have h3 : (k + 2 - 2) * (u + 2 - 2) = k * u := by simp
    rw [h2, h3]
    omega

theorem catSize_eq (r t : Nat) (hr : 2 ≤ r) (ht : r = 2 ∨ 2 ≤ t) :
    (r - 1) + (t - 1) + (r - 2) * (t - 2) + (t - 1) = catSize r t := by
  have h := catOrder_eq r t hr ht
  unfold catOrder catSize at *
  omega

/-- Index `CatVert r t` bijectively into `Fin (catOrder r t)`. -/
def catVertToFin {r t : Nat} (hr : 2 ≤ r) (ht : r = 2 ∨ 2 ≤ t) : CatVert r t → Fin (catOrder r t)
  | .spine i =>
      ⟨i.val, by have := catOrder_eq r t hr ht; omega⟩
  | .leaf0 s =>
      ⟨r + s.val, by have := catOrder_eq r t hr ht; omega⟩
  | .leafMid i s =>
      ⟨r + (t - 1) + (i.val * (t - 2) + s.val), by
        have hlt : i.val * (t - 2) + s.val < (r - 2) * (t - 2) := by
          calc i.val * (t - 2) + s.val
              < i.val * (t - 2) + (t - 2) := Nat.add_lt_add_left s.isLt _
            _ = (i.val + 1) * (t - 2) := by rw [Nat.succ_mul]
            _ ≤ (r - 2) * (t - 2) := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt i.isLt)
        have := catOrder_eq r t hr ht
        omega⟩
  | .leafLast s =>
      ⟨r + (t - 1) + (r - 2) * (t - 2) + s.val, by
        have := catOrder_eq r t hr ht; omega⟩

theorem sumFin_catVert (r t : Nat) (hr : 2 ≤ r) (ht : r = 2 ∨ 2 ≤ t) (g : Fin (catOrder r t) → Nat) :
    sumFin (catOrder r t) g = sumCatVert r t (fun v => g (catVertToFin hr ht v)) := by
  have heq := (catOrder_eq r t hr ht).symm
  rw [sumFin_cast heq g (fun k => g ⟨k.val, Nat.lt_of_lt_of_eq k.isLt heq.symm⟩) (fun _ => rfl)]
  rw [sumFin_split (r + (t - 1) + (r - 2) * (t - 2)) (t - 1)]
  rw [sumFin_split (r + (t - 1)) ((r - 2) * (t - 2))]
  rw [sumFin_split r (t - 1)]
  unfold sumCatVert
  have h1 : sumFin r (fun i => g ⟨i.val, by omega⟩) = sumFin r (fun i => g (catVertToFin hr ht (.spine i))) :=
    sumFin_congr (fun _ => rfl)
  have h2 : sumFin (t - 1) (fun j => g ⟨r + j.val, by omega⟩) = sumFin (t - 1) (fun s => g (catVertToFin hr ht (.leaf0 s))) :=
    sumFin_congr (fun _ => rfl)
  have h3 : sumFin ((r - 2) * (t - 2)) (fun j => g ⟨r + (t - 1) + j.val, by omega⟩)
          = sumFin (r - 2) (fun i => sumFin (t - 2) (fun s => g (catVertToFin hr ht (.leafMid i s)))) := by
    rw [← sumFin_prod (r - 2) (t - 2) (fun i s => g (catVertToFin hr ht (.leafMid i s)))]
    apply sumFin_congr
    intro k
    have hdivmod : k.val / (t - 2) * (t - 2) + k.val % (t - 2) = k.val := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod k.val (t - 2)
    simp only [catVertToFin, hdivmod]
  have h4 : sumFin (t - 1) (fun j => g ⟨r + (t - 1) + (r - 2) * (t - 2) + j.val, by omega⟩)
          = sumFin (t - 1) (fun s => g (catVertToFin hr ht (.leafLast s))) :=
    sumFin_congr (fun _ => rfl)
  simp only [h1, h2, h3, h4]

/-- Index `CatEdge r t` bijectively into `Fin (catSize r t)`. -/
def catEdgeToFin {r t : Nat} (hr : 2 ≤ r) (ht : r = 2 ∨ 2 ≤ t) : CatEdge r t → Fin (catSize r t)
  | .spineEdge i =>
      ⟨i.val, by have := catSize_eq r t hr ht; omega⟩
  | .leafEdge0 s =>
      ⟨(r - 1) + s.val, by have := catSize_eq r t hr ht; omega⟩
  | .leafEdgeMid i s =>
      ⟨(r - 1) + (t - 1) + (i.val * (t - 2) + s.val), by
        have hlt : i.val * (t - 2) + s.val < (r - 2) * (t - 2) := by
          calc i.val * (t - 2) + s.val
              < i.val * (t - 2) + (t - 2) := Nat.add_lt_add_left s.isLt _
            _ = (i.val + 1) * (t - 2) := by rw [Nat.succ_mul]
            _ ≤ (r - 2) * (t - 2) := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt i.isLt)
        have := catSize_eq r t hr ht
        omega⟩
  | .leafEdgeLast s =>
      ⟨(r - 1) + (t - 1) + (r - 2) * (t - 2) + s.val, by
        have := catSize_eq r t hr ht; omega⟩

theorem sumFin_catEdge (r t : Nat) (hr : 2 ≤ r) (ht : r = 2 ∨ 2 ≤ t) (g : Fin (catSize r t) → Nat) :
    sumFin (catSize r t) g = sumCatEdge r t (fun e => g (catEdgeToFin hr ht e)) := by
  have heq := (catSize_eq r t hr ht).symm
  rw [sumFin_cast heq g (fun k => g ⟨k.val, Nat.lt_of_lt_of_eq k.isLt heq.symm⟩) (fun _ => rfl)]
  rw [sumFin_split ((r - 1) + (t - 1) + (r - 2) * (t - 2)) (t - 1)]
  rw [sumFin_split ((r - 1) + (t - 1)) ((r - 2) * (t - 2))]
  rw [sumFin_split (r - 1) (t - 1)]
  unfold sumCatEdge
  have h1 : sumFin (r - 1) (fun i => g ⟨i.val, by omega⟩) = sumFin (r - 1) (fun i => g (catEdgeToFin hr ht (.spineEdge i))) :=
    sumFin_congr (fun _ => rfl)
  have h2 : sumFin (t - 1) (fun j => g ⟨(r - 1) + j.val, by omega⟩) = sumFin (t - 1) (fun s => g (catEdgeToFin hr ht (.leafEdge0 s))) :=
    sumFin_congr (fun _ => rfl)
  have h3 : sumFin ((r - 2) * (t - 2)) (fun j => g ⟨(r - 1) + (t - 1) + j.val, by omega⟩)
          = sumFin (r - 2) (fun i => sumFin (t - 2) (fun s => g (catEdgeToFin hr ht (.leafEdgeMid i s)))) := by
    rw [← sumFin_prod (r - 2) (t - 2) (fun i s => g (catEdgeToFin hr ht (.leafEdgeMid i s)))]
    apply sumFin_congr
    intro k
    have hdivmod : k.val / (t - 2) * (t - 2) + k.val % (t - 2) = k.val := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod k.val (t - 2)
    simp only [catEdgeToFin, hdivmod]
  have h4 : sumFin (t - 1) (fun j => g ⟨(r - 1) + (t - 1) + (r - 2) * (t - 2) + j.val, by omega⟩)
          = sumFin (t - 1) (fun s => g (catEdgeToFin hr ht (.leafEdgeLast s))) :=
    sumFin_congr (fun _ => rfl)
  simp only [h1, h2, h3, h4]

/-- Inverse of `catEdgeToFin`. -/
def finToCatEdge {r t : Nat} (hr : 2 ≤ r) (ht : r = 2 ∨ 2 ≤ t) (k : Fin (catSize r t)) : CatEdge r t :=
  if h1 : k.val < r - 1 then
    .spineEdge ⟨k.val, h1⟩
  else if h2 : k.val < (r - 1) + (t - 1) then
    .leafEdge0 ⟨k.val - (r - 1), by omega⟩
  else if h3 : k.val < (r - 1) + (t - 1) + (r - 2) * (t - 2) then
    have ht2pos : 0 < t - 2 := by
      rcases Nat.eq_zero_or_pos (t - 2) with h0 | hpos
      · rw [h0, Nat.mul_zero] at h3; omega
      · exact hpos
    let idx := k.val - ((r - 1) + (t - 1))
    .leafEdgeMid
      ⟨idx / (t - 2), Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)⟩
      ⟨idx % (t - 2), Nat.mod_lt idx ht2pos⟩
  else
    .leafEdgeLast ⟨k.val - ((r - 1) + (t - 1) + (r - 2) * (t - 2)), by
      have := catSize_eq r t hr ht; omega⟩

theorem finToCatEdge_catEdgeToFin {r t : Nat} (hr : 2 ≤ r) (ht : r = 2 ∨ 2 ≤ t) (e : CatEdge r t) :
    finToCatEdge hr ht (catEdgeToFin hr ht e) = e := by
  cases e with
  | spineEdge i =>
    simp only [catEdgeToFin, finToCatEdge, i.isLt, ↓reduceDIte]
  | leafEdge0 s =>
    have h1 : ¬ ((r - 1) + s.val < r - 1) := by omega
    have h2 : (r - 1) + s.val < (r - 1) + (t - 1) := by omega
    simp only [catEdgeToFin, finToCatEdge, h1, h2, ↓reduceDIte, Nat.add_sub_cancel_left]
  | leafEdgeMid i s =>
    have hlt : i.val * (t - 2) + s.val < (r - 2) * (t - 2) := by
      calc i.val * (t - 2) + s.val
          < i.val * (t - 2) + (t - 2) := Nat.add_lt_add_left s.isLt _
        _ = (i.val + 1) * (t - 2) := by rw [Nat.succ_mul]
        _ ≤ (r - 2) * (t - 2) := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt i.isLt)
    have h1 : ¬ ((r - 1) + (t - 1) + (i.val * (t - 2) + s.val) < r - 1) := by omega
    have h2 : ¬ ((r - 1) + (t - 1) + (i.val * (t - 2) + s.val) < (r - 1) + (t - 1)) := by omega
    have h3 : (r - 1) + (t - 1) + (i.val * (t - 2) + s.val) < (r - 1) + (t - 1) + (r - 2) * (t - 2) := by omega
    have ht2pos : 0 < t - 2 := Nat.lt_of_le_of_lt (Nat.zero_le _) s.isLt
    simp only [catEdgeToFin, finToCatEdge, h1, h2, h3, ↓reduceDIte, Nat.add_sub_cancel_left]
    have hdiv : (i.val * (t - 2) + s.val) / (t - 2) = i.val := by
      rw [Nat.mul_comm, Nat.mul_add_div ht2pos, Nat.div_eq_of_lt s.isLt, Nat.add_zero]
    have hmod : (i.val * (t - 2) + s.val) % (t - 2) = s.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt s.isLt]
    have hlt_comm : i.val * (t - 2) + s.val < (t - 2) * (r - 2) := by
      rw [Nat.mul_comm (r - 2)] at hlt; exact hlt
    have hi : (⟨(i.val * (t - 2) + s.val) / (t - 2), Nat.div_lt_of_lt_mul hlt_comm⟩ : Fin (r - 2)) = i :=
      Fin.ext hdiv
    have hs : (⟨(i.val * (t - 2) + s.val) % (t - 2), Nat.mod_lt _ ht2pos⟩ : Fin (t - 2)) = s :=
      Fin.ext hmod
    rw [hi, hs]
  | leafEdgeLast s =>
    have h1 : ¬ ((r - 1) + (t - 1) + (r - 2) * (t - 2) + s.val < r - 1) := by omega
    have h2 : ¬ ((r - 1) + (t - 1) + (r - 2) * (t - 2) + s.val < (r - 1) + (t - 1)) := by omega
    have h3 : ¬ ((r - 1) + (t - 1) + (r - 2) * (t - 2) + s.val < (r - 1) + (t - 1) + (r - 2) * (t - 2)) := by omega
    simp only [catEdgeToFin, finToCatEdge, h1, h2, h3, ↓reduceDIte, Nat.add_sub_cancel_left]

theorem catVertToFin_inj {r t : Nat} (hr : 2 ≤ r) (ht : r = 2 ∨ 2 ≤ t)
    {v₁ v₂ : CatVert r t} (h : catVertToFin hr ht v₁ = catVertToFin hr ht v₂) : v₁ = v₂ := by
  have hval := congrArg Fin.val h
  cases v₁ <;> cases v₂ <;> simp only [catVertToFin] at hval
  · exact congrArg CatVert.spine (Fin.ext hval)
  · omega
  · omega
  · omega
  · omega
  · exact congrArg CatVert.leaf0 (Fin.ext (by omega))
  · omega
  · omega
  · omega
  · omega
  · rename_i i₁ s₁ i₂ s₂
    have heq : i₁.val * (t - 2) + s₁.val = i₂.val * (t - 2) + s₂.val := by omega
    have ht2pos : 0 < t - 2 := Nat.lt_of_le_of_lt (Nat.zero_le _) s₁.isLt
    have hi : i₁.val = i₂.val := by
      have hdiv := congrArg (· / (t - 2)) heq
      rw [Nat.mul_comm i₁.val, Nat.mul_add_div ht2pos, Nat.div_eq_of_lt s₁.isLt, Nat.add_zero] at hdiv
      rw [Nat.mul_comm i₂.val, Nat.mul_add_div ht2pos, Nat.div_eq_of_lt s₂.isLt, Nat.add_zero] at hdiv
      exact hdiv
    have hs : s₁.val = s₂.val := by rw [hi] at heq; omega
    rw [Fin.ext hi, Fin.ext hs]
  · rename_i i₁ s₁ s₂
    have hlt : i₁.val * (t - 2) + s₁.val < (r - 2) * (t - 2) := by
      calc i₁.val * (t - 2) + s₁.val
          < i₁.val * (t - 2) + (t - 2) := Nat.add_lt_add_left s₁.isLt _
        _ = (i₁.val + 1) * (t - 2) := by rw [Nat.succ_mul]
        _ ≤ (r - 2) * (t - 2) := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt i₁.isLt)
    omega
  · omega
  · omega
  · rename_i s₁ i₂ s₂
    have hlt : i₂.val * (t - 2) + s₂.val < (r - 2) * (t - 2) := by
      calc i₂.val * (t - 2) + s₂.val
          < i₂.val * (t - 2) + (t - 2) := Nat.add_lt_add_left s₂.isLt _
        _ = (i₂.val + 1) * (t - 2) := by rw [Nat.succ_mul]
        _ ≤ (r - 2) * (t - 2) := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt i₂.isLt)
    omega
  · exact congrArg CatVert.leafLast (Fin.ext (by omega))

/-- Concrete endpoints of the `m`-fold disjoint union `m S_{t,...,t}`. -/
def mCatEdgeU (m r t : Nat) (hr : 2 ≤ r) (ht : r = 2 ∨ 2 ≤ t)
    (e : Fin (m * catSize r t)) : Fin (m * catOrder r t) :=
  let q0 := catSize r t
  have hq0 : 0 < q0 := by unfold q0 catSize; omega
  let c := e.val / q0
  have hc : c < m := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq e.isLt (Nat.mul_comm m q0))
  let e0 : Fin q0 := ⟨e.val % q0, Nat.mod_lt e.val hq0⟩
  let v0 := catVertToFin hr ht (catEdgeU hr (finToCatEdge hr ht e0))
  ⟨c * catOrder r t + v0.val, by
    calc c * catOrder r t + v0.val
        < c * catOrder r t + catOrder r t := Nat.add_lt_add_left v0.isLt _
      _ = (c + 1) * catOrder r t := by rw [Nat.succ_mul]
      _ ≤ m * catOrder r t := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hc)⟩

def mCatEdgeV (m r t : Nat) (hr : 2 ≤ r) (ht : r = 2 ∨ 2 ≤ t)
    (e : Fin (m * catSize r t)) : Fin (m * catOrder r t) :=
  let q0 := catSize r t
  have hq0 : 0 < q0 := by unfold q0 catSize; omega
  let c := e.val / q0
  have hc : c < m := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq e.isLt (Nat.mul_comm m q0))
  let e0 : Fin q0 := ⟨e.val % q0, Nat.mod_lt e.val hq0⟩
  let v0 := catVertToFin hr ht (catEdgeV hr (finToCatEdge hr ht e0))
  ⟨c * catOrder r t + v0.val, by
    calc c * catOrder r t + v0.val
        < c * catOrder r t + catOrder r t := Nat.add_lt_add_left v0.isLt _
      _ = (c + 1) * catOrder r t := by rw [Nat.succ_mul]
      _ ≤ m * catOrder r t := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hc)⟩

theorem mCatEdge_ne (m r t : Nat) (hr : 2 ≤ r) (ht : r = 2 ∨ 2 ≤ t)
    (e : Fin (m * catSize r t)) :
    mCatEdgeU m r t hr ht e ≠ mCatEdgeV m r t hr ht e := by
  intro h
  have hval := congrArg Fin.val h
  simp only [mCatEdgeU, mCatEdgeV] at hval
  have hveq : catVertToFin hr ht (catEdgeU hr (finToCatEdge hr ht ⟨e.val % catSize r t, _⟩))
            = catVertToFin hr ht (catEdgeV hr (finToCatEdge hr ht ⟨e.val % catSize r t, _⟩)) :=
    Fin.ext (by omega)
  exact catEdge_ne hr _ (catVertToFin_inj hr ht hveq)

/-! ## Section 4: Super `(a, 3)`-Edge-Antimagic Total Labeling Definition -/

/-- A super `(a, 3)`-edge-antimagic total labeling of a graph `(Fin p, Fin q, u, v)`. -/
structure SuperA3EAT (p q : Nat) (u v : Fin q → Fin p) (a : Nat) where
  fV : Fin p → Nat
  fE : Fin q → Nat
  fV_range : ∀ x, 1 ≤ fV x ∧ fV x ≤ p
  fV_inj : ∀ x y, fV x = fV y → x = y
  fE_range : ∀ e, p + 1 ≤ fE e ∧ fE e ≤ p + q
  fE_inj : ∀ e₁ e₂, fE e₁ = fE e₂ → e₁ = e₂
  weightIdx : Fin q → Fin q
  weightIdx_inj : ∀ e₁ e₂, weightIdx e₁ = weightIdx e₂ → e₁ = e₂
  weight_eq : ∀ e, fV (u e) + fV (v e) + fE e = a + 3 * (weightIdx e).val

theorem SuperA3EAT.two_mul_sum_fV {p q : Nat} {u v : Fin q → Fin p} {a : Nat}
    (L : SuperA3EAT p q u v a) :
    2 * sumFin p L.fV = p * (p + 1) := by
  let σ : Fin p → Fin p := fun x => ⟨L.fV x - 1, by have := L.fV_range x; omega⟩
  have hσ_inj : ∀ x y, σ x = σ y → x = y := by
    intro x y h
    have hv : L.fV x - 1 = L.fV y - 1 := congrArg Fin.val h
    have hx := L.fV_range x; have hy := L.fV_range y
    exact L.fV_inj x y (by omega)
  have hcongr : sumFin p L.fV = sumFin p (fun x => (σ x).val + 1) :=
    sumFin_congr (fun x => by have := L.fV_range x; simp only [σ]; omega)
  rw [hcongr, sumFin_perm p σ hσ_inj (fun i => i.val + 1), two_mul_sumFin_id_succ]

theorem SuperA3EAT.two_mul_sum_fE {p q : Nat} {u v : Fin q → Fin p} {a : Nat}
    (L : SuperA3EAT p q u v a) :
    2 * sumFin q L.fE = 2 * q * p + q * (q + 1) := by
  let σ : Fin q → Fin q := fun e => ⟨L.fE e - (p + 1), by have := L.fE_range e; omega⟩
  have hσ_inj : ∀ e₁ e₂, σ e₁ = σ e₂ → e₁ = e₂ := by
    intro e₁ e₂ h
    have hv : L.fE e₁ - (p + 1) = L.fE e₂ - (p + 1) := congrArg Fin.val h
    have h1 := L.fE_range e₁; have h2 := L.fE_range e₂
    exact L.fE_inj e₁ e₂ (by omega)
  have hcongr : sumFin q L.fE = sumFin q (fun e => p + ((σ e).val + 1)) :=
    sumFin_congr (fun e => by have := L.fE_range e; simp only [σ]; omega)
  rw [hcongr, sumFin_add, sumFin_const, sumFin_perm q σ hσ_inj (fun i => i.val + 1),
      Nat.mul_add, two_mul_sumFin_id_succ]
  rw [Nat.mul_assoc]

theorem SuperA3EAT.two_mul_sum_weights {p q : Nat} {u v : Fin q → Fin p} {a : Nat}
    (L : SuperA3EAT p q u v a) :
    2 * sumFin q (fun e => L.fV (u e) + L.fV (v e) + L.fE e)
    = 2 * q * a + 3 * (q * (q - 1)) := by
  have hcongr : sumFin q (fun e => L.fV (u e) + L.fV (v e) + L.fE e)
              = sumFin q (fun e => a + 3 * (L.weightIdx e).val) :=
    sumFin_congr L.weight_eq
  rw [hcongr, sumFin_add, sumFin_const, sumFin_mul_left,
      sumFin_perm q L.weightIdx L.weightIdx_inj (fun i => i.val)]
  rw [Nat.mul_add]
  have h3 : 2 * (3 * sumFin q (fun i => i.val)) = 3 * (2 * sumFin q (fun i => i.val)) := by
    rw [← Nat.mul_assoc, Nat.mul_comm 2 3, Nat.mul_assoc]
  rw [h3, two_mul_sumFin_id, Nat.mul_assoc]

/-- Lower and upper bounds on `a` for any loopless graph (`u e ≠ v e`) with `q >= 1`. -/
theorem SuperA3EAT.bounds_a {p q : Nat} {u v : Fin q → Fin p} {a : Nat}
    (hq : 1 ≤ q) (hne : ∀ e, u e ≠ v e) (L : SuperA3EAT p q u v a) :
    p + 4 ≤ a ∧ a + 3 * (q - 1) ≤ 3 * p + q - 1 := by
  constructor
  · obtain ⟨e0, he0⟩ := fin_inj_surj q L.weightIdx L.weightIdx_inj ⟨0, by omega⟩
    have hw := L.weight_eq e0
    rw [he0] at hw
    simp only [Nat.mul_zero, Nat.add_zero] at hw
    have hu := L.fV_range (u e0)
    have hv := L.fV_range (v e0)
    have he := L.fE_range e0
    have huv : L.fV (u e0) ≠ L.fV (v e0) := fun h => hne e0 (L.fV_inj _ _ h)
    omega
  · obtain ⟨e1, he1⟩ := fin_inj_surj q L.weightIdx L.weightIdx_inj ⟨q - 1, by omega⟩
    have hw := L.weight_eq e1
    rw [he1] at hw
    dsimp only at hw
    have hu := L.fV_range (u e1)
    have hv := L.fV_range (v e1)
    have he := L.fE_range e1
    have huv : L.fV (u e1) ≠ L.fV (v e1) := fun h => hne e1 (L.fV_inj _ _ h)
    omega

/-! ## Section 5: Main Non-Existence Theorems (Disproof of Problem 1.2) -/

/-- Exact weight-sum identity for `m S_{t,...,t}`. -/
theorem mCat_weight_sum_identity (m r t a : Nat) (hr : 2 ≤ r) (ht : r = 2 ∨ 2 ≤ t)
    (L : SuperA3EAT (m * catOrder r t) (m * catSize r t) (mCatEdgeU m r t hr ht) (mCatEdgeV m r t hr ht) a) :
    let p := m * catOrder r t
    let q := m * catSize r t
    let S_spine := sumFin m (fun c => sumFin r (fun i =>
      L.fV ⟨c.val * catOrder r t + (catVertToFin hr ht (.spine i)).val, by
        have hv := (catVertToFin hr ht (.spine i)).isLt
        calc c.val * catOrder r t + (catVertToFin hr ht (.spine i)).val
            < c.val * catOrder r t + catOrder r t := Nat.add_lt_add_left hv _
          _ = (c.val + 1) * catOrder r t := by rw [Nat.succ_mul]
          _ ≤ m * catOrder r t := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt c.isLt)⟩))
    2 * (t - 1) * S_spine + p * (p + 1) + 2 * q * p + q * (q + 1)
    = 2 * q * a + 3 * (q * (q - 1)) := by
  intro p q S_spine
  have hW := L.two_mul_sum_weights
  rw [sumFin_add] at hW
  rw [Nat.mul_add, L.two_mul_sum_fE] at hW
  have hE : sumFin q (fun e => L.fV (mCatEdgeU m r t hr ht e) + L.fV (mCatEdgeV m r t hr ht e))
          = sumFin p L.fV + (t - 1) * S_spine := by
    let p0 := catOrder r t
    let q0 := catSize r t
    let fCopy : Fin m → CatVert r t → Nat := fun c v =>
      L.fV ⟨c.val * p0 + (catVertToFin hr ht v).val, by
        have hv := (catVertToFin hr ht v).isLt
        calc c.val * p0 + (catVertToFin hr ht v).val
            < c.val * p0 + p0 := Nat.add_lt_add_left hv _
          _ = (c.val + 1) * p0 := by rw [Nat.succ_mul]
          _ ≤ m * p0 := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt c.isLt)⟩
    have hL' : sumFin q (fun e => L.fV (mCatEdgeU m r t hr ht e) + L.fV (mCatEdgeV m r t hr ht e))
             = sumFin m (fun c => sumFin q0 (fun e0 =>
                fCopy c (catEdgeU hr (finToCatEdge hr ht e0)) + fCopy c (catEdgeV hr (finToCatEdge hr ht e0)))) := by
      rw [← sumFin_prod m q0]
      exact sumFin_congr (fun _ => rfl)
    rw [hL']
    have hcopy : ∀ c : Fin m,
        sumFin q0 (fun e0 => fCopy c (catEdgeU hr (finToCatEdge hr ht e0)) + fCopy c (catEdgeV hr (finToCatEdge hr ht e0)))
        = sumCatVert r t (fCopy c) + (t - 1) * sumFin r (fun i => fCopy c (.spine i)) := by
      intro c
      rw [sumFin_catEdge r t hr ht]
      have hcongr : sumCatEdge r t (fun e => fCopy c (catEdgeU hr (finToCatEdge hr ht (catEdgeToFin hr ht e)))
                                          + fCopy c (catEdgeV hr (finToCatEdge hr ht (catEdgeToFin hr ht e))))
                  = sumCatEdge r t (fun e => fCopy c (catEdgeU hr e) + fCopy c (catEdgeV hr e)) := by
        unfold sumCatEdge
        have h1 : sumFin (r - 1) (fun i => fCopy c (catEdgeU hr (finToCatEdge hr ht (catEdgeToFin hr ht (.spineEdge i))))
                                         + fCopy c (catEdgeV hr (finToCatEdge hr ht (catEdgeToFin hr ht (.spineEdge i)))))
                = sumFin (r - 1) (fun i => fCopy c (catEdgeU hr (.spineEdge i)) + fCopy c (catEdgeV hr (.spineEdge i))) :=
          sumFin_congr (fun i => by rw [finToCatEdge_catEdgeToFin])
        have h2 : sumFin (t - 1) (fun s => fCopy c (catEdgeU hr (finToCatEdge hr ht (catEdgeToFin hr ht (.leafEdge0 s))))
                                         + fCopy c (catEdgeV hr (finToCatEdge hr ht (catEdgeToFin hr ht (.leafEdge0 s)))))
                = sumFin (t - 1) (fun s => fCopy c (catEdgeU hr (.leafEdge0 s)) + fCopy c (catEdgeV hr (.leafEdge0 s))) :=
          sumFin_congr (fun s => by rw [finToCatEdge_catEdgeToFin])
        have h3 : sumFin (r - 2) (fun i => sumFin (t - 2) (fun s =>
                    fCopy c (catEdgeU hr (finToCatEdge hr ht (catEdgeToFin hr ht (.leafEdgeMid i s))))
                  + fCopy c (catEdgeV hr (finToCatEdge hr ht (catEdgeToFin hr ht (.leafEdgeMid i s))))))
                = sumFin (r - 2) (fun i => sumFin (t - 2) (fun s =>
                    fCopy c (catEdgeU hr (.leafEdgeMid i s)) + fCopy c (catEdgeV hr (.leafEdgeMid i s)))) :=
          sumFin_congr (fun i => sumFin_congr (fun s => by rw [finToCatEdge_catEdgeToFin]))
        have h4 : sumFin (t - 1) (fun s => fCopy c (catEdgeU hr (finToCatEdge hr ht (catEdgeToFin hr ht (.leafEdgeLast s))))
                                         + fCopy c (catEdgeV hr (finToCatEdge hr ht (catEdgeToFin hr ht (.leafEdgeLast s)))))
                = sumFin (t - 1) (fun s => fCopy c (catEdgeU hr (.leafEdgeLast s)) + fCopy c (catEdgeV hr (.leafEdgeLast s))) :=
          sumFin_congr (fun s => by rw [finToCatEdge_catEdgeToFin])
        rw [h1, h2, h3, h4]
      rw [hcongr, sumCatEdge_endpoints r t hr ht (fCopy c)]
    rw [sumFin_congr hcopy, sumFin_add, sumFin_mul_left]
    congr 1
    have hV : sumFin p L.fV = sumFin m (fun c => sumFin p0 (fun v0 =>
        L.fV ⟨c.val * p0 + v0.val, by
          calc c.val * p0 + v0.val
              < c.val * p0 + p0 := Nat.add_lt_add_left v0.isLt _
            _ = (c.val + 1) * p0 := by rw [Nat.succ_mul]
            _ ≤ m * p0 := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt c.isLt)⟩)) := by
      rw [← sumFin_prod m p0]
      apply sumFin_congr
      intro x
      have hdm : x.val / p0 * p0 + x.val % p0 = x.val := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod x.val p0
      exact congrArg L.fV (Fin.ext hdm.symm)
    rw [hV]
    apply sumFin_congr
    intro c
    rw [sumFin_catVert r t hr ht]
  rw [hE, Nat.mul_add, L.two_mul_sum_fV] at hW
  rw [← Nat.mul_assoc] at hW
  dsimp only [p, q] at *
  omega

/-- **Theorem 1 (Exact Necessary Modular Condition for Odd `m, r, t`):**
    If `m >= 1`, `r >= 3`, `t >= 3` are all odd and `m S_{t,...,t}` has a super `(a, 3)`-EAT
    labeling, then writing `p = m * (r * (t - 1) + 2)` and `δ : Int := a - (p + m + 3)`,
    we have `-(m - 1 : Int) ≤ δ`, `δ ≤ (m - 1 : Int)`, and
    `(2 * (t - 1) : Int) ∣ (2 * (m : Int) * δ + ((t - 1 : Nat) : Int))`. -/
theorem necessary_congruence_odd (m r t a : Nat)
    (hm : 1 ≤ m) (hr : 3 ≤ r) (ht : 3 ≤ t)
    (hm_odd : m % 2 = 1) (hr_odd : r % 2 = 1) (ht_odd : t % 2 = 1)
    (L : SuperA3EAT (m * catOrder r t) (m * catSize r t)
           (mCatEdgeU m r t (by omega) (Or.inr (by omega)))
           (mCatEdgeV m r t (by omega) (Or.inr (by omega))) a) :
    let p : Nat := m * catOrder r t
    let δ : Int := (a : Int) - ((p + m + 3 : Nat) : Int)
    (-((m - 1 : Nat) : Int) ≤ δ ∧ δ ≤ ((m - 1 : Nat) : Int)) ∧
    ((2 * ((t - 1 : Nat) : Int)) ∣ (2 * (m : Int) * δ + ((t - 1 : Nat) : Int))) := by
  intro p δ
  let q : Nat := m * catSize r t
  have hq_ge : 1 ≤ q := by
    have : 1 ≤ catSize r t := by unfold catSize; omega
    exact Nat.mul_le_mul hm this
  have hb := L.bounds_a hq_ge (mCatEdge_ne m r t (by omega) (Or.inr (by omega)))
  have hq_eq : q + m = p := by
    show m * (r * (t - 1) + 1) + m = m * (r * (t - 1) + 2)
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_add]
    omega
  have hbounds : (-((m - 1 : Nat) : Int) ≤ δ ∧ δ ≤ ((m - 1 : Nat) : Int)) := by
    dsimp only [δ]
    omega
  refine ⟨hbounds, ?_⟩
  have hid := mCat_weight_sum_identity m r t a (by omega) (Or.inr (by omega)) L
  let hr2 : 2 ≤ r := by omega
  let ht2 : r = 2 ∨ 2 ≤ t := Or.inr (by omega)
  let S_nat : Nat := sumFin m (fun c => sumFin r (fun i =>
    L.fV ⟨c.val * catOrder r t + (catVertToFin hr2 ht2 (.spine i)).val, by
      have hv := (catVertToFin hr2 ht2 (.spine i)).isLt
      calc c.val * catOrder r t + (catVertToFin hr2 ht2 (.spine i)).val
          < c.val * catOrder r t + catOrder r t := Nat.add_lt_add_left hv _
        _ = (c.val + 1) * catOrder r t := by rw [Nat.succ_mul]
        _ ≤ m * catOrder r t := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt c.isLt)⟩))
  let t1 : Int := ((t - 1 : Nat) : Int)
  let mZ : Int := (m : Int)
  let rZ : Int := (r : Int)
  let pZ : Int := (p : Int)
  let qZ : Int := (q : Int)
  let S : Int := (S_nat : Int)
  have hidZ : 2 * t1 * S + pZ * (pZ + 1) + 2 * qZ * pZ + qZ * (qZ + 1)
            = 2 * qZ * (a : Int) + 3 * (qZ * (qZ - 1)) := by
    have hq1 : ((q - 1 : Nat) : Int) = qZ - 1 := by dsimp only [qZ]; omega
    have h := congrArg (fun n : Nat => (n : Int)) hid
    simp only [Int.natCast_add, Int.natCast_mul] at h
    change (2 : Int) * t1 * S + pZ * (pZ + 1) + 2 * qZ * pZ + qZ * (qZ + 1)
         = 2 * qZ * (a : Int) + 3 * (qZ * ((q - 1 : Nat) : Int)) at h
    rw [hq1] at h
    exact h
  have hpZ : pZ = mZ * rZ * t1 + 2 * mZ := by
    have hpN : p = m * r * (t - 1) + 2 * m := by
      show m * (r * (t - 1) + 2) = m * r * (t - 1) + 2 * m
      rw [Nat.mul_add, Nat.mul_assoc, Nat.mul_comm m 2]
    have h := congrArg (fun n : Nat => (n : Int)) hpN
    simp only [Int.natCast_add, Int.natCast_mul] at h
    exact h
  have hqZ : qZ = mZ * rZ * t1 + mZ := by
    have hqN : q = m * r * (t - 1) + m := by
      show m * (r * (t - 1) + 1) = m * r * (t - 1) + m
      rw [Nat.mul_add, Nat.mul_assoc, Nat.mul_one]
    have h := congrArg (fun n : Nat => (n : Int)) hqN
    simp only [Int.natCast_add, Int.natCast_mul] at h
    exact h
  have haZ : (a : Int) = pZ + mZ + 3 + δ := by
    dsimp only [δ, pZ, mZ]; omega
  have hkey : 2 * t1 * S = mZ * rZ * t1 * (pZ + 1) + 2 * qZ * δ := by
    have h1 : 2 * t1 * S + pZ * (pZ + 1) + 2 * qZ * pZ + qZ * (qZ + 1)
            = 2 * qZ * (pZ + mZ + 3 + δ) + 3 * (qZ * (qZ - 1)) := by
      rw [← haZ]; exact hidZ
    have hpm : pZ - 2 * mZ = mZ * rZ * t1 := by rw [hpZ]; omega
    have hqpm : qZ + mZ = pZ := by rw [hpZ, hqZ]; omega
    have h2qm : 2 * qZ - pZ = pZ - 2 * mZ := by omega
    have hstep : 2 * qZ * (pZ + mZ + 3 + δ) + 3 * (qZ * (qZ - 1))
               - (pZ * (pZ + 1) + 2 * qZ * pZ + qZ * (qZ + 1))
               = (pZ - 2 * mZ) * (pZ + 1) + 2 * qZ * δ := by
      calc 2 * qZ * (pZ + mZ + 3 + δ) + 3 * (qZ * (qZ - 1))
           - (pZ * (pZ + 1) + 2 * qZ * pZ + qZ * (qZ + 1))
          = 2 * qZ * pZ + 2 * qZ * mZ + 6 * qZ + 2 * qZ * δ + (3 * (qZ * qZ) - 3 * qZ)
            - (pZ * pZ + pZ + 2 * qZ * pZ + qZ * qZ + qZ) := by
              have e1 : 2 * qZ * (pZ + mZ + 3 + δ) = 2 * qZ * pZ + 2 * qZ * mZ + 6 * qZ + 2 * qZ * δ := by
                rw [Int.mul_add, Int.mul_add, Int.mul_add]; omega
              have e2 : 3 * (qZ * (qZ - 1)) = 3 * (qZ * qZ) - 3 * qZ := by
                rw [Int.mul_sub, Int.mul_one, Int.mul_sub]
              have e3 : pZ * (pZ + 1) = pZ * pZ + pZ := by rw [Int.mul_add, Int.mul_one]
              have e4 : qZ * (qZ + 1) = qZ * qZ + qZ := by rw [Int.mul_add, Int.mul_one]
              rw [e1, e2, e3, e4]; omega
        _ = 2 * qZ * (qZ + mZ + 1) - pZ * (pZ + 1) + 2 * qZ * δ := by
              have e1 : 2 * qZ * (qZ + mZ + 1) = 2 * (qZ * qZ) + 2 * qZ * mZ + 2 * qZ := by
                rw [Int.mul_add, Int.mul_add, Int.mul_one, Int.mul_assoc 2 qZ qZ]
              have e2 : pZ * (pZ + 1) = pZ * pZ + pZ := by rw [Int.mul_add, Int.mul_one]
              rw [e1, e2]; omega
        _ = (2 * qZ - pZ) * (pZ + 1) + 2 * qZ * δ := by
              rw [hqpm, Int.sub_mul]
        _ = (pZ - 2 * mZ) * (pZ + 1) + 2 * qZ * δ := by
              rw [h2qm]
    rw [hpm] at hstep
    omega
  have hkey2 : 2 * t1 * S = mZ * rZ * (pZ + 1) * t1 + 2 * t1 * (mZ * rZ * δ) + 2 * mZ * δ := by
    rw [hqZ] at hkey
    have e1 : 2 * (mZ * rZ * t1 + mZ) * δ = 2 * t1 * (mZ * rZ * δ) + 2 * mZ * δ := by
      rw [Int.mul_add, Int.add_mul]
      have hterm : 2 * (mZ * rZ * t1) * δ = 2 * t1 * (mZ * rZ * δ) := by
        calc 2 * (mZ * rZ * t1) * δ
            = 2 * (t1 * (mZ * rZ)) * δ := by rw [Int.mul_comm (mZ * rZ) t1]
          _ = (2 * t1) * (mZ * rZ) * δ := by rw [Int.mul_assoc 2 t1 (mZ * rZ)]
          _ = 2 * t1 * (mZ * rZ * δ) := by rw [Int.mul_assoc (2 * t1) (mZ * rZ) δ]
      rw [hterm]
    have e2 : mZ * rZ * t1 * (pZ + 1) = mZ * rZ * (pZ + 1) * t1 := by
      rw [Int.mul_assoc (mZ * rZ), Int.mul_comm t1 (pZ + 1), ← Int.mul_assoc]
    rw [e1, e2] at hkey
    omega
  have hp_even : p % 2 = 0 := by
    have ht1_even : (t - 1) % 2 = 0 := by omega
    have hrt1 : (r * (t - 1)) % 2 = 0 := by rw [Nat.mul_mod, ht1_even]; simp
    have hcat : catOrder r t % 2 = 0 := by unfold catOrder; omega
    show (m * catOrder r t) % 2 = 0
    rw [Nat.mul_mod, hcat]; simp
  have hmr_odd : (m * r) % 2 = 1 := by
    rw [Nat.mul_mod, hm_odd, hr_odd]
  have hmrp1_odd : (m * r * (p + 1)) % 2 = 1 := by
    rw [Nat.mul_mod, hmr_odd]
    have hp1 : (p + 1) % 2 = 1 := by omega
    rw [hp1]
  let K : Int := ((m * r * (p + 1) / 2 : Nat) : Int)
  have hmrp1_eq : mZ * rZ * (pZ + 1) = 2 * K + 1 := by
    have hN : m * r * (p + 1) = 2 * (m * r * (p + 1) / 2) + 1 := by omega
    have h := congrArg (fun n : Nat => (n : Int)) hN
    simp only [Int.natCast_add, Int.natCast_mul] at h
    exact h
  rw [hmrp1_eq] at hkey2
  have hdiv : 2 * mZ * δ + t1 = 2 * t1 * (S - K - mZ * rZ * δ) := by
    have e1 : (2 * K + 1) * t1 = 2 * t1 * K + t1 := by
      rw [Int.add_mul, Int.one_mul, Int.mul_comm (2 * K) t1, ← Int.mul_assoc, Int.mul_comm t1 2, Int.mul_assoc]
    have e2 : 2 * t1 * (S - K - mZ * rZ * δ) = 2 * t1 * S - 2 * t1 * K - 2 * t1 * (mZ * rZ * δ) := by
      rw [Int.mul_sub, Int.mul_sub]
    rw [e1] at hkey2
    rw [e2]
    omega
  exact ⟨S - K - mZ * rZ * δ, hdiv⟩

/-- **Theorem 2 (Infinite Non-Existence Family):**
    Whenever `m >= 1`, `r >= 3`, `t >= 3` are all odd and `t > 2 * m * (m - 1) + 1`,
    the graph `m S_{t,...,t}` has NO super `(a, 3)`-edge-antimagic total labeling for any `a`. -/
theorem no_super_a3_large_odd_t (m r t a : Nat)
    (hm : 1 ≤ m) (hr : 3 ≤ r) (ht : 3 ≤ t)
    (hm_odd : m % 2 = 1) (hr_odd : r % 2 = 1) (ht_odd : t % 2 = 1)
    (ht_large : 2 * m * (m - 1) + 1 < t) :
    ¬ Nonempty (SuperA3EAT (m * catOrder r t) (m * catSize r t)
        (mCatEdgeU m r t (by omega) (Or.inr (by omega)))
        (mCatEdgeV m r t (by omega) (Or.inr (by omega))) a) := by
  intro ⟨L⟩
  have ⟨⟨hlo, hhi⟩, ⟨qZ, hqZ⟩⟩ :=
    necessary_congruence_odd m r t a hm hr ht hm_odd hr_odd ht_odd L
  let δ : Int := (a : Int) - ((m * catOrder r t + m + 3 : Nat) : Int)
  have hbound_pos : 2 * (m : Int) * δ ≤ 2 * (m : Int) * ((m - 1 : Nat) : Int) := by
    have hm0 : (0 : Int) ≤ 2 * (m : Int) := by omega
    exact Int.mul_le_mul_of_nonneg_left hhi hm0
  have hbound_neg : -(2 * (m : Int) * ((m - 1 : Nat) : Int)) ≤ 2 * (m : Int) * δ := by
    have hm0 : (0 : Int) ≤ 2 * (m : Int) := by omega
    have h1 := Int.mul_le_mul_of_nonneg_left hlo hm0
    rw [Int.mul_neg] at h1
    exact h1
  have hltZ : 2 * (m : Int) * ((m - 1 : Nat) : Int) < ((t - 1 : Nat) : Int) := by
    have hN : 2 * m * (m - 1) < t - 1 := by omega
    have h := Int.ofNat_lt.mpr hN
    simp only [Int.natCast_mul] at h
    exact h
  have hpos : (0 : Int) < 2 * (m : Int) * δ + ((t - 1 : Nat) : Int) := by omega
  have hlt2 : 2 * (m : Int) * δ + ((t - 1 : Nat) : Int) < 2 * ((t - 1 : Nat) : Int) := by omega
  have hqZ_pos : 1 ≤ qZ := by
    by_cases hge : 1 ≤ qZ
    · exact hge
    · have hq0 : qZ ≤ 0 := by omega
      have hmul0 : 2 * ((t - 1 : Nat) : Int) * qZ ≤ 0 :=
        Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hq0
      rw [hqZ] at hpos
      omega
  have hmul1 : 2 * ((t - 1 : Nat) : Int) ≤ 2 * ((t - 1 : Nat) : Int) * qZ := by
    calc 2 * ((t - 1 : Nat) : Int)
        = 2 * ((t - 1 : Nat) : Int) * 1 := by rw [Int.mul_one]
      _ ≤ 2 * ((t - 1 : Nat) : Int) * qZ := Int.mul_le_mul_of_nonneg_left hqZ_pos (by omega)
  rw [hqZ] at hlt2
  omega

/-- **Theorem 3 (Minimal Counterexample with `m >= 2`):**
    The graph `3 S_{9, 9, 9}` (`m = 3`, `r = 3`, `t = 9`, with 78 vertices and 75 edges)
    has NO super `(a, 3)`-edge-antimagic total labeling for any `a`. -/
theorem counterexample_3S999 (a : Nat) :
    ¬ Nonempty (SuperA3EAT (3 * catOrder 3 9) (3 * catSize 3 9)
        (mCatEdgeU 3 3 9 (by omega) (Or.inr (by omega)))
        (mCatEdgeV 3 3 9 (by omega) (Or.inr (by omega))) a) := by
  intro ⟨L⟩
  have ⟨⟨hlo, hhi⟩, ⟨qZ, hqZ⟩⟩ :=
    necessary_congruence_odd 3 3 9 a (by omega) (by omega) (by omega) rfl rfl rfl L
  omega

/-- **Theorem 4 (Complete Negative Resolution of Problem 1.2):**
    It is FALSE that for every `m >= 2`, `r >= 2`, and valid `t != 2`,
    there exists `a` such that `m S_{t,...,t}` has a super `(a, 3)`-EAT labeling. -/
theorem problem_1_2_disproved :
    ¬ (∀ (m r t : Nat) (hr : 2 ≤ r) (ht : r = 2 ∨ 2 ≤ t),
        2 ≤ m → t ≠ 2 →
        ∃ a : Nat, Nonempty (SuperA3EAT (m * catOrder r t) (m * catSize r t)
          (mCatEdgeU m r t hr ht) (mCatEdgeV m r t hr ht) a)) := by
  intro hall
  obtain ⟨a, hL⟩ := hall 3 3 9 (by omega) (Or.inr (by omega)) (by omega) (by omega)
  exact counterexample_3S999 a hL

/-! ## Section 6: Constructive Positive Theorems (Multiplier Lemma & Even-`r` Family) -/

/-- **Theorem 5 (General Multiplier Lemma for Super `(a, 3)`-EAT Labelings):**
    If a single uniform caterpillar `S_{t,...,t}` has a super `(a₀, 3)`-EAT labeling
    (with `3 ≤ a₀`), then for EVERY `m ≥ 1`, the `m`-fold disjoint union `m S_{t,...,t}`
    has a super `(m * (a₀ - 3) + 3, 3)`-EAT labeling. -/
def mCat_multiplier (m r t a₀ : Nat) (hm : 1 ≤ m) (hr : 2 ≤ r) (ht : r = 2 ∨ 2 ≤ t)
    (ha₀ : 3 ≤ a₀)
    (L₀ : SuperA3EAT (catOrder r t) (catSize r t)
            (fun e => catVertToFin hr ht (catEdgeU hr (finToCatEdge hr ht e)))
            (fun e => catVertToFin hr ht (catEdgeV hr (finToCatEdge hr ht e))) a₀) :
    SuperA3EAT (m * catOrder r t) (m * catSize r t)
      (mCatEdgeU m r t hr ht) (mCatEdgeV m r t hr ht) (m * (a₀ - 3) + 3) := by
  let p0 := catOrder r t
  let q0 := catSize r t
  have hp0 : 0 < p0 := by unfold p0 catOrder; omega
  have hq0 : 0 < q0 := by unfold q0 catSize; omega
  refine
    { fV := fun x =>
        let c := x.val / p0
        let v0 : Fin p0 := ⟨x.val % p0, Nat.mod_lt x.val hp0⟩
        m * (L₀.fV v0 - 1) + (c + 1)
      fE := fun e =>
        let c := e.val / q0
        let e0 : Fin q0 := ⟨e.val % q0, Nat.mod_lt e.val hq0⟩
        m * (L₀.fE e0 - 1) + (c + 1)
      weightIdx := fun e =>
        let c := e.val / q0
        let e0 : Fin q0 := ⟨e.val % q0, Nat.mod_lt e.val hq0⟩
        ⟨(L₀.weightIdx e0).val * m + c, by
          have hc : c < m := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq e.isLt (Nat.mul_comm m q0))
          calc (L₀.weightIdx e0).val * m + c
              < (L₀.weightIdx e0).val * m + m := Nat.add_lt_add_left hc _
            _ = ((L₀.weightIdx e0).val + 1) * m := by rw [Nat.succ_mul]
            _ ≤ q0 * m := Nat.mul_le_mul_right m (Nat.succ_le_of_lt (L₀.weightIdx e0).isLt)
            _ = m * q0 := Nat.mul_comm q0 m⟩
      fV_range := ?_
      fV_inj := ?_
      fE_range := ?_
      fE_inj := ?_
      weightIdx_inj := ?_
      weight_eq := ?_ }
  · intro x
    dsimp only
    let c := x.val / p0
    have hc : c < m := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq x.isLt (Nat.mul_comm m p0))
    let v0 : Fin p0 := ⟨x.val % p0, Nat.mod_lt x.val hp0⟩
    have hv := L₀.fV_range v0
    constructor
    · exact Nat.le_add_left 1 _
    · have hle : L₀.fV v0 - 1 ≤ p0 - 1 := by omega
      have hmul : m * (L₀.fV v0 - 1) ≤ m * (p0 - 1) := Nat.mul_le_mul_left m hle
      have hmp0 : m * (p0 - 1) + m = m * p0 := by
        calc m * (p0 - 1) + m = m * (p0 - 1) + m * 1 := by rw [Nat.mul_one]
          _ = m * (p0 - 1 + 1) := by rw [← Nat.mul_add]
          _ = m * p0 := by rw [Nat.sub_add_cancel (by omega)]
      show m * (L₀.fV v0 - 1) + (c + 1) ≤ m * p0
      omega
  · intro x y h
    dsimp only at h
    let cx := x.val / p0; let cy := y.val / p0
    have hcx : cx < m := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq x.isLt (Nat.mul_comm m p0))
    have hcy : cy < m := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq y.isLt (Nat.mul_comm m p0))
    let vx : Fin p0 := ⟨x.val % p0, Nat.mod_lt x.val hp0⟩
    let vy : Fin p0 := ⟨y.val % p0, Nat.mod_lt y.val hp0⟩
    have hmpos : 0 < m := by omega
    have h1 : m * (L₀.fV vx - 1) + cx = m * (L₀.fV vy - 1) + cy := by
      dsimp only [cx, cy, vx, vy] at *; omega
    have hdiv := congrArg (· / m) h1
    rw [Nat.mul_add_div hmpos, Nat.div_eq_of_lt hcx, Nat.add_zero] at hdiv
    rw [Nat.mul_add_div hmpos, Nat.div_eq_of_lt hcy, Nat.add_zero] at hdiv
    have hmod := congrArg (· % m) h1
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hcx] at hmod
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hcy] at hmod
    have hrx := L₀.fV_range vx; have hry := L₀.fV_range vy
    have hveq : vx = vy := L₀.fV_inj vx vy (by omega)
    have hmodp : x.val % p0 = y.val % p0 := congrArg Fin.val hveq
    apply Fin.ext
    have hdx : p0 * cx + x.val % p0 = x.val := Nat.div_add_mod x.val p0
    have hdy : p0 * cy + y.val % p0 = y.val := Nat.div_add_mod y.val p0
    rw [← hdx, ← hdy, hmod, hmodp]
  · intro e
    dsimp only
    let c := e.val / q0
    have hc : c < m := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq e.isLt (Nat.mul_comm m q0))
    let e0 : Fin q0 := ⟨e.val % q0, Nat.mod_lt e.val hq0⟩
    have he := L₀.fE_range e0
    constructor
    · have hge : p0 ≤ L₀.fE e0 - 1 := by omega
      have hmul : m * p0 ≤ m * (L₀.fE e0 - 1) := Nat.mul_le_mul_left m hge
      show m * p0 + 1 ≤ m * (L₀.fE e0 - 1) + (c + 1)
      exact Nat.add_le_add hmul (Nat.le_add_left 1 c)
    · have hle : L₀.fE e0 - 1 ≤ p0 + q0 - 1 := by omega
      have hmul : m * (L₀.fE e0 - 1) ≤ m * (p0 + q0 - 1) := Nat.mul_le_mul_left m hle
      have hmpq : m * (p0 + q0 - 1) + m = m * p0 + m * q0 := by
        calc m * (p0 + q0 - 1) + m = m * (p0 + q0 - 1) + m * 1 := by rw [Nat.mul_one]
          _ = m * (p0 + q0 - 1 + 1) := by rw [← Nat.mul_add]
          _ = m * (p0 + q0) := by rw [Nat.sub_add_cancel (by omega)]
          _ = m * p0 + m * q0 := Nat.mul_add m p0 q0
      show m * (L₀.fE e0 - 1) + (c + 1) ≤ m * p0 + m * q0
      omega
  · intro e₁ e₂ h
    dsimp only at h
    let c1 := e₁.val / q0; let c2 := e₂.val / q0
    have hc1 : c1 < m := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq e₁.isLt (Nat.mul_comm m q0))
    have hc2 : c2 < m := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq e₂.isLt (Nat.mul_comm m q0))
    let x1 : Fin q0 := ⟨e₁.val % q0, Nat.mod_lt e₁.val hq0⟩
    let x2 : Fin q0 := ⟨e₂.val % q0, Nat.mod_lt e₂.val hq0⟩
    have hmpos : 0 < m := by omega
    have h1 : m * (L₀.fE x1 - 1) + c1 = m * (L₀.fE x2 - 1) + c2 := by
      dsimp only [c1, c2, x1, x2] at *; omega
    have hdiv := congrArg (· / m) h1
    rw [Nat.mul_add_div hmpos, Nat.div_eq_of_lt hc1, Nat.add_zero] at hdiv
    rw [Nat.mul_add_div hmpos, Nat.div_eq_of_lt hc2, Nat.add_zero] at hdiv
    have hmod := congrArg (· % m) h1
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hc1] at hmod
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hc2] at hmod
    have hr1 := L₀.fE_range x1; have hr2 := L₀.fE_range x2
    have heq : x1 = x2 := L₀.fE_inj x1 x2 (by omega)
    have hmodq : e₁.val % q0 = e₂.val % q0 := congrArg Fin.val heq
    apply Fin.ext
    have hd1 : q0 * c1 + e₁.val % q0 = e₁.val := Nat.div_add_mod e₁.val q0
    have hd2 : q0 * c2 + e₂.val % q0 = e₂.val := Nat.div_add_mod e₂.val q0
    rw [← hd1, ← hd2, hmod, hmodq]
  · intro e₁ e₂ h
    have hv := congrArg Fin.val h
    dsimp only at hv
    let c1 := e₁.val / q0; let c2 := e₂.val / q0
    have hc1 : c1 < m := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq e₁.isLt (Nat.mul_comm m q0))
    have hc2 : c2 < m := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq e₂.isLt (Nat.mul_comm m q0))
    let x1 : Fin q0 := ⟨e₁.val % q0, Nat.mod_lt e₁.val hq0⟩
    let x2 : Fin q0 := ⟨e₂.val % q0, Nat.mod_lt e₂.val hq0⟩
    have hmpos : 0 < m := by omega
    have hdiv := congrArg (· / m) hv
    rw [Nat.mul_comm (L₀.weightIdx x1).val, Nat.mul_add_div hmpos, Nat.div_eq_of_lt hc1, Nat.add_zero] at hdiv
    rw [Nat.mul_comm (L₀.weightIdx x2).val, Nat.mul_add_div hmpos, Nat.div_eq_of_lt hc2, Nat.add_zero] at hdiv
    have hmod := congrArg (· % m) hv
    rw [Nat.mul_comm (L₀.weightIdx x1).val, Nat.mul_add_mod, Nat.mod_eq_of_lt hc1] at hmod
    rw [Nat.mul_comm (L₀.weightIdx x2).val, Nat.mul_add_mod, Nat.mod_eq_of_lt hc2] at hmod
    have heq : x1 = x2 := L₀.weightIdx_inj x1 x2 (Fin.ext hdiv)
    have hmodq : e₁.val % q0 = e₂.val % q0 := congrArg Fin.val heq
    apply Fin.ext
    have hd1 : q0 * c1 + e₁.val % q0 = e₁.val := Nat.div_add_mod e₁.val q0
    have hd2 : q0 * c2 + e₂.val % q0 = e₂.val := Nat.div_add_mod e₂.val q0
    rw [← hd1, ← hd2, hmod, hmodq]
  · intro e
    dsimp only [mCatEdgeU, mCatEdgeV]
    let c := e.val / q0
    let e0 : Fin q0 := ⟨e.val % q0, Nat.mod_lt e.val hq0⟩
    let u0 := catVertToFin hr ht (catEdgeU hr (finToCatEdge hr ht e0))
    let v0 := catVertToFin hr ht (catEdgeV hr (finToCatEdge hr ht e0))
    have hdivU : (c * p0 + u0.val) / p0 = c := by
      rw [Nat.mul_comm, Nat.mul_add_div hp0, Nat.div_eq_of_lt u0.isLt, Nat.add_zero]
    have hmodU : (c * p0 + u0.val) % p0 = u0.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt u0.isLt]
    have hdivV : (c * p0 + v0.val) / p0 = c := by
      rw [Nat.mul_comm, Nat.mul_add_div hp0, Nat.div_eq_of_lt v0.isLt, Nat.add_zero]
    have hmodV : (c * p0 + v0.val) % p0 = v0.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt v0.isLt]
    have hu_eq : (⟨(c * p0 + u0.val) % p0, Nat.mod_lt _ hp0⟩ : Fin p0) = u0 := Fin.ext hmodU
    have hv_eq : (⟨(c * p0 + v0.val) % p0, Nat.mod_lt _ hp0⟩ : Fin p0) = v0 := Fin.ext hmodV
    rw [hdivU, hdivV, hu_eq, hv_eq]
    have hw0 : L₀.fV u0 + L₀.fV v0 + L₀.fE e0 = a₀ + 3 * (L₀.weightIdx e0).val := L₀.weight_eq e0
    have hu1 := L₀.fV_range u0
    have hv1 := L₀.fV_range v0
    have he1 := L₀.fE_range e0
    have hsum : (L₀.fV u0 - 1) + (L₀.fV v0 - 1) + (L₀.fE e0 - 1)
              = (a₀ - 3) + 3 * (L₀.weightIdx e0).val := by omega
    calc m * (L₀.fV u0 - 1) + (c + 1) + (m * (L₀.fV v0 - 1) + (c + 1)) + (m * (L₀.fE e0 - 1) + (c + 1))
        = m * ((L₀.fV u0 - 1) + (L₀.fV v0 - 1) + (L₀.fE e0 - 1)) + 3 * c + 3 := by
            rw [Nat.mul_add, Nat.mul_add]; omega
      _ = m * ((a₀ - 3) + 3 * (L₀.weightIdx e0).val) + 3 * c + 3 := by rw [hsum]
      _ = m * (a₀ - 3) + 3 + 3 * ((L₀.weightIdx e0).val * m + c) := by
            rw [Nat.mul_add, Nat.mul_add]
            have h3 : m * (3 * (L₀.weightIdx e0).val) = 3 * ((L₀.weightIdx e0).val * m) := by
              rw [← Nat.mul_assoc, Nat.mul_comm m 3, Nat.mul_assoc, Nat.mul_comm m]
            rw [h3]; omega

/-- Inverse of `catVertToFin`. -/
def finToCatVert {r t : Nat} (hr : 2 ≤ r) (ht : r = 2 ∨ 2 ≤ t) (k : Fin (catOrder r t)) : CatVert r t :=
  if h1 : k.val < r then
    .spine ⟨k.val, h1⟩
  else if h2 : k.val < r + (t - 1) then
    .leaf0 ⟨k.val - r, by omega⟩
  else if h3 : k.val < r + (t - 1) + (r - 2) * (t - 2) then
    have ht2pos : 0 < t - 2 := by
      rcases Nat.eq_zero_or_pos (t - 2) with h0 | hpos
      · rw [h0, Nat.mul_zero] at h3; omega
      · exact hpos
    let idx := k.val - (r + (t - 1))
    .leafMid
      ⟨idx / (t - 2), Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)⟩
      ⟨idx % (t - 2), Nat.mod_lt idx ht2pos⟩
  else
    .leafLast ⟨k.val - (r + (t - 1) + (r - 2) * (t - 2)), by
      have := catOrder_eq r t hr ht; omega⟩

theorem finToCatVert_catVertToFin {r t : Nat} (hr : 2 ≤ r) (ht : r = 2 ∨ 2 ≤ t) (v : CatVert r t) :
    finToCatVert hr ht (catVertToFin hr ht v) = v := by
  cases v with
  | spine i =>
    simp only [catVertToFin, finToCatVert, i.isLt, ↓reduceDIte]
  | leaf0 s =>
    have h1 : ¬ (r + s.val < r) := by omega
    have h2 : r + s.val < r + (t - 1) := by omega
    simp only [catVertToFin, finToCatVert, h1, h2, ↓reduceDIte, Nat.add_sub_cancel_left]
  | leafMid i s =>
    have hlt : i.val * (t - 2) + s.val < (r - 2) * (t - 2) := by
      calc i.val * (t - 2) + s.val
          < i.val * (t - 2) + (t - 2) := Nat.add_lt_add_left s.isLt _
        _ = (i.val + 1) * (t - 2) := by rw [Nat.succ_mul]
        _ ≤ (r - 2) * (t - 2) := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt i.isLt)
    have h1 : ¬ (r + (t - 1) + (i.val * (t - 2) + s.val) < r) := by omega
    have h2 : ¬ (r + (t - 1) + (i.val * (t - 2) + s.val) < r + (t - 1)) := by omega
    have h3 : r + (t - 1) + (i.val * (t - 2) + s.val) < r + (t - 1) + (r - 2) * (t - 2) := by omega
    have ht2pos : 0 < t - 2 := Nat.lt_of_le_of_lt (Nat.zero_le _) s.isLt
    simp only [catVertToFin, finToCatVert, h1, h2, h3, ↓reduceDIte, Nat.add_sub_cancel_left]
    have hdiv : (i.val * (t - 2) + s.val) / (t - 2) = i.val := by
      rw [Nat.mul_comm, Nat.mul_add_div ht2pos, Nat.div_eq_of_lt s.isLt, Nat.add_zero]
    have hmod : (i.val * (t - 2) + s.val) % (t - 2) = s.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt s.isLt]
    have hlt_comm : i.val * (t - 2) + s.val < (t - 2) * (r - 2) := by
      rw [Nat.mul_comm (r - 2)] at hlt; exact hlt
    have hi : (⟨(i.val * (t - 2) + s.val) / (t - 2), Nat.div_lt_of_lt_mul hlt_comm⟩ : Fin (r - 2)) = i :=
      Fin.ext hdiv
    have hs : (⟨(i.val * (t - 2) + s.val) % (t - 2), Nat.mod_lt _ ht2pos⟩ : Fin (t - 2)) = s :=
      Fin.ext hmod
    rw [hi, hs]
  | leafLast s =>
    have h1 : ¬ (r + (t - 1) + (r - 2) * (t - 2) + s.val < r) := by omega
    have h2 : ¬ (r + (t - 1) + (r - 2) * (t - 2) + s.val < r + (t - 1)) := by omega
    have h3 : ¬ (r + (t - 1) + (r - 2) * (t - 2) + s.val < r + (t - 1) + (r - 2) * (t - 2)) := by omega
    simp only [catVertToFin, finToCatVert, h1, h2, h3, ↓reduceDIte, Nat.add_sub_cancel_left]

theorem finToCatVert_inj {r t : Nat} (hr : 2 ≤ r) (ht : r = 2 ∨ 2 ≤ t)
    {x y : Fin (catOrder r t)} (h : finToCatVert hr ht x = finToCatVert hr ht y) : x = y := by
  have h1 : ∀ z : Fin (catOrder r t), catVertToFin hr ht (finToCatVert hr ht z) = z := by
    intro z
    unfold finToCatVert
    split
    · rfl
    · split
      · apply Fin.ext; simp only [catVertToFin]; omega
      · split
        · rename_i h1 h2 h3
          apply Fin.ext; simp only [catVertToFin]
          have hdm : (z.val - (r + (t - 1))) / (t - 2) * (t - 2) + (z.val - (r + (t - 1))) % (t - 2)
                   = z.val - (r + (t - 1)) := by
            rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
          rw [hdm]; omega
        · apply Fin.ext; simp only [catVertToFin]; omega
  rw [← h1 x, ← h1 y, h]

theorem finToCatEdge_inj {r t : Nat} (hr : 2 ≤ r) (ht : r = 2 ∨ 2 ≤ t)
    {e₁ e₂ : Fin (catSize r t)} (h : finToCatEdge hr ht e₁ = finToCatEdge hr ht e₂) : e₁ = e₂ := by
  have h1 : ∀ z : Fin (catSize r t), catEdgeToFin hr ht (finToCatEdge hr ht z) = z := by
    intro z
    unfold finToCatEdge
    split
    · rfl
    · split
      · apply Fin.ext; simp only [catEdgeToFin]; omega
      · split
        · rename_i h1 h2 h3
          apply Fin.ext; simp only [catEdgeToFin]
          have hdm : (z.val - ((r - 1) + (t - 1))) / (t - 2) * (t - 2) + (z.val - ((r - 1) + (t - 1))) % (t - 2)
                   = z.val - ((r - 1) + (t - 1)) := by
            rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
          rw [hdm]; omega
        · apply Fin.ext; simp only [catEdgeToFin]; omega
  rw [← h1 e₁, ← h1 e₂, h]

/-- Closed-form `(3, 2)`-edge-antimagic vertex labeling of `S_{t,...,t}` for even `r >= 2`. -/
def evenRLabelV (r t : Nat) : CatVert r t → Nat
  | .spine i =>
      if i.val % 2 = 0 then
        2 * ((i.val / 2) * (t - 1)) + 1
      else
        2 * ((i.val / 2 + 1) * (t - 1)) + 2
  | .leaf0 s =>
      2 * s.val + 2
  | .leafMid i s =>
      if (i.val + 1) % 2 = 0 then
        2 * (((i.val + 1) / 2) * (t - 1) + 1 + s.val) + 2
      else
        2 * ((i.val / 2) * (t - 1) + 1 + s.val) + 1
  | .leafLast s =>
      2 * ((r / 2 - 1) * (t - 1) + 1 + s.val) + 1

/-- Corresponding edge index `0 ≤ k < catSize r t` with `evenRLabelV (u e) + evenRLabelV (v e) = 3 + 2 * k`. -/
def evenREdgeIdx (r t : Nat) : CatEdge r t → Nat
  | .spineEdge i    => (i.val + 1) * (t - 1)
  | .leafEdge0 s    => s.val
  | .leafEdgeMid i s => (i.val + 1) * (t - 1) + 1 + s.val
  | .leafEdgeLast s => (r - 1) * (t - 1) + 1 + s.val

theorem evenRLabelV_range (r t : Nat) (hr : 2 ≤ r) (hr_even : r % 2 = 0)
    (v : CatVert r t) :
    1 ≤ evenRLabelV r t v ∧ evenRLabelV r t v ≤ catOrder r t := by
  have hp0 : catOrder r t = 2 * ((r / 2) * (t - 1)) + 2 := by
    unfold catOrder
    have hr2 : r = 2 * (r / 2) := by omega
    conv => lhs; rw [hr2, Nat.mul_assoc]
  rw [hp0]
  cases v with
  | spine i =>
    simp only [evenRLabelV]
    split
    · have hle : i.val / 2 ≤ r / 2 := by omega
      have hmul := Nat.mul_le_mul_right (t - 1) hle
      omega
    · have hle : i.val / 2 + 1 ≤ r / 2 := by omega
      have hmul := Nat.mul_le_mul_right (t - 1) hle
      omega
  | leaf0 s =>
    simp only [evenRLabelV]
    have h1 : s.val ≤ t - 1 := by omega
    have h2 : 1 ≤ r / 2 := by omega
    have h3 : t - 1 ≤ (r / 2) * (t - 1) := by
      calc t - 1 = 1 * (t - 1) := (Nat.one_mul _).symm
        _ ≤ (r / 2) * (t - 1) := Nat.mul_le_mul_right _ h2
    omega
  | leafMid i s =>
    simp only [evenRLabelV]
    have ht1 : s.val + 1 ≤ t - 1 := by omega
    split
    · have hlt : (i.val + 1) / 2 < r / 2 := by omega
      have hmul : ((i.val + 1) / 2) * (t - 1) + (t - 1) ≤ (r / 2) * (t - 1) := by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right (t - 1) (Nat.succ_le_of_lt hlt)
      omega
    · have hlt : i.val / 2 < r / 2 := by omega
      have hmul : (i.val / 2) * (t - 1) + (t - 1) ≤ (r / 2) * (t - 1) := by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right (t - 1) (Nat.succ_le_of_lt hlt)
      omega
  | leafLast s =>
    simp only [evenRLabelV]
    have hle : (r / 2 - 1) * (t - 1) + (t - 1) = (r / 2) * (t - 1) := by
      rw [← Nat.succ_mul]
      congr 1; omega
    omega

theorem evenRLabelV_inj (r t : Nat) (hr : 2 ≤ r) (hr_even : r % 2 = 0) (ht : r = 2 ∨ 2 ≤ t)
    {v₁ v₂ : CatVert r t} (h : evenRLabelV r t v₁ = evenRLabelV r t v₂) : v₁ = v₂ := by
  -- Helper: from q₁ * d + r₁ = q₂ * d + r₂ with r₁, r₂ < d, deduce q₁ = q₂ ∧ r₁ = r₂
  have hdivmod : ∀ d q₁ r₁ q₂ r₂ : Nat, r₁ < d → r₂ < d →
      q₁ * d + r₁ = q₂ * d + r₂ → q₁ = q₂ ∧ r₁ = r₂ := by
    intro d q₁ r₁ q₂ r₂ hr1 hr2 heq
    have hd : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le _) hr1
    have hq : q₁ = q₂ := by
      have hdiv := congrArg (· / d) heq
      rw [Nat.mul_comm q₁, Nat.mul_add_div hd, Nat.div_eq_of_lt hr1, Nat.add_zero] at hdiv
      rw [Nat.mul_comm q₂, Nat.mul_add_div hd, Nat.div_eq_of_lt hr2, Nat.add_zero] at hdiv
      exact hdiv
    exact ⟨hq, by rw [hq] at heq; omega⟩
  cases v₁ <;> cases v₂ <;> simp only [evenRLabelV] at h
  · -- spine vs spine
    rename_i i₁ i₂
    split at h <;> split at h
    · have hmul : (i₁.val / 2) * (t - 1) = (i₂.val / 2) * (t - 1) := by omega
      rcases Nat.eq_zero_or_pos (t - 1) with ht0 | htpos
      · rcases ht with rfl | ht2
        · exact congrArg CatVert.spine (Fin.ext (by omega))
        · omega
      · have hq := (hdivmod (t - 1) (i₁.val / 2) 0 (i₂.val / 2) 0 htpos htpos (by omega)).1
        exact congrArg CatVert.spine (Fin.ext (by omega))
    · omega
    · omega
    · have hmul : (i₁.val / 2 + 1) * (t - 1) = (i₂.val / 2 + 1) * (t - 1) := by omega
      rcases Nat.eq_zero_or_pos (t - 1) with ht0 | htpos
      · rcases ht with rfl | ht2
        · exact congrArg CatVert.spine (Fin.ext (by omega))
        · omega
      · have hq := (hdivmod (t - 1) (i₁.val / 2 + 1) 0 (i₂.val / 2 + 1) 0 htpos htpos (by omega)).1
        exact congrArg CatVert.spine (Fin.ext (by omega))
  · -- spine vs leaf0
    rename_i i s
    split at h
    · omega
    · have h1 : (i.val / 2 + 1) * (t - 1) = s.val := by omega
      have hge : t - 1 ≤ (i.val / 2 + 1) * (t - 1) := by
        calc t - 1 = 1 * (t - 1) := (Nat.one_mul _).symm
          _ ≤ (i.val / 2 + 1) * (t - 1) := Nat.mul_le_mul_right _ (by omega)
      omega
  · -- spine vs leafMid
    rename_i i₁ i₂ s₂
    split at h <;> split at h
    · omega
    · have heq : (i₁.val / 2) * (t - 1) + 0 = (i₂.val / 2) * (t - 1) + (s₂.val + 1) := by omega
      have hr2 : s₂.val + 1 < t - 1 := by omega
      have hr1 : 0 < t - 1 := by omega
      have ⟨_, h0⟩ := hdivmod (t - 1) (i₁.val / 2) 0 (i₂.val / 2) (s₂.val + 1) hr1 hr2 heq
      omega
    · have heq : (i₁.val / 2 + 1) * (t - 1) + 0 = ((i₂.val + 1) / 2) * (t - 1) + (s₂.val + 1) := by omega
      have hr2 : s₂.val + 1 < t - 1 := by omega
      have hr1 : 0 < t - 1 := by omega
      have ⟨_, h0⟩ := hdivmod (t - 1) (i₁.val / 2 + 1) 0 ((i₂.val + 1) / 2) (s₂.val + 1) hr1 hr2 heq
      omega
    · omega
  · -- spine vs leafLast
    rename_i i s
    split at h
    · have heq : (i.val / 2) * (t - 1) = (r / 2 - 1) * (t - 1) + (s.val + 1) := by omega
      have hle : i.val / 2 ≤ r / 2 - 1 := by omega
      have hmul := Nat.mul_le_mul_right (t - 1) hle
      omega
    · omega
  · -- leaf0 vs spine
    rename_i s i
    split at h
    · omega
    · have h1 : s.val = (i.val / 2 + 1) * (t - 1) := by omega
      have hge : t - 1 ≤ (i.val / 2 + 1) * (t - 1) := by
        calc t - 1 = 1 * (t - 1) := (Nat.one_mul _).symm
          _ ≤ (i.val / 2 + 1) * (t - 1) := Nat.mul_le_mul_right _ (by omega)
      omega
  · -- leaf0 vs leaf0
    rename_i s₁ s₂
    exact congrArg CatVert.leaf0 (Fin.ext (by omega))
  · -- leaf0 vs leafMid
    rename_i s₁ i₂ s₂
    split at h
    · have hge : t - 1 ≤ ((i₂.val + 1) / 2) * (t - 1) := by
        calc t - 1 = 1 * (t - 1) := (Nat.one_mul _).symm
          _ ≤ ((i₂.val + 1) / 2) * (t - 1) := Nat.mul_le_mul_right _ (by omega)
      omega
    · omega
  · -- leaf0 vs leafLast
    omega
  · -- leafMid vs spine
    rename_i i₁ s₁ i₂
    split at h <;> split at h
    · omega
    · have heq : ((i₁.val + 1) / 2) * (t - 1) + (s₁.val + 1) = (i₂.val / 2 + 1) * (t - 1) + 0 := by omega
      have hr1 : s₁.val + 1 < t - 1 := by omega
      have hr2 : 0 < t - 1 := by omega
      have ⟨_, h0⟩ := hdivmod (t - 1) ((i₁.val + 1) / 2) (s₁.val + 1) (i₂.val / 2 + 1) 0 hr1 hr2 heq
      omega
    · have heq : (i₁.val / 2) * (t - 1) + (s₁.val + 1) = (i₂.val / 2) * (t - 1) + 0 := by omega
      have hr1 : s₁.val + 1 < t - 1 := by omega
      have hr2 : 0 < t - 1 := by omega
      have ⟨_, h0⟩ := hdivmod (t - 1) (i₁.val / 2) (s₁.val + 1) (i₂.val / 2) 0 hr1 hr2 heq
      omega
    · omega
  · -- leafMid vs leaf0
    rename_i i₁ s₁ s₂
    split at h
    · have hge : t - 1 ≤ ((i₁.val + 1) / 2) * (t - 1) := by
        calc t - 1 = 1 * (t - 1) := (Nat.one_mul _).symm
          _ ≤ ((i₁.val + 1) / 2) * (t - 1) := Nat.mul_le_mul_right _ (by omega)
      omega
    · omega
  · -- leafMid vs leafMid
    rename_i i₁ s₁ i₂ s₂
    split at h <;> split at h
    · have heq : ((i₁.val + 1) / 2) * (t - 1) + (s₁.val + 1) = ((i₂.val + 1) / 2) * (t - 1) + (s₂.val + 1) := by omega
      have hr1 : s₁.val + 1 < t - 1 := by omega
      have hr2 : s₂.val + 1 < t - 1 := by omega
      have ⟨hq, hrem⟩ := hdivmod (t - 1) ((i₁.val + 1) / 2) (s₁.val + 1) ((i₂.val + 1) / 2) (s₂.val + 1) hr1 hr2 heq
      rw [Fin.ext (show i₁.val = i₂.val by omega), Fin.ext (show s₁.val = s₂.val by omega)]
    · omega
    · omega
    · have heq : (i₁.val / 2) * (t - 1) + (s₁.val + 1) = (i₂.val / 2) * (t - 1) + (s₂.val + 1) := by omega
      have hr1 : s₁.val + 1 < t - 1 := by omega
      have hr2 : s₂.val + 1 < t - 1 := by omega
      have ⟨hq, hrem⟩ := hdivmod (t - 1) (i₁.val / 2) (s₁.val + 1) (i₂.val / 2) (s₂.val + 1) hr1 hr2 heq
      rw [Fin.ext (show i₁.val = i₂.val by omega), Fin.ext (show s₁.val = s₂.val by omega)]
  · -- leafMid vs leafLast
    rename_i i₁ s₁ s₂
    split at h
    · omega
    · have hle : i₁.val / 2 + 1 ≤ r / 2 - 1 := by omega
      have hlt : (i₁.val / 2) * (t - 1) + (s₁.val + 1) < (r / 2 - 1) * (t - 1) := by
        calc (i₁.val / 2) * (t - 1) + (s₁.val + 1)
            < (i₁.val / 2) * (t - 1) + (t - 1) := Nat.add_lt_add_left (by omega) _
          _ = (i₁.val / 2 + 1) * (t - 1) := by rw [Nat.succ_mul]
          _ ≤ (r / 2 - 1) * (t - 1) := Nat.mul_le_mul_right _ hle
      omega
  · -- leafLast vs spine
    rename_i s i
    split at h
    · have heq : (r / 2 - 1) * (t - 1) + (s.val + 1) = (i.val / 2) * (t - 1) := by omega
      have hle : i.val / 2 ≤ r / 2 - 1 := by omega
      have hmul := Nat.mul_le_mul_right (t - 1) hle
      omega
    · omega
  · -- leafLast vs leaf0
    omega
  · -- leafLast vs leafMid
    rename_i s₁ i₂ s₂
    split at h
    · omega
    · have hle : i₂.val / 2 + 1 ≤ r / 2 - 1 := by omega
      have hlt : (i₂.val / 2) * (t - 1) + (s₂.val + 1) < (r / 2 - 1) * (t - 1) := by
        calc (i₂.val / 2) * (t - 1) + (s₂.val + 1)
            < (i₂.val / 2) * (t - 1) + (t - 1) := Nat.add_lt_add_left (by omega) _
          _ = (i₂.val / 2 + 1) * (t - 1) := by rw [Nat.succ_mul]
          _ ≤ (r / 2 - 1) * (t - 1) := Nat.mul_le_mul_right _ hle
      omega
  · -- leafLast vs leafLast
    rename_i s₁ s₂
    exact congrArg CatVert.leafLast (Fin.ext (by omega))

theorem evenREdgeIdx_lt (r t : Nat) (hr : 2 ≤ r) (e : CatEdge r t) :
    evenREdgeIdx r t e < catSize r t := by
  unfold catSize
  cases e with
  | spineEdge i =>
    simp only [evenREdgeIdx]
    have hle : i.val + 1 ≤ r := by omega
    have hmul := Nat.mul_le_mul_right (t - 1) hle
    omega
  | leafEdge0 s =>
    simp only [evenREdgeIdx]
    have hmul : t - 1 ≤ r * (t - 1) := by
      calc t - 1 = 1 * (t - 1) := (Nat.one_mul _).symm
        _ ≤ r * (t - 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  | leafEdgeMid i s =>
    simp only [evenREdgeIdx]
    have hle : i.val + 2 ≤ r := by omega
    have hmul : (i.val + 1) * (t - 1) + (t - 1) ≤ r * (t - 1) := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right (t - 1) hle
    omega
  | leafEdgeLast s =>
    simp only [evenREdgeIdx]
    have hmul : (r - 1) * (t - 1) + (t - 1) = r * (t - 1) := by
      rw [← Nat.succ_mul]; congr 1; omega
    omega

theorem evenREdgeIdx_inj (r t : Nat) (hr : 2 ≤ r) (ht : r = 2 ∨ 2 ≤ t)
    {e₁ e₂ : CatEdge r t} (h : evenREdgeIdx r t e₁ = evenREdgeIdx r t e₂) : e₁ = e₂ := by
  have hdivmod : ∀ d q₁ r₁ q₂ r₂ : Nat, r₁ < d → r₂ < d →
      q₁ * d + r₁ = q₂ * d + r₂ → q₁ = q₂ ∧ r₁ = r₂ := by
    intro d q₁ r₁ q₂ r₂ hr1 hr2 heq
    have hd : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le _) hr1
    have hq : q₁ = q₂ := by
      have hdiv := congrArg (· / d) heq
      rw [Nat.mul_comm q₁, Nat.mul_add_div hd, Nat.div_eq_of_lt hr1, Nat.add_zero] at hdiv
      rw [Nat.mul_comm q₂, Nat.mul_add_div hd, Nat.div_eq_of_lt hr2, Nat.add_zero] at hdiv
      exact hdiv
    exact ⟨hq, by rw [hq] at heq; omega⟩
  cases e₁ <;> cases e₂ <;> simp only [evenREdgeIdx] at h
  · rename_i i₁ i₂
    rcases Nat.eq_zero_or_pos (t - 1) with ht0 | htpos
    · rcases ht with rfl | ht2
      · exact congrArg CatEdge.spineEdge (Fin.ext (by omega))
      · omega
    · have hq := (hdivmod (t - 1) (i₁.val + 1) 0 (i₂.val + 1) 0 htpos htpos (by omega)).1
      exact congrArg CatEdge.spineEdge (Fin.ext (by omega))
  · rename_i i s
    have hge : t - 1 ≤ (i.val + 1) * (t - 1) := by
      calc t - 1 = 1 * (t - 1) := (Nat.one_mul _).symm
        _ ≤ (i.val + 1) * (t - 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  · rename_i i₁ i₂ s₂
    have hr1 : 0 < t - 1 := by omega
    have hr2 : s₂.val + 1 < t - 1 := by omega
    have ⟨_, h0⟩ := hdivmod (t - 1) (i₁.val + 1) 0 (i₂.val + 1) (s₂.val + 1) hr1 hr2 (by omega)
    omega
  · rename_i i s
    have hle : i.val + 1 ≤ r - 1 := by omega
    have hmul := Nat.mul_le_mul_right (t - 1) hle
    omega
  · rename_i s i
    have hge : t - 1 ≤ (i.val + 1) * (t - 1) := by
      calc t - 1 = 1 * (t - 1) := (Nat.one_mul _).symm
        _ ≤ (i.val + 1) * (t - 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  · rename_i s₁ s₂
    exact congrArg CatEdge.leafEdge0 (Fin.ext h)
  · rename_i s₁ i₂ s₂
    have hge : t - 1 ≤ (i₂.val + 1) * (t - 1) := by
      calc t - 1 = 1 * (t - 1) := (Nat.one_mul _).symm
        _ ≤ (i₂.val + 1) * (t - 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  · rename_i s₁ s₂
    have hge : t - 1 ≤ (r - 1) * (t - 1) := by
      calc t - 1 = 1 * (t - 1) := (Nat.one_mul _).symm
        _ ≤ (r - 1) * (t - 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  · rename_i i₁ s₁ i₂
    have hr1 : s₁.val + 1 < t - 1 := by omega
    have hr2 : 0 < t - 1 := by omega
    have ⟨_, h0⟩ := hdivmod (t - 1) (i₁.val + 1) (s₁.val + 1) (i₂.val + 1) 0 hr1 hr2 (by omega)
    omega
  · rename_i i₁ s₁ s₂
    have hge : t - 1 ≤ (i₁.val + 1) * (t - 1) := by
      calc t - 1 = 1 * (t - 1) := (Nat.one_mul _).symm
        _ ≤ (i₁.val + 1) * (t - 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  · rename_i i₁ s₁ i₂ s₂
    have hr1 : s₁.val + 1 < t - 1 := by omega
    have hr2 : s₂.val + 1 < t - 1 := by omega
    have ⟨hq, hrem⟩ := hdivmod (t - 1) (i₁.val + 1) (s₁.val + 1) (i₂.val + 1) (s₂.val + 1) hr1 hr2 (by omega)
    rw [Fin.ext (show i₁.val = i₂.val by omega), Fin.ext (show s₁.val = s₂.val by omega)]
  · rename_i i₁ s₁ s₂
    have hle : i₁.val + 2 ≤ r - 1 := by omega
    have hlt : (i₁.val + 1) * (t - 1) + (s₁.val + 1) < (r - 1) * (t - 1) := by
      calc (i₁.val + 1) * (t - 1) + (s₁.val + 1)
          < (i₁.val + 1) * (t - 1) + (t - 1) := Nat.add_lt_add_left (by omega) _
        _ = (i₁.val + 2) * (t - 1) := (Nat.succ_mul (i₁.val + 1) (t - 1)).symm
        _ ≤ (r - 1) * (t - 1) := Nat.mul_le_mul_right _ hle
    omega
  · rename_i s i
    have hle : i.val + 1 ≤ r - 1 := by omega
    have hmul := Nat.mul_le_mul_right (t - 1) hle
    omega
  · rename_i s₁ s₂
    have hge : t - 1 ≤ (r - 1) * (t - 1) := by
      calc t - 1 = 1 * (t - 1) := (Nat.one_mul _).symm
        _ ≤ (r - 1) * (t - 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  · rename_i s₁ i₂ s₂
    have hle : i₂.val + 2 ≤ r - 1 := by omega
    have hlt : (i₂.val + 1) * (t - 1) + (s₂.val + 1) < (r - 1) * (t - 1) := by
      calc (i₂.val + 1) * (t - 1) + (s₂.val + 1)
          < (i₂.val + 1) * (t - 1) + (t - 1) := Nat.add_lt_add_left (by omega) _
        _ = (i₂.val + 2) * (t - 1) := (Nat.succ_mul (i₂.val + 1) (t - 1)).symm
        _ ≤ (r - 1) * (t - 1) := Nat.mul_le_mul_right _ hle
    omega
  · rename_i s₁ s₂
    exact congrArg CatEdge.leafEdgeLast (Fin.ext (by omega))

theorem evenRLabelV_sum (r t : Nat) (hr : 2 ≤ r) (hr_even : r % 2 = 0) (e : CatEdge r t) :
    evenRLabelV r t (catEdgeU hr e) + evenRLabelV r t (catEdgeV hr e)
    = 3 + 2 * evenREdgeIdx r t e := by
  cases e with
  | spineEdge i =>
    simp only [catEdgeU, catEdgeV, evenRLabelV, evenREdgeIdx]
    by_cases hpar : i.val % 2 = 0
    · have hpar1 : ¬ ((i.val + 1) % 2 = 0) := by omega
      have hdiv1 : (i.val + 1) / 2 = i.val / 2 := by omega
      simp only [hpar, hpar1, hdiv1, ↓reduceIte]
      have hmul : (i.val / 2) * (t - 1) + (i.val / 2 + 1) * (t - 1) = (i.val + 1) * (t - 1) := by
        rw [← Nat.add_mul]; congr 1; omega
      omega
    · have hpar1 : (i.val + 1) % 2 = 0 := by omega
      have hdiv1 : (i.val + 1) / 2 = i.val / 2 + 1 := by omega
      simp only [hpar, hpar1, hdiv1, ↓reduceIte]
      have hmul : (i.val / 2 + 1) * (t - 1) + (i.val / 2 + 1) * (t - 1) = (i.val + 1) * (t - 1) := by
        rw [← Nat.add_mul]; congr 1; omega
      omega
  | leafEdge0 s =>
    simp [catEdgeU, catEdgeV, evenRLabelV, evenREdgeIdx]
    omega
  | leafEdgeMid i s =>
    simp only [catEdgeU, catEdgeV, evenRLabelV, evenREdgeIdx]
    by_cases hpar : (i.val + 1) % 2 = 0
    · simp only [hpar, ↓reduceIte]
      have hmul : ((i.val + 1) / 2) * (t - 1) + ((i.val + 1) / 2) * (t - 1) = (i.val + 1) * (t - 1) := by
        rw [← Nat.add_mul]; congr 1; omega
      omega
    · simp only [hpar, ↓reduceIte]
      have hdiv : (i.val + 1) / 2 = i.val / 2 := by omega
      rw [hdiv]
      have hmul : (i.val / 2 + 1) * (t - 1) + (i.val / 2) * (t - 1) = (i.val + 1) * (t - 1) := by
        rw [← Nat.add_mul]; congr 1; omega
      omega
  | leafEdgeLast s =>
    simp only [catEdgeU, catEdgeV, evenRLabelV, evenREdgeIdx]
    have hpar : ¬ ((r - 1) % 2 = 0) := by omega
    simp only [hpar, ↓reduceIte]
    have hdiv : (r - 1) / 2 + 1 = r / 2 := by omega
    rw [hdiv]
    have hmul : (r / 2) * (t - 1) + (r / 2 - 1) * (t - 1) = (r - 1) * (t - 1) := by
      rw [← Nat.add_mul]; congr 1; omega
    omega

/-- Explicit super `(catOrder r t + 4, 3)`-EAT labeling of a single caterpillar `S_{t,...,t}`
    for every even `r >= 2` and valid `t`. -/
def evenR_single_super_a3 (r t : Nat) (hr : 2 ≤ r) (hr_even : r % 2 = 0) (ht : r = 2 ∨ 2 ≤ t) :
    SuperA3EAT (catOrder r t) (catSize r t)
      (fun e => catVertToFin hr ht (catEdgeU hr (finToCatEdge hr ht e)))
      (fun e => catVertToFin hr ht (catEdgeV hr (finToCatEdge hr ht e)))
      (catOrder r t + 4) :=
  { fV := fun x => evenRLabelV r t (finToCatVert hr ht x)
    fE := fun e => catOrder r t + 1 + evenREdgeIdx r t (finToCatEdge hr ht e)
    weightIdx := fun e => ⟨evenREdgeIdx r t (finToCatEdge hr ht e), evenREdgeIdx_lt r t hr _⟩
    fV_range := fun x => evenRLabelV_range r t hr hr_even (finToCatVert hr ht x)
    fV_inj := fun x y h => finToCatVert_inj hr ht (evenRLabelV_inj r t hr hr_even ht h)
    fE_range := fun e => by
      have hlt := evenREdgeIdx_lt r t hr (finToCatEdge hr ht e)
      omega
    fE_inj := fun e₁ e₂ h =>
      finToCatEdge_inj hr ht (evenREdgeIdx_inj r t hr ht (by omega))
    weightIdx_inj := fun e₁ e₂ h =>
      finToCatEdge_inj hr ht (evenREdgeIdx_inj r t hr ht (congrArg Fin.val h))
    weight_eq := fun e => by
      dsimp only
      rw [finToCatVert_catVertToFin, finToCatVert_catVertToFin]
      have hsum := evenRLabelV_sum r t hr hr_even (finToCatEdge hr ht e)
      omega }

/-- **Theorem 6 (Positive Existence Theorem for All Even `r >= 2`):**
    For EVERY `m >= 1`, EVERY even `r >= 2`, and EVERY valid `t` (`t >= 1` for `r = 2`,
    `t >= 2` for `r >= 4`), the graph `m S_{t,...,t}` has a super
    `(m * (r * (t - 1) + 3) + 3, 3)`-edge-antimagic total labeling. -/
theorem even_r_super_a3_exists (m r t : Nat) (hm : 1 ≤ m) (hr : 2 ≤ r)
    (hr_even : r % 2 = 0) (ht : r = 2 ∨ 2 ≤ t) :
    Nonempty (SuperA3EAT (m * catOrder r t) (m * catSize r t)
      (mCatEdgeU m r t hr ht) (mCatEdgeV m r t hr ht)
      (m * (r * (t - 1) + 3) + 3)) := by
  have hsingle := evenR_single_super_a3 r t hr hr_even ht
  have ha3 : 3 ≤ catOrder r t + 4 := by omega
  have hmult := mCat_multiplier m r t (catOrder r t + 4) hm hr ht ha3 hsingle
  have heq : m * (catOrder r t + 4 - 3) + 3 = m * (r * (t - 1) + 3) + 3 := by
    unfold catOrder; rfl
  rw [← heq]
  exact ⟨hmult⟩

end CaterpillarSuperEAT

#print axioms CaterpillarSuperEAT.necessary_congruence_odd
#print axioms CaterpillarSuperEAT.no_super_a3_large_odd_t
#print axioms CaterpillarSuperEAT.counterexample_3S999
#print axioms CaterpillarSuperEAT.problem_1_2_disproved
#print axioms CaterpillarSuperEAT.mCat_multiplier
#print axioms CaterpillarSuperEAT.even_r_super_a3_exists

