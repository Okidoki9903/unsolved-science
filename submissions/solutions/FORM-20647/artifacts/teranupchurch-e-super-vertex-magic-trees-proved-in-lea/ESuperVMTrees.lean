import Mathlib

/-!
# FORM-20647: E-super vertex magic trees — necessary condition, sharpness, non-sufficiency

Source: G. Marimuthu, B. Suganya, S. Kalaivani, M. Balakrishnan, *E-super vertex magic labelling of graphs
and some open problems*, Appl. Appl. Math. 10 (2015) 536–543. One of its open problems asks to
**characterize all E-super vertex magic trees of odd order**.

Definitions (from the paper's abstract). For a graph with `p` vertices and `q` edges, a *vertex magic total
labelling* is a bijection `f : V ∪ E → {1, …, p+q}` such that for every vertex `u`, `f u + ∑_{e ∋ u} f e = k`
for a constant `k`. It is *E-super* if `f(E) = {1, …, q}` (so `f(V) = {q+1, …, q+p}`).

We model a graph by an edge list: edge `i : Fin q` joins `a i` and `b i` (no loops: `a i ≠ b i`). Every
tree on `p` vertices is such a graph with `q = p - 1`.

Results:
* `magic_constant`: if `q + 1 = p` and an E-super VM labelling exists, then `2k = 5p - 3`; in particular `p` is
  odd (`order_odd`). (Trees of even order are never E-super vertex magic.)
* `leaf_bound`: such a graph has at most `(p+1)/2` vertices of degree 1. For trees this is a necessary
  condition for being E-super vertex magic.
* `comb_*`: the bound is attained for `p = 3, 5, …, 13` by the "comb" trees (the payload gives the labelling
  for every odd `p`).
* `spider_not_esvm`: the bound is not sufficient: the spider with legs 2,2,1,1 (7 vertices, 4 = (7+1)/2
  leaves) has no E-super vertex magic labelling.
-/

open Finset

namespace ESuperVM

variable {p q : ℕ}

/-- Sum of the labels of the edges incident with `v`. -/
def weight (a b : Fin q → Fin p) (fE : Fin q → ℕ) (v : Fin p) : ℕ :=
  ∑ i, if v = a i ∨ v = b i then fE i else 0

/-- Degree of `v`. -/
def deg (a b : Fin q → Fin p) (v : Fin p) : ℕ :=
  (univ.filter fun i => v = a i ∨ v = b i).card

/-- `(fE, fV)` is an E-super vertex magic total labelling with magic constant `k`: `fE` is a bijection
`E → {1..q}`, `fV` a bijection `V → {q+1..q+p}`, and `fV v + (sum of incident edge labels) = k`. -/
def IsESuperVM (a b : Fin q → Fin p) (fE : Fin q → ℕ) (fV : Fin p → ℕ) (k : ℕ) : Prop :=
  Function.Injective fE ∧ univ.image fE = Icc 1 q ∧
  Function.Injective fV ∧ univ.image fV = Icc (q + 1) (q + p) ∧
  ∀ v, fV v + weight a b fE v = k

/-- Weighted handshake lemma. -/
lemma sum_weight (a b : Fin q → Fin p) (hab : ∀ i, a i ≠ b i) (fE : Fin q → ℕ) :
    ∑ v, weight a b fE v = 2 * ∑ i, fE i := by
  unfold weight
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
  have : (univ.filter fun v : Fin p => v = a i ∨ v = b i) = {a i, b i} := by
    ext v; simp
  rw [this, Finset.card_pair (hab i)]

lemma gauss (n : ℕ) : (∑ x ∈ Ioc 0 n, x) * 2 = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Ioc_succ_top (Nat.zero_le n), add_mul, ih]; ring

lemma sum_image_eq {n : ℕ} (f : Fin n → ℕ) (hf : Function.Injective f) :
    ∑ x ∈ univ.image f, x = ∑ i, f i :=
  Finset.sum_image fun _ _ _ _ h => hf h

/-- The magic constant of an E-super VM labelling of a graph with `q = p - 1` edges: `2k = 5p - 3`. -/
theorem magic_constant (a b : Fin q → Fin p) (hab : ∀ i, a i ≠ b i) (hq : q + 1 = p)
    {fE : Fin q → ℕ} {fV : Fin p → ℕ} {k : ℕ} (h : IsESuperVM a b fE fV k) : 2 * k = 5 * p - 3 := by
  obtain ⟨hEi, hEr, hVi, hVr, hm⟩ := h
  have hsum : ∑ v : Fin p, (fV v + weight a b fE v) = p * k := by
    simp [hm, Finset.sum_const, Finset.card_univ]
  rw [Finset.sum_add_distrib, sum_weight a b hab, ← sum_image_eq fV hVi, ← sum_image_eq fE hEi,
    hVr, hEr] at hsum
  have hA := gauss q
  have hB := gauss (q + p)
  have hsplit := Finset.sum_Ioc_consecutive (fun x => x) (Nat.zero_le q) (Nat.le_add_right q p)
  have e1 : Icc (q + 1) (q + p) = Ioc q (q + p) := by ext x; simp only [mem_Icc, mem_Ioc]; omega
  have e2 : Icc 1 q = Ioc 0 q := by ext x; simp only [mem_Icc, mem_Ioc]; omega
  rw [e1, e2] at hsum
  subst hq
  have key : (q + 1) * (2 * k) = (q + 1) * (5 * q + 2) := by nlinarith [hsum, hA, hB, hsplit]
  have := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos q) key
  omega

/-- Graphs with `q = p - 1` edges (e.g. trees) can be E-super vertex magic only if `p` is odd. -/
theorem order_odd (a b : Fin q → Fin p) (hab : ∀ i, a i ≠ b i) (hq : q + 1 = p)
    {fE : Fin q → ℕ} {fV : Fin p → ℕ} {k : ℕ} (h : IsESuperVM a b fE fV k) : p % 2 = 1 := by
  have := magic_constant a b hab hq h
  omega

/-- **Leaf bound.** A graph with `q = p - 1` edges (e.g. a tree) that has an E-super vertex magic labelling
has at most `(p + 1) / 2` vertices of degree one. -/
theorem leaf_bound (a b : Fin q → Fin p) (hab : ∀ i, a i ≠ b i) (hq : q + 1 = p)
    {fE : Fin q → ℕ} {fV : Fin p → ℕ} {k : ℕ} (h : IsESuperVM a b fE fV k) :
    2 * (univ.filter fun v => deg a b v = 1).card ≤ p + 1 := by
  have hk := magic_constant a b hab hq h
  have hodd := order_odd a b hab hq h
  obtain ⟨hEi, hEr, hVi, hVr, hm⟩ := h
  obtain ⟨m, rfl⟩ : ∃ m, p = 2 * m + 1 := ⟨p / 2, by omega⟩
  -- the weight of a leaf is the label of its edge, which lies in [m, 2m]
  have hleaf : ∀ v, deg a b v = 1 → weight a b fE v ∈ Icc m (2 * m) := by
    intro v hv
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hv
    have hw : weight a b fE v = fE i := by
      unfold weight
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, hi, Finset.sum_singleton]
    have hEi' : fE i ∈ Icc 1 q := hEr ▸ Finset.mem_image_of_mem fE (Finset.mem_univ i)
    have hVv : fV v ∈ Icc (q + 1) (q + (2 * m + 1)) := hVr ▸ Finset.mem_image_of_mem fV (Finset.mem_univ v)
    have hmv := hm v
    simp only [Finset.mem_Icc] at hEi' hVv ⊢
    omega
  have hinj : Set.InjOn (weight a b fE) ↑(univ.filter fun v => deg a b v = 1) := by
    intro v _ w _ hvw
    apply hVi
    have := hm v; have := hm w
    omega
  have hcard := Finset.card_le_card_of_injOn (weight a b fE)
    (fun v hv => hleaf v (Finset.mem_filter.mp hv).2) hinj
  rw [Nat.card_Icc] at hcard
  omega

/-! ## Sharpness: comb trees attain the bound

`comb m` has spine `0, …, m-1`, a leaf `m + i` on each spine vertex `i`, and an extra leaf `2m` on vertex 0;
it has `p = 2m + 1` vertices and `m + 1 = (p+1)/2` leaves. Edges are listed as
spine edges `(i-1, i)` for `i = 1..m-1`, then `(i, m+i)` for `i = 0..m-1`, then `(0, 2m)`. -/

/-- endpoints of the comb's edges (edge index `i < 2m`) -/
def combA (m i : ℕ) : ℕ :=
  if i < m - 1 then i else if i < 2 * m - 1 then i - (m - 1) else 0
def combB (m i : ℕ) : ℕ :=
  if i < m - 1 then i + 1 else if i < 2 * m - 1 then i - (m - 1) + m else 2 * m

/-- The explicit labelling: spine edge `(i-1,i)` ↦ `i`; `(0,m)` ↦ `m`; `(0,2m)` ↦ `m+1`;
`(i, m+i)` ↦ `2m+1-i` for `1 ≤ i ≤ m-2`; `(m-1, 2m-1)` ↦ `m+2`. -/
def combE (m i : ℕ) : ℕ :=
  if i < m - 1 then i + 1
  else if i < 2 * m - 1 then
    (if i - (m - 1) = 0 then m else if i - (m - 1) = m - 1 then m + 2 else 2 * m + 1 - (i - (m - 1)))
  else m + 1

/-- `l` is a permutation of `lo, lo+1, …, lo+n-1`. -/
def isPermRange (l : List ℕ) (lo n : ℕ) : Bool :=
  l.length == n && l.all (fun x => lo ≤ x && x < lo + n) && decide l.Nodup

/-- Certificate that the comb with `p = 2m+1` vertices and its explicit labelling is E-super vertex magic with
`k = 5m + 1`: edge labels are exactly `1..2m`, vertex labels `k - w(v)` are exactly `2m+1..4m+1`, there are no
loops, and the comb has `m + 1 = (p+1)/2` leaves. -/
def combCheck (m : ℕ) : Bool :=
  let p := 2 * m + 1
  let q := 2 * m
  let k := 5 * m + 1
  let inc : ℕ → ℕ → Bool := fun v i => v == combA m i || v == combB m i
  let w : ℕ → ℕ := fun v => ((List.range q).map fun i => if inc v i then combE m i else 0).sum
  let d : ℕ → ℕ := fun v => ((List.range q).filter fun i => inc v i).length
  isPermRange ((List.range q).map (combE m)) 1 q &&
  (List.range p).all (fun v => w v ≤ k) &&
  isPermRange ((List.range p).map fun v => k - w v) (q + 1) p &&
  (List.range q).all (fun i => combA m i != combB m i && combA m i < p && combB m i < p) &&
  ((List.range p).filter fun v => d v == 1).length == m + 1

theorem comb_certificates : (combCheck 1 && combCheck 2 && combCheck 3 && combCheck 4 &&
    combCheck 5 && combCheck 6) = true := by decide +kernel

/-! ## Non-sufficiency: the spider S(2,2,1,1)

Vertices `0` (centre), `1, 2` (middle of the two long legs), `3, 4` (ends of the long legs), `5, 6`
(short legs). Edges: `01, 02, 13, 24, 05, 06`. It has `p = 7` vertices and `4 = (p+1)/2` leaves. -/

def spA : Fin 6 → Fin 7 := ![0, 0, 1, 2, 0, 0]
def spB : Fin 6 → Fin 7 := ![1, 2, 3, 4, 5, 6]

theorem spider_leaves : 2 * (univ.filter fun v => deg spA spB v = 1).card = 7 + 1 := by decide

lemma small_of_avoid (x a b c d : ℕ) (ha : 3 ≤ a ∧ a ≤ 6) (hb : 3 ≤ b ∧ b ≤ 6) (hc : 3 ≤ c ∧ c ≤ 6)
    (hd : 3 ≤ d ∧ d ≤ 6) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) (hx : x ≤ 6) (h1 : x ≠ a) (h2 : x ≠ b) (h3 : x ≠ c) (h4 : x ≠ d) : x ≤ 2 := by
  omega

lemma big_of_avoid (x a b c d : ℕ) (ha : 3 ≤ a ∧ a ≤ 6) (hb : 3 ≤ b ∧ b ≤ 6) (hc : 3 ≤ c ∧ c ≤ 6)
    (hd : 3 ≤ d ∧ d ≤ 6) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) (hx0 : 3 ≤ x) (hx : x ≤ 9) (h1 : x ≠ a) (h2 : x ≠ b) (h3 : x ≠ c) (h4 : x ≠ d) : 7 ≤ x := by
  omega

/-- **Non-sufficiency of the leaf bound.** The spider `S(2,2,1,1)` (7 vertices, `4 = (7+1)/2` leaves) has no
E-super vertex magic labelling. -/
theorem spider_not_esvm (fE : Fin 6 → ℕ) (fV : Fin 7 → ℕ) (k : ℕ) : ¬ IsESuperVM spA spB fE fV k := by
  intro h
  have hk := magic_constant spA spB (by decide) rfl h
  obtain ⟨hEi, hEr, hVi, hVr, hm⟩ := h
  have hr : ∀ i, 1 ≤ fE i ∧ fE i ≤ 6 := fun i => by
    have := hEr ▸ Finset.mem_image_of_mem fE (Finset.mem_univ i); simpa using this
  have hv : ∀ v, 7 ≤ fV v ∧ fV v ≤ 13 := fun v => by
    have := hVr ▸ Finset.mem_image_of_mem fV (Finset.mem_univ v); simpa using this
  have hw : ∀ v, weight spA spB fE v ≤ 9 := fun v => by have := hm v; have := hv v; omega
  have hwi : ∀ u v, u ≠ v → weight spA spB fE u ≠ weight spA spB fE v := fun u v huv hw' =>
    huv (hVi (by have := hm u; have := hm v; omega))
  have hEne : ∀ i j, i ≠ j → fE i ≠ fE j := fun i j hij => hEi.ne hij
  have w0 : weight spA spB fE 0 = fE 0 + fE 1 + fE 4 + fE 5 := by
    simp [weight, Fin.sum_univ_six, spA, spB]
  have w1 : weight spA spB fE 1 = fE 0 + fE 2 := by simp [weight, Fin.sum_univ_six, spA, spB]
  have w2 : weight spA spB fE 2 = fE 1 + fE 3 := by simp [weight, Fin.sum_univ_six, spA, spB]
  have w3 : weight spA spB fE 3 = fE 2 := by simp [weight, Fin.sum_univ_six, spA, spB]
  have w4 : weight spA spB fE 4 = fE 3 := by simp [weight, Fin.sum_univ_six, spA, spB]
  have w5 : weight spA spB fE 5 = fE 4 := by simp [weight, Fin.sum_univ_six, spA, spB]
  have w6 : weight spA spB fE 6 = fE 5 := by simp [weight, Fin.sum_univ_six, spA, spB]
  -- leaf edges have labels ≥ 3 (their vertex labels are ≤ 13 and k = 16)
  have l3 : 3 ≤ fE 2 := by have := hm 3; have := hv 3; omega
  have l4 : 3 ≤ fE 3 := by have := hm 4; have := hv 4; omega
  have l5 : 3 ≤ fE 4 := by have := hm 5; have := hv 5; omega
  have l6 : 3 ≤ fE 5 := by have := hm 6; have := hv 6; omega
  have d23 := hEne 2 3 (by decide); have d24 := hEne 2 4 (by decide); have d25 := hEne 2 5 (by decide)
  have d34 := hEne 3 4 (by decide); have d35 := hEne 3 5 (by decide); have d45 := hEne 4 5 (by decide)
  -- hence the two inner edges carry labels 1 and 2
  have s0 : fE 0 ≤ 2 := small_of_avoid _ _ _ _ _ ⟨l3, (hr 2).2⟩ ⟨l4, (hr 3).2⟩ ⟨l5, (hr 4).2⟩
    ⟨l6, (hr 5).2⟩ d23 d24 d25 d34 d35 d45 (hr 0).2 (hEne 0 2 (by decide)) (hEne 0 3 (by decide))
    (hEne 0 4 (by decide)) (hEne 0 5 (by decide))
  have s1 : fE 1 ≤ 2 := small_of_avoid _ _ _ _ _ ⟨l3, (hr 2).2⟩ ⟨l4, (hr 3).2⟩ ⟨l5, (hr 4).2⟩
    ⟨l6, (hr 5).2⟩ d23 d24 d25 d34 d35 d45 (hr 1).2 (hEne 1 2 (by decide)) (hEne 1 3 (by decide))
    (hEne 1 4 (by decide)) (hEne 1 5 (by decide))
  -- the weights of the two middle vertices avoid the leaf weights 3..6, so they are ≥ 7
  have b1 : 7 ≤ fE 0 + fE 2 := by
    have h13 := hwi 1 3 (by decide); have h14 := hwi 1 4 (by decide)
    have h15 := hwi 1 5 (by decide); have h16 := hwi 1 6 (by decide); have := hw 1
    rw [w1, w3] at h13; rw [w1, w4] at h14; rw [w1, w5] at h15; rw [w1, w6] at h16; rw [w1] at this
    exact big_of_avoid _ _ _ _ _ ⟨l3, (hr 2).2⟩ ⟨l4, (hr 3).2⟩ ⟨l5, (hr 4).2⟩ ⟨l6, (hr 5).2⟩
      d23 d24 d25 d34 d35 d45 (by have := (hr 0).1; omega) this h13 h14 h15 h16
  have b2 : 7 ≤ fE 1 + fE 3 := by
    have h23 := hwi 2 3 (by decide); have h24 := hwi 2 4 (by decide)
    have h25 := hwi 2 5 (by decide); have h26 := hwi 2 6 (by decide); have := hw 2
    rw [w2, w3] at h23; rw [w2, w4] at h24; rw [w2, w5] at h25; rw [w2, w6] at h26; rw [w2] at this
    exact big_of_avoid _ _ _ _ _ ⟨l3, (hr 2).2⟩ ⟨l4, (hr 3).2⟩ ⟨l5, (hr 4).2⟩ ⟨l6, (hr 5).2⟩
      d23 d24 d25 d34 d35 d45 (by have := (hr 1).1; omega) this h23 h24 h25 h26
  have h12 := hwi 1 2 (by decide)
  rw [w1, w2] at h12
  have d01 := hEne 0 1 (by decide)
  have := (hr 0).1; have := (hr 1).1; have := (hr 2).2; have := (hr 3).2
  omega

end ESuperVM
