/-!
# Growth Function of Evolution Algebras over Finite Fields (Question 34)

Standalone Lean 4 (`Init`-only) resolution of Question 34 (`q:growth`) from
I. Kaygorodov, C. Martín González, and A. Viruel,
"Evolution algebras: a survey of results and a list of open problems" (arXiv:2610.22248).

For any finite field `K`, the growth function `f(X) = |Aut(X)| / dim(X)` has image
`ℚ_{>0}` on all three classes of finite-dimensional evolution `K`-algebras:
1. Perfect evolution algebras,
2. Non-degenerate evolution algebras,
3. Nilpotent evolution algebras.
-/

namespace EvoGrowth

/-! ## Section 1: Equivalences, Finite Cardinality, and Cyclic Orbit Divisibility -/

structure Equiv (α β : Type) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y

namespace Equiv

def refl (α : Type) : Equiv α α where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl

def symm {α β : Type} (e : Equiv α β) : Equiv β α where
  toFun := e.invFun
  invFun := e.toFun
  left_inv := e.right_inv
  right_inv := e.left_inv

def trans {α β γ : Type} (e₁ : Equiv α β) (e₂ : Equiv β γ) : Equiv α γ where
  toFun x := e₂.toFun (e₁.toFun x)
  invFun z := e₁.invFun (e₂.invFun z)
  left_inv x := by rw [e₂.left_inv, e₁.left_inv]
  right_inv z := by rw [e₁.right_inv, e₂.right_inv]

theorem toFun_injective {α β : Type} (e : Equiv α β) {x y : α}
    (h : e.toFun x = e.toFun y) : x = y := by
  have := congrArg e.invFun h
  simpa [e.left_inv] using this

def prodCongr {α₁ α₂ β₁ β₂ : Type} (e₁ : Equiv α₁ β₁) (e₂ : Equiv α₂ β₂) :
    Equiv (α₁ × α₂) (β₁ × β₂) where
  toFun p := (e₁.toFun p.1, e₂.toFun p.2)
  invFun q := (e₁.invFun q.1, e₂.invFun q.2)
  left_inv p := by cases p; simp [e₁.left_inv, e₂.left_inv]
  right_inv q := by cases q; simp [e₁.right_inv, e₂.right_inv]

def finProd (m n : Nat) : Equiv (Fin m × Fin n) (Fin (m * n)) where
  toFun p := ⟨p.1.val * n + p.2.val, by
    have h1 := p.1.isLt
    have h2 := p.2.isLt
    have hmul : (p.1.val + 1) * n ≤ m * n := Nat.mul_le_mul_right n h1
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega⟩
  invFun k :=
    have hn : 0 < n := by
      cases n with
      | zero => exact absurd k.isLt (by simp)
      | succ _ => exact Nat.succ_pos _
    (⟨k.val / n, (Nat.div_lt_iff_lt_mul hn).2 (by simp [k.isLt])⟩,
     ⟨k.val % n, Nat.mod_lt _ hn⟩)
  left_inv p := by
    cases p with | mk a b =>
    have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) b.isLt
    apply Prod.ext
    · apply Fin.ext
      show (a.val * n + b.val) / n = a.val
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt b.isLt, Nat.zero_add]
    · apply Fin.ext
      show (a.val * n + b.val) % n = b.val
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt b.isLt]
  right_inv k := by
    have hn : 0 < n := by
      cases n with
      | zero => exact absurd k.isLt (by simp)
      | succ _ => exact Nat.succ_pos _
    apply Fin.ext
    show (k.val / n) * n + k.val % n = k.val
    rw [Nat.mul_comm]
    exact Nat.div_add_mod k.val n

def funFinZero (β : Type) : Equiv (Fin 0 → β) (Fin 1) where
  toFun _ := ⟨0, Nat.zero_lt_one⟩
  invFun _ i := absurd i.isLt (Nat.not_lt_zero _)
  left_inv f := funext fun i => absurd i.isLt (Nat.not_lt_zero _)
  right_inv x := by apply Fin.ext; exact (Nat.lt_one_iff.mp x.isLt).symm

def funFinSucc (k : Nat) (β : Type) : Equiv (Fin (k + 1) → β) (β × (Fin k → β)) where
  toFun f := (f ⟨0, Nat.succ_pos k⟩, fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
  invFun p i :=
    match i with
    | ⟨0, _⟩ => p.1
    | ⟨j + 1, hj⟩ => p.2 ⟨j, Nat.lt_of_succ_lt_succ hj⟩
  left_inv f := by
    funext i
    cases i with | mk v hv =>
    cases v with
    | zero => rfl
    | succ j => rfl
  right_inv p := by
    cases p; rfl

end Equiv

def HasCard (α : Type) (n : Nat) : Prop := Nonempty (Equiv α (Fin n))

namespace HasCard

theorem of_equiv {α β : Type} (e : Equiv α β) {n : Nat} (h : HasCard β n) : HasCard α n :=
  let ⟨e'⟩ := h
  ⟨e.trans e'⟩

theorem fin (n : Nat) : HasCard (Fin n) n := ⟨Equiv.refl _⟩

theorem prod {α β : Type} {m n : Nat} (hα : HasCard α m) (hβ : HasCard β n) :
    HasCard (α × β) (m * n) :=
  let ⟨eα⟩ := hα
  let ⟨eβ⟩ := hβ
  ⟨(Equiv.prodCongr eα eβ).trans (Equiv.finProd m n)⟩

theorem fun_fin {β : Type} {q : Nat} (hβ : HasCard β q) :
    ∀ k, HasCard (Fin k → β) (q ^ k)
  | 0 => ⟨Equiv.funFinZero β⟩
  | k + 1 => by
    have ih := fun_fin hβ k
    have hp := prod hβ ih
    rw [Nat.pow_succ, Nat.mul_comm]
    exact of_equiv (Equiv.funFinSucc k β) hp

theorem pos_of_nonempty {α : Type} {n : Nat} (hne : Nonempty α) (hc : HasCard α n) : 0 < n := by
  let ⟨x⟩ := hne
  let ⟨e⟩ := hc
  exact Nat.lt_of_le_of_lt (Nat.zero_le _) (e.toFun x).isLt

end HasCard

/-! ### Finite Subtypes via Classical Decidability -/

noncomputable def listEnum (n : Nat) : List (Fin n) :=
  match n with
  | 0 => []
  | k + 1 => ⟨0, Nat.succ_pos k⟩ :: (listEnum k).map (fun i => ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

theorem mem_listEnum {n : Nat} (i : Fin n) : i ∈ listEnum n := by
  induction n with
  | zero => exact absurd i.isLt (Nat.not_lt_zero _)
  | succ k ih =>
    cases i with | mk v hv =>
    cases v with
    | zero => exact List.Mem.head _
    | succ j =>
      apply List.Mem.tail
      exact List.mem_map.2 ⟨⟨j, Nat.lt_of_succ_lt_succ hv⟩, ih _, rfl⟩

theorem nodup_listEnum (n : Nat) : (listEnum n).Nodup := by
  induction n with
  | zero => exact List.Pairwise.nil
  | succ k ih =>
    refine List.pairwise_cons.2 ⟨?_, ?_⟩
    · intro x hx
      rcases List.mem_map.1 hx with ⟨y, _, rfl⟩
      intro heq
      have := congrArg Fin.val heq
      exact Nat.noConfusion this
    · rw [List.pairwise_map]
      exact ih.imp fun hne heq => hne (Fin.ext (Nat.succ.inj (congrArg Fin.val heq)))

theorem length_listEnum (n : Nat) : (listEnum n).length = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [listEnum, ih]

theorem nodup_getElem_inj {α : Type} {l : List α} (hnd : l.Nodup) {i j : Nat}
    (hi : i < l.length) (hj : j < l.length) (heq : l[i] = l[j]) : i = j := by
  induction l generalizing i j with
  | nil => exact absurd hi (Nat.not_lt_zero _)
  | cons a rest ih =>
    rcases List.pairwise_cons.1 hnd with ⟨ha, hnd'⟩
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        have hj' : j' < rest.length := Nat.lt_of_succ_lt_succ hj
        have hmem : rest[j'] ∈ rest := List.getElem_mem hj'
        exact absurd heq (ha _ hmem)
    | succ i' =>
      cases j with
      | zero =>
        have hi' : i' < rest.length := Nat.lt_of_succ_lt_succ hi
        have hmem : rest[i'] ∈ rest := List.getElem_mem hi'
        exact absurd heq.symm (ha _ hmem)
      | succ j' =>
        exact congrArg Nat.succ (ih hnd' (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) heq)

noncomputable def subtypeEquivOfList {α : Type} (l : List α)
    (hnd : l.Nodup) (P : α → Prop) (hmem : ∀ x, P x ↔ x ∈ l) :
    Equiv { x : α // P x } (Fin l.length) := by
  classical
  have idxOf : ∀ x : { x : α // P x }, { k : Fin l.length // l[k.val] = x.val } := fun x => by
    have hx : x.val ∈ l := (hmem x.val).1 x.property
    have hex : ∃ k : Fin l.length, l[k.val] = x.val := List.mem_iff_getElem.1 hx |> fun ⟨i, hi, h⟩ => ⟨⟨i, hi⟩, h⟩
    exact ⟨Classical.choose hex, Classical.choose_spec hex⟩
  exact {
    toFun := fun x => (idxOf x).val
    invFun := fun k => ⟨l[k.val], (hmem _).2 (List.getElem_mem k.isLt)⟩
    left_inv := fun x => by
      apply Subtype.ext
      exact (idxOf x).property
    right_inv := fun k => by
      apply Fin.ext
      have h1 : l[(idxOf ⟨l[k.val], (hmem _).2 (List.getElem_mem k.isLt)⟩).val.val] = l[k.val] :=
        (idxOf _).property
      exact nodup_getElem_inj hnd (idxOf _).val.isLt k.isLt h1
  }

theorem HasCard.exists_subtype {α : Type} {n : Nat} (hc : HasCard α n) (P : α → Prop) :
    ∃ m, HasCard { x : α // P x } m := by
  classical
  let ⟨e⟩ := hc
  let allA : List α := (listEnum n).map e.invFun
  have hndA : allA.Nodup := by
    show List.Pairwise (· ≠ ·) ((listEnum n).map e.invFun)
    rw [List.pairwise_map]
    exact (nodup_listEnum n).imp fun hne heq => hne (e.symm.toFun_injective heq)
  let filt : List α := allA.filter (fun x => decide (P x))
  have hndF : filt.Nodup := hndA.filter _
  have hmem : ∀ x, P x ↔ x ∈ filt := by
    intro x
    simp only [filt, List.mem_filter, decide_eq_true_eq]
    constructor
    · intro hx
      refine ⟨?_, hx⟩
      exact List.mem_map.2 ⟨e.toFun x, mem_listEnum _, e.left_inv x⟩
    · exact And.right
  exact ⟨filt.length, ⟨subtypeEquivOfList filt hndF P hmem⟩⟩

theorem HasCard.exists_of_injective {α β : Type} {n : Nat}
    (f : α → β) (hinj : ∀ x y, f x = f y → x = y) (hc : HasCard β n) :
    ∃ m, HasCard α m := by
  classical
  let P : β → Prop := fun b => ∃ a, f a = b
  rcases HasCard.exists_subtype hc P with ⟨m, hm⟩
  have e : Equiv α { b : β // P b } := {
    toFun := fun a => ⟨f a, ⟨a, rfl⟩⟩
    invFun := fun b => Classical.choose b.property
    left_inv := fun a => hinj _ _ (Classical.choose_spec (⟨a, rfl⟩ : P (f a)))
    right_inv := fun b => Subtype.ext (Classical.choose_spec b.property)
  }
  exact ⟨m, HasCard.of_equiv e hm⟩

/-! ### Cyclic Orbit Divisibility (Lagrange for a Free Cyclic Action) -/

def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => iter f k (f x)

theorem iter_succ_right {α : Type} (f : α → α) (k : Nat) (x : α) :
    iter f (k + 1) x = f (iter f k x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => exact ih (f x)

theorem iter_add {α : Type} (f : α → α) (j k : Nat) (x : α) :
    iter f (j + k) x = iter f k (iter f j x) := by
  induction j generalizing x with
  | zero => simp [iter]
  | succ j ih =>
    rw [Nat.succ_add]
    exact ih (f x)

def orbitList {α : Type} (f : α → α) (x : α) : Nat → List α
  | 0 => []
  | k + 1 => x :: orbitList f (f x) k

theorem length_orbitList {α : Type} (f : α → α) (x : α) (k : Nat) :
    (orbitList f x k).length = k := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp [orbitList, ih]

theorem mem_orbitList {α : Type} (f : α → α) (x y : α) (k : Nat) :
    y ∈ orbitList f x k ↔ ∃ j, j < k ∧ iter f j x = y := by
  induction k generalizing x with
  | zero => simp [orbitList]
  | succ k ih =>
    simp only [orbitList, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨0, Nat.succ_pos _, rfl⟩
      · exact ⟨j + 1, Nat.succ_lt_succ hj, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      cases j with
      | zero => left; rfl
      | succ j => right; exact ⟨j, Nat.lt_of_succ_lt_succ hj, rfl⟩

theorem nodup_orbitList {α : Type} (f : α → α) (p : Nat)
    (hfree : ∀ z k, 0 < k → k < p → iter f k z ≠ z) :
    ∀ k ≤ p, ∀ x, (orbitList f x k).Nodup := by
  intro k
  induction k with
  | zero => intro _ _; exact List.Pairwise.nil
  | succ k ih =>
    intro hle x
    refine List.pairwise_cons.2 ⟨?_, ih (Nat.le_of_succ_le hle) (f x)⟩
    intro y hy heq
    rw [← heq] at hy
    rcases (mem_orbitList f (f x) x k).1 hy with ⟨j, hj, hiter⟩
    have h1 : iter f (j + 1) x = x := hiter
    exact hfree x (j + 1) (Nat.succ_pos j) (by omega) h1

theorem dvd_length_of_free_cyclic {α : Type} (f : α → α) (p : Nat) (hp : 0 < p)
    (hper : ∀ x, iter f p x = x)
    (hfree : ∀ x k, 0 < k → k < p → iter f k x ≠ x) :
    ∀ n (l : List α), l.length = n → l.Nodup → (∀ x, x ∈ l → f x ∈ l) → p ∣ n := by
  classical
  intro n
  refine Nat.strongRecOn n (fun n ih => ?_)
  intro l hlen hnd hclosed
  cases l with
  | nil =>
    cases hlen
    exact Nat.dvd_zero p
  | cons a rest =>
    let orb := orbitList f a p
    have horb_len : orb.length = p := length_orbitList f a p
    have horb_nd : orb.Nodup := nodup_orbitList f p hfree p (Nat.le_refl p) a
    have horb_sub : ∀ y, y ∈ orb → y ∈ (a :: rest) := by
      intro y hy
      rcases (mem_orbitList f a y p).1 hy with ⟨j, _, rfl⟩
      have hiter_in : ∀ m, iter f m a ∈ a :: rest := by
        intro m
        induction m with
        | zero => exact List.Mem.head _
        | succ m ihm =>
          rw [iter_succ_right]
          exact hclosed _ ihm
      exact hiter_in j
    have horb_closed : ∀ y, y ∈ orb ↔ f y ∈ orb := by
      intro y
      constructor
      · intro hy
        rcases (mem_orbitList f a y p).1 hy with ⟨j, hj, rfl⟩
        rw [← iter_succ_right f j a]
        by_cases hj' : j + 1 < p
        · exact (mem_orbitList f a _ p).2 ⟨j + 1, hj', rfl⟩
        · have heq : j + 1 = p := by omega
          rw [heq, hper a]
          exact (mem_orbitList f a a p).2 ⟨0, hp, rfl⟩
      · intro hfy
        rcases (mem_orbitList f a (f y) p).1 hfy with ⟨j, hj, hjeq⟩
        have hfy_inv : iter f (p - 1) (f y) = y := by
          have h1 : iter f (1 + (p - 1)) y = y := by
            rw [Nat.add_sub_of_le hp]
            exact hper y
          rw [Nat.one_add, iter] at h1
          exact h1
        have hpred : iter f ((j + (p - 1)) % p) a = y := by
          have hiter_mod : ∀ m z, iter f (m % p) z = iter f m z := by
            intro m z
            have hdiv : m = p * (m / p) + m % p := (Nat.div_add_mod m p).symm
            have hmul : ∀ q z, iter f (p * q) z = z := by
              intro q
              induction q with
              | zero => intro z; rfl
              | succ q ihq =>
                intro z
                rw [Nat.mul_succ, iter_add, ihq, hper]
            have hstep : iter f m z = iter f (m % p) (iter f (p * (m / p)) z) := by
              rw [← iter_add, ← hdiv]
            rw [hmul] at hstep
            exact hstep.symm
          rw [hiter_mod, iter_add, hjeq, hfy_inv]
        exact (mem_orbitList f a y p).2 ⟨(j + (p - 1)) % p, Nat.mod_lt _ hp, hpred⟩
    let l_in := (a :: rest).filter (fun x => decide (x ∈ orb))
    let l_out := (a :: rest).filter (fun x => !decide (x ∈ orb))
    have hsplit : l_in.length + l_out.length = (a :: rest).length := by
      have hfilt : ∀ (u : List α) (q : α → Bool),
          (u.filter q).length + (u.filter (fun x => !q x)).length = u.length := by
        intro u q
        induction u with
        | nil => simp
        | cons x xs ihu =>
          cases hqx : q x <;> simp [hqx] <;> omega
      exact hfilt (a :: rest) (fun x => decide (x ∈ orb))
    have hlin_len : l_in.length = orb.length := by
      have hsub1 : ∀ x, x ∈ l_in → x ∈ orb := by
        intro x hx; exact of_decide_eq_true (List.mem_filter.1 hx).2
      have hsub2 : ∀ x, x ∈ orb → x ∈ l_in := by
        intro x hx
        exact List.mem_filter.2 ⟨horb_sub x hx, decide_eq_true hx⟩
      have hnd1 : l_in.Nodup := hnd.filter _
      have hle1 : l_in.length ≤ orb.length := by
        have hperm : ∀ (u v : List α), u.Nodup → (∀ x, x ∈ u → x ∈ v) → u.length ≤ v.length := by
          intro u
          induction u with
          | nil => intro _ _ _; exact Nat.zero_le _
          | cons x xs ihu =>
            intro v hndu hsubu
            have hxv : x ∈ v := hsubu x (List.Mem.head _)
            rcases List.append_of_mem hxv with ⟨v1, v2, rfl⟩
            have hx_not_xs : x ∉ xs := (List.pairwise_cons.1 hndu).1 x |> fun h => fun hm => h hm rfl
            have hsub_xs : ∀ y, y ∈ xs → y ∈ v1 ++ v2 := by
              intro y hy
              have hmemv := hsubu y (List.Mem.tail _ hy)
              simp only [List.mem_append, List.mem_cons] at hmemv ⊢
              rcases hmemv with h1 | rfl | h2
              · exact Or.inl h1
              · exact absurd hy hx_not_xs
              · exact Or.inr h2
            have hle := ihu (v1 ++ v2) (List.pairwise_cons.1 hndu).2 hsub_xs
            simp only [List.length_cons, List.length_append] at hle ⊢
            omega
        exact hperm l_in orb hnd1 hsub1
      have hle2 : orb.length ≤ l_in.length := by
        have hperm : ∀ (u v : List α), u.Nodup → (∀ x, x ∈ u → x ∈ v) → u.length ≤ v.length := by
          intro u
          induction u with
          | nil => intro _ _ _; exact Nat.zero_le _
          | cons x xs ihu =>
            intro v hndu hsubu
            have hxv : x ∈ v := hsubu x (List.Mem.head _)
            rcases List.append_of_mem hxv with ⟨v1, v2, rfl⟩
            have hx_not_xs : x ∉ xs := (List.pairwise_cons.1 hndu).1 x |> fun h => fun hm => h hm rfl
            have hsub_xs : ∀ y, y ∈ xs → y ∈ v1 ++ v2 := by
              intro y hy
              have hmemv := hsubu y (List.Mem.tail _ hy)
              simp only [List.mem_append, List.mem_cons] at hmemv ⊢
              rcases hmemv with h1 | rfl | h2
              · exact Or.inl h1
              · exact absurd hy hx_not_xs
              · exact Or.inr h2
            have hle := ihu (v1 ++ v2) (List.pairwise_cons.1 hndu).2 hsub_xs
            simp only [List.length_cons, List.length_append] at hle ⊢
            omega
        exact hperm orb l_in horb_nd hsub2
      omega
    have hlout_lt : l_out.length < n := by omega
    have hlout_closed : ∀ x, x ∈ l_out → f x ∈ l_out := by
      intro x hx
      rcases List.mem_filter.1 hx with ⟨hmem, hnot⟩
      have hnot' : x ∉ orb := by
        intro h; rw [decide_eq_true h] at hnot; exact Bool.noConfusion hnot
      have hfnot : f x ∉ orb := fun hf => hnot' ((horb_closed x).2 hf)
      exact List.mem_filter.2 ⟨hclosed x hmem, by simp [hfnot]⟩
    have hdvd_out : p ∣ l_out.length :=
      ih l_out.length hlout_lt l_out rfl (hnd.filter _) hlout_closed
    rcases hdvd_out with ⟨q, hq⟩
    refine ⟨q + 1, ?_⟩
    rw [Nat.mul_succ, ← hq]
    omega

theorem HasCard.dvd_of_free_cyclic {α : Type} {N : Nat} (hc : HasCard α N)
    (f : α → α) (p : Nat) (hp : 0 < p)
    (hper : ∀ x, iter f p x = x)
    (hfree : ∀ x k, 0 < k → k < p → iter f k x ≠ x) : p ∣ N := by
  let ⟨e⟩ := hc
  let l : List α := (listEnum N).map e.invFun
  have hlen : l.length = N := by
    simp only [l, List.length_map, length_listEnum]
  have hnd : l.Nodup := by
    show List.Pairwise (· ≠ ·) ((listEnum N).map e.invFun)
    rw [List.pairwise_map]
    exact (nodup_listEnum N).imp fun hne heq => hne (e.symm.toFun_injective heq)
  have hclosed : ∀ x, x ∈ l → f x ∈ l := fun x _ =>
    List.mem_map.2 ⟨e.toFun (f x), mem_listEnum _, e.left_inv _⟩
  exact dvd_length_of_free_cyclic f p hp hper hfree N l hlen hnd hclosed

/-! ## Section 2: Fields, Finite Fields, and Finite Sums -/

class Field (K : Type) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv : ∀ a, a ≠ zero → mul a (inv a) = one

namespace Field

variable {K : Type} [F : Field K]

def sub (a b : K) : K := F.add a (F.neg b)

theorem add_zero (a : K) : F.add a F.zero = a := by
  rw [F.add_comm, F.zero_add]

theorem neg_add (a : K) : F.add (F.neg a) a = F.zero := by
  rw [F.add_comm, F.add_neg]

theorem mul_one (a : K) : F.mul a F.one = a := by
  rw [F.mul_comm, F.one_mul]

theorem right_distrib (a b c : K) : F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

theorem add_left_cancel {a b c : K} (h : F.add a b = F.add a c) : b = c := by
  have h1 := congrArg (F.add (F.neg a)) h
  rw [← F.add_assoc, ← F.add_assoc, neg_add, F.zero_add, F.zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : K} (h : F.add a c = F.add b c) : a = b := by
  rw [F.add_comm a c, F.add_comm b c] at h
  exact add_left_cancel h

theorem mul_zero (a : K) : F.mul a F.zero = F.zero := by
  have h : F.add (F.mul a F.zero) (F.mul a F.zero) = F.add (F.mul a F.zero) F.zero := by
    rw [← F.left_distrib, F.zero_add, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : K) : F.mul F.zero a = F.zero := by
  rw [F.mul_comm, mul_zero]

theorem neg_zero : F.neg F.zero = F.zero := by
  have h : F.add F.zero (F.neg F.zero) = F.add F.zero F.zero := by
    rw [F.add_neg, F.zero_add]
  exact add_left_cancel h

theorem neg_neg (a : K) : F.neg (F.neg a) = a := by
  have h : F.add (F.neg a) (F.neg (F.neg a)) = F.add (F.neg a) a := by
    rw [F.add_neg, neg_add]
  exact add_left_cancel h

theorem neg_add_distrib (a b : K) : F.neg (F.add a b) = F.add (F.neg a) (F.neg b) := by
  have h : F.add (F.add a b) (F.neg (F.add a b)) =
      F.add (F.add a b) (F.add (F.neg a) (F.neg b)) := by
    rw [F.add_neg]
    rw [F.add_assoc, ← F.add_assoc b (F.neg a), F.add_comm b (F.neg a),
        F.add_assoc (F.neg a) b, F.add_neg, add_zero, F.add_neg]
  exact add_left_cancel h

theorem mul_neg (a b : K) : F.mul a (F.neg b) = F.neg (F.mul a b) := by
  have h : F.add (F.mul a b) (F.mul a (F.neg b)) = F.add (F.mul a b) (F.neg (F.mul a b)) := by
    rw [← F.left_distrib, F.add_neg, mul_zero, F.add_neg]
  exact add_left_cancel h

theorem neg_mul (a b : K) : F.mul (F.neg a) b = F.neg (F.mul a b) := by
  rw [F.mul_comm, mul_neg, F.mul_comm]

theorem sub_self (a : K) : sub a a = F.zero := F.add_neg a

theorem eq_of_sub_eq_zero {a b : K} (h : sub a b = F.zero) : a = b := by
  have h1 := congrArg (fun x => F.add x b) h
  dsimp [sub] at h1
  rw [F.add_assoc, neg_add, add_zero, F.zero_add] at h1
  exact h1

theorem mul_eq_zero {a b : K} (h : F.mul a b = F.zero) : a = F.zero ∨ b = F.zero := by
  by_cases ha : a = F.zero
  · exact Or.inl ha
  · right
    have h1 := congrArg (F.mul (F.inv a)) h
    rw [← F.mul_assoc, F.mul_comm (F.inv a) a, F.mul_inv a ha, F.one_mul, mul_zero] at h1
    exact h1

theorem mul_left_cancel {a b c : K} (ha : a ≠ F.zero) (h : F.mul a b = F.mul a c) : b = c := by
  have h1 := congrArg (F.mul (F.inv a)) h
  rw [← F.mul_assoc, ← F.mul_assoc, F.mul_comm (F.inv a) a, F.mul_inv a ha,
      F.one_mul, F.one_mul] at h1
  exact h1

theorem eq_one_of_sq_eq_self {a : K} (ha : a ≠ F.zero) (h : F.mul a a = a) : a = F.one := by
  apply mul_left_cancel ha
  rw [h, mul_one]

theorem inv_mul (a : K) (ha : a ≠ F.zero) : F.mul (F.inv a) a = F.one := by
  rw [F.mul_comm, F.mul_inv a ha]

end Field

class FiniteField (K : Type) extends Field K where
  card : Nat
  hasCard : HasCard K card

theorem FiniteField.card_ge_two {K : Type} [FF : FiniteField K] : 2 ≤ FF.card := by
  let ⟨e⟩ := FF.hasCard
  have h0 : (e.toFun FF.zero).val < FF.card := (e.toFun FF.zero).isLt
  have h1 : (e.toFun FF.one).val < FF.card := (e.toFun FF.one).isLt
  have hne : (e.toFun FF.zero).val ≠ (e.toFun FF.one).val := fun h =>
    FF.zero_ne_one (e.toFun_injective (Fin.ext h))
  omega

/-! ### Finite Sums over `Fin n` -/

def finSum {K : Type} [F : Field K] : {n : Nat} → (Fin n → K) → K
  | 0, _ => F.zero
  | n + 1, f => F.add (finSum (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                      (f ⟨n, Nat.lt_succ_self n⟩)

namespace finSum

variable {K : Type} [F : Field K]

theorem congr {n : Nat} {f g : Fin n → K} (h : ∀ i, f i = g i) : finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => h _), h _]

theorem zero (n : Nat) : finSum (fun _ : Fin n => F.zero) = F.zero := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finSum, ih, F.zero_add]

theorem add {n : Nat} (f g : Fin n → K) :
    finSum (fun i => F.add (f i) (g i)) = F.add (finSum f) (finSum g) := by
  induction n with
  | zero => simp only [finSum, F.zero_add]
  | succ n ih =>
    simp only [finSum]
    rw [ih]
    rw [F.add_assoc, ← F.add_assoc (finSum (fun i : Fin n => g ⟨i.val, _⟩)),
        F.add_comm (finSum (fun i : Fin n => g ⟨i.val, _⟩)) (f ⟨n, _⟩),
        F.add_assoc (f ⟨n, _⟩), ← F.add_assoc]

theorem mul_left {n : Nat} (c : K) (f : Fin n → K) :
    finSum (fun i => F.mul c (f i)) = F.mul c (finSum f) := by
  induction n with
  | zero => simp only [finSum, Field.mul_zero]
  | succ n ih => simp only [finSum, ih, F.left_distrib]

theorem mul_right {n : Nat} (f : Fin n → K) (c : K) :
    finSum (fun i => F.mul (f i) c) = F.mul (finSum f) c := by
  induction n with
  | zero => simp only [finSum, Field.zero_mul]
  | succ n ih => simp only [finSum, ih, Field.right_distrib]

theorem single {n : Nat} (j : Fin n) (f : Fin n → K)
    (h : ∀ i, i ≠ j → f i = F.zero) : finSum f = f j := by
  induction n with
  | zero => exact absurd j.isLt (Nat.not_lt_zero _)
  | succ n ih =>
    simp only [finSum]
    by_cases hj : j.val = n
    · have hj' : j = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hj
      subst hj'
      have h0 : finSum (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = F.zero := by
        rw [congr (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ (fun heq => by
          have := congrArg Fin.val heq; exact Nat.ne_of_lt i.isLt this))]
        exact zero n
      rw [h0, F.zero_add]
    · have hjlt : j.val < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt) hj
      have hlast : f ⟨n, Nat.lt_succ_self n⟩ = F.zero :=
        h ⟨n, Nat.lt_succ_self n⟩ (fun heq => hj (congrArg Fin.val heq).symm)
      rw [hlast, Field.add_zero]
      exact ih ⟨j.val, hjlt⟩ (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        (fun i hi => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ (fun heq =>
          hi (Fin.ext (show i.val = j.val from congrArg Fin.val heq))))

theorem swap {m n : Nat} (f : Fin m → Fin n → K) :
    finSum (fun i => finSum (fun j => f i j)) =
    finSum (fun j => finSum (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSum]
    rw [zero]
  | succ m ih =>
    simp only [finSum]
    rw [ih, ← add]

end finSum

/-! ## Section 3: Evolution Algebras, Automorphisms, and the Three Classes -/

section EvoDef

variable {K : Type} [F : Field K]

def stdBasis {n : Nat} (i : Fin n) : Fin n → K :=
  fun j => if j = i then F.one else F.zero

def vecZero {n : Nat} : Fin n → K := fun _ => F.zero
def vecAdd {n : Nat} (x y : Fin n → K) : Fin n → K := fun i => F.add (x i) (y i)
def vecSmul {n : Nat} (c : K) (x : Fin n → K) : Fin n → K := fun i => F.mul c (x i)

def evoMul {n : Nat} (ω : Fin n → Fin n → K) (x y : Fin n → K) : Fin n → K :=
  fun k => finSum (fun i => F.mul (ω i k) (F.mul (x i) (y i)))

theorem evoMul_stdBasis_ne {n : Nat} (ω : Fin n → Fin n → K) {i j : Fin n} (h : i ≠ j) :
    evoMul ω (stdBasis i) (stdBasis j) = vecZero := by
  funext k
  simp only [evoMul, vecZero, stdBasis]
  rw [finSum.congr (f := fun r => F.mul (ω r k) (F.mul (if r = i then F.one else F.zero)
      (if r = j then F.one else F.zero))) (g := fun _ => F.zero)]
  · exact finSum.zero n
  · intro r
    by_cases hri : r = i
    · subst hri
      simp [h, Field.mul_zero]
    · simp [hri, Field.zero_mul, Field.mul_zero]

theorem evoMul_stdBasis_self {n : Nat} (ω : Fin n → Fin n → K) (i : Fin n) :
    evoMul ω (stdBasis i) (stdBasis i) = fun k => ω i k := by
  funext k
  simp only [evoMul, stdBasis]
  rw [finSum.single i]
  · simp [F.one_mul, Field.mul_one]
  · intro r hr
    simp [hr, Field.mul_zero]

theorem vec_decomp {n : Nat} (x : Fin n → K) :
    ∀ k, x k = finSum (fun i => F.mul (x i) (stdBasis i k)) := by
  intro k
  rw [finSum.single k]
  · simp [stdBasis, Field.mul_one]
  · intro i hi
    have : k ≠ i := fun h => hi h.symm
    simp [stdBasis, this, Field.mul_zero]

structure AlgAut {n : Nat} (ω : Fin n → Fin n → K) where
  toFun : (Fin n → K) → (Fin n → K)
  invFun : (Fin n → K) → (Fin n → K)
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y
  map_add : ∀ x y, toFun (vecAdd x y) = vecAdd (toFun x) (toFun y)
  map_smul : ∀ c x, toFun (vecSmul c x) = vecSmul c (toFun x)
  map_mul : ∀ x y, toFun (evoMul ω x y) = evoMul ω (toFun x) (toFun y)

namespace AlgAut

theorem ext {n : Nat} {ω : Fin n → Fin n → K} {φ ψ : AlgAut ω}
    (h : φ.toFun = ψ.toFun) : φ = ψ := by
  cases φ with | mk f1 g1 l1 r1 a1 s1 m1 =>
  cases ψ with | mk f2 g2 l2 r2 a2 s2 m2 =>
  simp only [AlgAut.mk.injEq] at h ⊢
  refine ⟨h, ?_⟩
  funext y
  have h1 : f1 (g1 y) = f1 (g2 y) := by
    rw [r1, h, r2]
  have h2 := congrArg g1 h1
  simpa [l1] using h2

def idAut {n : Nat} (ω : Fin n → Fin n → K) : AlgAut ω where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_add _ _ := rfl
  map_smul _ _ := rfl
  map_mul _ _ := rfl

theorem map_zero {n : Nat} {ω : Fin n → Fin n → K} (φ : AlgAut ω) :
    φ.toFun vecZero = vecZero := by
  have h : vecZero = vecSmul (K := K) F.zero (vecZero (n := n)) := by
    funext i; simp [vecZero, vecSmul, Field.zero_mul]
  rw [h, φ.map_smul]
  funext i; simp [vecZero, vecSmul, Field.zero_mul]

def symm {n : Nat} {ω : Fin n → Fin n → K} (φ : AlgAut ω) : AlgAut ω where
  toFun := φ.invFun
  invFun := φ.toFun
  left_inv := φ.right_inv
  right_inv := φ.left_inv
  map_add x y := by
    have h : φ.toFun (φ.invFun (vecAdd x y)) =
        φ.toFun (vecAdd (φ.invFun x) (φ.invFun y)) := by
      rw [φ.right_inv, φ.map_add, φ.right_inv, φ.right_inv]
    have h2 := congrArg φ.invFun h
    simpa [φ.left_inv] using h2
  map_smul c x := by
    have h : φ.toFun (φ.invFun (vecSmul c x)) =
        φ.toFun (vecSmul c (φ.invFun x)) := by
      rw [φ.right_inv, φ.map_smul, φ.right_inv]
    have h2 := congrArg φ.invFun h
    simpa [φ.left_inv] using h2
  map_mul x y := by
    have h : φ.toFun (φ.invFun (evoMul ω x y)) =
        φ.toFun (evoMul ω (φ.invFun x) (φ.invFun y)) := by
      rw [φ.right_inv, φ.map_mul, φ.right_inv, φ.right_inv]
    have h2 := congrArg φ.invFun h
    simpa [φ.left_inv] using h2

theorem map_finSum {n m : Nat} {ω : Fin n → Fin n → K} (φ : AlgAut ω)
    (f : Fin m → (Fin n → K)) :
    φ.toFun (fun k => finSum (fun i => f i k)) =
    fun k => finSum (fun i => φ.toFun (f i) k) := by
  induction m with
  | zero =>
    have h0 : (fun k : Fin n => finSum (fun i : Fin 0 => f i k)) = vecZero := rfl
    rw [h0, φ.map_zero]
    rfl
  | succ m ih =>
    have hsplit : (fun k => finSum (fun i : Fin (m + 1) => f i k)) =
        vecAdd (fun k => finSum (fun i : Fin m => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ k))
               (f ⟨m, Nat.lt_succ_self m⟩) := rfl
    rw [hsplit, φ.map_add, ih]
    rfl

theorem apply_eq_finSum {n : Nat} {ω : Fin n → Fin n → K} (φ : AlgAut ω)
    (x : Fin n → K) (k : Fin n) :
    φ.toFun x k = finSum (fun i => F.mul (x i) (φ.toFun (stdBasis i) k)) := by
  have hx : x = fun j => finSum (fun i => vecSmul (x i) (stdBasis i) j) := by
    funext j; exact vec_decomp x j
  have h1 : φ.toFun x = fun j => finSum (fun i => φ.toFun (vecSmul (x i) (stdBasis i)) j) := by
    calc φ.toFun x
        = φ.toFun (fun j => finSum (fun i => vecSmul (x i) (stdBasis i) j)) := congrArg φ.toFun hx
      _ = fun j => finSum (fun i => φ.toFun (vecSmul (x i) (stdBasis i)) j) :=
          φ.map_finSum (fun i => vecSmul (x i) (stdBasis i))
  rw [congrFun h1 k]
  apply finSum.congr
  intro i
  rw [φ.map_smul]
  rfl

def toMatrix {n : Nat} {ω : Fin n → Fin n → K} (φ : AlgAut ω) : Fin n → Fin n → K :=
  fun i j => φ.toFun (stdBasis i) j

theorem toMatrix_injective {n : Nat} {ω : Fin n → Fin n → K} {φ ψ : AlgAut ω}
    (h : φ.toMatrix = ψ.toMatrix) : φ = ψ := by
  apply ext
  funext x k
  rw [φ.apply_eq_finSum, ψ.apply_eq_finSum]
  apply finSum.congr
  intro i
  have hij : φ.toFun (stdBasis i) k = ψ.toFun (stdBasis i) k := congrFun (congrFun h i) k
  rw [hij]

end AlgAut

/-! ### The Three Classes: Perfect, Non-degenerate, Nilpotent -/

/-- Linear span of a predicate `S` on `K^n`. -/
inductive InSpan {n : Nat} (S : (Fin n → K) → Prop) : (Fin n → K) → Prop
  | base {x} : S x → InSpan S x
  | zero : InSpan S vecZero
  | add {x y} : InSpan S x → InSpan S y → InSpan S (vecAdd x y)
  | smul (c : K) {x} : InSpan S x → InSpan S (vecSmul c x)

/-- Perfect evolution algebra: `A^2 = A`. -/
def IsPerfect {n : Nat} (ω : Fin n → Fin n → K) : Prop :=
  ∀ y : Fin n → K, InSpan (fun z => ∃ u v, z = evoMul ω u v) y

/-- Non-degenerate evolution algebra: `Ann(A) = 0` and `e_i^2 ≠ 0` for all `i`. -/
def IsNonDegenerate {n : Nat} (ω : Fin n → Fin n → K) : Prop :=
  (∀ x : Fin n → K, (∀ y, evoMul ω x y = vecZero) → x = vecZero) ∧
  (∀ i : Fin n, evoMul ω (stdBasis i) (stdBasis i) ≠ vecZero)

/-- Lower power series `A^1 = A`, `A^k = ∑_{i+j=k} A^i A^j` (verbatim from arXiv:2610.22248). -/
inductive InLowerPower {n : Nat} (ω : Fin n → Fin n → K) : Nat → (Fin n → K) → Prop
  | one (x : Fin n → K) : InLowerPower ω 1 x
  | mul {i j : Nat} {u v : Fin n → K} :
      1 ≤ i → 1 ≤ j → InLowerPower ω i u → InLowerPower ω j v →
      InLowerPower ω (i + j) (evoMul ω u v)
  | zero {k : Nat} : 1 ≤ k → InLowerPower ω k vecZero
  | add {k : Nat} {x y : Fin n → K} :
      InLowerPower ω k x → InLowerPower ω k y → InLowerPower ω k (vecAdd x y)
  | smul {k : Nat} (c : K) {x : Fin n → K} :
      InLowerPower ω k x → InLowerPower ω k (vecSmul c x)

/-- Nilpotent evolution algebra: `A^k = 0` for some `k ≥ 1`. -/
def IsNilpotent {n : Nat} (ω : Fin n → Fin n → K) : Prop :=
  ∃ k : Nat, 1 ≤ k ∧ ∀ x : Fin n → K, InLowerPower ω k x → x = vecZero

theorem growth_finite_and_pos {K : Type} [FF : FiniteField K] {n : Nat}
    (ω : Fin n → Fin n → K) :
    ∃ M : Nat, 0 < M ∧ HasCard (AlgAut ω) M := by
  have hmat : HasCard (Fin n → Fin n → K) ((FF.card ^ n) ^ n) :=
    HasCard.fun_fin (HasCard.fun_fin FF.hasCard n) n
  rcases HasCard.exists_of_injective (AlgAut.toMatrix (ω := ω))
    (fun _ _ h => AlgAut.toMatrix_injective h) hmat with ⟨M, hM⟩
  exact ⟨M, HasCard.pos_of_nonempty ⟨AlgAut.idAut ω⟩ hM, hM⟩

end EvoDef

/-! ## Section 4: Nilpotent Evolution Algebras `B_a ⊕ C_s` -/

section NilpotentPart

variable {K : Type} [F : Field K]

/-- Structure matrix of `B_a ⊕ C_s` of dimension `a + s`. -/
def nilMatrix (a s : Nat) : Fin (a + s) → Fin (a + s) → K :=
  fun i j => if a ≤ i.val ∧ i.val < j.val then F.one else F.zero

theorem evoMul_nilMatrix_le {a s : Nat} (x y : Fin (a + s) → K)
    (k : Fin (a + s)) (hk : k.val ≤ a) :
    evoMul (nilMatrix a s) x y k = F.zero := by
  simp only [evoMul, nilMatrix]
  rw [finSum.congr (g := fun _ => F.zero)]
  · exact finSum.zero (a + s)
  · intro i
    have hnot : ¬(a ≤ i.val ∧ i.val < k.val) := by omega
    simp [hnot, Field.zero_mul]

theorem evoMul_nilMatrix_diff {a s : Nat} (x y : Fin (a + s) → K)
    (j : Nat) (hj : a ≤ j) (hj1 : j + 1 < a + s) :
    Field.sub (evoMul (nilMatrix a s) x y ⟨j + 1, hj1⟩)
              (evoMul (nilMatrix a s) x y ⟨j, by omega⟩) =
    F.mul (x ⟨j, by omega⟩) (y ⟨j, by omega⟩) := by
  have hjlt : j < a + s := by omega
  have h1 : evoMul (nilMatrix a s) x y ⟨j + 1, hj1⟩ =
      F.add (evoMul (nilMatrix a s) x y ⟨j, hjlt⟩)
            (F.mul (x ⟨j, hjlt⟩) (y ⟨j, hjlt⟩)) := by
    simp only [evoMul, nilMatrix]
    have hsplit : ∀ i : Fin (a + s),
        F.mul (if a ≤ i.val ∧ i.val < j + 1 then F.one else F.zero) (F.mul (x i) (y i)) =
        F.add (F.mul (if a ≤ i.val ∧ i.val < j then F.one else F.zero) (F.mul (x i) (y i)))
              (if i = ⟨j, hjlt⟩ then F.mul (x i) (y i) else F.zero) := by
      intro i
      by_cases hlt : i.val < j
      · have hne : i ≠ ⟨j, hjlt⟩ := fun h => by
          have hv : i.val = j := congrArg Fin.val h
          omega
        by_cases ha : a ≤ i.val
        · have hlt1 : i.val < j + 1 := by omega
          simp [ha, hlt, hlt1, hne, Field.add_zero]
        · simp [ha, hne, Field.zero_mul, Field.add_zero]
      · by_cases heq : i.val = j
        · have hi : i = ⟨j, hjlt⟩ := Fin.ext heq
          subst hi
          have hlt1 : j < j + 1 := Nat.lt_succ_self j
          simp [hj, hlt, hlt1, F.one_mul, Field.zero_mul, F.zero_add]
        · have hne : i ≠ ⟨j, hjlt⟩ := fun h => heq (congrArg Fin.val h)
          have hnot1 : ¬(a ≤ i.val ∧ i.val < j + 1) := by omega
          have hnot2 : ¬(a ≤ i.val ∧ i.val < j) := by omega
          simp [hnot1, hnot2, hne, Field.zero_mul, F.zero_add]
    rw [finSum.congr hsplit, finSum.add]
    congr 1
    rw [finSum.single ⟨j, hjlt⟩]
    · simp
    · intro i hi; simp [hi]
  rw [h1]
  dsimp [Field.sub]
  rw [F.add_comm (evoMul (nilMatrix a s) x y ⟨j, hjlt⟩), F.add_assoc,
      F.add_neg, Field.add_zero]

/-! ### Nilpotency of `nilMatrix a s` -/

theorem nil_lower_vanish {a s : Nat} :
    ∀ m, 1 ≤ m → ∀ k x, 2 ^ m ≤ k → InLowerPower (nilMatrix a s) k x →
      ∀ r : Fin (a + s), r.val < a + m → x r = F.zero := by
  intro m
  induction m with
  | zero => intro h; omega
  | succ m ih =>
    intro _ k x hk hpow
    induction hpow with
    | one _ =>
      have h2 : 2 ≤ 2 ^ (m + 1) := by
        rw [Nat.pow_succ]
        have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
        omega
      omega
    | @mul i j u v hi hj hu hv ihu ihv =>
      intro r hr
      by_cases hm : m = 0
      · subst hm
        exact evoMul_nilMatrix_le u v r (by omega)
      · have hm1 : 1 ≤ m := by omega
        have hpow_split : 2 ^ m ≤ i ∨ 2 ^ m ≤ j := by
          rw [Nat.pow_succ] at hk; omega
        simp only [evoMul, nilMatrix]
        rw [finSum.congr (g := fun _ => F.zero)]
        · exact finSum.zero (a + s)
        · intro t
          by_cases ht : a ≤ t.val ∧ t.val < r.val
          · have htm : t.val < a + m := by omega
            rcases hpow_split with hi2 | hj2
            · rw [ih hm1 i u hi2 hu t htm, Field.zero_mul, Field.mul_zero]
            · rw [ih hm1 j v hj2 hv t htm, Field.mul_zero, Field.mul_zero]
          · simp [ht, Field.zero_mul]
    | zero _ =>
      intro r _; rfl
    | add _ _ ihx ihy =>
      intro r hr
      simp only [vecAdd]
      rw [ihx hk r hr, ihy hk r hr, F.zero_add]
    | smul c _ ihx =>
      intro r hr
      simp only [vecSmul]
      rw [ihx hk r hr, Field.mul_zero]

theorem nilMatrix_isNilpotent {a s : Nat} (hs : 1 ≤ s) :
    IsNilpotent (nilMatrix (K := K) a s) := by
  refine ⟨2 ^ s, Nat.one_le_pow s 2 (by decide), ?_⟩
  intro x hx
  funext r
  exact nil_lower_vanish s hs (2 ^ s) x (Nat.le_refl _) hx r r.isLt

/-! ### `GL a K` and Divisibility by `a` -/

def matMul {a : Nat} (A B : Fin a → Fin a → K) : Fin a → Fin a → K :=
  fun i j => finSum (fun k => F.mul (A i k) (B k j))

def matId (a : Nat) : Fin a → Fin a → K :=
  fun i j => if i = j then F.one else F.zero

theorem matMul_assoc {a : Nat} (A B C : Fin a → Fin a → K) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  simp only [matMul]
  have h1 : finSum (fun k => F.mul (finSum (fun r => F.mul (A i r) (B r k))) (C k j)) =
      finSum (fun k => finSum (fun r => F.mul (A i r) (F.mul (B r k) (C k j)))) := by
    apply finSum.congr; intro k
    rw [← finSum.mul_right]
    apply finSum.congr; intro r
    exact F.mul_assoc _ _ _
  rw [h1, finSum.swap]
  apply finSum.congr; intro r
  rw [finSum.mul_left]

theorem matMul_one_left {a : Nat} (A : Fin a → Fin a → K) :
    matMul (matId a) A = A := by
  funext i j
  simp only [matMul, matId]
  rw [finSum.single i]
  · simp [F.one_mul]
  · intro k hk
    have : i ≠ k := fun h => hk h.symm
    simp [this, Field.zero_mul]

theorem matMul_one_right {a : Nat} (A : Fin a → Fin a → K) :
    matMul A (matId a) = A := by
  funext i j
  simp only [matMul, matId]
  rw [finSum.single j]
  · simp [Field.mul_one]
  · intro k hk
    simp [hk, Field.mul_zero]

structure GL (a : Nat) (K : Type) [Field K] where
  mat : Fin a → Fin a → K
  inv : Fin a → Fin a → K
  mul_inv : matMul mat inv = matId a
  inv_mul : matMul inv mat = matId a

namespace GL

theorem ext {a : Nat} {g₁ g₂ : GL a K} (h : g₁.mat = g₂.mat) : g₁ = g₂ := by
  cases g₁ with | mk m1 i1 mi1 im1 =>
  cases g₂ with | mk m2 i2 mi2 im2 =>
  simp only [GL.mk.injEq] at h ⊢
  refine ⟨h, ?_⟩
  subst h
  calc i1 = matMul i1 (matId a) := (matMul_one_right i1).symm
    _ = matMul i1 (matMul m1 i2) := by rw [mi2]
    _ = matMul (matMul i1 m1) i2 := (matMul_assoc i1 m1 i2).symm
    _ = matMul (matId a) i2 := by rw [im1]
    _ = i2 := matMul_one_left i2

def one (a : Nat) : GL a K where
  mat := matId a
  inv := matId a
  mul_inv := matMul_one_left (matId a)
  inv_mul := matMul_one_left (matId a)

theorem finSum_shift {a : Nat} (ha : 0 < a) (f : Fin a → K) :
    finSum (fun k : Fin a => f ⟨(k.val + 1) % a, Nat.mod_lt _ ha⟩) = finSum f := by
  cases a with
  | zero => exact absurd ha (Nat.lt_irrefl 0)
  | succ m =>
    have hsplit :
        finSum (fun i : Fin (m + 1) => f ⟨(i.val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩) =
        F.add (finSum (fun i : Fin m => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))
              (f ⟨0, Nat.succ_pos m⟩) := by
      simp only [finSum]
      congr 1
      · apply finSum.congr; intro i
        congr 1; apply Fin.ext
        exact Nat.mod_eq_of_lt (Nat.succ_lt_succ i.isLt)
      · congr 1; apply Fin.ext; exact Nat.mod_self (m + 1)
    rw [hsplit, F.add_comm]
    have hshift : ∀ (k : Nat) (hk : k ≤ m),
        F.add (f ⟨0, Nat.succ_pos m⟩) (finSum (fun i : Fin k => f ⟨i.val + 1, by omega⟩)) =
        finSum (fun i : Fin (k + 1) => f ⟨i.val, by omega⟩) := by
      intro k
      induction k with
      | zero =>
        intro _
        simp only [finSum, Field.add_zero, F.zero_add]
      | succ k ihk =>
        intro hk
        simp only [finSum]
        rw [← F.add_assoc, ihk (by omega)]
        rfl
    exact hshift m (Nat.le_refl m)

def colShift {a : Nat} (ha : 0 < a) (g : GL a K) : GL a K where
  mat i j := g.mat i ⟨(j.val + 1) % a, Nat.mod_lt _ ha⟩
  inv i j := g.inv ⟨(i.val + 1) % a, Nat.mod_lt _ ha⟩ j
  mul_inv := by
    funext i j
    simp only [matMul]
    rw [finSum_shift ha (fun k => F.mul (g.mat i k) (g.inv k j))]
    exact congrFun (congrFun g.mul_inv i) j
  inv_mul := by
    funext i j
    simp only [matMul, matId]
    have h := congrFun (congrFun g.inv_mul ⟨(i.val + 1) % a, Nat.mod_lt _ ha⟩)
      ⟨(j.val + 1) % a, Nat.mod_lt _ ha⟩
    simp only [matMul, matId] at h
    rw [h]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : (⟨(i.val + 1) % a, Nat.mod_lt _ ha⟩ : Fin a) ≠
                 ⟨(j.val + 1) % a, Nat.mod_lt _ ha⟩ := by
        intro heq
        have hval : (i.val + 1) % a = (j.val + 1) % a := congrArg Fin.val heq
        have hi := i.isLt
        have hj := j.isLt
        by_cases hi1 : i.val + 1 = a <;> by_cases hj1 : j.val + 1 = a
        · exact hij (Fin.ext (by omega))
        · rw [hi1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hval; omega
        · rw [hj1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hval; omega
        · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval
          exact hij (Fin.ext (by omega))
      simp [hij, hne]

theorem iter_colShift_mat {a : Nat} (ha : 0 < a) (k : Nat) (g : GL a K) (i j : Fin a) :
    (iter (colShift ha) k g).mat i j = g.mat i ⟨(j.val + k) % a, Nat.mod_lt _ ha⟩ := by
  induction k generalizing g with
  | zero =>
    simp only [iter, Nat.add_zero]
    congr 1; apply Fin.ext; exact (Nat.mod_eq_of_lt j.isLt).symm
  | succ k ih =>
    simp only [iter]
    rw [ih (colShift ha g)]
    simp only [colShift]
    congr 1; apply Fin.ext
    have : ((j.val + k) % a + 1) % a = (j.val + (k + 1)) % a := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    exact this

theorem card_divisible_by_dim {K : Type} [FF : FiniteField K] (a : Nat) (ha : 0 < a) :
    ∃ G : Nat, HasCard (GL a K) G ∧ a ∣ G ∧ a ≤ G := by
  have hmat : HasCard (Fin a → Fin a → K) ((FF.card ^ a) ^ a) :=
    HasCard.fun_fin (HasCard.fun_fin FF.hasCard a) a
  rcases HasCard.exists_of_injective (fun g : GL a K => g.mat)
    (fun _ _ h => GL.ext h) hmat with ⟨G, hG⟩
  have hper : ∀ g : GL a K, iter (colShift ha) a g = g := by
    intro g; apply GL.ext; funext i j
    rw [iter_colShift_mat]
    congr 1; apply Fin.ext
    simp [Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
  have hfree : ∀ (g : GL a K) k, 0 < k → k < a → iter (colShift ha) k g ≠ g := by
    intro g k hk0 hka heq
    have hmat_eq : ∀ i : Fin a,
        g.mat i ⟨k, hka⟩ = g.mat i ⟨0, ha⟩ := by
      intro i
      have h1 := congrFun (congrFun (congrArg GL.mat heq) i) ⟨0, ha⟩
      rw [iter_colShift_mat] at h1
      have hfin : (⟨(0 + k) % a, Nat.mod_lt _ ha⟩ : Fin a) = ⟨k, hka⟩ :=
        Fin.ext (by simp [Nat.mod_eq_of_lt hka])
      rw [hfin] at h1
      exact h1
    have h01 : (matId (K := K) a) ⟨0, ha⟩ ⟨k, hka⟩ = (matId (K := K) a) ⟨0, ha⟩ ⟨0, ha⟩ := by
      rw [← g.inv_mul]
      simp only [matMul]
      exact finSum.congr (fun i => congrArg (FF.mul (g.inv ⟨0, ha⟩ i)) (hmat_eq i))
    have hne : (⟨0, ha⟩ : Fin a) ≠ ⟨k, hka⟩ := fun h => by
      have hv : (0 : Nat) = k := congrArg Fin.val h
      omega
    simp only [matId, hne, ite_false, ite_true] at h01
    exact FF.zero_ne_one h01
  have hdvd : a ∣ G := HasCard.dvd_of_free_cyclic hG (colShift ha) a ha hper hfree
  have hpos : 0 < G := HasCard.pos_of_nonempty ⟨GL.one a⟩ hG
  have hle : a ≤ G := Nat.le_of_dvd hpos hdvd
  exact ⟨G, hG, hdvd, hle⟩

end GL

/-! ### Explicit Characterization of `AlgAut (nilMatrix a s)` for `a ≥ 1, s ≥ 4` -/

def Mu2 (K : Type) [F : Field K] : Type := { t : K // F.mul t t = F.one }

def NilParam (a : Nat) (K : Type) [Field K] : Type :=
  Mu2 K × (Fin a → K) × K × GL a K × (Fin a → K)

/-- Principal subspace `F_m = {x : ∀ j < a + m, x j = 0}` for `1 ≤ m ≤ s`. -/
def InSubspace (a s m : Nat) (x : Fin (a + s) → K) : Prop :=
  ∀ j : Fin (a + s), j.val < a + m → x j = F.zero

theorem aut_preserves_subspace {a s : Nat} (φ : AlgAut (nilMatrix (K := K) a s)) :
    ∀ m, 1 ≤ m → m ≤ s → ∀ x, InSubspace a s m x → InSubspace a s m (φ.toFun x) := by
  intro m hm hms
  induction m with
  | zero => omega
  | succ m ih =>
    intro x hx
    have hbasis : ∀ k : Fin (a + s), a + m + 1 ≤ k.val →
        InSubspace a s (m + 1) (φ.toFun (stdBasis k)) := by
      intro k hk
      have hk1 : k.val - 1 < a + s := by omega
      have hsq_in : ∀ r : Fin (a + s), a + m ≤ r.val →
          InSubspace a s (m + 1) (φ.toFun (evoMul (nilMatrix a s) (stdBasis r) (stdBasis r))) := by
        intro r hr
        rw [φ.map_mul]
        intro j hj
        by_cases hm0 : m = 0
        · subst hm0
          exact evoMul_nilMatrix_le _ _ j (by omega)
        · have hm1 : 1 ≤ m := by omega
          have hr_in : InSubspace a s m (stdBasis (K := K) r) := by
            intro t ht
            have hne : t ≠ r := fun h => by subst h; omega
            simp [stdBasis, hne]
          have hφr : InSubspace a s m (φ.toFun (stdBasis r)) := ih hm1 (by omega) _ hr_in
          simp only [evoMul, nilMatrix]
          rw [finSum.congr (g := fun _ => F.zero)]
          · exact finSum.zero (a + s)
          · intro t
            by_cases hcond : a ≤ t.val ∧ t.val < j.val
            · rw [hφr t (by omega), Field.zero_mul, Field.mul_zero]
            · simp [hcond, Field.zero_mul]
      by_cases hlast : k.val = a + s - 1
      · have heq : stdBasis (K := K) k =
            evoMul (nilMatrix a s) (stdBasis ⟨k.val - 1, hk1⟩) (stdBasis ⟨k.val - 1, hk1⟩) := by
          funext j
          rw [evoMul_stdBasis_self]
          simp only [stdBasis, nilMatrix]
          by_cases hjk : j = k
          · subst hjk
            have hcond : a ≤ j.val - 1 ∧ j.val - 1 < j.val := by omega
            simp [hcond]
          · have hnot : ¬(a ≤ k.val - 1 ∧ k.val - 1 < j.val) := by
              intro h; exact hjk (Fin.ext (by omega))
            simp [hjk, hnot]
        rw [heq]
        exact hsq_in ⟨k.val - 1, hk1⟩ (by dsimp; omega)
      · have heq : stdBasis (K := K) k =
            vecAdd (evoMul (nilMatrix a s) (stdBasis ⟨k.val - 1, hk1⟩) (stdBasis ⟨k.val - 1, hk1⟩))
                   (vecSmul (F.neg F.one) (evoMul (nilMatrix a s) (stdBasis k) (stdBasis k))) := by
          funext j
          simp only [vecAdd, vecSmul]
          rw [evoMul_stdBasis_self, evoMul_stdBasis_self]
          simp only [stdBasis, nilMatrix]
          by_cases hjk : j = k
          · subst hjk
            have h1 : a ≤ j.val - 1 ∧ j.val - 1 < j.val := by omega
            have h2 : ¬(a ≤ j.val ∧ j.val < j.val) := by omega
            simp [h1, h2, Field.mul_zero, Field.add_zero]
          · by_cases hgt : k.val < j.val
            · have h1 : a ≤ k.val - 1 ∧ k.val - 1 < j.val := by omega
              have h2 : a ≤ k.val ∧ k.val < j.val := by omega
              simp [hjk, h1, h2, Field.mul_one, F.add_neg]
            · have h1 : ¬(a ≤ k.val - 1 ∧ k.val - 1 < j.val) := by
                intro h; exact hjk (Fin.ext (by omega))
              have h2 : ¬(a ≤ k.val ∧ k.val < j.val) := by omega
              simp [hjk, h1, h2, Field.mul_zero, F.zero_add]
        rw [heq, φ.map_add, φ.map_smul]
        intro j hj
        simp only [vecAdd, vecSmul]
        rw [hsq_in ⟨k.val - 1, hk1⟩ (by dsimp; omega) j hj,
            hsq_in k (by omega) j hj, Field.mul_zero, F.zero_add]
    intro j hj
    rw [φ.apply_eq_finSum]
    rw [finSum.congr (g := fun _ => F.zero)]
    · exact finSum.zero (a + s)
    · intro k
      by_cases hk : k.val < a + (m + 1)
      · rw [hx k hk, Field.zero_mul]
      · rw [hbasis k (by omega) j hj, Field.mul_zero]

/-- Key structural theorem: every entry of `φ.toMatrix` is pinned down for `s ≥ 4`. -/
theorem nilAut_structure {a s : Nat} (hs : 4 ≤ s) (φ : AlgAut (nilMatrix (K := K) a s)) :
    let P := φ.toMatrix
    (∀ (i j : Fin (a + s)), (i.val < a ∨ i.val = a + s - 1) → a ≤ j.val → j.val < a + s - 1 →
      P i j = F.zero) ∧
    (∀ (i j : Fin (a + s)), a < i.val → j.val < i.val → P i j = F.zero) ∧
    (∀ (i j : Fin (a + s)), a ≤ j.val → j.val < a + s - 1 → i ≠ j → P i j = F.zero) ∧
    (F.mul (P ⟨a, by omega⟩ ⟨a, by omega⟩) (P ⟨a, by omega⟩ ⟨a, by omega⟩) = F.one) ∧
    (∀ (i : Fin (a + s)), a < i.val → i.val < a + s → P i i = F.one) ∧
    (∀ (i j : Fin (a + s)), a < i.val → i ≠ j → P i j = F.zero) := by
  intro P
  have hAnn : ∀ (i j : Fin (a + s)), (i.val < a ∨ i.val = a + s - 1) →
      a ≤ j.val → j.val < a + s - 1 → P i j = F.zero := by
    intro i j hi hja hjs
    have he_ann : ∀ y, evoMul (nilMatrix (K := K) a s) (stdBasis i) y = vecZero := by
      intro y; funext k
      simp only [evoMul, nilMatrix, stdBasis, vecZero]
      rw [finSum.congr (g := fun _ => F.zero)]
      · exact finSum.zero (a + s)
      · intro r
        by_cases hri : r = i
        · subst hri
          have hnot : ¬(a ≤ r.val ∧ r.val < k.val) := by omega
          simp [hnot, Field.zero_mul]
        · simp [hri, Field.zero_mul, Field.mul_zero]
    have hφ_ann : ∀ y, evoMul (nilMatrix (K := K) a s) (φ.toFun (stdBasis i)) y = vecZero := by
      intro y
      have h1 := φ.map_mul (stdBasis i) (φ.invFun y)
      rw [φ.right_inv, he_ann, φ.map_zero] at h1
      exact h1.symm
    have hdiff := evoMul_nilMatrix_diff (φ.toFun (stdBasis i)) (stdBasis j) j.val hja (by omega)
    rw [hφ_ann (stdBasis j)] at hdiff
    simp only [vecZero, Field.sub_self, stdBasis, ite_true, Field.mul_one] at hdiff
    exact hdiff.symm
  have hTri : ∀ (i j : Fin (a + s)), a < i.val → j.val < i.val → P i j = F.zero := by
    intro i j hi hji
    have hm1 : 1 ≤ i.val - a := by omega
    have hms : i.val - a ≤ s := by omega
    have hin : InSubspace a s (i.val - a) (stdBasis (K := K) i) := by
      intro r hr
      have hne : r ≠ i := fun h => by subst h; omega
      simp [stdBasis, hne]
    exact aut_preserves_subspace φ (i.val - a) hm1 hms (stdBasis i) hin j (by omega)
  have hTriInv : ∀ (i j : Fin (a + s)), a < i.val → j.val < i.val →
      φ.symm.toMatrix i j = F.zero := by
    intro i j hi hji
    have hm1 : 1 ≤ i.val - a := by omega
    have hms : i.val - a ≤ s := by omega
    have hin : InSubspace a s (i.val - a) (stdBasis (K := K) i) := by
      intro r hr
      have hne : r ≠ i := fun h => by subst h; omega
      simp [stdBasis, hne]
    exact aut_preserves_subspace φ.symm (i.val - a) hm1 hms (stdBasis i) hin j (by omega)
  have hDiagNe : ∀ (j : Fin (a + s)), a ≤ j.val → P j j ≠ F.zero := by
    intro j hja hzero
    have h1 : φ.symm.toFun (φ.toFun (stdBasis j)) j = F.one := by
      change φ.invFun (φ.toFun (stdBasis j)) j = F.one
      rw [φ.left_inv]; simp [stdBasis]
    rw [φ.symm.apply_eq_finSum] at h1
    have h0 : finSum (fun r => F.mul (P j r) (φ.symm.toMatrix r j)) = F.zero := by
      rw [finSum.congr (g := fun _ => F.zero)]
      · exact finSum.zero (a + s)
      · intro r
        by_cases hrj : r = j
        · subst hrj; rw [hzero, Field.zero_mul]
        · by_cases hgt : j.val < r.val
          · rw [hTriInv r j (by omega) hgt, Field.mul_zero]
          · have hlt : r.val < j.val := by omega
            by_cases hja' : a < j.val
            · rw [hTri j r hja' hlt, Field.zero_mul]
            · have hAnnInv : φ.symm.toMatrix r j = F.zero := by
                have he_ann : ∀ y, evoMul (nilMatrix (K := K) a s) (stdBasis r) y = vecZero := by
                  intro y; funext k
                  simp only [evoMul, nilMatrix, stdBasis, vecZero]
                  rw [finSum.congr (g := fun _ => F.zero)]
                  · exact finSum.zero (a + s)
                  · intro t
                    by_cases htr : t = r
                    · subst htr
                      have hnot : ¬(a ≤ t.val ∧ t.val < k.val) := by omega
                      simp [hnot, Field.zero_mul]
                    · simp [htr, Field.zero_mul, Field.mul_zero]
                have hφ_ann : ∀ y, evoMul (nilMatrix (K := K) a s) (φ.symm.toFun (stdBasis r)) y = vecZero := by
                  intro y
                  have hm := φ.symm.map_mul (stdBasis r) (φ.symm.invFun y)
                  rw [φ.symm.right_inv, he_ann, φ.symm.map_zero] at hm
                  exact hm.symm
                have hdiff := evoMul_nilMatrix_diff (φ.symm.toFun (stdBasis r)) (stdBasis j) j.val hja (by omega)
                rw [hφ_ann (stdBasis j)] at hdiff
                simp only [vecZero, Field.sub_self, stdBasis, ite_true, Field.mul_one] at hdiff
                exact hdiff.symm
              rw [hAnnInv, Field.mul_zero]
    exact F.zero_ne_one (h0.symm.trans h1)
  have hOffDiag : ∀ (i j : Fin (a + s)), a ≤ j.val → j.val < a + s - 1 → i ≠ j →
      P i j = F.zero := by
    intro i j hja hjs hij
    have hmul : evoMul (nilMatrix (K := K) a s) (φ.toFun (stdBasis i)) (φ.toFun (stdBasis j)) = vecZero := by
      rw [← φ.map_mul, evoMul_stdBasis_ne _ hij, φ.map_zero]
    have hdiff := evoMul_nilMatrix_diff (φ.toFun (stdBasis i)) (φ.toFun (stdBasis j)) j.val hja (by omega)
    rw [hmul] at hdiff
    simp only [vecZero, Field.sub_self] at hdiff
    rcases Field.mul_eq_zero hdiff.symm with hpi | hpj
    · exact hpi
    · exact absurd hpj (hDiagNe j hja)
  have hSqCoord : ∀ (i k : Fin (a + s)), a ≤ i.val → i.val < a + s - 1 →
      (if i.val < k.val then F.mul (P i i) (P i i) else F.zero) =
      finSum (fun r => if i.val < r.val then P r k else F.zero) := by
    intro i k hia his
    have hm := congrFun (φ.map_mul (stdBasis i) (stdBasis i)) k
    rw [φ.apply_eq_finSum, evoMul_stdBasis_self] at hm
    have hLHS : finSum (fun r => F.mul (nilMatrix a s i r) (φ.toFun (stdBasis r) k)) =
        finSum (fun r => if i.val < r.val then P r k else F.zero) := by
      apply finSum.congr; intro r
      simp only [nilMatrix]
      by_cases hir : i.val < r.val
      · simp [hia, hir, F.one_mul]; rfl
      · simp [hir, Field.zero_mul]
    have hRHS : evoMul (nilMatrix a s) (φ.toFun (stdBasis i)) (φ.toFun (stdBasis i)) k =
        if i.val < k.val then F.mul (P i i) (P i i) else F.zero := by
      simp only [evoMul, nilMatrix]
      rw [finSum.single i]
      · by_cases hik : i.val < k.val
        · simp [hia, hik, F.one_mul]; rfl
        · simp [hik, Field.zero_mul]
      · intro r hri
        by_cases hcond : a ≤ r.val ∧ r.val < k.val
        · have hrs : r.val < a + s - 1 := by omega
          have hzero : P i r = F.zero := hOffDiag i r hcond.1 hrs (fun h => hri h.symm)
          change F.mul (if a ≤ r.val ∧ r.val < k.val then F.one else F.zero) (F.mul (P i r) (P i r)) = F.zero
          rw [hzero, Field.zero_mul, Field.mul_zero]
        · simp [hcond, Field.zero_mul]
    rw [hLHS, hRHS] at hm
    exact hm.symm
  have hSqDiag : ∀ (i k : Fin (a + s)), a ≤ i.val → i.val < k.val → k.val < a + s - 1 →
      F.mul (P i i) (P i i) = P k k := by
    intro i k hia hik hks
    have h := hSqCoord i k hia (by omega)
    simp only [hik, ite_true] at h
    rw [h, finSum.single k]
    · simp [hik]
    · intro r hrk
      by_cases hir : i.val < r.val
      · simp only [hir, ite_true]
        exact hOffDiag r k (by omega) hks hrk
      · simp [hir]
  have hPa1 : P ⟨a + 1, by omega⟩ ⟨a + 1, by omega⟩ = F.one := by
    have h1 := hSqDiag ⟨a, by omega⟩ ⟨a + 1, by omega⟩ (Nat.le_refl a) (by dsimp; omega) (by dsimp; omega)
    have h2 := hSqDiag ⟨a, by omega⟩ ⟨a + 2, by omega⟩ (Nat.le_refl a) (by dsimp; omega) (by dsimp; omega)
    have h3 := hSqDiag ⟨a + 1, by omega⟩ ⟨a + 2, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
    have hsq : F.mul (P ⟨a + 1, by omega⟩ ⟨a + 1, by omega⟩)
                     (P ⟨a + 1, by omega⟩ ⟨a + 1, by omega⟩) =
               P ⟨a + 1, by omega⟩ ⟨a + 1, by omega⟩ := by
      rw [h3, ← h2, h1]
    exact Field.eq_one_of_sq_eq_self (hDiagNe ⟨a + 1, by omega⟩ (by dsimp; omega)) hsq
  have hPa_sq : F.mul (P ⟨a, by omega⟩ ⟨a, by omega⟩) (P ⟨a, by omega⟩ ⟨a, by omega⟩) = F.one := by
    rw [hSqDiag ⟨a, by omega⟩ ⟨a + 1, by omega⟩ (Nat.le_refl a) (by dsimp; omega) (by dsimp; omega), hPa1]
  have hPk_one : ∀ (k : Fin (a + s)), a < k.val → k.val < a + s - 1 → P k k = F.one := by
    intro k hka hks
    rw [← hSqDiag ⟨a, by omega⟩ k (Nat.le_refl a) hka hks, hPa_sq]
  have hPlast : P ⟨a + s - 1, by omega⟩ ⟨a + s - 1, by omega⟩ = F.one := by
    have h := hSqCoord ⟨a + s - 2, by omega⟩ ⟨a + s - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    have hlt : a + s - 2 < a + s - 1 := by omega
    simp only [hlt, ite_true] at h
    rw [hPk_one ⟨a + s - 2, by omega⟩ (by dsimp; omega) (by dsimp; omega), F.one_mul] at h
    rw [finSum.single ⟨a + s - 1, by omega⟩] at h
    · simp only [hlt, ite_true] at h
      exact h.symm
    · intro r hr
      have hnot : ¬(a + s - 2 < r.val) := by
        intro hgt
        apply hr
        apply Fin.ext
        have hlt_r := r.isLt
        show r.val = a + s - 1
        omega
      simp [hnot]
  have hAllDiag : ∀ (i : Fin (a + s)), a < i.val → i.val < a + s → P i i = F.one := by
    intro i hia his
    by_cases hlast : i.val = a + s - 1
    · have hi : i = ⟨a + s - 1, by omega⟩ := Fin.ext hlast
      rw [hi]; exact hPlast
    · exact hPk_one i hia (by omega)
  have hLastCol : ∀ (k : Fin (a + s)), a < k.val → k.val < a + s - 1 →
      P k ⟨a + s - 1, by omega⟩ = F.zero := by
    intro k hka hks
    have hsum_eq : ∀ (i : Fin (a + s)), a ≤ i.val → i.val < a + s - 1 →
        finSum (fun r => if i.val < r.val then P r ⟨a + s - 1, by omega⟩ else F.zero) = F.one := by
      intro i hia his
      have h := hSqCoord i ⟨a + s - 1, by omega⟩ hia his
      have hlt : i.val < a + s - 1 := his
      simp only [hlt, ite_true] at h
      rw [← h]
      by_cases hi0 : i.val = a
      · have hi : i = ⟨a, by omega⟩ := Fin.ext hi0
        rw [hi]; exact hPa_sq
      · rw [hPk_one i (by omega) his, F.one_mul]
    have h1 := hsum_eq ⟨k.val - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    have h2 := hsum_eq k (by omega) hks
    have hdiff : finSum (fun r => if k.val - 1 < r.val then P r ⟨a + s - 1, by omega⟩ else F.zero) =
        F.add (finSum (fun r => if k.val < r.val then P r ⟨a + s - 1, by omega⟩ else F.zero))
              (P k ⟨a + s - 1, by omega⟩) := by
      have hpt : ∀ r : Fin (a + s),
          (if k.val - 1 < r.val then P r ⟨a + s - 1, by omega⟩ else F.zero) =
          F.add (if k.val < r.val then P r ⟨a + s - 1, by omega⟩ else F.zero)
                (if r = k then P r ⟨a + s - 1, by omega⟩ else F.zero) := by
        intro r
        by_cases hrk : r = k
        · subst hrk
          have h1' : r.val - 1 < r.val := by omega
          have h2' : ¬(r.val < r.val) := Nat.lt_irrefl _
          simp [h1', h2', F.zero_add]
        · have hne : r.val ≠ k.val := fun h => hrk (Fin.ext h)
          by_cases hgt : k.val < r.val
          · have h1' : k.val - 1 < r.val := by omega
            simp [hrk, hgt, h1', Field.add_zero]
          · have h1' : ¬(k.val - 1 < r.val) := by omega
            simp [hrk, hgt, h1', F.zero_add]
      rw [finSum.congr hpt, finSum.add]
      congr 1
      rw [finSum.single k]
      · simp
      · intro r hr; simp [hr]
    rw [h1, h2] at hdiff
    have hcancel : F.add F.one F.zero = F.add F.one (P k ⟨a + s - 1, by omega⟩) := by
      rw [Field.add_zero]; exact hdiff
    exact (Field.add_left_cancel hcancel).symm
  have hRowId : ∀ (i j : Fin (a + s)), a < i.val → i ≠ j → P i j = F.zero := by
    intro i j hia hij
    by_cases hlt : j.val < i.val
    · exact hTri i j hia hlt
    · by_cases hlast : j.val = a + s - 1
      · have hj : j = ⟨a + s - 1, by omega⟩ := Fin.ext hlast
        have his : i.val < a + s - 1 := by
          have : i.val ≠ a + s - 1 := fun h => hij (Fin.ext (h.trans hlast.symm))
          omega
        rw [hj]
        exact hLastCol i hia his
      · exact hOffDiag i j (by omega) (by omega) hij
  exact ⟨hAnn, hTri, hOffDiag, hPa_sq, hAllDiag, hRowId⟩

/-! ### Clean `finSum` Truncation Helpers for `Fin (a + s)` -/

theorem finSum_neg {m : Nat} (f : Fin m → K) :
    finSum (fun r : Fin m => F.neg (f r)) = F.neg (finSum f) := by
  induction m with
  | zero => simp [finSum, Field.neg_zero]
  | succ m ihm => simp only [finSum, ihm, Field.neg_add_distrib]

theorem finSum_trunc_ge (a : Nat) : ∀ (m : Nat) (f : Fin (a + m) → K),
    (∀ r : Fin (a + m), a ≤ r.val → f r = F.zero) →
    finSum f = finSum (fun r : Fin a => f ⟨r.val, by omega⟩)
  | 0, f, _ => finSum.congr (fun _ => rfl)
  | m + 1, f, hf => by
    have hlast : f ⟨a + m, Nat.lt_succ_self (a + m)⟩ = F.zero :=
      hf ⟨a + m, Nat.lt_succ_self (a + m)⟩ (Nat.le_add_right a m)
    change F.add (finSum (fun r : Fin (a + m) => f ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩))
                 (f ⟨a + m, Nat.lt_succ_self (a + m)⟩) = _
    rw [hlast, Field.add_zero]
    exact finSum_trunc_ge a m (fun r => f ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩)
      (fun r hr => hf ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩ hr)

theorem finSum_trunc_last (a : Nat) : ∀ (m : Nat) (hm : 1 ≤ m) (f : Fin (a + m) → K),
    (∀ r : Fin (a + m), a ≤ r.val → r.val ≠ a + m - 1 → f r = F.zero) →
    finSum f = F.add (finSum (fun r : Fin a => f ⟨r.val, by omega⟩))
                     (f ⟨a + m - 1, by omega⟩)
  | 0, hm, _, _ => by omega
  | m + 1, _, f, hf => by
    change F.add (finSum (fun r : Fin (a + m) => f ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩))
                 (f ⟨a + m, Nat.lt_succ_self (a + m)⟩) = _
    congr 1
    exact finSum_trunc_ge a m (fun r => f ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩)
      (fun r hr => hf ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩ hr (by
        show r.val ≠ a + (m + 1) - 1; have := r.isLt; omega))

theorem finSum_trunc_gt_a (a : Nat) : ∀ (m : Nat) (hm : 1 ≤ m) (f : Fin (a + m) → K),
    (∀ r : Fin (a + m), a < r.val → f r = F.zero) →
    finSum f = F.add (finSum (fun r : Fin a => f ⟨r.val, by omega⟩))
                     (f ⟨a, by omega⟩)
  | 0, hm, _, _ => by omega
  | 1, _, f, _ => by rfl
  | m + 2, _, f, hf => by
    have hlast : f ⟨a + (m + 1), Nat.lt_succ_self _⟩ = F.zero :=
      hf ⟨a + (m + 1), Nat.lt_succ_self _⟩ (by show a < a + (m + 1); omega)
    change F.add (finSum (fun r : Fin (a + (m + 1)) => f ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩))
                 (f ⟨a + (m + 1), Nat.lt_succ_self _⟩) = _
    rw [hlast, Field.add_zero]
    exact finSum_trunc_gt_a a (m + 1) (Nat.succ_pos m)
      (fun r => f ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩)
      (fun r hr => hf ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩ hr)

theorem finSum_trunc_mid (a : Nat) : ∀ (m : Nat) (hm : 2 ≤ m) (f : Fin (a + m) → K),
    (∀ r : Fin (a + m), a < r.val → r.val < a + m - 1 → f r = F.zero) →
    finSum f = F.add (F.add (finSum (fun r : Fin a => f ⟨r.val, by omega⟩))
                            (f ⟨a, by omega⟩))
                     (f ⟨a + m - 1, by omega⟩)
  | 0, hm, _, _ => by omega
  | 1, hm, _, _ => by omega
  | m + 2, _, f, hf => by
    change F.add (finSum (fun r : Fin (a + (m + 1)) => f ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩))
                 (f ⟨a + (m + 1), Nat.lt_succ_self _⟩) = _
    congr 1
    exact finSum_trunc_gt_a a (m + 1) (Nat.succ_pos m)
      (fun r => f ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩)
      (fun r hr => hf ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩ hr (by
        show r.val < a + (m + 2) - 1; have := r.isLt; omega))

/-! ### Explicit Bijection `AlgAut (nilMatrix a s) ≃ NilParam a K` -/

def nilMat {a s : Nat} (p : NilParam a K) : Fin (a + s) → Fin (a + s) → K :=
  let ⟨⟨t, _⟩, u, v, g, ψ⟩ := p
  fun i j =>
    if hi : i.val < a then
      if hj : j.val < a then g.mat ⟨i.val, hi⟩ ⟨j.val, hj⟩
      else if j.val = a + s - 1 then ψ ⟨i.val, hi⟩
      else F.zero
    else if i.val = a then
      if hj : j.val < a then u ⟨j.val, hj⟩
      else if j.val = a then t
      else if j.val = a + s - 1 then v
      else F.zero
    else
      if i = j then F.one else F.zero

def nilParamInv {a : Nat} (p : NilParam a K) : NilParam a K :=
  let ⟨⟨t, ht⟩, u, v, g, ψ⟩ := p
  let u' : Fin a → K := fun j =>
    F.neg (F.mul t (finSum (fun r : Fin a => F.mul (u r) (g.inv r j))))
  let ψ' : Fin a → K := fun i =>
    F.neg (finSum (fun r : Fin a => F.mul (g.inv i r) (ψ r)))
  let v' : K :=
    F.neg (F.mul t (F.add v (finSum (fun r : Fin a => F.mul (u r) (ψ' r)))))
  let gInv : GL a K := { mat := g.inv, inv := g.mat, mul_inv := g.inv_mul, inv_mul := g.mul_inv }
  (⟨t, ht⟩, u', v', gInv, ψ')

theorem nilMat_mul_inv {a s : Nat} (hs : 4 ≤ s) (p : NilParam a K) :
    matMul (nilMat (s := s) p) (nilMat (s := s) (nilParamInv p)) = matId (a + s) := by
  rcases p with ⟨⟨t, ht⟩, u, v, g, ψ⟩
  let u' : Fin a → K := fun j =>
    F.neg (F.mul t (finSum (fun r : Fin a => F.mul (u r) (g.inv r j))))
  let ψ' : Fin a → K := fun i =>
    F.neg (finSum (fun r : Fin a => F.mul (g.inv i r) (ψ r)))
  let v' : K :=
    F.neg (F.mul t (F.add v (finSum (fun r : Fin a => F.mul (u r) (ψ' r)))))
  let M := nilMat (s := s) (⟨t, ht⟩, u, v, g, ψ)
  let N := nilMat (s := s) (nilParamInv (⟨t, ht⟩, u, v, g, ψ))
  funext i j
  simp only [matMul, matId]
  change finSum (fun r => F.mul (M i r) (N r j)) = if i = j then F.one else F.zero
  by_cases hi : i.val < a
  · by_cases hj : j.val < a
    · rw [finSum_trunc_ge a s _ (fun r hra => by
        have hnotr : ¬(r.val < a) := by omega
        by_cases hrl : r.val = a + s - 1
        · have hrne : r.val ≠ a := by omega
          have hrj : r ≠ j := fun h => by subst h; omega
          have hnr : N r j = F.zero := by simp [N, nilMat, nilParamInv, hnotr, hrne, hrj]
          rw [hnr, Field.mul_zero]
        · have hmr : M i r = F.zero := by simp [M, nilMat, hi, hnotr, hrl]
          rw [hmr, Field.zero_mul])]
      have hsum : finSum (fun r : Fin a => F.mul (M i ⟨r.val, by omega⟩) (N ⟨r.val, by omega⟩ j)) =
          matMul g.mat g.inv ⟨i.val, hi⟩ ⟨j.val, hj⟩ := by
        apply finSum.congr; intro r
        simp [M, N, nilMat, nilParamInv, hi, hj, r.isLt]
      rw [hsum, g.mul_inv]
      simp only [matId]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : (⟨i.val, hi⟩ : Fin a) ≠ ⟨j.val, hj⟩ :=
          fun h => hij (Fin.ext (congrArg (fun x : Fin a => x.val) h))
        simp [hij, hne]
    · have hij : i ≠ j := fun h => by subst h; omega
      simp only [hij, ite_false]
      by_cases hjlast : j.val = a + s - 1
      · rw [finSum_trunc_last a s (by omega) _ (fun r hra hrl => by
          have hnotr : ¬(r.val < a) := by omega
          have hmr : M i r = F.zero := by simp [M, nilMat, hi, hnotr, hrl]
          rw [hmr, Field.zero_mul])]
        have hlast_term : F.mul (M i ⟨a + s - 1, by omega⟩) (N ⟨a + s - 1, by omega⟩ j) = ψ ⟨i.val, hi⟩ := by
          have hnot : ¬(a + s - 1 < a) := by omega
          have hnea : a + s - 1 ≠ a := by omega
          have hjeq : (⟨a + s - 1, by omega⟩ : Fin (a + s)) = j := Fin.ext hjlast.symm
          have hm1 : M i ⟨a + s - 1, by omega⟩ = ψ ⟨i.val, hi⟩ := by simp [M, nilMat, hi, hnot]
          have hn1 : N ⟨a + s - 1, by omega⟩ j = F.one := by
            have hjnea : j.val ≠ a := by omega
            rw [hjeq]; simp [N, nilMat, nilParamInv, hj, hjnea]
          rw [hm1, hn1, Field.mul_one]
        have hfirst : finSum (fun r : Fin a => F.mul (M i ⟨r.val, by omega⟩) (N ⟨r.val, by omega⟩ j)) =
            F.neg (ψ ⟨i.val, hi⟩) := by
          have h1 : finSum (fun r : Fin a => F.mul (M i ⟨r.val, by omega⟩) (N ⟨r.val, by omega⟩ j)) =
              finSum (fun r : Fin a => F.mul (g.mat ⟨i.val, hi⟩ r) (ψ' r)) := by
            apply finSum.congr; intro r
            have hmr : M i ⟨r.val, by omega⟩ = g.mat ⟨i.val, hi⟩ r := by simp [M, nilMat, hi, r.isLt]
            have hnr : N ⟨r.val, by omega⟩ j = ψ' r := by
              have hnotl : ¬(a + s - 1 < a) := by omega
              simp only [N, nilMat, nilParamInv, ψ', r.isLt, dite_true, hjlast, hnotl, dite_false, ite_true]
            rw [hmr, hnr]
          rw [h1]
          have h2 : finSum (fun r : Fin a => F.mul (g.mat ⟨i.val, hi⟩ r) (ψ' r)) =
              F.neg (finSum (fun r : Fin a => F.mul (g.mat ⟨i.val, hi⟩ r)
                (finSum (fun k : Fin a => F.mul (g.inv r k) (ψ k))))) := by
            rw [← finSum_neg]
            apply finSum.congr; intro r
            simp only [ψ', Field.mul_neg]
          rw [h2]; congr 1
          have h3 : finSum (fun r : Fin a => F.mul (g.mat ⟨i.val, hi⟩ r)
                (finSum (fun k : Fin a => F.mul (g.inv r k) (ψ k)))) =
              finSum (fun k : Fin a => F.mul (matMul g.mat g.inv ⟨i.val, hi⟩ k) (ψ k)) := by
            have hp : finSum (fun r : Fin a => F.mul (g.mat ⟨i.val, hi⟩ r)
                  (finSum (fun k : Fin a => F.mul (g.inv r k) (ψ k)))) =
                finSum (fun r : Fin a => finSum (fun k : Fin a =>
                  F.mul (F.mul (g.mat ⟨i.val, hi⟩ r) (g.inv r k)) (ψ k))) := by
              apply finSum.congr; intro r
              rw [← finSum.mul_left]
              apply finSum.congr; intro k
              exact (F.mul_assoc _ _ _).symm
            rw [hp, finSum.swap]
            apply finSum.congr; intro k
            rw [finSum.mul_right]; rfl
          rw [h3, g.mul_inv, finSum.single ⟨i.val, hi⟩]
          · simp [matId, F.one_mul]
          · intro k hk
            have hne : (⟨i.val, hi⟩ : Fin a) ≠ k := fun h => hk h.symm
            simp [matId, hne, Field.zero_mul]
        rw [hfirst, hlast_term, Field.neg_add]
      · rw [finSum.congr (g := fun _ => F.zero)]
        · exact finSum.zero (a + s)
        · intro r
          by_cases hr : r.val < a
          · have hnr : N r j = F.zero := by simp [N, nilMat, nilParamInv, hr, hj, hjlast]
            rw [hnr, Field.mul_zero]
          · by_cases hrl : r.val = a + s - 1
            · have hrne : r.val ≠ a := by omega
              have hrj : r ≠ j := fun h => by subst h; omega
              have hnr : N r j = F.zero := by simp [N, nilMat, nilParamInv, hr, hrne, hrj]
              rw [hnr, Field.mul_zero]
            · have hmr : M i r = F.zero := by simp [M, nilMat, hi, hr, hrl]
              rw [hmr, Field.zero_mul]
  · by_cases hia : i.val = a
    · by_cases hj : j.val < a
      · have hij : i ≠ j := fun h => by subst h; omega
        simp only [hij, ite_false]
        rw [finSum_trunc_gt_a a s (by omega) _ (fun r hra => by
          have hnotr : ¬(r.val < a) := by omega
          have hrne : r.val ≠ a := by omega
          have hrj : r ≠ j := fun h => by subst h; omega
          have hnr : N r j = F.zero := by simp [N, nilMat, nilParamInv, hnotr, hrne, hrj]
          rw [hnr, Field.mul_zero])]
        have hfirst : finSum (fun r : Fin a => F.mul (M i ⟨r.val, by omega⟩) (N ⟨r.val, by omega⟩ j)) =
            finSum (fun r : Fin a => F.mul (u r) (g.inv r ⟨j.val, hj⟩)) := by
          apply finSum.congr; intro r
          simp [M, N, nilMat, nilParamInv, hi, hia, r.isLt, hj]
        have hsec : F.mul (M i ⟨a, by omega⟩) (N ⟨a, by omega⟩ j) = F.mul t (u' ⟨j.val, hj⟩) := by
          have hnota : ¬(a < a) := Nat.lt_irrefl a
          simp [M, N, nilMat, nilParamInv, u', hi, hia, hnota, hj]
        rw [hfirst, hsec]
        simp only [u', Field.mul_neg, ← F.mul_assoc, ht, F.one_mul, F.add_neg]
      · by_cases hja : j.val = a
        · have hij : i = j := Fin.ext (hia.trans hja.symm)
          subst hij
          simp only [ite_true]
          rw [finSum.single i]
          · simp [M, N, nilMat, nilParamInv, hi, hia, ht]
          · intro r hri
            by_cases hr : r.val < a
            · have hne : i.val ≠ a + s - 1 := by omega
              have hnr : N r i = F.zero := by simp [N, nilMat, nilParamInv, hr, hi, hne]
              rw [hnr, Field.mul_zero]
            · have hrne : r.val ≠ a := fun h => hri (Fin.ext (h.trans hia.symm))
              have hnr : N r i = F.zero := by simp [N, nilMat, nilParamInv, hr, hrne, hri]
              rw [hnr, Field.mul_zero]
        · have hij : i ≠ j := fun h => hja (by have := congrArg Fin.val h; omega)
          simp only [hij, ite_false]
          by_cases hjlast : j.val = a + s - 1
          · rw [finSum_trunc_mid a s (by omega) _ (fun r hra hrs => by
              have hnotr : ¬(r.val < a) := by omega
              have hrne : r.val ≠ a := by omega
              have hrj : r ≠ j := fun h => by subst h; omega
              have hnr : N r j = F.zero := by simp [N, nilMat, nilParamInv, hnotr, hrne, hrj]
              rw [hnr, Field.mul_zero])]
            have hfirst : finSum (fun r : Fin a => F.mul (M i ⟨r.val, by omega⟩) (N ⟨r.val, by omega⟩ j)) =
                finSum (fun r : Fin a => F.mul (u r) (ψ' r)) := by
              apply finSum.congr; intro r
              have hmr : M i ⟨r.val, by omega⟩ = u r := by simp [M, nilMat, hi, hia, r.isLt]
              have hnr : N ⟨r.val, by omega⟩ j = ψ' r := by
                have hnotl : ¬(a + s - 1 < a) := by omega
                simp only [N, nilMat, nilParamInv, ψ', r.isLt, dite_true, hjlast, hnotl, dite_false, ite_true]
              rw [hmr, hnr]
            have hsec : F.mul (M i ⟨a, by omega⟩) (N ⟨a, by omega⟩ j) = F.mul t v' := by
              have hnota : ¬(a < a) := Nat.lt_irrefl a
              have hnotl : ¬(a + s - 1 < a) := by omega
              have hneal : a + s - 1 ≠ a := by omega
              have hm1 : M i ⟨a, by omega⟩ = t := by simp [M, nilMat, hi, hia, hnota]
              have hn1 : N ⟨a, by omega⟩ j = v' := by
                simp only [N, nilMat, nilParamInv, v', ψ', hnota, dite_false, ite_true, hjlast, hnotl, hneal, ite_false]
              rw [hm1, hn1]
            have hthird : F.mul (M i ⟨a + s - 1, by omega⟩) (N ⟨a + s - 1, by omega⟩ j) = v := by
              have hnot : ¬(a + s - 1 < a) := by omega
              have hnea : a + s - 1 ≠ a := by omega
              have hjeq : (⟨a + s - 1, by omega⟩ : Fin (a + s)) = j := Fin.ext hjlast.symm
              have hm1 : M i ⟨a + s - 1, by omega⟩ = v := by simp [M, nilMat, hi, hia, hnot, hnea]
              have hn1 : N ⟨a + s - 1, by omega⟩ j = F.one := by
                have hjnea : j.val ≠ a := by omega
                rw [hjeq]; simp [N, nilMat, nilParamInv, hj, hjnea]
              rw [hm1, hn1, Field.mul_one]
            rw [hfirst, hsec, hthird]
            simp only [v', Field.mul_neg, ← F.mul_assoc, ht, F.one_mul, Field.neg_add_distrib]
            rw [F.add_comm (F.neg v), ← F.add_assoc, F.add_neg, F.zero_add, Field.neg_add]
          · rw [finSum.congr (g := fun _ => F.zero)]
            · exact finSum.zero (a + s)
            · intro r
              by_cases hr : r.val < a
              · have hnr : N r j = F.zero := by simp [N, nilMat, nilParamInv, hr, hj, hjlast]
                rw [hnr, Field.mul_zero]
              · by_cases hra : r.val = a
                · have hnr : N r j = F.zero := by simp [N, nilMat, nilParamInv, hr, hra, hj, hja, hjlast]
                  rw [hnr, Field.mul_zero]
                · by_cases hrl : r.val = a + s - 1
                  · have hrj : r ≠ j := fun h => by subst h; omega
                    have hnr : N r j = F.zero := by simp [N, nilMat, nilParamInv, hr, hra, hrj]
                    rw [hnr, Field.mul_zero]
                  · have hmr : M i r = F.zero := by simp [M, nilMat, hi, hia, hr, hra, hrl]
                    rw [hmr, Field.zero_mul]
    · rw [finSum.single i]
      · have hmi : M i i = F.one := by simp [M, nilMat, hi, hia]
        rw [hmi, F.one_mul]
        simp [N, nilMat, nilParamInv, hi, hia]
      · intro r hri
        have hmr : M i r = F.zero := by
          have hir : i ≠ r := fun h => hri h.symm
          simp [M, nilMat, hi, hia, hir]
        rw [hmr, Field.zero_mul]

theorem nilParamInv_inv {a : Nat} (p : NilParam a K) :
    nilParamInv (nilParamInv p) = p := by
  rcases p with ⟨⟨t, ht⟩, u, v, g, ψ⟩
  simp only [nilParamInv]
  apply Prod.ext; · rfl
  apply Prod.ext
  · -- `u'' = u`
    funext j
    have h1 : finSum (fun r : Fin a => F.mul (F.neg (F.mul t (finSum (fun k : Fin a => F.mul (u k) (g.inv k r))))) (g.mat r j)) =
        F.neg (F.mul t (u j)) := by
      have h2 : finSum (fun r : Fin a => F.mul (F.neg (F.mul t (finSum (fun k : Fin a => F.mul (u k) (g.inv k r))))) (g.mat r j)) =
          F.neg (F.mul t (finSum (fun r : Fin a => F.mul (finSum (fun k : Fin a => F.mul (u k) (g.inv k r))) (g.mat r j)))) := by
        rw [← finSum.mul_left, ← finSum_neg]
        apply finSum.congr; intro r
        rw [Field.neg_mul, F.mul_assoc]
      rw [h2]; congr 2
      have hp : finSum (fun r : Fin a => F.mul (finSum (fun k : Fin a => F.mul (u k) (g.inv k r))) (g.mat r j)) =
          finSum (fun k : Fin a => F.mul (u k) (matMul g.inv g.mat k j)) := by
        have hp' : finSum (fun r : Fin a => F.mul (finSum (fun k : Fin a => F.mul (u k) (g.inv k r))) (g.mat r j)) =
            finSum (fun r : Fin a => finSum (fun k : Fin a => F.mul (u k) (F.mul (g.inv k r) (g.mat r j)))) := by
          apply finSum.congr; intro r
          rw [← finSum.mul_right]
          apply finSum.congr; intro k
          exact F.mul_assoc _ _ _
        rw [hp', finSum.swap]
        apply finSum.congr; intro k
        rw [finSum.mul_left]; rfl
      rw [hp, g.inv_mul, finSum.single j]
      · simp [matId, Field.mul_one]
      · intro k hk; simp [matId, hk, Field.mul_zero]
    dsimp only
    rw [h1, Field.mul_neg, ← F.mul_assoc, ht, F.one_mul, Field.neg_neg]
  apply Prod.ext
  · -- `v'' = v`
    dsimp only
    have hψ'' : (fun i : Fin a => F.neg (finSum (fun r : Fin a =>
        F.mul (g.mat i r) (F.neg (finSum (fun k : Fin a => F.mul (g.inv r k) (ψ k))))))) = ψ := by
      funext i
      have h1 : finSum (fun r : Fin a => F.mul (g.mat i r) (F.neg (finSum (fun k : Fin a => F.mul (g.inv r k) (ψ k))))) =
          F.neg (ψ i) := by
        have h2 : finSum (fun r : Fin a => F.mul (g.mat i r) (F.neg (finSum (fun k : Fin a => F.mul (g.inv r k) (ψ k))))) =
            finSum (fun r : Fin a => F.neg (F.mul (g.mat i r) (finSum (fun k : Fin a => F.mul (g.inv r k) (ψ k))))) := by
          apply finSum.congr; intro r; exact Field.mul_neg _ _
        rw [h2, finSum_neg]; congr 1
        have hp : finSum (fun r : Fin a => F.mul (g.mat i r) (finSum (fun k : Fin a => F.mul (g.inv r k) (ψ k)))) =
            finSum (fun k : Fin a => F.mul (matMul g.mat g.inv i k) (ψ k)) := by
          have hp' : finSum (fun r : Fin a => F.mul (g.mat i r) (finSum (fun k : Fin a => F.mul (g.inv r k) (ψ k)))) =
              finSum (fun r : Fin a => finSum (fun k : Fin a => F.mul (F.mul (g.mat i r) (g.inv r k)) (ψ k))) := by
            apply finSum.congr; intro r
            rw [← finSum.mul_left]
            apply finSum.congr; intro k
            exact (F.mul_assoc _ _ _).symm
          rw [hp', finSum.swap]
          apply finSum.congr; intro k
          rw [finSum.mul_right]; rfl
        rw [hp, g.mul_inv, finSum.single i]
        · simp [matId, F.one_mul]
        · intro k hk
          have hne : i ≠ k := fun h => hk h.symm
          simp [matId, hne, Field.zero_mul]
      rw [h1, Field.neg_neg]
    have hdot : finSum (fun r : Fin a => F.mul (F.neg (F.mul t (finSum (fun k : Fin a => F.mul (u k) (g.inv k r))))) (ψ r)) =
        F.mul t (finSum (fun k : Fin a => F.mul (u k) (F.neg (finSum (fun r : Fin a => F.mul (g.inv k r) (ψ r)))))) := by
      have h1 : finSum (fun r : Fin a => F.mul (F.neg (F.mul t (finSum (fun k : Fin a => F.mul (u k) (g.inv k r))))) (ψ r)) =
          F.neg (F.mul t (finSum (fun r : Fin a => F.mul (finSum (fun k : Fin a => F.mul (u k) (g.inv k r))) (ψ r)))) := by
        rw [← finSum.mul_left, ← finSum_neg]
        apply finSum.congr; intro r
        rw [Field.neg_mul, F.mul_assoc]
      rw [h1]
      have hp : finSum (fun r : Fin a => F.mul (finSum (fun k : Fin a => F.mul (u k) (g.inv k r))) (ψ r)) =
          finSum (fun k : Fin a => F.mul (u k) (finSum (fun r : Fin a => F.mul (g.inv k r) (ψ r)))) := by
        have hp' : finSum (fun r : Fin a => F.mul (finSum (fun k : Fin a => F.mul (u k) (g.inv k r))) (ψ r)) =
            finSum (fun r : Fin a => finSum (fun k : Fin a => F.mul (u k) (F.mul (g.inv k r) (ψ r)))) := by
          apply finSum.congr; intro r
          rw [← finSum.mul_right]
          apply finSum.congr; intro k
          exact F.mul_assoc _ _ _
        rw [hp', finSum.swap]
        apply finSum.congr; intro k
        rw [finSum.mul_left]
      rw [hp, ← Field.mul_neg, ← finSum_neg]
      congr 1; apply finSum.congr; intro k
      exact (Field.mul_neg _ _).symm
    have hinner : finSum (fun r : Fin a => F.mul (F.neg (F.mul t (finSum (fun k : Fin a => F.mul (u k) (g.inv k r)))))
        (F.neg (finSum (fun k : Fin a => F.mul (g.mat r k) (F.neg (finSum (fun r_1 : Fin a => F.mul (g.inv k r_1) (ψ r_1)))))))) =
        F.mul t (finSum (fun k : Fin a => F.mul (u k) (F.neg (finSum (fun r : Fin a => F.mul (g.inv k r) (ψ r)))))) := by
      have harg : finSum (fun r : Fin a => F.mul (F.neg (F.mul t (finSum (fun k : Fin a => F.mul (u k) (g.inv k r)))))
          (F.neg (finSum (fun k : Fin a => F.mul (g.mat r k) (F.neg (finSum (fun r_1 : Fin a => F.mul (g.inv k r_1) (ψ r_1)))))))) =
          finSum (fun r : Fin a => F.mul (F.neg (F.mul t (finSum (fun k : Fin a => F.mul (u k) (g.inv k r))))) (ψ r)) := by
        apply finSum.congr; intro r
        exact congrArg (F.mul _) (congrFun hψ'' r)
      rw [harg, hdot]
    rw [hinner, F.left_distrib t v, Field.neg_add_distrib, F.add_assoc, Field.neg_add,
        Field.add_zero, Field.mul_neg, ← F.mul_assoc, ht, F.one_mul, Field.neg_neg]
  apply Prod.ext; · rfl
  · -- `ψ'' = ψ`
    funext i
    dsimp only
    have h1 : finSum (fun r : Fin a => F.mul (g.mat i r) (F.neg (finSum (fun k : Fin a => F.mul (g.inv r k) (ψ k))))) =
        F.neg (ψ i) := by
      have h2 : finSum (fun r : Fin a => F.mul (g.mat i r) (F.neg (finSum (fun k : Fin a => F.mul (g.inv r k) (ψ k))))) =
          finSum (fun r : Fin a => F.neg (F.mul (g.mat i r) (finSum (fun k : Fin a => F.mul (g.inv r k) (ψ k))))) := by
        apply finSum.congr; intro r; exact Field.mul_neg _ _
      rw [h2, finSum_neg]; congr 1
      have hp : finSum (fun r : Fin a => F.mul (g.mat i r) (finSum (fun k : Fin a => F.mul (g.inv r k) (ψ k)))) =
          finSum (fun k : Fin a => F.mul (matMul g.mat g.inv i k) (ψ k)) := by
        have hp' : finSum (fun r : Fin a => F.mul (g.mat i r) (finSum (fun k : Fin a => F.mul (g.inv r k) (ψ k)))) =
            finSum (fun r : Fin a => finSum (fun k : Fin a => F.mul (F.mul (g.mat i r) (g.inv r k)) (ψ k))) := by
          apply finSum.congr; intro r
          rw [← finSum.mul_left]
          apply finSum.congr; intro k
          exact (F.mul_assoc _ _ _).symm
        rw [hp', finSum.swap]
        apply finSum.congr; intro k
        rw [finSum.mul_right]; rfl
      rw [hp, g.mul_inv, finSum.single i]
      · simp [matId, F.one_mul]
      · intro k hk
        have hne : i ≠ k := fun h => hk h.symm
        simp [matId, hne, Field.zero_mul]
    rw [h1, Field.neg_neg]

def nilAutFromParam {a s : Nat} (hs : 4 ≤ s) (p : NilParam a K) :
    AlgAut (nilMatrix (K := K) a s) :=
  let ⟨⟨t, ht⟩, u, v, g, ψ⟩ := p
  let p' : NilParam a K := (⟨t, ht⟩, u, v, g, ψ)
  let M := nilMat (s := s) p'
  let N := nilMat (s := s) (nilParamInv p')
  have hMN : matMul M N = matId (a + s) := nilMat_mul_inv hs p'
  have hNM : matMul N M = matId (a + s) := by
    have h := nilMat_mul_inv (s := s) hs (nilParamInv p')
    rw [nilParamInv_inv] at h
    exact h
  let toF : (Fin (a + s) → K) → (Fin (a + s) → K) := fun x j => finSum (fun i => F.mul (x i) (M i j))
  let invF : (Fin (a + s) → K) → (Fin (a + s) → K) := fun y j => finSum (fun i => F.mul (y i) (N i j))
  { toFun := toF
    invFun := invF
    left_inv := fun x => by
      funext j
      simp only [invF, toF]
      have hpush : finSum (fun r => F.mul (finSum (fun i => F.mul (x i) (M i r))) (N r j)) =
          finSum (fun i => F.mul (x i) (matMul M N i j)) := by
        have hp : finSum (fun r => F.mul (finSum (fun i => F.mul (x i) (M i r))) (N r j)) =
            finSum (fun r => finSum (fun i => F.mul (x i) (F.mul (M i r) (N r j)))) := by
          apply finSum.congr; intro r
          rw [← finSum.mul_right]
          apply finSum.congr; intro i
          exact F.mul_assoc _ _ _
        rw [hp, finSum.swap]
        apply finSum.congr; intro i
        rw [finSum.mul_left]; rfl
      rw [hpush, hMN, finSum.single j]
      · simp [matId, Field.mul_one]
      · intro i hi; simp [matId, hi, Field.mul_zero]
    right_inv := fun y => by
      funext j
      simp only [toF, invF]
      have hpush : finSum (fun r => F.mul (finSum (fun i => F.mul (y i) (N i r))) (M r j)) =
          finSum (fun i => F.mul (y i) (matMul N M i j)) := by
        have hp : finSum (fun r => F.mul (finSum (fun i => F.mul (y i) (N i r))) (M r j)) =
            finSum (fun r => finSum (fun i => F.mul (y i) (F.mul (N i r) (M r j)))) := by
          apply finSum.congr; intro r
          rw [← finSum.mul_right]
          apply finSum.congr; intro i
          exact F.mul_assoc _ _ _
        rw [hp, finSum.swap]
        apply finSum.congr; intro i
        rw [finSum.mul_left]; rfl
      rw [hpush, hNM, finSum.single j]
      · simp [matId, Field.mul_one]
      · intro i hi; simp [matId, hi, Field.mul_zero]
    map_add := fun x y => by
      funext j
      simp only [toF, vecAdd]
      rw [← finSum.add]
      apply finSum.congr; intro i
      exact Field.right_distrib _ _ _
    map_smul := fun c x => by
      funext j
      simp only [toF, vecSmul]
      rw [← finSum.mul_left]
      apply finSum.congr; intro i
      exact F.mul_assoc _ _ _
    map_mul := fun x y => by
      funext k
      have hLHS : toF (evoMul (nilMatrix a s) x y) k = evoMul (nilMatrix a s) x y k := by
        simp only [toF]
        by_cases hka : k.val ≤ a
        · rw [evoMul_nilMatrix_le x y k hka]
          rw [finSum.congr (g := fun _ => F.zero)]
          · exact finSum.zero (a + s)
          · intro i
            by_cases hia : i.val ≤ a
            · rw [evoMul_nilMatrix_le x y i hia, Field.zero_mul]
            · have hmi : M i k = F.zero := by
                have hi1 : ¬(i.val < a) := by omega
                have hi2 : i.val ≠ a := by omega
                have hik : i ≠ k := fun h => by subst h; omega
                simp [M, p', nilMat, hi1, hi2, hik]
              rw [hmi, Field.mul_zero]
        · rw [finSum.single k]
          · have hmk : M k k = F.one := by
              have hk1 : ¬(k.val < a) := by omega
              have hk2 : k.val ≠ a := by omega
              simp [M, p', nilMat, hk1, hk2]
            rw [hmk, Field.mul_one]
          · intro i hik
            by_cases hia : i.val ≤ a
            · rw [evoMul_nilMatrix_le x y i hia, Field.zero_mul]
            · have hmi : M i k = F.zero := by
                have hi1 : ¬(i.val < a) := by omega
                have hi2 : i.val ≠ a := by omega
                simp [M, p', nilMat, hi1, hi2, hik]
              rw [hmi, Field.mul_zero]
      have hRHS : evoMul (nilMatrix a s) (toF x) (toF y) k = evoMul (nilMatrix a s) x y k := by
        simp only [evoMul, nilMatrix]
        apply finSum.congr; intro r
        by_cases hcond : a ≤ r.val ∧ r.val < k.val
        · simp only [hcond.1, hcond.2, and_self, ite_true, F.one_mul]
          have hrs : r.val < a + s - 1 := by omega
          have htoF_r : ∀ z : Fin (a + s) → K,
              toF z r = if r.val = a then F.mul (z r) t else z r := by
            intro z
            simp only [toF]
            rw [finSum.single r]
            · by_cases hra : r.val = a
              · have hr1 : ¬(r.val < a) := by omega
                simp [M, p', nilMat, hr1, hra]
              · have hr1 : ¬(r.val < a) := by omega
                simp [M, p', nilMat, hr1, hra, Field.mul_one]
            · intro i hir
              have hmi : M i r = F.zero := by
                have hr1 : ¬(r.val < a) := by omega
                have hrl : r.val ≠ a + s - 1 := by omega
                by_cases hi1 : i.val < a
                · simp [M, p', nilMat, hi1, hr1, hrl]
                · by_cases hi2 : i.val = a
                  · have hra : r.val ≠ a := fun h => hir (Fin.ext (hi2.trans h.symm))
                    simp [M, p', nilMat, hi1, hi2, hr1, hra, hrl]
                  · simp [M, p', nilMat, hi1, hi2, hir]
              rw [hmi, Field.mul_zero]
          rw [htoF_r x, htoF_r y]
          by_cases hra : r.val = a
          · simp only [hra, ite_true]
            calc F.mul (F.mul (x r) t) (F.mul (y r) t)
                = F.mul (F.mul (x r) (y r)) (F.mul t t) := by
                    rw [F.mul_assoc, ← F.mul_assoc t (y r) t, F.mul_comm t (y r),
                        F.mul_assoc (y r) t t, ← F.mul_assoc]
              _ = F.mul (x r) (y r) := by rw [ht, Field.mul_one]
          · simp [hra]
        · simp [hcond, Field.zero_mul]
      rw [hLHS, hRHS] }

def nilAutEquiv {a s : Nat} (hs : 4 ≤ s) :
    Equiv (AlgAut (nilMatrix (K := K) a s)) (NilParam a K) where
  toFun φ :=
    let hφ := nilAut_structure hs φ
    let hφi := nilAut_structure hs φ.symm
    let P := φ.toMatrix
    let Q := φ.symm.toMatrix
    let t : Mu2 K := ⟨P ⟨a, by omega⟩ ⟨a, by omega⟩, hφ.2.2.2.1⟩
    let u : Fin a → K := fun j => P ⟨a, by omega⟩ ⟨j.val, by omega⟩
    let v : K := P ⟨a, by omega⟩ ⟨a + s - 1, by omega⟩
    let ψ : Fin a → K := fun i => P ⟨i.val, by omega⟩ ⟨a + s - 1, by omega⟩
    let g : GL a K := {
      mat := fun i j => P ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
      inv := fun i j => Q ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
      mul_inv := by
        funext i j
        have hi' : i.val < a + s := by omega
        have hj' : j.val < a + s := by omega
        have h1 : φ.symm.toFun (φ.toFun (stdBasis ⟨i.val, hi'⟩)) ⟨j.val, hj'⟩ =
            stdBasis ⟨i.val, hi'⟩ ⟨j.val, hj'⟩ := by
          change φ.invFun (φ.toFun (stdBasis ⟨i.val, hi'⟩)) ⟨j.val, hj'⟩ = _
          rw [φ.left_inv]
        rw [φ.symm.apply_eq_finSum] at h1
        have hzero : ∀ r : Fin (a + s), a ≤ r.val →
            F.mul (φ.toFun (stdBasis ⟨i.val, hi'⟩) r) (φ.symm.toFun (stdBasis r) ⟨j.val, hj'⟩) = F.zero := by
          intro r hra
          by_cases hrl : r.val = a + s - 1
          · change F.mul (P ⟨i.val, hi'⟩ r) (Q r ⟨j.val, hj'⟩) = F.zero
            have hq0 : Q r ⟨j.val, hj'⟩ = F.zero := hφi.2.1 r ⟨j.val, hj'⟩ (by omega) (by show j.val < r.val; omega)
            rw [hq0, Field.mul_zero]
          · change F.mul (P ⟨i.val, hi'⟩ r) (Q r ⟨j.val, hj'⟩) = F.zero
            have hp0 : P ⟨i.val, hi'⟩ r = F.zero := hφ.1 ⟨i.val, hi'⟩ r (Or.inl (by show i.val < a; exact i.isLt)) hra (by omega)
            rw [hp0, Field.zero_mul]
        rw [finSum_trunc_ge a s _ hzero] at h1
        simp only [matMul, matId]
        change finSum (fun r : Fin a => F.mul (φ.toFun (stdBasis ⟨i.val, hi'⟩) ⟨r.val, by omega⟩)
          (φ.symm.toFun (stdBasis ⟨r.val, by omega⟩) ⟨j.val, hj'⟩)) = _
        rw [h1]
        simp only [stdBasis]
        by_cases hij : i = j
        · subst hij; simp
        · have hne : (⟨j.val, hj'⟩ : Fin (a + s)) ≠ ⟨i.val, hi'⟩ :=
            fun h => hij (Fin.ext (show i.val = j.val from (congrArg Fin.val h).symm))
          simp [hij, hne]
      inv_mul := by
        funext i j
        have hi' : i.val < a + s := by omega
        have hj' : j.val < a + s := by omega
        have h1 : φ.toFun (φ.symm.toFun (stdBasis ⟨i.val, hi'⟩)) ⟨j.val, hj'⟩ =
            stdBasis ⟨i.val, hi'⟩ ⟨j.val, hj'⟩ := by
          change φ.toFun (φ.invFun (stdBasis ⟨i.val, hi'⟩)) ⟨j.val, hj'⟩ = _
          rw [φ.right_inv]
        rw [φ.apply_eq_finSum] at h1
        have hzero : ∀ r : Fin (a + s), a ≤ r.val →
            F.mul (φ.symm.toFun (stdBasis ⟨i.val, hi'⟩) r) (φ.toFun (stdBasis r) ⟨j.val, hj'⟩) = F.zero := by
          intro r hra
          by_cases hrl : r.val = a + s - 1
          · change F.mul (Q ⟨i.val, hi'⟩ r) (P r ⟨j.val, hj'⟩) = F.zero
            have hp0 : P r ⟨j.val, hj'⟩ = F.zero := hφ.2.1 r ⟨j.val, hj'⟩ (by omega) (by show j.val < r.val; omega)
            rw [hp0, Field.mul_zero]
          · change F.mul (Q ⟨i.val, hi'⟩ r) (P r ⟨j.val, hj'⟩) = F.zero
            have hq0 : Q ⟨i.val, hi'⟩ r = F.zero := hφi.1 ⟨i.val, hi'⟩ r (Or.inl (by show i.val < a; exact i.isLt)) hra (by omega)
            rw [hq0, Field.zero_mul]
        rw [finSum_trunc_ge a s _ hzero] at h1
        simp only [matMul, matId]
        change finSum (fun r : Fin a => F.mul (φ.symm.toFun (stdBasis ⟨i.val, hi'⟩) ⟨r.val, by omega⟩)
          (φ.toFun (stdBasis ⟨r.val, by omega⟩) ⟨j.val, hj'⟩)) = _
        rw [h1]
        simp only [stdBasis]
        by_cases hij : i = j
        · subst hij; simp
        · have hne : (⟨j.val, hj'⟩ : Fin (a + s)) ≠ ⟨i.val, hi'⟩ :=
            fun h => hij (Fin.ext (show i.val = j.val from (congrArg Fin.val h).symm))
          simp [hij, hne]
    }
    (t, u, v, g, ψ)
  invFun := nilAutFromParam hs
  left_inv φ := by
    apply AlgAut.toMatrix_injective
    funext i j
    have hφ := nilAut_structure hs φ
    simp only [AlgAut.toMatrix, nilAutFromParam]
    rw [finSum.single i]
    · simp only [stdBasis, ite_true, F.one_mul]
      by_cases hi : i.val < a
      · simp only [nilMat, hi, dite_true]
        by_cases hj : j.val < a
        · simp [hj]
        · by_cases hjl : j.val = a + s - 1
          · have hj' : j = ⟨a + s - 1, by omega⟩ := Fin.ext hjl
            have hnotl : ¬(a + s - 1 < a) := by omega
            rw [hj']; simp [hnotl]
          · simp only [hj, dite_false, hjl, ite_false]
            exact (hφ.1 i j (Or.inl hi) (by omega) (by omega)).symm
      · by_cases hia : i.val = a
        · have hi' : i = ⟨a, by omega⟩ := Fin.ext hia
          rw [hi']
          have hnota : ¬(a < a) := Nat.lt_irrefl a
          simp only [nilMat, hnota, dite_false, ite_true]
          by_cases hj : j.val < a
          · simp [hj]
          · by_cases hja : j.val = a
            · have hj' : j = ⟨a, by omega⟩ := Fin.ext hja
              rw [hj']; simp [hnota]
            · by_cases hjl : j.val = a + s - 1
              · have hj' : j = ⟨a + s - 1, by omega⟩ := Fin.ext hjl
                have hnotl : ¬(a + s - 1 < a) := by omega
                have hneal : a + s - 1 ≠ a := by omega
                rw [hj']; simp [hnotl, hneal]
              · simp only [hj, dite_false, hja, ite_false, hjl]
                have hij : (⟨a, by omega⟩ : Fin (a + s)) ≠ j := fun h => hja (congrArg Fin.val h).symm
                exact (hφ.2.2.1 ⟨a, by omega⟩ j (by omega) (by omega) hij).symm
        · simp only [nilMat, hi, dite_false, hia, ite_false]
          by_cases hij : i = j
          · subst hij
            simp only [ite_true]
            exact (hφ.2.2.2.2.1 i (by omega) i.isLt).symm
          · simp only [hij, ite_false]
            exact (hφ.2.2.2.2.2 i j (by omega) hij).symm
    · intro r hri
      have : r ≠ i := hri
      simp [stdBasis, this, Field.zero_mul]
  right_inv p := by
    rcases p with ⟨⟨t, ht⟩, u, v, g, ψ⟩
    have hmat : ∀ i j : Fin (a + s),
        (nilAutFromParam hs (⟨t, ht⟩, u, v, g, ψ)).toMatrix i j =
        nilMat (s := s) (⟨t, ht⟩, u, v, g, ψ) i j := by
      intro i j
      simp only [AlgAut.toMatrix, nilAutFromParam]
      rw [finSum.single i]
      · simp [stdBasis, F.one_mul]
      · intro r hr; simp [stdBasis, hr, Field.zero_mul]
    have ht_eq : (nilAutFromParam hs (⟨t, ht⟩, u, v, g, ψ)).toMatrix ⟨a, by omega⟩ ⟨a, by omega⟩ = t := by
      rw [hmat]; simp [nilMat]
    have hu_eq : (fun j : Fin a => (nilAutFromParam hs (⟨t, ht⟩, u, v, g, ψ)).toMatrix ⟨a, by omega⟩ ⟨j.val, by omega⟩) = u := by
      funext j; rw [hmat]; simp [nilMat, j.isLt]
    have hv_eq : (nilAutFromParam hs (⟨t, ht⟩, u, v, g, ψ)).toMatrix ⟨a, by omega⟩ ⟨a + s - 1, by omega⟩ = v := by
      rw [hmat]
      have h1 : ¬(a + s - 1 < a) := by omega
      have h2 : a + s - 1 ≠ a := by omega
      simp [nilMat, h1, h2]
    have hg_eq : (fun i j : Fin a => (nilAutFromParam hs (⟨t, ht⟩, u, v, g, ψ)).toMatrix ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) = g.mat := by
      funext i j; rw [hmat]; simp [nilMat, i.isLt, j.isLt]
    have hψ_eq : (fun i : Fin a => (nilAutFromParam hs (⟨t, ht⟩, u, v, g, ψ)).toMatrix ⟨i.val, by omega⟩ ⟨a + s - 1, by omega⟩) = ψ := by
      funext i; rw [hmat]
      have h1 : ¬(a + s - 1 < a) := by omega
      simp [nilMat, i.isLt, h1]
    apply Prod.ext; · exact Subtype.ext ht_eq
    apply Prod.ext; · exact hu_eq
    apply Prod.ext; · exact hv_eq
    apply Prod.ext; · exact GL.ext hg_eq
    exact hψ_eq

/-! ### Main Nilpotent Theorem: Image of `f` on Nilpotent Algebras is `ℚ_{>0}` -/

theorem two_pow_two_mul_succ_ge (p : Nat) (hp : 1 ≤ p) : p + 4 ≤ 2 ^ (2 * p + 1) := by
  induction p with
  | zero => omega
  | succ p ih =>
    cases p with
    | zero => decide
    | succ p' =>
      have h1 : (p' + 1) + 4 ≤ 2 ^ (2 * (p' + 1) + 1) := ih (Nat.succ_pos p')
      have hpow : 2 ^ (2 * (p' + 2) + 1) = 4 * 2 ^ (2 * (p' + 1) + 1) := by
        have heq : 2 * (p' + 2) + 1 = (2 * (p' + 1) + 1) + 2 := by omega
        rw [heq, Nat.pow_add]
        exact Nat.mul_comm _ _
      calc (p' + 2) + 4 ≤ 4 * ((p' + 1) + 4) := by omega
        _ ≤ 4 * 2 ^ (2 * (p' + 1) + 1) := Nat.mul_le_mul_left 4 h1
        _ = 2 ^ (2 * (p' + 2) + 1) := hpow.symm

theorem pow_le_pow_left_aux {a b : Nat} (h : a ≤ b) : ∀ k, a ^ k ≤ b ^ k
  | 0 => Nat.le_refl 1
  | k + 1 => Nat.mul_le_mul (pow_le_pow_left_aux h k) h

theorem nilpotent_growth_image {K : Type} [FF : FiniteField K]
    (p r : Nat) (hp : 0 < p) (hr : 0 < r) :
    ∃ (n : Nat) (ω : Fin n → Fin n → K) (M : Nat),
      0 < n ∧ IsNilpotent ω ∧ HasCard (AlgAut ω) M ∧ M * r = p * n := by
  rcases HasCard.exists_subtype FF.hasCard (fun t : K => FF.mul t t = FF.one) with ⟨m2, hm2⟩
  have hm2_pos : 1 ≤ m2 := HasCard.pos_of_nonempty ⟨⟨FF.one, FF.one_mul FF.one⟩⟩ hm2
  rcases GL.card_divisible_by_dim (K := K) p hp with ⟨G, hG, hpdvd, hpG⟩
  rcases hpdvd with ⟨G', hG'⟩
  have hG'_pos : 1 ≤ G' := by
    cases G' with
    | zero => simp at hG'; omega
    | succ _ => exact Nat.succ_pos _
  let q := FF.card
  have hq2 : 2 ≤ q := FiniteField.card_ge_two
  let M : Nat := m2 * (q ^ p * (q * (G * q ^ p)))
  -- Note `M = p * (m2 * (q ^ p * (q * (G' * q ^ p))))`
  let L : Nat := m2 * (q ^ p * (q * (G' * q ^ p)))
  have hML : M = p * L := by
    simp only [M, L, hG']
    ac_rfl
  have hpow_ge : 2 ^ (2 * p + 1) ≤ q ^ p * (q * q ^ p) := by
    have hqpow : q ^ p * (q * q ^ p) = q ^ (2 * p + 1) := by
      have : 2 * p + 1 = p + (1 + p) := by omega
      rw [this, Nat.pow_add, Nat.pow_add, Nat.pow_one]
    rw [hqpow]
    exact pow_le_pow_left_aux hq2 (2 * p + 1)
  have hL_ge : p + 4 ≤ L := by
    have h1 : p + 4 ≤ 2 ^ (2 * p + 1) := two_pow_two_mul_succ_ge p hp
    have h2 : q ^ p * (q * q ^ p) ≤ q ^ p * (q * (G' * q ^ p)) := by
      apply Nat.mul_le_mul_left
      apply Nat.mul_le_mul_left
      have : 1 * q ^ p ≤ G' * q ^ p := Nat.mul_le_mul_right _ hG'_pos
      simpa using this
    have h3 : q ^ p * (q * (G' * q ^ p)) ≤ L := by
      have : 1 * (q ^ p * (q * (G' * q ^ p))) ≤ m2 * (q ^ p * (q * (G' * q ^ p))) :=
        Nat.mul_le_mul_right _ hm2_pos
      simpa [L] using this
    omega
  have hrL_ge : p + 4 ≤ r * L := by
    have : 1 * L ≤ r * L := Nat.mul_le_mul_right L hr
    omega
  let s : Nat := r * L - p
  have hs : 4 ≤ s := by omega
  have hdim : p + s = r * L := by omega
  refine ⟨p + s, nilMatrix p s, M, by omega, nilMatrix_isNilpotent (by omega), ?_, ?_⟩
  · have hparam : HasCard (NilParam p K) M := by
      have h1 : HasCard (Fin p → K) (q ^ p) := HasCard.fun_fin FF.hasCard p
      have h2 : HasCard (GL p K × (Fin p → K)) (G * q ^ p) := HasCard.prod hG h1
      have h3 : HasCard (K × (GL p K × (Fin p → K))) (q * (G * q ^ p)) :=
        HasCard.prod FF.hasCard h2
      have h4 : HasCard ((Fin p → K) × (K × (GL p K × (Fin p → K)))) (q ^ p * (q * (G * q ^ p))) :=
        HasCard.prod h1 h3
      exact HasCard.prod hm2 h4
    exact HasCard.of_equiv (nilAutEquiv hs) hparam
  · rw [hdim, hML, Nat.mul_assoc, Nat.mul_comm L r]

end NilpotentPart

/-! ## Section 5: Perfect and Non-Degenerate Evolution Algebras `A_Δ` -/

section PerfectPart

variable {K : Type} [F : Field K]

/-- Digraph `Δ(a, b, s)` on `m = 1 + a + b + s` vertices (`a ≥ 6, b = a + 1, s ≥ 7`).
Vertex `0` is hub `h`; `1..a` is `a`-cycle `X`; `1+a..a+b` is `b`-cycle `Y`; `1+a+b..a+b+s` is path `Z`. -/
def deltaAdj (a b s : Nat) (u v : Fin (1 + a + b + s)) : Bool :=
  if u.val = 0 then
    decide (1 ≤ v.val ∧ v.val ≤ 1 + a + b)
  else if u.val ≤ a then
    decide (v.val = 0 ∨ v.val = if u.val < a then u.val + 1 else 1)
  else if u.val ≤ a + b then
    decide (v.val = 0 ∨ v.val = if u.val < a + b then u.val + 1 else 1 + a)
  else
    decide (v.val = if u.val < a + b + s then u.val + 1 else 0)

theorem deltaAdj_irrefl (a b s : Nat) (ha : 6 ≤ a) (hb : b = a + 1) (hs : 7 ≤ s)
    (u : Fin (1 + a + b + s)) : deltaAdj a b s u u = false := by
  simp only [deltaAdj]
  by_cases h0 : u.val = 0
  · simp [h0]
  · by_cases h1 : u.val ≤ a
    · simp only [h0, ite_false, h1, ite_true, decide_eq_false_iff_not]
      intro h; rcases h with h | h
      · exact h
      · split at h <;> omega
    · by_cases h2 : u.val ≤ a + b
      · simp only [h0, ite_false, h1, h2, ite_true, decide_eq_false_iff_not]
        intro h; rcases h with h | h
        · exact h
        · split at h <;> omega
      · simp only [h0, ite_false, h1, h2, decide_eq_false_iff_not]
        intro h; split at h <;> omega

/-- Structure matrix of `A_Δ` of dimension `2 * (1 + a + b + s)`. -/
def perfectMatrix (a b s : Nat) :
    Fin (2 * (1 + a + b + s)) → Fin (2 * (1 + a + b + s)) → K :=
  let m := 1 + a + b + s
  fun i j =>
    if hi : i.val < m then
      if hj : j.val < m then
        if i.val = j.val ∨ deltaAdj a b s ⟨i.val, hi⟩ ⟨j.val, hj⟩ = true then F.one else F.zero
      else
        if i.val + m = j.val then F.one else F.zero
    else
      if j.val + m = i.val then F.one else F.zero

theorem InSpan.finSum_mem {n k : Nat} {S : (Fin n → K) → Prop}
    (f : Fin k → (Fin n → K)) (hf : ∀ i, InSpan S (f i)) :
    InSpan S (fun j => finSum (fun i => f i j)) := by
  induction k with
  | zero => exact InSpan.zero
  | succ k ih =>
    exact InSpan.add (ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i => hf ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) (hf ⟨k, Nat.lt_succ_self k⟩)

theorem perfectMatrix_isPerfect (a b s : Nat) :
    IsPerfect (perfectMatrix (K := K) a b s) := by
  let m := 1 + a + b + s
  let ω := perfectMatrix (K := K) a b s
  let S : (Fin (2 * m) → K) → Prop := fun z => ∃ u v, z = evoMul ω u v
  -- First, every unprimed basis vector `e_v` (`v < m`) is `(e_{m+v})^2`
  have hUnprimed : ∀ (v : Fin (2 * m)), v.val < m → InSpan S (stdBasis v) := by
    intro v hv
    have hmv : v.val + m < 2 * m := by omega
    have heq : stdBasis (K := K) v = evoMul ω (stdBasis ⟨v.val + m, hmv⟩) (stdBasis ⟨v.val + m, hmv⟩) := by
      funext k
      rw [evoMul_stdBasis_self]
      have hnot : ¬(v.val + m < m) := by omega
      simp only [ω, perfectMatrix, stdBasis, m, hnot, dite_false]
      by_cases hkv : k = v
      · subst hkv; simp
      · have hne : k.val ≠ v.val := fun h => hkv (Fin.ext h)
        simp [hkv, hne, m]
    rw [heq]
    exact InSpan.base ⟨stdBasis ⟨v.val + m, hmv⟩, stdBasis ⟨v.val + m, hmv⟩, rfl⟩
  -- Next, every primed basis vector `e_{m+v}` is `e_v^2 - ∑_{w < m} ω v w • e_w`
  have hPrimed : ∀ (v : Fin (2 * m)), m ≤ v.val → InSpan S (stdBasis v) := by
    intro v hv
    have hv0 : v.val - m < m := by omega
    have hv0' : v.val - m < 2 * m := by omega
    let u : Fin (2 * m) := ⟨v.val - m, hv0'⟩
    have hdiff : stdBasis (K := K) v =
        vecAdd (evoMul ω (stdBasis u) (stdBasis u))
               (fun k => finSum (fun w : Fin m =>
                 vecSmul (F.neg (ω u ⟨w.val, by omega⟩)) (stdBasis ⟨w.val, by omega⟩) k)) := by
      funext k
      simp only [vecAdd, vecSmul]
      rw [evoMul_stdBasis_self]
      by_cases hk : k.val < m
      · have hkv : k ≠ v := fun h => by subst h; omega
        simp only [stdBasis, hkv, ite_false]
        rw [finSum.single ⟨k.val, hk⟩]
        · simp [stdBasis, Field.mul_one, F.add_neg]
        · intro w hw
          have hne : k ≠ ⟨w.val, by omega⟩ := fun h => hw (Fin.ext (congrArg Fin.val h).symm)
          simp [stdBasis, hne, Field.mul_zero]
      · have hsum0 : finSum (fun w : Fin m =>
            F.mul (F.neg (ω u ⟨w.val, by omega⟩)) (stdBasis ⟨w.val, by omega⟩ k)) = F.zero := by
          rw [finSum.congr (g := fun _ => F.zero)]
          · exact finSum.zero m
          · intro w
            have hne : k ≠ ⟨w.val, by omega⟩ := fun h => by
              have hv' : k.val = w.val := congrArg Fin.val h
              have := w.isLt; omega
            simp [stdBasis, hne, Field.mul_zero]
        rw [hsum0, Field.add_zero]
        have hu_lt : u.val < m := hv0
        simp only [ω, perfectMatrix, stdBasis, m, hu_lt, dite_true, hk, dite_false]
        by_cases hkv : k = v
        · have heq : u.val + m = k.val := by rw [hkv]; show v.val - m + m = v.val; omega
          simp [hkv, heq, m]
        · have hne : u.val + m ≠ k.val := by
            intro h; apply hkv; apply Fin.ext
            show k.val = v.val; have : u.val = v.val - m := rfl; omega
          simp [hkv, hne, m]
    rw [hdiff]
    apply InSpan.add (InSpan.base ⟨stdBasis u, stdBasis u, rfl⟩)
    apply InSpan.finSum_mem
    intro w
    exact InSpan.smul _ (hUnprimed ⟨w.val, by omega⟩ w.isLt)
  intro y
  have hy : y = fun k => finSum (fun i : Fin (2 * m) => vecSmul (y i) (stdBasis i) k) := by
    funext k; exact vec_decomp y k
  rw [hy]
  apply InSpan.finSum_mem
  intro i
  apply InSpan.smul
  by_cases hi : i.val < m
  · exact hUnprimed i hi
  · exact hPrimed i (by omega)

theorem perfectMatrix_isNonDegenerate (a b s : Nat) :
    IsNonDegenerate (perfectMatrix (K := K) a b s) := by
  let m := 1 + a + b + s
  let ω := perfectMatrix (K := K) a b s
  constructor
  · intro x hx
    funext i
    by_cases hi : i.val < m
    · have h1 := congrFun (hx (stdBasis i)) ⟨i.val + m, by omega⟩
      simp only [evoMul, stdBasis, vecZero] at h1
      rw [finSum.single i] at h1
      · have hnot : ¬(i.val + m < m) := by omega
        have hω : ω i ⟨i.val + m, by omega⟩ = F.one := by
          simp [ω, perfectMatrix, m, hi, hnot]
        simp only [ite_true] at h1
        change F.mul (ω i ⟨i.val + m, by omega⟩) (F.mul (x i) F.one) = F.zero at h1
        rw [hω, F.one_mul, Field.mul_one] at h1
        exact h1
      · intro r hr; simp [hr, Field.mul_zero]
    · have h1 := congrFun (hx (stdBasis i)) ⟨i.val - m, by omega⟩
      simp only [evoMul, stdBasis, vecZero] at h1
      rw [finSum.single i] at h1
      · have hω : ω i ⟨i.val - m, by omega⟩ = F.one := by
          have heq : i.val - m + m = i.val := by omega
          simp [ω, perfectMatrix, m, hi, heq]
        simp only [ite_true] at h1
        change F.mul (ω i ⟨i.val - m, by omega⟩) (F.mul (x i) F.one) = F.zero at h1
        rw [hω, F.one_mul, Field.mul_one] at h1
        exact h1
      · intro r hr; simp [hr, Field.mul_zero]
  · intro i heq
    by_cases hi : i.val < m
    · have h1 := congrFun heq ⟨i.val + m, by omega⟩
      rw [evoMul_stdBasis_self] at h1
      have hnot : ¬(i.val + m < m) := by omega
      have hω : ω i ⟨i.val + m, by omega⟩ = F.one := by simp [ω, perfectMatrix, m, hi, hnot]
      change ω i ⟨i.val + m, by omega⟩ = F.zero at h1
      rw [hω] at h1
      exact F.zero_ne_one h1.symm
    · have h1 := congrFun heq ⟨i.val - m, by omega⟩
      rw [evoMul_stdBasis_self] at h1
      have heq' : i.val - m + m = i.val := by omega
      have hω : ω i ⟨i.val - m, by omega⟩ = F.one := by simp [ω, perfectMatrix, m, hi, heq']
      change ω i ⟨i.val - m, by omega⟩ = F.zero at h1
      rw [hω] at h1
      exact F.zero_ne_one h1.symm

/-! ### Digraph Automorphisms of `Δ(a, b, s)` -/

structure DigraphAut (a b s : Nat) where
  toFun : Fin (1 + a + b + s) → Fin (1 + a + b + s)
  invFun : Fin (1 + a + b + s) → Fin (1 + a + b + s)
  left_inv : ∀ u, invFun (toFun u) = u
  right_inv : ∀ v, toFun (invFun v) = v
  map_adj : ∀ u v, deltaAdj a b s (toFun u) (toFun v) = deltaAdj a b s u v

theorem DigraphAut.ext {a b s : Nat} {τ₁ τ₂ : DigraphAut a b s}
    (h : τ₁.toFun = τ₂.toFun) : τ₁ = τ₂ := by
  cases τ₁ with | mk f1 g1 l1 r1 m1 =>
  cases τ₂ with | mk f2 g2 l2 r2 m2 =>
  simp only [DigraphAut.mk.injEq] at h ⊢
  refine ⟨h, ?_⟩
  funext v
  have h1 : f1 (g1 v) = f1 (g2 v) := by rw [r1, h, r2]
  have h2 := congrArg g1 h1
  simpa [l1] using h2

theorem DigraphAut.injective {a b s : Nat} (τ : DigraphAut a b s) {u v}
    (h : τ.toFun u = τ.toFun v) : u = v := by
  have := congrArg τ.invFun h
  simpa [τ.left_inv] using this

/-- Next vertex on the `X`-cycle or `Y`-cycle. -/
def nextXY (a b s : Nat) (u : Fin (1 + a + b + s)) : Fin (1 + a + b + s) :=
  if h1 : 1 ≤ u.val ∧ u.val ≤ a then
    ⟨if u.val < a then u.val + 1 else 1, by split <;> omega⟩
  else if h2 : a < u.val ∧ u.val ≤ a + b then
    ⟨if u.val < a + b then u.val + 1 else 1 + a, by split <;> omega⟩
  else u

theorem iter_nextXY_X {a b s : Nat} (ha : 6 ≤ a) :
    ∀ k (i : Nat) (hi : i < a),
      iter (nextXY a b s) k ⟨1 + i, by omega⟩ = ⟨1 + (i + k) % a, by
        have := Nat.mod_lt (i + k) (by omega : 0 < a); omega⟩
  | 0, i, hi => by
    simp only [iter, Nat.add_zero]
    apply Fin.ext; simp [Nat.mod_eq_of_lt hi]
  | k + 1, i, hi => by
    simp only [iter]
    have hstep : nextXY a b s ⟨1 + i, by omega⟩ =
        ⟨1 + (i + 1) % a, by have := Nat.mod_lt (i + 1) (by omega : 0 < a); omega⟩ := by
      apply Fin.ext
      simp only [nextXY]
      have h1 : 1 ≤ 1 + i ∧ 1 + i ≤ a := by omega
      simp only [h1, and_self, dite_true]
      by_cases hlt : 1 + i < a
      · simp only [hlt, ite_true]
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      · have heq : i + 1 = a := by omega
        simp only [hlt, ite_false, heq, Nat.mod_self, Nat.add_zero]
    rw [hstep, iter_nextXY_X ha k ((i + 1) % a) (Nat.mod_lt _ (by omega))]
    apply Fin.ext
    have hmod : ((i + 1) % a + k) % a = (i + (k + 1)) % a := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
    simp [hmod]

theorem iter_nextXY_Y {a b s : Nat} (hb : 7 ≤ b) :
    ∀ k (j : Nat) (hj : j < b),
      iter (nextXY a b s) k ⟨1 + a + j, by omega⟩ = ⟨1 + a + (j + k) % b, by
        have := Nat.mod_lt (j + k) (by omega : 0 < b); omega⟩
  | 0, j, hj => by
    simp only [iter, Nat.add_zero]
    apply Fin.ext; simp [Nat.mod_eq_of_lt hj]
  | k + 1, j, hj => by
    simp only [iter]
    have hstep : nextXY a b s ⟨1 + a + j, by omega⟩ =
        ⟨1 + a + (j + 1) % b, by have := Nat.mod_lt (j + 1) (by omega : 0 < b); omega⟩ := by
      apply Fin.ext
      simp only [nextXY]
      have h1 : ¬(1 ≤ 1 + a + j ∧ 1 + a + j ≤ a) := by omega
      have h2 : a < 1 + a + j ∧ 1 + a + j ≤ a + b := by omega
      simp only [h1, dite_false, h2, and_self, dite_true]
      by_cases hlt : 1 + a + j < a + b
      · simp only [hlt, ite_true]
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      · have heq : j + 1 = b := by omega
        simp only [hlt, ite_false, heq, Nat.mod_self, Nat.add_zero]
    rw [hstep, iter_nextXY_Y hb k ((j + 1) % b) (Nat.mod_lt _ (by omega))]
    apply Fin.ext
    have hmod : ((j + 1) % b + k) % b = (j + (k + 1)) % b := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
    simp [hmod]

def digraphAutFromPair {a b s : Nat} (ha : 6 ≤ a) (hb : b = a + 1) (hs : 7 ≤ s)
    (cd : Fin a × Fin b) : DigraphAut a b s :=
  let c := cd.1.val
  let d := cd.2.val
  let rot : Nat → Nat → Fin (1 + a + b + s) → Fin (1 + a + b + s) := fun c' d' u =>
    if h1 : 1 ≤ u.val ∧ u.val ≤ a then
      ⟨1 + (u.val - 1 + c') % a, by have := Nat.mod_lt (u.val - 1 + c') (by omega : 0 < a); omega⟩
    else if h2 : a < u.val ∧ u.val ≤ a + b then
      ⟨1 + a + (u.val - (1 + a) + d') % b, by have := Nat.mod_lt (u.val - (1 + a) + d') (by omega : 0 < b); omega⟩
    else u
  have hrot_add : ∀ c1 c2 d1 d2 u,
      rot c1 d1 (rot c2 d2 u) = rot ((c1 + c2) % a) ((d1 + d2) % b) u := by
    intro c1 c2 d1 d2 u
    apply Fin.ext
    by_cases h1 : 1 ≤ u.val ∧ u.val ≤ a
    · have hlt := Nat.mod_lt (u.val - 1 + c2) (by omega : 0 < a)
      have h1' : 1 ≤ 1 + (u.val - 1 + c2) % a ∧ 1 + (u.val - 1 + c2) % a ≤ a := by omega
      simp only [rot, dif_pos h1, dif_pos h1']
      show 1 + (1 + (u.val - 1 + c2) % a - 1 + c1) % a = 1 + (u.val - 1 + (c1 + c2) % a) % a
      have hsub : 1 + (u.val - 1 + c2) % a - 1 = (u.val - 1 + c2) % a := by omega
      rw [hsub]
      congr 1
      calc ((u.val - 1 + c2) % a + c1) % a
          = (u.val - 1 + c2 + c1) % a := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        _ = (u.val - 1 + (c1 + c2)) % a := by congr 1; omega
        _ = (u.val - 1 + (c1 + c2) % a) % a := by symm; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    · by_cases h2 : a < u.val ∧ u.val ≤ a + b
      · have hlt := Nat.mod_lt (u.val - (1 + a) + d2) (by omega : 0 < b)
        have h1' : ¬(1 ≤ 1 + a + (u.val - (1 + a) + d2) % b ∧ 1 + a + (u.val - (1 + a) + d2) % b ≤ a) := by omega
        have h2' : a < 1 + a + (u.val - (1 + a) + d2) % b ∧ 1 + a + (u.val - (1 + a) + d2) % b ≤ a + b := by omega
        simp only [rot, dif_neg h1, dif_pos h2, dif_neg h1', dif_pos h2']
        show 1 + a + (1 + a + (u.val - (1 + a) + d2) % b - (1 + a) + d1) % b =
             1 + a + (u.val - (1 + a) + (d1 + d2) % b) % b
        have hsub : 1 + a + (u.val - (1 + a) + d2) % b - (1 + a) = (u.val - (1 + a) + d2) % b := by omega
        rw [hsub]
        congr 1
        calc ((u.val - (1 + a) + d2) % b + d1) % b
            = (u.val - (1 + a) + d2 + d1) % b := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          _ = (u.val - (1 + a) + (d1 + d2)) % b := by congr 1; omega
          _ = (u.val - (1 + a) + (d1 + d2) % b) % b := by symm; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      · simp only [rot, dif_neg h1, dif_neg h2]
  have hrot_zero : ∀ u, rot 0 0 u = u := by
    intro u; apply Fin.ext
    by_cases h1 : 1 ≤ u.val ∧ u.val ≤ a
    · simp only [rot, dif_pos h1]
      show 1 + (u.val - 1 + 0) % a = u.val
      rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega)]; omega
    · by_cases h2 : a < u.val ∧ u.val ≤ a + b
      · simp only [rot, dif_neg h1, dif_pos h2]
        show 1 + a + (u.val - (1 + a) + 0) % b = u.val
        rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega)]; omega
      · simp only [rot, dif_neg h1, dif_neg h2]
  let c' := (a - c) % a
  let d' := (b - d) % b
  have hc_inv : (c' + c) % a = 0 := by
    have : c < a := cd.1.isLt
    simp only [c']
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.sub_add_cancel (by omega), Nat.mod_self]
  have hd_inv : (d' + d) % b = 0 := by
    have : d < b := cd.2.isLt
    simp only [d']
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.sub_add_cancel (by omega), Nat.mod_self]
  have hrot_adj : ∀ c0 d0 u v, deltaAdj a b s (rot c0 d0 u) (rot c0 d0 v) = deltaAdj a b s u v := by
    intro c0 d0 u v
    have h0 : ∀ w, (rot c0 d0 w).val = 0 ↔ w.val = 0 := by
      intro w
      by_cases h1 : 1 ≤ w.val ∧ w.val ≤ a
      · simp only [rot, dif_pos h1]; constructor <;> intro h <;> omega
      · by_cases h2 : a < w.val ∧ w.val ≤ a + b
        · simp only [rot, dif_neg h1, dif_pos h2]; constructor <;> intro h <;> omega
        · simp only [rot, dif_neg h1, dif_neg h2]
    have hX : ∀ w, (1 ≤ (rot c0 d0 w).val ∧ (rot c0 d0 w).val ≤ a) ↔ (1 ≤ w.val ∧ w.val ≤ a) := by
      intro w
      by_cases h1 : 1 ≤ w.val ∧ w.val ≤ a
      · have hlt := Nat.mod_lt (w.val - 1 + c0) (by omega : 0 < a)
        simp only [rot, dif_pos h1]; omega
      · by_cases h2 : a < w.val ∧ w.val ≤ a + b
        · have hlt := Nat.mod_lt (w.val - (1 + a) + d0) (by omega : 0 < b)
          simp only [rot, dif_neg h1, dif_pos h2]; omega
        · simp only [rot, dif_neg h1, dif_neg h2]
    have hY : ∀ w, (a < (rot c0 d0 w).val ∧ (rot c0 d0 w).val ≤ a + b) ↔ (a < w.val ∧ w.val ≤ a + b) := by
      intro w
      by_cases h1 : 1 ≤ w.val ∧ w.val ≤ a
      · have hlt := Nat.mod_lt (w.val - 1 + c0) (by omega : 0 < a)
        simp only [rot, dif_pos h1]; omega
      · by_cases h2 : a < w.val ∧ w.val ≤ a + b
        · have hlt := Nat.mod_lt (w.val - (1 + a) + d0) (by omega : 0 < b)
          simp only [rot, dif_neg h1, dif_pos h2]; omega
        · simp only [rot, dif_neg h1, dif_neg h2]
    have hZ : ∀ w, a + b < w.val → rot c0 d0 w = w := by
      intro w hw
      have h1 : ¬(1 ≤ w.val ∧ w.val ≤ a) := by omega
      have h2 : ¬(a < w.val ∧ w.val ≤ a + b) := by omega
      simp [rot, h1, h2]
    by_cases hu0 : u.val = 0
    · have hru0 : (rot c0 d0 u).val = 0 := (h0 u).2 hu0
      simp only [deltaAdj, hu0, hru0, ite_true]
      apply Bool.eq_iff_iff.2
      simp only [decide_eq_true_eq]
      have h0v := h0 v; have h1 := hX v; have h2 := hY v
      by_cases hvz : a + b < v.val
      · rw [hZ v hvz]
      · omega
    · have hru0 : (rot c0 d0 u).val ≠ 0 := fun h => hu0 ((h0 u).1 h)
      by_cases hu1 : u.val ≤ a
      · have huX : 1 ≤ u.val ∧ u.val ≤ a := by omega
        have hruX := (hX u).2 huX
        simp only [deltaAdj, hu0, hru0, ite_false, hu1, hruX.2, ite_true]
        apply Bool.eq_iff_iff.2
        simp only [decide_eq_true_eq]
        rw [h0 v]
        -- Check `rot c0 d0 v = nextX (rot c0 d0 u) ↔ v = nextX u`
        have hnext : (rot c0 d0 v).val = (if (rot c0 d0 u).val < a then (rot c0 d0 u).val + 1 else 1) ↔
            v.val = (if u.val < a then u.val + 1 else 1) := by
          have hStepX : ∀ w : Fin (1 + a + b + s), 1 ≤ w.val ∧ w.val ≤ a →
              (if w.val < a then w.val + 1 else 1) = 1 + (w.val - 1 + 1) % a := by
            intro w hw
            by_cases hlt : w.val < a
            · simp only [hlt, ite_true]; rw [Nat.mod_eq_of_lt (by omega)]; omega
            · have heq : w.val - 1 + 1 = a := by omega
              simp only [hlt, ite_false, heq, Nat.mod_self, Nat.add_zero]
          rw [hStepX (rot c0 d0 u) hruX, hStepX u huX]
          by_cases hvX : 1 ≤ v.val ∧ v.val ≤ a
          · have hrvX := (hX v).2 hvX
            simp only [rot, dif_pos huX, dif_pos hvX]
            have hmod1 : (1 + (u.val - 1 + c0) % a - 1 + 1) % a = (u.val - 1 + 1 + c0) % a := by
              have hsub : 1 + (u.val - 1 + c0) % a - 1 = (u.val - 1 + c0) % a := by omega
              rw [hsub, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
            rw [hmod1]
            constructor
            · intro h
              have h2 : (v.val - 1 + c0) % a = (u.val - 1 + 1 + c0) % a := by omega
              have h3 : ((v.val - 1 + c0) % a + (a - c0 % a)) % a =
                        ((u.val - 1 + 1 + c0) % a + (a - c0 % a)) % a := congrArg (fun x => (x + (a - c0 % a)) % a) h2
              have hcancel : ∀ x, ((x + c0) % a + (a - c0 % a)) % a = x % a := by
                intro x
                have hlt := Nat.mod_lt c0 (by omega : 0 < a)
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
                have hsplit : x + c0 + (a - c0 % a) = x + (c0 / a + 1) * a := by
                  have hdiv := Nat.div_add_mod c0 a
                  have : (c0 / a + 1) * a = a * (c0 / a) + a := by
                    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
                  omega
                rw [hsplit, Nat.add_mul_mod_self_right]
              rw [hcancel, hcancel, Nat.mod_eq_of_lt (by omega)] at h3
              omega
            · intro h
              have hsub : v.val - 1 = (u.val - 1 + 1) % a := by omega
              rw [hsub, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          · have hrvNotX : ¬(1 ≤ (rot c0 d0 v).val ∧ (rot c0 d0 v).val ≤ a) := fun h => hvX ((hX v).1 h)
            have hlt1 := Nat.mod_lt ((rot c0 d0 u).val - 1 + 1) (by omega : 0 < a)
            have hlt2 := Nat.mod_lt (u.val - 1 + 1) (by omega : 0 < a)
            constructor <;> intro h <;> omega
        rw [hnext]
      · by_cases hu2 : u.val ≤ a + b
        · have huY : a < u.val ∧ u.val ≤ a + b := by omega
          have hruY := (hY u).2 huY
          have hruNot1 : ¬((rot c0 d0 u).val ≤ a) := by omega
          simp only [deltaAdj, hu0, hru0, ite_false, hu1, hruNot1, hu2, hruY.2, ite_true]
          apply Bool.eq_iff_iff.2
          simp only [decide_eq_true_eq]
          rw [h0 v]
          have hnext : (rot c0 d0 v).val = (if (rot c0 d0 u).val < a + b then (rot c0 d0 u).val + 1 else 1 + a) ↔
              v.val = (if u.val < a + b then u.val + 1 else 1 + a) := by
            have hStepY : ∀ w : Fin (1 + a + b + s), a < w.val ∧ w.val ≤ a + b →
                (if w.val < a + b then w.val + 1 else 1 + a) = 1 + a + (w.val - (1 + a) + 1) % b := by
              intro w hw
              by_cases hlt : w.val < a + b
              · simp only [hlt, ite_true]; rw [Nat.mod_eq_of_lt (by omega)]; omega
              · have heq : w.val - (1 + a) + 1 = b := by omega
                simp only [hlt, ite_false, heq, Nat.mod_self, Nat.add_zero]
            rw [hStepY (rot c0 d0 u) hruY, hStepY u huY]
            by_cases hvY : a < v.val ∧ v.val ≤ a + b
            · have hrvY := (hY v).2 hvY
              have huNotX : ¬(1 ≤ u.val ∧ u.val ≤ a) := by omega
              have hvNotX : ¬(1 ≤ v.val ∧ v.val ≤ a) := by omega
              simp only [rot, dif_neg huNotX, dif_neg hvNotX, dif_pos huY, dif_pos hvY]
              have hmod1 : (1 + a + (u.val - (1 + a) + d0) % b - (1 + a) + 1) % b = (u.val - (1 + a) + 1 + d0) % b := by
                have hsub : 1 + a + (u.val - (1 + a) + d0) % b - (1 + a) = (u.val - (1 + a) + d0) % b := by omega
                rw [hsub, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
              rw [hmod1]
              constructor
              · intro h
                have h2 : (v.val - (1 + a) + d0) % b = (u.val - (1 + a) + 1 + d0) % b := by omega
                have h3 : ((v.val - (1 + a) + d0) % b + (b - d0 % b)) % b =
                          ((u.val - (1 + a) + 1 + d0) % b + (b - d0 % b)) % b :=
                  congrArg (fun x => (x + (b - d0 % b)) % b) h2
                have hcancel : ∀ x, ((x + d0) % b + (b - d0 % b)) % b = x % b := by
                  intro x
                  have hlt := Nat.mod_lt d0 (by omega : 0 < b)
                  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
                  have hsplit : x + d0 + (b - d0 % b) = x + (d0 / b + 1) * b := by
                    have hdiv := Nat.div_add_mod d0 b
                    have : (d0 / b + 1) * b = b * (d0 / b) + b := by
                      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
                    omega
                  rw [hsplit, Nat.add_mul_mod_self_right]
                rw [hcancel, hcancel, Nat.mod_eq_of_lt (by omega)] at h3
                omega
              · intro h
                have hsub : v.val - (1 + a) = (u.val - (1 + a) + 1) % b := by omega
                rw [hsub, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            · have hrvNotY : ¬(a < (rot c0 d0 v).val ∧ (rot c0 d0 v).val ≤ a + b) := fun h => hvY ((hY v).1 h)
              have hlt1 := Nat.mod_lt ((rot c0 d0 u).val - (1 + a) + 1) (by omega : 0 < b)
              have hlt2 := Nat.mod_lt (u.val - (1 + a) + 1) (by omega : 0 < b)
              constructor <;> intro h <;> omega
          rw [hnext]
        · -- `u ∈ Z`: `rot c0 d0 u = u`
          have huZ : a + b < u.val := by omega
          rw [hZ u huZ]
          simp only [deltaAdj, hu0, hu1, hu2, ite_false]
          apply Bool.eq_iff_iff.2
          simp only [decide_eq_true_eq]
          by_cases hlt : u.val < a + b + s
          · simp only [hlt, ite_true]
            by_cases hvZ : a + b < v.val
            · rw [hZ v hvZ]
            · have hrvNotZ : ¬(a + b < (rot c0 d0 v).val) := by
                have h1 := h0 v; have h2 := hX v; have h3 := hY v
                omega
              constructor <;> intro h <;> omega
          · simp only [hlt, ite_false]
            exact h0 v
  { toFun := rot c d
    invFun := rot c' d'
    left_inv := fun u => by rw [hrot_add, hc_inv, hd_inv, hrot_zero]
    right_inv := fun v => by rw [hrot_add, Nat.add_comm c c', Nat.add_comm d d', hc_inv, hd_inv, hrot_zero]
    map_adj := fun u v => hrot_adj c d u v }

theorem digraphAut_structure {a b s : Nat} (ha : 6 ≤ a) (hb : b = a + 1) (hs : 7 ≤ s)
  (τ : DigraphAut a b s) :
  τ.toFun ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧
  (∃ c : Fin a, ∀ i (hi : i < a),
    τ.toFun ⟨1 + i, by omega⟩ = ⟨1 + (i + c.val) % a, by
      have := Nat.mod_lt (i + c.val) (by omega : 0 < a); omega⟩) ∧
  (∃ d : Fin b, ∀ j (hj : j < b),
    τ.toFun ⟨1 + a + j, by omega⟩ = ⟨1 + a + (j + d.val) % b, by
      have := Nat.mod_lt (j + d.val) (by omega : 0 < b); omega⟩) ∧
  (∀ w : Fin (1 + a + b + s), a + b < w.val → τ.toFun w = w) := by
  -- 1. `τ 0 = 0`: `0` is the unique vertex with 3 pairwise distinct out-neighbors (`1, 2, 3`)
  have hτ0 : τ.toFun ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
    apply Classical.byContradiction
    intro hne
    let u := τ.toFun ⟨0, by omega⟩
    have hu0 : u.val ≠ 0 := fun h => hne (Fin.ext h)
    have ha1 : deltaAdj a b s u (τ.toFun ⟨1, by omega⟩) = true := by
      rw [τ.map_adj]; simp [deltaAdj]; omega
    have ha2 : deltaAdj a b s u (τ.toFun ⟨2, by omega⟩) = true := by
      rw [τ.map_adj]; simp [deltaAdj]; omega
    have ha3 : deltaAdj a b s u (τ.toFun ⟨3, by omega⟩) = true := by
      rw [τ.map_adj]; simp [deltaAdj]; omega
    have h12 : τ.toFun ⟨1, by omega⟩ ≠ τ.toFun ⟨2, by omega⟩ := fun h => by
      have := congrArg Fin.val (τ.injective h); dsimp at this; omega
    have h13 : τ.toFun ⟨1, by omega⟩ ≠ τ.toFun ⟨3, by omega⟩ := fun h => by
      have := congrArg Fin.val (τ.injective h); dsimp at this; omega
    have h23 : τ.toFun ⟨2, by omega⟩ ≠ τ.toFun ⟨3, by omega⟩ := fun h => by
      have := congrArg Fin.val (τ.injective h); dsimp at this; omega
    have hatMost2 : ∀ v : Fin (1 + a + b + s), deltaAdj a b s u v = true →
        v.val = 0 ∨ v.val = (if u.val ≤ a then (if u.val < a then u.val + 1 else 1)
                             else if u.val ≤ a + b then (if u.val < a + b then u.val + 1 else 1 + a)
                             else (if u.val < a + b + s then u.val + 1 else 0)) := by
      intro v hv
      simp only [deltaAdj, hu0, ite_false] at hv
      by_cases h1 : u.val ≤ a
      · simp only [h1, ite_true, decide_eq_true_eq] at hv ⊢; exact hv
      · by_cases h2 : u.val ≤ a + b
        · simp only [h1, ite_false, h2, ite_true, decide_eq_true_eq] at hv ⊢; exact hv
        · simp only [h1, ite_false, h2, decide_eq_true_eq] at hv ⊢; exact Or.inr hv
    rcases hatMost2 _ ha1 with h1 | h1 <;> rcases hatMost2 _ ha2 with h2 | h2 <;>
      rcases hatMost2 _ ha3 with h3 | h3
    · exact h12 (Fin.ext (h1.trans h2.symm))
    · exact h12 (Fin.ext (h1.trans h2.symm))
    · exact h13 (Fin.ext (h1.trans h3.symm))
    · exact h23 (Fin.ext (h2.trans h3.symm))
    · exact h23 (Fin.ext (h2.trans h3.symm))
    · exact h13 (Fin.ext (h1.trans h3.symm))
    · exact h12 (Fin.ext (h1.trans h2.symm))
    · exact h12 (Fin.ext (h1.trans h2.symm))
  -- 2. `Z` is preserved: `Z` is the set of vertices with at most 1 out-neighbor
  have hZ_char : ∀ u : Fin (1 + a + b + s),
      a + b < u.val ↔ (∀ v w, deltaAdj a b s u v = true → deltaAdj a b s u w = true → v = w) := by
    intro u
    constructor
    · intro hu v w hv hw
      have h0 : u.val ≠ 0 := by omega
      have h1 : ¬(u.val ≤ a) := by omega
      have h2 : ¬(u.val ≤ a + b) := by omega
      simp only [deltaAdj, h0, h1, h2, ite_false, decide_eq_true_eq] at hv hw
      exact Fin.ext (hv.trans hw.symm)
    · intro huniq
      apply Classical.byContradiction
      intro hle
      by_cases h0 : u.val = 0
      · have heq := huniq ⟨1, by omega⟩ ⟨2, by omega⟩
          (by simp [deltaAdj, h0]; omega) (by simp [deltaAdj, h0]; omega)
        have := congrArg Fin.val heq; dsimp at this; omega
      · by_cases h1 : u.val ≤ a
        · have heq := huniq ⟨0, by omega⟩ ⟨if u.val < a then u.val + 1 else 1, by split <;> omega⟩
            (by simp [deltaAdj, h0, h1]) (by simp [deltaAdj, h0, h1])
          have hv := congrArg Fin.val heq
          dsimp at hv; split at hv <;> omega
        · have h2 : u.val ≤ a + b := by omega
          have heq := huniq ⟨0, by omega⟩ ⟨if u.val < a + b then u.val + 1 else 1 + a, by split <;> omega⟩
            (by simp [deltaAdj, h0, h1, h2]) (by simp [deltaAdj, h0, h1, h2])
          have hv := congrArg Fin.val heq
          dsimp at hv; split at hv <;> omega
  have hτZ_pres : ∀ u : Fin (1 + a + b + s), a + b < u.val ↔ a + b < (τ.toFun u).val := by
    intro u
    rw [hZ_char u, hZ_char (τ.toFun u)]
    constructor
    · intro hu v w hv hw
      have hv' : deltaAdj a b s u (τ.invFun v) = true := by
        rw [← τ.map_adj, τ.right_inv]; exact hv
      have hw' : deltaAdj a b s u (τ.invFun w) = true := by
        rw [← τ.map_adj, τ.right_inv]; exact hw
      have heq := hu _ _ hv' hw'
      have := congrArg τ.toFun heq
      simpa [τ.right_inv] using this
    · intro hu v w hv hw
      rw [← τ.map_adj] at hv hw
      exact τ.injective (hu _ _ hv hw)
  -- 2b. Every `z_k` is fixed by induction on `k < s`
  have hτZ_fix : ∀ k (hk : k < s), τ.toFun ⟨1 + a + b + k, by omega⟩ = ⟨1 + a + b + k, by omega⟩ := by
    intro k
    induction k with
    | zero =>
      intro _
      have hgt : a + b < (τ.toFun ⟨1 + a + b, by omega⟩).val :=
        (hτZ_pres ⟨1 + a + b, by omega⟩).1 (by dsimp; omega)
      have hadj : deltaAdj a b s ⟨0, by omega⟩ (τ.toFun ⟨1 + a + b, by omega⟩) = true := by
        rw [← hτ0, τ.map_adj]; simp [deltaAdj]; omega
      simp only [deltaAdj, ite_true, decide_eq_true_eq] at hadj
      apply Fin.ext; dsimp; omega
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hadj : deltaAdj a b s ⟨1 + a + b + k, by omega⟩ (τ.toFun ⟨1 + a + b + (k + 1), by omega⟩) = true := by
        rw [← hprev, τ.map_adj]
        simp only [deltaAdj]
        have h0 : 1 + a + b + k ≠ 0 := by omega
        have h1 : ¬(1 + a + b + k ≤ a) := by omega
        have h2 : ¬(1 + a + b + k ≤ a + b) := by omega
        have h3 : 1 + a + b + k < a + b + s := by omega
        simp [h0, h1, h2, h3]; omega
      simp only [deltaAdj] at hadj
      have h0 : 1 + a + b + k ≠ 0 := by omega
      have h1 : ¬(1 + a + b + k ≤ a) := by omega
      have h2 : ¬(1 + a + b + k ≤ a + b) := by omega
      have h3 : 1 + a + b + k < a + b + s := by omega
      simp only [h0, h1, h2, ite_false, h3, ite_true, decide_eq_true_eq] at hadj
      apply Fin.ext; dsimp; omega
  have hτZ_all : ∀ w : Fin (1 + a + b + s), a + b < w.val → τ.toFun w = w := by
    intro w hw
    have hk : w.val - (1 + a + b) < s := by omega
    have hweq : w = ⟨1 + a + b + (w.val - (1 + a + b)), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hweq, hτZ_fix _ hk]
  -- 3. `τ` preserves `X ∪ Y` and commutes with `nextXY` on `X ∪ Y`
  have hτXY : ∀ u : Fin (1 + a + b + s), 1 ≤ u.val ∧ u.val ≤ a + b →
      1 ≤ (τ.toFun u).val ∧ (τ.toFun u).val ≤ a + b := by
    intro u hu
    have hne0 : (τ.toFun u).val ≠ 0 := fun h => by
      have h1 := τ.injective (Fin.ext h |>.trans hτ0.symm)
      have h2 := congrArg Fin.val h1; dsimp at h2; omega
    have hnotZ : ¬(a + b < (τ.toFun u).val) := fun h => by
      have := (hτZ_pres u).2 h; omega
    omega
  have hτ_nextXY : ∀ u : Fin (1 + a + b + s), 1 ≤ u.val ∧ u.val ≤ a + b →
      τ.toFun (nextXY a b s u) = nextXY a b s (τ.toFun u) := by
    intro u hu
    have hru := hτXY u hu
    have hadj_u : deltaAdj a b s u (nextXY a b s u) = true := by
      simp only [deltaAdj, nextXY]
      have h0 : u.val ≠ 0 := by omega
      by_cases h1 : u.val ≤ a
      · have hu1 : 1 ≤ u.val ∧ u.val ≤ a := by omega
        simp [h0, h1, hu1]
      · have hu1 : ¬(1 ≤ u.val ∧ u.val ≤ a) := by omega
        have hu2 : a < u.val ∧ u.val ≤ a + b := by omega
        simp [h0, h1, hu1, hu2, hu.2]
    have hadj_ru : deltaAdj a b s (τ.toFun u) (τ.toFun (nextXY a b s u)) = true := by
      rw [τ.map_adj]; exact hadj_u
    have hne0 : (τ.toFun (nextXY a b s u)).val ≠ 0 := by
      intro h
      have heq := τ.injective (Fin.ext h |>.trans hτ0.symm)
      have hv := congrArg Fin.val heq
      simp only [nextXY] at hv
      by_cases h1 : 1 ≤ u.val ∧ u.val ≤ a
      · simp only [h1, dite_true] at hv; dsimp at hv; split at hv <;> omega
      · have h2 : a < u.val ∧ u.val ≤ a + b := by omega
        simp only [h1, dite_false, h2, dite_true] at hv; dsimp at hv; split at hv <;> omega
    simp only [deltaAdj] at hadj_ru
    have hru0 : (τ.toFun u).val ≠ 0 := by omega
    apply Fin.ext
    by_cases h1 : (τ.toFun u).val ≤ a
    · have hru1 : 1 ≤ (τ.toFun u).val ∧ (τ.toFun u).val ≤ a := by omega
      simp only [hru0, ite_false, h1, ite_true, decide_eq_true_eq] at hadj_ru
      simp only [nextXY, hru1, dite_true]
      rcases hadj_ru with h0 | hok
      · exact absurd h0 hne0
      · exact hok
    · have hru1 : ¬(1 ≤ (τ.toFun u).val ∧ (τ.toFun u).val ≤ a) := by omega
      have hru2 : a < (τ.toFun u).val ∧ (τ.toFun u).val ≤ a + b := by omega
      simp only [hru0, ite_false, h1, hru.2, ite_true, decide_eq_true_eq] at hadj_ru
      simp only [nextXY, hru1, dite_false, hru2, dite_true]
      rcases hadj_ru with h0 | hok
      · exact absurd h0 hne0
      · exact hok
  have hτ_iter : ∀ k u, 1 ≤ u.val ∧ u.val ≤ a + b →
      τ.toFun (iter (nextXY a b s) k u) = iter (nextXY a b s) k (τ.toFun u) := by
    intro k
    induction k with
    | zero => intro u _; rfl
    | succ k ih =>
      intro u hu
      simp only [iter]
      have hnext_in : 1 ≤ (nextXY a b s u).val ∧ (nextXY a b s u).val ≤ a + b := by
        simp only [nextXY]
        by_cases h1 : 1 ≤ u.val ∧ u.val ≤ a
        · simp only [h1, dite_true]; dsimp; split <;> omega
        · have h2 : a < u.val ∧ u.val ≤ a + b := by omega
          simp only [h1, dite_false, h2, dite_true]; dsimp; split <;> omega
      rw [ih (nextXY a b s u) hnext_in, hτ_nextXY u hu]
  -- 4. `τ x_0 ∈ X` (cannot be in `Y` because `b = a + 1`!)
  have hx0_inX : 1 ≤ (τ.toFun ⟨1, by omega⟩).val ∧ (τ.toFun ⟨1, by omega⟩).val ≤ a := by
    have hxy := hτXY ⟨1, by omega⟩ (by dsimp; omega)
    apply Classical.byContradiction
    intro hnotX
    have hY : a < (τ.toFun ⟨1, by omega⟩).val ∧ (τ.toFun ⟨1, by omega⟩).val ≤ a + b := by omega
    let j := (τ.toFun ⟨1, by omega⟩).val - (1 + a)
    have hj : j < b := by omega
    have hτx0 : τ.toFun ⟨1, by omega⟩ = ⟨1 + a + j, by omega⟩ := Fin.ext (by dsimp [j]; omega)
    have hfix : iter (nextXY a b s) a ⟨1, by omega⟩ = ⟨1, by omega⟩ := by
      have h := iter_nextXY_X (a := a) (b := b) (s := s) ha a 0 (by omega)
      simpa [Nat.zero_add, Nat.mod_self] using h
    have h1 : iter (nextXY a b s) a (τ.toFun ⟨1, by omega⟩) = τ.toFun ⟨1, by omega⟩ := by
      rw [← hτ_iter a ⟨1, by omega⟩ (by dsimp; omega), hfix]
    rw [hτx0, iter_nextXY_Y (by omega) a j hj] at h1
    have hv := congrArg Fin.val h1
    dsimp at hv
    have hmod : (j + a) % b ≠ j := by
      by_cases hj0 : j = 0
      · rw [hj0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
      · have heq : j + a = b + (j - 1) := by omega
        rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
    omega
  let c : Fin a := ⟨(τ.toFun ⟨1, by omega⟩).val - 1, by omega⟩
  have hτX : ∀ i (hi : i < a),
      τ.toFun ⟨1 + i, by omega⟩ = ⟨1 + (i + c.val) % a, by
        have := Nat.mod_lt (i + c.val) (by omega : 0 < a); omega⟩ := by
    intro i hi
    have h1 : (⟨1 + i, by omega⟩ : Fin (1 + a + b + s)) = iter (nextXY a b s) i ⟨1, by omega⟩ := by
      rw [iter_nextXY_X ha i 0 (by omega)]
      apply Fin.ext; simp [Nat.mod_eq_of_lt hi]
    rw [h1, hτ_iter i ⟨1, by omega⟩ (by dsimp; omega)]
    have hbase : τ.toFun ⟨1, by omega⟩ = ⟨1 + c.val, by omega⟩ := Fin.ext (by dsimp [c]; omega)
    rw [hbase, iter_nextXY_X ha i c.val c.isLt]
    apply Fin.ext; simp [Nat.add_comm]
  -- 5. `τ y_0 ∈ Y` (cannot be in `X` by injectivity since `τ(X) = X`!)
  have hy0_inY : a < (τ.toFun ⟨1 + a, by omega⟩).val ∧ (τ.toFun ⟨1 + a, by omega⟩).val ≤ a + b := by
    have hxy := hτXY ⟨1 + a, by omega⟩ (by dsimp; omega)
    apply Classical.byContradiction
    intro hnotY
    have hX : 1 ≤ (τ.toFun ⟨1 + a, by omega⟩).val ∧ (τ.toFun ⟨1 + a, by omega⟩).val ≤ a := by omega
    let t := (τ.toFun ⟨1 + a, by omega⟩).val - 1
    have ht : t < a := by omega
    let i := (t + (a - c.val)) % a
    have hi : i < a := Nat.mod_lt _ (by omega)
    have hhit : τ.toFun ⟨1 + i, by omega⟩ = τ.toFun ⟨1 + a, by omega⟩ := by
      rw [hτX i hi]
      apply Fin.ext
      have hmod : (i + c.val) % a = t := by
        simp only [i]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hadd : t + (a - c.val) + c.val = t + a := by have := c.isLt; omega
        rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt ht]
      dsimp [t]; omega
    have := congrArg Fin.val (τ.injective hhit)
    dsimp at this; omega
  let d : Fin b := ⟨(τ.toFun ⟨1 + a, by omega⟩).val - (1 + a), by omega⟩
  have hτY : ∀ j (hj : j < b),
      τ.toFun ⟨1 + a + j, by omega⟩ = ⟨1 + a + (j + d.val) % b, by
        have := Nat.mod_lt (j + d.val) (by omega : 0 < b); omega⟩ := by
    intro j hj
    have h1 : (⟨1 + a + j, by omega⟩ : Fin (1 + a + b + s)) = iter (nextXY a b s) j ⟨1 + a, by omega⟩ := by
      have h2 := iter_nextXY_Y (a := a) (b := b) (s := s) (by omega) j 0 (by omega)
      simp only [Nat.add_zero] at h2
      rw [h2]
      apply Fin.ext; simp [Nat.mod_eq_of_lt hj]
    rw [h1, hτ_iter j ⟨1 + a, by omega⟩ (by dsimp; omega)]
    have hbase : τ.toFun ⟨1 + a, by omega⟩ = ⟨1 + a + d.val, by omega⟩ := Fin.ext (by dsimp [d]; omega)
    rw [hbase, iter_nextXY_Y (by omega) j d.val d.isLt]
    apply Fin.ext; simp [Nat.add_comm]
  exact ⟨hτ0, ⟨c, hτX⟩, ⟨d, hτY⟩, hτZ_all⟩

def digraphAutEquiv {a b s : Nat} (ha : 6 ≤ a) (hb : b = a + 1) (hs : 7 ≤ s) :
    Equiv (DigraphAut a b s) (Fin a × Fin b) :=
  let hStruct := digraphAut_structure ha hb hs
  { toFun := fun τ =>
      let h := hStruct τ
      have hx : 1 ≤ (τ.toFun ⟨1, by omega⟩).val ∧ (τ.toFun ⟨1, by omega⟩).val ≤ a := by
        rcases h.2.1 with ⟨c, hc⟩
        have h0 := hc 0 (by omega)
        have hlt := Nat.mod_lt (0 + c.val) (by omega : 0 < a)
        have hv := congrArg Fin.val h0
        dsimp at hv; omega
      have hy : a < (τ.toFun ⟨1 + a, by omega⟩).val ∧ (τ.toFun ⟨1 + a, by omega⟩).val ≤ a + b := by
        rcases h.2.2.1 with ⟨d, hd⟩
        have h0 := hd 0 (by omega)
        have hlt := Nat.mod_lt (0 + d.val) (by omega : 0 < b)
        have hv := congrArg Fin.val h0
        dsimp at hv; omega
      (⟨(τ.toFun ⟨1, by omega⟩).val - 1, by omega⟩,
       ⟨(τ.toFun ⟨1 + a, by omega⟩).val - (1 + a), by omega⟩)
    invFun := digraphAutFromPair ha hb hs
    left_inv := fun τ => by
      apply DigraphAut.ext
      funext u
      rcases hStruct τ with ⟨h0, ⟨c, hc⟩, ⟨d, hd⟩, hZ⟩
      have hc0 : (τ.toFun ⟨1, by omega⟩).val - 1 = c.val := by
        have := congrArg Fin.val (hc 0 (by omega))
        dsimp at this
        rw [Nat.zero_add, Nat.mod_eq_of_lt c.isLt] at this; omega
      have hd0 : (τ.toFun ⟨1 + a, by omega⟩).val - (1 + a) = d.val := by
        have := congrArg Fin.val (hd 0 (by omega))
        dsimp at this
        rw [Nat.zero_add, Nat.mod_eq_of_lt d.isLt] at this; omega
      simp only [digraphAutFromPair, hc0, hd0]
      by_cases h1 : 1 ≤ u.val ∧ u.val ≤ a
      · simp only [h1, dite_true]
        have hu : u = ⟨1 + (u.val - 1), by omega⟩ := Fin.ext (by dsimp; omega)
        have hcu := hc (u.val - 1) (by omega)
        rw [← hu] at hcu
        exact hcu.symm
      · by_cases h2 : a < u.val ∧ u.val ≤ a + b
        · simp only [h1, dite_false, h2, dite_true]
          have hu : u = ⟨1 + a + (u.val - (1 + a)), by omega⟩ := Fin.ext (by dsimp; omega)
          have hdu := hd (u.val - (1 + a)) (by omega)
          rw [← hu] at hdu
          exact hdu.symm
        · simp only [h1, dite_false, h2]
          by_cases hu0 : u.val = 0
          · have hu : u = ⟨0, by omega⟩ := Fin.ext hu0
            rw [hu, h0]
          · exact (hZ u (by omega)).symm
    right_inv := fun cd => by
      rcases cd with ⟨c, d⟩
      apply Prod.ext
      · apply Fin.ext
        simp only [digraphAutFromPair]
        have h1 : 1 ≤ 1 ∧ 1 ≤ a := by omega
        simp only [h1, and_self, dite_true, Nat.sub_self, Nat.zero_add, Nat.mod_eq_of_lt c.isLt]
        omega
      · apply Fin.ext
        simp only [digraphAutFromPair]
        have h1 : ¬(1 ≤ 1 + a ∧ 1 + a ≤ a) := by omega
        have h2 : a < 1 + a ∧ 1 + a ≤ a + b := by omega
        simp only [h1, dite_false, h2, and_self, dite_true, Nat.sub_self, Nat.zero_add, Nat.mod_eq_of_lt d.isLt]
        omega }

/-! ### Bijection `AlgAut (perfectMatrix a b s) ≃ DigraphAut a b s` -/

theorem perfect_squares_linIndep {a b s : Nat} (c : Fin (2 * (1 + a + b + s)) → K)
    (h : ∀ k, finSum (fun r => F.mul (c r) (perfectMatrix (K := K) a b s r k)) = F.zero) :
    ∀ r, c r = F.zero := by
  let m := 1 + a + b + s
  let ω := perfectMatrix (K := K) a b s
  have hUnp : ∀ r : Fin (2 * m), r.val < m → c r = F.zero := by
    intro r hr
    have hk := h ⟨r.val + m, by omega⟩
    rw [finSum.single r] at hk
    · have hnot : ¬(r.val + m < m) := by omega
      have hω : ω r ⟨r.val + m, by omega⟩ = F.one := by simp [ω, perfectMatrix, m, hr, hnot]
      change F.mul (c r) (ω r ⟨r.val + m, by omega⟩) = F.zero at hk
      rw [hω, Field.mul_one] at hk
      exact hk
    · intro i hir
      have hnot : ¬(r.val + m < m) := by omega
      by_cases hi : i.val < m
      · have hne : i.val ≠ r.val := fun h' => hir (Fin.ext h')
        have hω : ω i ⟨r.val + m, by omega⟩ = F.zero := by simp [ω, perfectMatrix, m, hi, hnot, hne]
        change F.mul (c i) (ω i ⟨r.val + m, by omega⟩) = F.zero
        rw [hω, Field.mul_zero]
      · have hne : r.val + (1 + a + b + s) + (1 + a + b + s) ≠ i.val := by have := i.isLt; omega
        have hω : ω i ⟨r.val + m, by omega⟩ = F.zero := by simp [ω, perfectMatrix, m, hi, hne]
        change F.mul (c i) (ω i ⟨r.val + m, by omega⟩) = F.zero
        rw [hω, Field.mul_zero]
  intro r
  by_cases hr : r.val < m
  · exact hUnp r hr
  · have hk := h ⟨r.val - m, by omega⟩
    rw [finSum.single r] at hk
    · have hω : ω r ⟨r.val - m, by omega⟩ = F.one := by
        have heq : r.val - m + m = r.val := by omega
        simp [ω, perfectMatrix, m, hr, heq]
      change F.mul (c r) (ω r ⟨r.val - m, by omega⟩) = F.zero at hk
      rw [hω, Field.mul_one] at hk
      exact hk
    · intro i hir
      by_cases hi : i.val < m
      · rw [hUnp i hi, Field.zero_mul]
      · have hne : r.val - m + m ≠ i.val := fun h' => hir (Fin.ext (by omega))
        have hω : ω i ⟨r.val - m, by omega⟩ = F.zero := by simp [ω, perfectMatrix, m, hi, hne]
        change F.mul (c i) (ω i ⟨r.val - m, by omega⟩) = F.zero
        rw [hω, Field.mul_zero]

def perfectAutFromDigraph {a b s : Nat} (τ : DigraphAut a b s) :
    AlgAut (perfectMatrix (K := K) a b s) :=
  let m := 1 + a + b + s
  let ω := perfectMatrix (K := K) a b s
  let σ : Fin (2 * m) → Fin (2 * m) := fun i =>
    if hi : i.val < m then ⟨(τ.toFun ⟨i.val, hi⟩).val, by omega⟩
    else ⟨(τ.toFun ⟨i.val - m, by omega⟩).val + m, by omega⟩
  let σi : Fin (2 * m) → Fin (2 * m) := fun i =>
    if hi : i.val < m then ⟨(τ.invFun ⟨i.val, hi⟩).val, by omega⟩
    else ⟨(τ.invFun ⟨i.val - m, by omega⟩).val + m, by omega⟩
  have hlr : ∀ i, σi (σ i) = i := by
    intro i; apply Fin.ext
    by_cases hi : i.val < m
    · have hlt : (τ.toFun ⟨i.val, hi⟩).val < m := (τ.toFun ⟨i.val, hi⟩).isLt
      simp only [σ, σi, dif_pos hi, dif_pos hlt]
      show (τ.invFun (τ.toFun ⟨i.val, hi⟩)).val = i.val
      rw [τ.left_inv]
    · have hlt := (τ.toFun ⟨i.val - m, by omega⟩).isLt
      have hnot : ¬((τ.toFun ⟨i.val - m, by omega⟩).val + m < m) := by omega
      simp only [σ, σi, dif_neg hi, dif_neg hnot]
      have hsub : (τ.toFun ⟨i.val - m, by omega⟩).val + m - m = (τ.toFun ⟨i.val - m, by omega⟩).val := by omega
      have hfin : (⟨(τ.toFun ⟨i.val - m, by omega⟩).val + m - m, by omega⟩ : Fin m) =
          τ.toFun ⟨i.val - m, by omega⟩ := Fin.ext hsub
      rw [hfin, τ.left_inv]; dsimp; omega
  have hrl : ∀ i, σ (σi i) = i := by
    intro i; apply Fin.ext
    by_cases hi : i.val < m
    · have hlt : (τ.invFun ⟨i.val, hi⟩).val < m := (τ.invFun ⟨i.val, hi⟩).isLt
      simp only [σ, σi, dif_pos hi, dif_pos hlt]
      show (τ.toFun (τ.invFun ⟨i.val, hi⟩)).val = i.val
      rw [τ.right_inv]
    · have hlt := (τ.invFun ⟨i.val - m, by omega⟩).isLt
      have hnot : ¬((τ.invFun ⟨i.val - m, by omega⟩).val + m < m) := by omega
      simp only [σ, σi, dif_neg hi, dif_neg hnot]
      have hsub : (τ.invFun ⟨i.val - m, by omega⟩).val + m - m = (τ.invFun ⟨i.val - m, by omega⟩).val := by omega
      have hfin : (⟨(τ.invFun ⟨i.val - m, by omega⟩).val + m - m, by omega⟩ : Fin m) =
          τ.invFun ⟨i.val - m, by omega⟩ := Fin.ext hsub
      rw [hfin, τ.right_inv]; dsimp; omega
  have hω_pres : ∀ i j, ω (σ i) (σ j) = ω i j := by
    intro i j
    by_cases hi : i.val < m <;> by_cases hj : j.val < m
    · have hsi := (τ.toFun ⟨i.val, hi⟩).isLt
      have hsj := (τ.toFun ⟨j.val, hj⟩).isLt
      simp only [ω, perfectMatrix, σ, m, hi, hj, dite_true, hsi, hsj]
      have h1 : (τ.toFun ⟨i.val, hi⟩).val = (τ.toFun ⟨j.val, hj⟩).val ↔ i.val = j.val := by
        constructor
        · intro h; exact congrArg (fun x : Fin m => x.val) (τ.injective (Fin.ext h))
        · intro h; exact congrArg (fun x : Fin m => x.val) (congrArg τ.toFun (Fin.ext h))
      have h2 := τ.map_adj ⟨i.val, hi⟩ ⟨j.val, hj⟩
      simp only [h1, h2]
    · have hsi := (τ.toFun ⟨i.val, hi⟩).isLt
      have hnotj : ¬((τ.toFun ⟨j.val - m, by omega⟩).val + m < m) := by omega
      simp only [ω, perfectMatrix, σ, m, hi, hj, dite_true, dite_false, hsi, hnotj]
      have h1 : (τ.toFun ⟨i.val, hi⟩).val + m = (τ.toFun ⟨j.val - m, by omega⟩).val + m ↔ i.val + m = j.val := by
        constructor
        · intro h
          have heq : (τ.toFun ⟨i.val, hi⟩).val = (τ.toFun ⟨j.val - m, by omega⟩).val := by omega
          have heq2 := congrArg (fun x : Fin m => x.val) (τ.injective (Fin.ext heq))
          change i.val = j.val - m at heq2; omega
        · intro h
          have heq : (⟨i.val, hi⟩ : Fin m) = ⟨j.val - m, by omega⟩ := Fin.ext (by show i.val = j.val - m; omega)
          rw [heq]
      simp only [h1, m]
    · have hnoti : ¬((τ.toFun ⟨i.val - m, by omega⟩).val + m < m) := by omega
      simp only [ω, perfectMatrix, σ, m, hi, hj, dite_true, dite_false, hnoti]
      have h1 : (τ.toFun ⟨j.val, hj⟩).val + m = (τ.toFun ⟨i.val - m, by omega⟩).val + m ↔ j.val + m = i.val := by
        constructor
        · intro h
          have heq : (τ.toFun ⟨j.val, hj⟩).val = (τ.toFun ⟨i.val - m, by omega⟩).val := by omega
          have heq2 := congrArg (fun x : Fin m => x.val) (τ.injective (Fin.ext heq))
          change j.val = i.val - m at heq2; omega
        · intro h
          have heq : (⟨j.val, hj⟩ : Fin m) = ⟨i.val - m, by omega⟩ := Fin.ext (by show j.val = i.val - m; omega)
          rw [heq]
      simp only [h1, m]
    · have hnoti : ¬((τ.toFun ⟨i.val - m, by omega⟩).val + m < m) := by omega
      have hlti := (τ.toFun ⟨i.val - m, by omega⟩).isLt
      have hltj := (τ.toFun ⟨j.val - m, by omega⟩).isLt
      have hi_lt := i.isLt
      simp only [ω, perfectMatrix, σ, m, hi, hj, dite_false, hnoti]
      have h1 : ¬((τ.toFun ⟨j.val - (1 + a + b + s), by omega⟩).val + (1 + a + b + s) + (1 + a + b + s) =
                  (τ.toFun ⟨i.val - (1 + a + b + s), by omega⟩).val + (1 + a + b + s)) := by omega
      have h2 : ¬(j.val + (1 + a + b + s) = i.val) := by omega
      rw [if_neg h1, if_neg h2]
  -- Permutation linear map `x ↦ (fun k => x (σi k))`
  { toFun := fun x k => x (σi k)
    invFun := fun y k => y (σ k)
    left_inv := fun x => by funext k; simp [hlr]
    right_inv := fun y => by funext k; simp [hrl]
    map_add := fun _ _ => rfl
    map_smul := fun _ _ => rfl
    map_mul := fun x y => by
      funext k
      simp only [evoMul]
      -- Reindex `finSum` by bijection `σ`!
      have hbij : ∀ (f : Fin (2 * m) → K),
          finSum (fun i => f (σ i)) = finSum f := by
        intro f
        -- Prove via `finSum_perm` using `σ` and `σi`
        have hstep : ∀ (g : Fin (2 * m) → K),
            finSum g = finSum (fun i => finSum (fun j => if σ i = j then g j else F.zero)) := by
          intro g
          rw [finSum.swap]
          apply finSum.congr; intro j
          rw [finSum.single (σi j)]
          · simp [hrl]
          · intro i hi
            have hne : σ i ≠ j := fun h => hi (by rw [← h, hlr])
            simp [hne]
        rw [hstep f]
        apply finSum.congr; intro i
        rw [finSum.single (σ i)]
        · simp
        · intro j hj
          have hne : σ i ≠ j := fun h => hj h.symm
          simp [hne]
      rw [← hbij (fun i => F.mul (ω i k) (F.mul (x (σi i)) (y (σi i))))]
      apply finSum.congr; intro i
      rw [hlr i]
      have hω' : ω (σ i) k = ω i (σi k) := by
        have := hω_pres i (σi k)
        rw [hrl k] at this
        exact this
      rw [hω'] }

theorem perfectAut_exists_digraph {a b s : Nat} (ha : 6 ≤ a) (hb : b = a + 1) (hs : 7 ≤ s)
  (φ : AlgAut (perfectMatrix (K := K) a b s)) :
  ∃ τ : DigraphAut a b s, φ = perfectAutFromDigraph τ := by
  classical
  let m := 1 + a + b + s
  let ω := perfectMatrix (K := K) a b s
  let P := φ.toMatrix
  -- Step 1: `P i r * P j r = 0` for all `i ≠ j` and all `r`
  have hOrth : ∀ (i j r : Fin (2 * m)), i ≠ j → F.mul (P i r) (P j r) = F.zero := by
    intro i j r hij
    have hmul : evoMul ω (φ.toFun (stdBasis i)) (φ.toFun (stdBasis j)) = vecZero := by
      rw [← φ.map_mul, evoMul_stdBasis_ne _ hij, φ.map_zero]
    exact perfect_squares_linIndep (fun t => F.mul (P i t) (P j t)) (fun k => by
      have hk := congrFun hmul k
      simp only [evoMul, vecZero] at hk
      rw [← hk]
      apply finSum.congr; intro t
      exact F.mul_comm _ _) r
  have hRowNe : ∀ i : Fin (2 * m), ∃ r : Fin (2 * m), P i r ≠ F.zero := by
    intro i
    apply Classical.byContradiction
    intro hall
    have hzero : φ.toFun (stdBasis i) = vecZero := by
      funext r
      apply Classical.byContradiction
      intro hne
      exact hall ⟨r, hne⟩
    have h1 : stdBasis (K := K) i = vecZero := by
      calc stdBasis i = φ.invFun (φ.toFun (stdBasis i)) := (φ.left_inv _).symm
        _ = φ.invFun vecZero := congrArg φ.invFun hzero
        _ = vecZero := φ.symm.map_zero
    have h01 := congrFun h1 i
    simp [stdBasis, vecZero] at h01
    exact F.zero_ne_one h01.symm
  have hColNe : ∀ r : Fin (2 * m), ∃ i : Fin (2 * m), P i r ≠ F.zero := by
    intro r
    apply Classical.byContradiction
    intro hall
    have h1 : φ.toFun (φ.invFun (stdBasis r)) r = F.one := by
      rw [φ.right_inv]; simp [stdBasis]
    rw [φ.apply_eq_finSum] at h1
    have h0 : finSum (fun i => F.mul (φ.invFun (stdBasis r) i) (P i r)) = F.zero := by
      rw [finSum.congr (g := fun _ => F.zero)]
      · exact finSum.zero (2 * m)
      · intro i
        have hpi : P i r = F.zero := by
          apply Classical.byContradiction
          intro hne; exact hall ⟨i, hne⟩
        rw [hpi, Field.mul_zero]
    exact F.zero_ne_one (h0.symm.trans h1)
  let colRow : Fin (2 * m) → Fin (2 * m) := fun r => Classical.choose (hColNe r)
  have hColRow_ne : ∀ r, P (colRow r) r ≠ F.zero := fun r => Classical.choose_spec (hColNe r)
  have hColRow_uniq : ∀ i r, P i r ≠ F.zero → i = colRow r := by
    intro i r hne
    apply Classical.byContradiction
    intro hij
    rcases Field.mul_eq_zero (hOrth i (colRow r) r hij) with h1 | h2
    · exact hne h1
    · exact hColRow_ne r h2
  have hOrthInv : ∀ (r₁ r₂ j : Fin (2 * m)), r₁ ≠ r₂ →
      F.mul (φ.symm.toMatrix r₁ j) (φ.symm.toMatrix r₂ j) = F.zero := by
    intro r₁ r₂ j hne
    have hmul : evoMul ω (φ.symm.toFun (stdBasis r₁)) (φ.symm.toFun (stdBasis r₂)) = vecZero := by
      rw [← φ.symm.map_mul, evoMul_stdBasis_ne _ hne, φ.symm.map_zero]
    exact perfect_squares_linIndep (fun t => F.mul (φ.symm.toMatrix r₁ t) (φ.symm.toMatrix r₂ t))
      (fun k => by
        have hk := congrFun hmul k
        simp only [evoMul, vecZero] at hk
        rw [← hk]
        apply finSum.congr; intro t
        exact F.mul_comm _ _) j
  have hRowUniq : ∀ i r₁ r₂, P i r₁ ≠ F.zero → P i r₂ ≠ F.zero → r₁ = r₂ := by
    intro i r₁ r₂ h1 h2
    apply Classical.byContradiction
    intro hne
    have hQne : ∀ r, P i r ≠ F.zero → φ.symm.toMatrix r i ≠ F.zero := by
      intro r hpr hq0
      have hrr : φ.toFun (φ.symm.toFun (stdBasis r)) r = F.one := by
        change φ.toFun (φ.invFun (stdBasis r)) r = F.one
        rw [φ.right_inv]; simp [stdBasis]
      rw [φ.apply_eq_finSum] at hrr
      have h0 : finSum (fun j => F.mul (φ.symm.toMatrix r j) (P j r)) = F.zero := by
        rw [finSum.congr (g := fun _ => F.zero)]
        · exact finSum.zero (2 * m)
        · intro j
          by_cases hji : j = i
          · subst hji; rw [hq0, Field.zero_mul]
          · have hp0 : P j r = F.zero := by
              rcases Field.mul_eq_zero (hOrth j i r hji) with h | h
              · exact h
              · exact absurd h hpr
            rw [hp0, Field.mul_zero]
      exact F.zero_ne_one (h0.symm.trans hrr)
    rcases Field.mul_eq_zero (hOrthInv r₁ r₂ i hne) with hq1 | hq2
    · exact hQne r₁ h1 hq1
    · exact hQne r₂ h2 hq2
  let σ : Fin (2 * m) → Fin (2 * m) := fun i => Classical.choose (hRowNe i)
  have hσ_ne : ∀ i, P i (σ i) ≠ F.zero := fun i => Classical.choose_spec (hRowNe i)
  have hP_eq : ∀ i r, P i r = if r = σ i then P i (σ i) else F.zero := by
    intro i r
    by_cases hr : r = σ i
    · subst hr; simp
    · simp only [hr, ite_false]
      apply Classical.byContradiction
      intro hne
      exact hr (hRowUniq i r (σ i) hne (hσ_ne i))
  have hσ_left : ∀ i, colRow (σ i) = i := fun i => (hColRow_uniq i (σ i) (hσ_ne i)).symm
  have hσ_right : ∀ r, σ (colRow r) = r := fun r => hRowUniq (colRow r) (σ (colRow r)) r (hσ_ne _) (hColRow_ne r)
  let t : Fin (2 * m) → K := fun i => P i (σ i)
  have hRel : ∀ x y : Fin (2 * m),
      F.mul (F.mul (t x) (t x)) (ω (σ x) (σ y)) = F.mul (ω x y) (t y) := by
    intro x y
    have hm := congrFun (φ.map_mul (stdBasis x) (stdBasis x)) (σ y)
    rw [φ.apply_eq_finSum, evoMul_stdBasis_self] at hm
    have hLHS : finSum (fun r => F.mul (ω x r) (P r (σ y))) = F.mul (ω x y) (t y) := by
      rw [finSum.single y]
      intro r hry
      have hne : σ y ≠ σ r := fun h => hry (by
        have := congrArg colRow h; simpa [hσ_left] using this.symm)
      rw [hP_eq r (σ y), if_neg hne, Field.mul_zero]
    have hRHS : evoMul ω (φ.toFun (stdBasis x)) (φ.toFun (stdBasis x)) (σ y) =
        F.mul (F.mul (t x) (t x)) (ω (σ x) (σ y)) := by
      simp only [evoMul]
      rw [finSum.single (σ x)]
      · exact F.mul_comm _ _
      · intro r hr
        change F.mul (ω r (σ y)) (F.mul (P x r) (P x r)) = F.zero
        rw [hP_eq x r, if_neg hr, Field.zero_mul, Field.mul_zero]
    change finSum (fun r => F.mul (ω x r) (P r (σ y))) =
           evoMul ω (φ.toFun (stdBasis x)) (φ.toFun (stdBasis x)) (σ y) at hm
    rw [hLHS, hRHS] at hm
    exact hm.symm
  have hω_diag : ∀ x : Fin (2 * m), ω x x = if x.val < m then F.one else F.zero := by
    intro x
    by_cases hx : x.val < m
    · simp [ω, perfectMatrix, m, hx]
    · have hne : x.val + m ≠ x.val := by omega
      simp [ω, perfectMatrix, m, hx, hne]
  have hPresUnp : ∀ x : Fin (2 * m), (σ x).val < m ↔ x.val < m := by
    intro x
    have h := hRel x x
    rw [hω_diag x, hω_diag (σ x)] at h
    constructor
    · intro hsx
      apply Classical.byContradiction
      intro hnx
      simp only [hsx, ite_true, Field.mul_one, hnx, ite_false, Field.zero_mul] at h
      rcases Field.mul_eq_zero h with ht0 | ht0 <;> exact hσ_ne x ht0
    · intro hx
      apply Classical.byContradiction
      intro hnsx
      simp only [hnsx, ite_false, Field.mul_zero, hx, ite_true, F.one_mul] at h
      exact hσ_ne x h.symm
  have ht_unp : ∀ x : Fin (2 * m), x.val < m → t x = F.one := by
    intro x hx
    have h := hRel x x
    have hsx := (hPresUnp x).2 hx
    rw [hω_diag x, hω_diag (σ x)] at h
    simp only [hsx, hx, ite_true, Field.mul_one, F.one_mul] at h
    exact Field.eq_one_of_sq_eq_self (hσ_ne x) h
  have hPrimed : ∀ (v : Fin (2 * m)) (hv : v.val < m),
      (σ ⟨v.val + m, by omega⟩).val = (σ v).val + m ∧ t ⟨v.val + m, by omega⟩ = F.one := by
    intro v hv
    have h := hRel v ⟨v.val + m, by omega⟩
    rw [ht_unp v hv, F.one_mul, F.one_mul] at h
    have hnot : ¬(v.val + m < m) := by omega
    have hω1 : ω v ⟨v.val + m, by omega⟩ = F.one := by simp [ω, perfectMatrix, m, hv, hnot]
    rw [hω1, F.one_mul] at h
    have hsv : (σ v).val < m := (hPresUnp v).2 hv
    have hsvm : ¬((σ ⟨v.val + m, by omega⟩).val < m) := fun hlt => hnot ((hPresUnp _).1 hlt)
    have hω2 : ω (σ v) (σ ⟨v.val + m, by omega⟩) =
        if (σ v).val + m = (σ ⟨v.val + m, by omega⟩).val then F.one else F.zero := by
      simp [ω, perfectMatrix, m, hsv, hsvm]
    rw [hω2] at h
    by_cases heq : (σ v).val + m = (σ ⟨v.val + m, by omega⟩).val
    · simp only [heq, ite_true] at h
      exact ⟨heq.symm, h.symm⟩
    · simp only [heq, ite_false] at h
      exact absurd h.symm (hσ_ne ⟨v.val + m, by omega⟩)
  let τ : DigraphAut a b s := {
    toFun := fun u => ⟨(σ ⟨u.val, by omega⟩).val, (hPresUnp ⟨u.val, by omega⟩).2 u.isLt⟩
    invFun := fun v => ⟨(colRow ⟨v.val, by omega⟩).val, by
      have h1 : (σ (colRow ⟨v.val, by omega⟩)).val < m := by rw [hσ_right]; exact v.isLt
      exact (hPresUnp _).1 h1⟩
    left_inv := fun u => by
      apply Fin.ext
      show (colRow (σ ⟨u.val, by omega⟩)).val = u.val
      rw [hσ_left]
    right_inv := fun v => by
      apply Fin.ext
      show (σ (colRow ⟨v.val, by omega⟩)).val = v.val
      rw [hσ_right]
    map_adj := fun u v => by
      have hu : (⟨u.val, by omega⟩ : Fin (2 * m)).val < m := u.isLt
      have hv : (⟨v.val, by omega⟩ : Fin (2 * m)).val < m := v.isLt
      have h := hRel ⟨u.val, by omega⟩ ⟨v.val, by omega⟩
      rw [ht_unp _ hu, ht_unp _ hv, F.one_mul, F.one_mul, Field.mul_one] at h
      have hsu : (σ ⟨u.val, by omega⟩).val < m := (hPresUnp _).2 hu
      have hsv : (σ ⟨v.val, by omega⟩).val < m := (hPresUnp _).2 hv
      simp only [ω, perfectMatrix, m, hu, hv, hsu, hsv, dite_true] at h
      by_cases huv : u = v
      · subst huv
        rw [deltaAdj_irrefl a b s ha hb hs, deltaAdj_irrefl a b s ha hb hs]
      · have hne1 : u.val ≠ v.val := fun heq => huv (Fin.ext heq)
        have hne2 : (σ ⟨u.val, by omega⟩).val ≠ (σ ⟨v.val, by omega⟩).val := fun heq => by
          have := congrArg colRow (Fin.ext heq : σ ⟨u.val, by omega⟩ = σ ⟨v.val, by omega⟩)
          rw [hσ_left, hσ_left] at this
          exact hne1 (congrArg (fun x : Fin (2 * m) => x.val) this)
        simp only [hne1, hne2, false_or] at h
        cases h1 : deltaAdj a b s ⟨(σ ⟨u.val, by omega⟩).val, hsu⟩ ⟨(σ ⟨v.val, by omega⟩).val, hsv⟩ <;>
          cases h2 : deltaAdj a b s u v
        · rfl
        · simp [h1, h2] at h; exact absurd h F.zero_ne_one
        · simp [h1, h2] at h; exact absurd h.symm F.zero_ne_one
        · rfl
  }
  refine ⟨τ, ?_⟩
  apply AlgAut.toMatrix_injective
  funext i j
  simp only [AlgAut.toMatrix, perfectAutFromDigraph]
  have hσ_eq : ∀ r : Fin (2 * m),
      (if hr : r.val < m then (⟨(τ.toFun ⟨r.val, hr⟩).val, by omega⟩ : Fin (2 * m))
       else ⟨(τ.toFun ⟨r.val - m, by omega⟩).val + m, by omega⟩) = σ r := by
    intro r
    apply Fin.ext
    by_cases hr : r.val < m
    · simp [hr, τ]
    · simp only [hr, dite_false, τ]
      have hr' : r = ⟨(r.val - m) + m, by omega⟩ := Fin.ext (by dsimp; omega)
      have hp := (hPrimed ⟨r.val - m, by omega⟩ (by show r.val - m < m; omega)).1
      rw [← hr'] at hp
      exact hp.symm
  have ht_all : ∀ r : Fin (2 * m), t r = F.one := by
    intro r
    by_cases hr : r.val < m
    · exact ht_unp r hr
    · have hr' : r = ⟨(r.val - m) + m, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hr']
      exact (hPrimed ⟨r.val - m, by omega⟩ (by show r.val - m < m; omega)).2
  have hσi_eq : (if hj : j.val < m then (⟨(τ.invFun ⟨j.val, hj⟩).val, by omega⟩ : Fin (2 * m))
      else ⟨(τ.invFun ⟨j.val - m, by omega⟩).val + m, by omega⟩) = colRow j := by
    apply Fin.ext
    by_cases hj : j.val < m
    · simp [hj, τ]
    · simp only [hj, dite_false, τ]
      have hcr_not : ¬((colRow j).val < m) := by
        intro hlt
        have := (hPresUnp (colRow j)).2 hlt
        rw [hσ_right j] at this; omega
      have hcr_eq : colRow j = ⟨((colRow j).val - m) + m, by omega⟩ := Fin.ext (by dsimp; omega)
      have hp := (hPrimed ⟨(colRow j).val - m, by omega⟩ (by show (colRow j).val - m < m; omega)).1
      rw [← hcr_eq, hσ_right j] at hp
      have hσ_sub : σ ⟨(colRow j).val - m, by omega⟩ = ⟨j.val - m, by omega⟩ := Fin.ext (by dsimp; omega)
      have hcol_sub : colRow ⟨j.val - m, by omega⟩ = ⟨(colRow j).val - m, by omega⟩ := by
        rw [← hσ_sub, hσ_left]
      show (colRow ⟨j.val - m, by omega⟩).val + m = (colRow j).val
      rw [hcol_sub]; dsimp; omega
  change P i j = stdBasis i (if hj : j.val < m then ⟨(τ.invFun ⟨j.val, hj⟩).val, by omega⟩
      else ⟨(τ.invFun ⟨j.val - m, by omega⟩).val + m, by omega⟩)
  rw [hσi_eq, hP_eq i j]
  change (if j = σ i then t i else F.zero) = stdBasis i (colRow j)
  rw [ht_all i]
  simp only [stdBasis]
  by_cases hij : j = σ i
  · subst hij; rw [hσ_left i]; simp
  · have hne : colRow j ≠ i := fun h => hij (by rw [← h, hσ_right])
    simp [hij, hne]

noncomputable def perfectAutEquiv {a b s : Nat} (ha : 6 ≤ a) (hb : b = a + 1) (hs : 7 ≤ s) :
    Equiv (AlgAut (perfectMatrix (K := K) a b s)) (DigraphAut a b s) := by
  let m := 1 + a + b + s
  let hMono := perfectAut_exists_digraph (K := K) ha hb hs
  exact {
    toFun := fun φ => Classical.choose (hMono φ)
    invFun := perfectAutFromDigraph
    left_inv := fun φ => (Classical.choose_spec (hMono φ)).symm
    right_inv := fun τ => by
      let τ' := Classical.choose (hMono (perfectAutFromDigraph τ))
      have h : perfectAutFromDigraph (K := K) τ = perfectAutFromDigraph τ' :=
        Classical.choose_spec (hMono (perfectAutFromDigraph τ))
      apply DigraphAut.ext
      funext u
      have hfun : ∀ (τ₀ : DigraphAut a b s) (v : Fin m),
          (perfectAutFromDigraph (K := K) τ₀).toFun (stdBasis ⟨u.val, by omega⟩) ⟨v.val, by omega⟩ =
          if (⟨(τ₀.invFun v).val, by omega⟩ : Fin (2 * m)) = ⟨u.val, by omega⟩ then F.one else F.zero := by
        intro τ₀ v
        have hv : v.val < 1 + a + b + s := v.isLt
        show stdBasis ⟨u.val, by omega⟩
          (if hi : v.val < 1 + a + b + s then ⟨(τ₀.invFun ⟨v.val, hi⟩).val, by omega⟩
           else ⟨(τ₀.invFun ⟨v.val - (1 + a + b + s), by omega⟩).val + (1 + a + b + s), by omega⟩) = _
        split
        · rfl
        · exact absurd hv ‹_›
      have h1 := congrFun (congrFun (congrArg AlgAut.toFun h) (stdBasis ⟨u.val, by omega⟩))
        ⟨(τ.toFun u).val, by omega⟩
      rw [hfun τ (τ.toFun u), hfun τ' (τ.toFun u)] at h1
      have hleft : (⟨(τ.invFun (τ.toFun u)).val, by omega⟩ : Fin (2 * m)) = ⟨u.val, by omega⟩ := by
        apply Fin.ext
        show (τ.invFun (τ.toFun u)).val = u.val
        rw [τ.left_inv]
      rw [hleft] at h1
      simp only [ite_true] at h1
      split at h1
      · rename_i heq
        have hv : (τ'.invFun (τ.toFun u)).val = u.val :=
          congrArg (fun x : Fin (2 * m) => x.val) heq
        have heq2 : τ'.invFun (τ.toFun u) = u := Fin.ext hv
        have heq3 := congrArg τ'.toFun heq2
        rw [τ'.right_inv] at heq3
        exact heq3.symm
      · exact absurd h1.symm F.zero_ne_one
  }

/-! ### Main Perfect and Non-Degenerate Theorems: Image of `f` is `ℚ_{>0}` -/

theorem perfect_growth_image {K : Type} [FF : FiniteField K]
    (p r : Nat) (hp : 0 < p) (hr : 0 < r) :
    ∃ (n : Nat) (ω : Fin n → Fin n → K) (M : Nat),
      0 < n ∧ IsPerfect ω ∧ IsNonDegenerate ω ∧ HasCard (AlgAut ω) M ∧ M * r = p * n := by
  let N : Nat := 3
  let a : Nat := 2 * p * N
  let b : Nat := 2 * p * N + 1
  have ha : 6 ≤ a := by omega
  have hb : b = a + 1 := rfl
  have hrNb : 1 + a + b + 7 ≤ r * N * b := by
    have h1 : 1 * N * b ≤ r * N * b := Nat.mul_le_mul_right b (Nat.mul_le_mul_right N hr)
    have h2 : 1 * N * b = 3 * (6 * p + 1) := by simp [N, b]; omega
    have h3 : 1 + a + b + 7 = 12 * p + 9 := by simp [a, b, N]; omega
    omega
  let s : Nat := r * N * b - (1 + a + b)
  have hs : 7 ≤ s := by omega
  have hm : 1 + a + b + s = r * N * b := by omega
  refine ⟨2 * (1 + a + b + s), perfectMatrix a b s, a * b, by omega,
    perfectMatrix_isPerfect a b s, perfectMatrix_isNonDegenerate a b s, ?_, ?_⟩
  · have h1 : HasCard (DigraphAut a b s) (a * b) :=
      HasCard.of_equiv (digraphAutEquiv ha hb hs) (HasCard.prod (HasCard.fin a) (HasCard.fin b))
    exact HasCard.of_equiv (perfectAutEquiv ha hb hs) h1
  · rw [hm]
    simp only [a]
    ac_rfl

theorem nondegenerate_growth_image {K : Type} [FF : FiniteField K]
    (p r : Nat) (hp : 0 < p) (hr : 0 < r) :
    ∃ (n : Nat) (ω : Fin n → Fin n → K) (M : Nat),
      0 < n ∧ IsNonDegenerate ω ∧ HasCard (AlgAut ω) M ∧ M * r = p * n := by
  rcases perfect_growth_image (K := K) p r hp hr with ⟨n, ω, M, hn, _, hnd, hcard, hrat⟩
  exact ⟨n, ω, M, hn, hnd, hcard, hrat⟩

end PerfectPart

/-! ## Section 6: Complete Resolution of Question 34 & Concrete Finite Field Instances -/

/-- **Complete Resolution of Question 34 (`q:growth`, arXiv:2610.22248)**:
Over every finite field `K`, the growth function `f(X) = |Aut(X)| / dim(X)` maps every
nonzero finite-dimensional evolution `K`-algebra into `ℚ_{>0}`, and its image is
**all of `ℚ_{>0}`** on each of the three classes:
1. perfect evolution `K`-algebras,
2. non-degenerate evolution `K`-algebras,
3. nilpotent evolution `K`-algebras. -/
theorem question34_growth_over_finite_fields {K : Type} [FF : FiniteField K] :
    (∀ (n : Nat) (ω : Fin n → Fin n → K), ∃ M, 0 < M ∧ HasCard (AlgAut ω) M) ∧
    (∀ (p r : Nat), 0 < p → 0 < r →
      ∃ (n : Nat) (ω : Fin n → Fin n → K) (M : Nat),
        0 < n ∧ IsPerfect ω ∧ HasCard (AlgAut ω) M ∧ M * r = p * n) ∧
    (∀ (p r : Nat), 0 < p → 0 < r →
      ∃ (n : Nat) (ω : Fin n → Fin n → K) (M : Nat),
        0 < n ∧ IsNonDegenerate ω ∧ HasCard (AlgAut ω) M ∧ M * r = p * n) ∧
    (∀ (p r : Nat), 0 < p → 0 < r →
      ∃ (n : Nat) (ω : Fin n → Fin n → K) (M : Nat),
        0 < n ∧ IsNilpotent ω ∧ HasCard (AlgAut ω) M ∧ M * r = p * n) :=
  ⟨fun _ ω => growth_finite_and_pos ω,
   fun p r hp hr => by
     rcases perfect_growth_image (K := K) p r hp hr with ⟨n, ω, M, hn, hperf, _, hcard, hrat⟩
     exact ⟨n, ω, M, hn, hperf, hcard, hrat⟩,
   fun p r hp hr => nondegenerate_growth_image p r hp hr,
   fun p r hp hr => nilpotent_growth_image p r hp hr⟩

/-! ### Concrete Non-Vacuity Instances: `𝔽₂` and `𝔽₃` -/

instance instFiniteFieldF2 : FiniteField (Fin 2) where
  zero := ⟨0, by decide⟩
  one := ⟨1, by decide⟩
  add a b := ⟨(a.val + b.val) % 2, Nat.mod_lt _ (by decide)⟩
  neg a := a
  mul a b := ⟨(a.val * b.val) % 2, Nat.mod_lt _ (by decide)⟩
  inv a := a
  add_assoc a b c := by revert a b c; decide
  add_comm a b := by revert a b; decide
  zero_add a := by revert a; decide
  add_neg a := by revert a; decide
  mul_assoc a b c := by revert a b c; decide
  mul_comm a b := by revert a b; decide
  one_mul a := by revert a; decide
  left_distrib a b c := by revert a b c; decide
  zero_ne_one := by decide
  mul_inv a := by revert a; decide
  card := 2
  hasCard := HasCard.fin 2

instance instFiniteFieldF3 : FiniteField (Fin 3) where
  zero := ⟨0, by decide⟩
  one := ⟨1, by decide⟩
  add a b := ⟨(a.val + b.val) % 3, Nat.mod_lt _ (by decide)⟩
  neg a := ⟨(3 - a.val) % 3, Nat.mod_lt _ (by decide)⟩
  mul a b := ⟨(a.val * b.val) % 3, Nat.mod_lt _ (by decide)⟩
  inv a := a
  add_assoc a b c := by revert a b c; decide
  add_comm a b := by revert a b; decide
  zero_add a := by revert a; decide
  add_neg a := by revert a; decide
  mul_assoc a b c := by revert a b c; decide
  mul_comm a b := by revert a b; decide
  one_mul a := by revert a; decide
  left_distrib a b c := by revert a b c; decide
  zero_ne_one := by decide
  mul_inv a := by revert a; decide
  card := 3
  hasCard := HasCard.fin 3

end EvoGrowth

#print axioms EvoGrowth.question34_growth_over_finite_fields
#print axioms EvoGrowth.nilpotent_growth_image
#print axioms EvoGrowth.perfect_growth_image
#print axioms EvoGrowth.nondegenerate_growth_image
#print axioms EvoGrowth.growth_finite_and_pos



