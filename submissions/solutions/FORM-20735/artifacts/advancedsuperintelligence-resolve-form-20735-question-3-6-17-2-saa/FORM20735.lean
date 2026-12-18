import Mathlib.Tactic

namespace FORM20735

/-- A nonempty word equal to its own reverse. -/
def IsNonemptyPal {α : Type*} (p : List α) : Prop :=
  p ≠ [] ∧ p.reverse = p

/-- A decomposition of `w` into a list `ps` of nonempty palindromes whose concatenation is `w`. -/
def IsPalDecomp {α : Type*} (ps : List (List α)) (w : List α) : Prop :=
  (∀ p ∈ ps, IsNonemptyPal p) ∧ ps.flatten = w

/-- Every list has a trivial singleton palindrome decomposition of length `w.length`. -/
lemma exists_palDecomp {α : Type*} (w : List α) :
    ∃ k : ℕ, ∃ ps : List (List α), ps.length = k ∧ IsPalDecomp ps w := by
  refine ⟨w.length, w.map (fun x => [x]), List.length_map _, ?_⟩
  constructor
  · intro p hp
    rw [List.mem_map] at hp
    rcases hp with ⟨x, _, rfl⟩
    exact ⟨by simp, rfl⟩
  · induction w with
    | nil => simp
    | cons x xs ih => simp [ih]

/-- The palindromic length `PL(w)` is the minimum number of nonempty palindromes concatenating to `w`. -/
noncomputable def palLen {α : Type*} (w : List α) : ℕ :=
  @Nat.find (fun k => ∃ ps : List (List α), ps.length = k ∧ IsPalDecomp ps w)
    (Classical.decPred _) (exists_palDecomp w)

lemma palLen_spec {α : Type*} (w : List α) :
    ∃ ps : List (List α), ps.length = palLen w ∧ IsPalDecomp ps w :=
  @Nat.find_spec (fun k => ∃ ps : List (List α), ps.length = k ∧ IsPalDecomp ps w)
    (Classical.decPred _) (exists_palDecomp w)

lemma palLen_le_of_decomp {α : Type*} {ps : List (List α)} {w : List α}
    (h : IsPalDecomp ps w) : palLen w ≤ ps.length :=
  @Nat.find_min' (fun k => ∃ ps : List (List α), ps.length = k ∧ IsPalDecomp ps w)
    (Classical.decPred _) (exists_palDecomp w) ps.length ⟨ps, rfl, h⟩

@[simp]
lemma palLen_nil {α : Type*} : palLen ([] : List α) = 0 := by
  have h : IsPalDecomp ([] : List (List α)) ([] : List α) := ⟨by simp, rfl⟩
  exact Nat.eq_zero_of_le_zero (palLen_le_of_decomp h)

lemma palLen_pos_of_ne_nil {α : Type*} {w : List α} (hw : w ≠ []) : 0 < palLen w := by
  rcases palLen_spec w with ⟨ps, hlen, _, hflat⟩
  rw [← hlen]
  cases ps with
  | nil => simp at hflat; exact absurd hflat hw
  | cons p ps' => simp

lemma palLen_le_length {α : Type*} (w : List α) : palLen w ≤ w.length := by
  have h : IsPalDecomp (w.map fun x => [x]) w := by
    constructor
    · intro p hp
      rw [List.mem_map] at hp
      rcases hp with ⟨x, _, rfl⟩
      exact ⟨by simp, rfl⟩
    · induction w with
      | nil => simp
      | cons x xs ih => simp [ih]
  simpa [List.length_map] using palLen_le_of_decomp h

lemma palLen_eq_one_of_pal {α : Type*} {w : List α} (hne : w ≠ []) (hpal : w.reverse = w) :
    palLen w = 1 := by
  have hpos : 0 < palLen w := palLen_pos_of_ne_nil hne
  have hle : palLen w ≤ 1 := by
    have hd : IsPalDecomp [w] w := ⟨fun p hp => by simp at hp; subst hp; exact ⟨hne, hpal⟩, by simp⟩
    simpa using palLen_le_of_decomp hd
  omega

lemma palLen_le_one_of_pal {α : Type*} {w : List α} (hpal : w.reverse = w) :
    palLen w ≤ 1 := by
  by_cases hne : w = []
  · subst hne; simp
  · exact (palLen_eq_one_of_pal hne hpal).le

lemma palLen_append_le {α : Type*} (A B : List α) :
    palLen (A ++ B) ≤ palLen A + palLen B := by
  rcases palLen_spec A with ⟨psA, hlenA, hpA, hflatA⟩
  rcases palLen_spec B with ⟨psB, hlenB, hpB, hflatB⟩
  have hd : IsPalDecomp (psA ++ psB) (A ++ B) := by
    constructor
    · intro p hp
      rw [List.mem_append] at hp
      rcases hp with hp | hp
      · exact hpA p hp
      · exact hpB p hp
    · rw [List.flatten_append, hflatA, hflatB]
  calc
    palLen (A ++ B) ≤ (psA ++ psB).length := palLen_le_of_decomp hd
    _ = psA.length + psB.length := List.length_append
    _ = palLen A + palLen B := by rw [hlenA, hlenB]

lemma flatten_reverse_of_pal {α : Type*} :
    ∀ ps : List (List α), (∀ p ∈ ps, p.reverse = p) →
      ps.reverse.flatten = ps.flatten.reverse
  | [], _ => by simp
  | p :: qs, h => by
    have hp : p.reverse = p := h p (by simp)
    have hqs : qs.reverse.flatten = qs.flatten.reverse :=
      flatten_reverse_of_pal qs (fun q hq => h q (by simp [hq]))
    simp only [List.reverse_cons, List.flatten_append, List.flatten_cons, List.flatten_nil,
      List.append_nil, List.reverse_append, hqs, hp]

lemma isPalDecomp_reverse {α : Type*} {ps : List (List α)} {w : List α}
    (h : IsPalDecomp ps w) : IsPalDecomp ps.reverse w.reverse := by
  rcases h with ⟨hp, hflat⟩
  refine ⟨fun q hq => hp q (List.mem_reverse.mp hq), ?_⟩
  rw [flatten_reverse_of_pal ps (fun q hq => (hp q hq).2), hflat]

lemma palLen_reverse {α : Type*} (w : List α) : palLen w.reverse = palLen w := by
  apply le_antisymm
  · rcases palLen_spec w with ⟨ps, hlen, hdec⟩
    simpa [List.length_reverse, hlen] using palLen_le_of_decomp (isPalDecomp_reverse hdec)
  · rcases palLen_spec w.reverse with ⟨ps, hlen, hdec⟩
    have hdec' := isPalDecomp_reverse hdec
    rw [List.reverse_reverse] at hdec'
    simpa [List.length_reverse, hlen] using palLen_le_of_decomp hdec'

lemma isPalDecomp_of_append_left {α : Type*} {xs ys : List (List α)} {w : List α}
    (h : IsPalDecomp (xs ++ ys) w) : IsPalDecomp xs xs.flatten :=
  ⟨fun p hp => h.1 p (List.mem_append_left ys hp), rfl⟩

lemma isPalDecomp_of_append_right {α : Type*} {xs ys : List (List α)} {w : List α}
    (h : IsPalDecomp (xs ++ ys) w) : IsPalDecomp ys ys.flatten :=
  ⟨fun p hp => h.1 p (List.mem_append_right xs hp), rfl⟩

lemma length_le_flatten_length {α : Type*} :
    ∀ zs : List (List α), (∀ p ∈ zs, p ≠ []) → zs.length ≤ zs.flatten.length
  | [], _ => by simp
  | p :: ps, h => by
    have hp : p ≠ [] := h p (by simp)
    have hlen : 1 ≤ p.length := List.length_pos_of_ne_nil hp
    have ih : ps.length ≤ ps.flatten.length :=
      length_le_flatten_length ps (fun q hq => h q (by simp [hq]))
    simp only [List.length_cons, List.flatten_cons, List.length_append]
    omega

lemma split_decomp_left {α : Type*} :
    ∀ (ps : List (List α)) (A B : List α),
      (∀ p ∈ ps, p ≠ []) →
      ps.flatten = A ++ B →
      A ≠ [] →
      ∃ xs P ys L R,
        ps = xs ++ [P] ++ ys ∧
        P = L ++ R ∧
        L ≠ [] ∧
        xs.flatten ++ L = A ∧
        R ++ ys.flatten = B
  | [], A, B, _, hflat, hAne => by
    simp only [List.flatten_nil] at hflat
    have hA : A = [] := (List.append_eq_nil_iff.mp hflat.symm).1
    exact absurd hA hAne
  | P :: qs, A, B, hne, hflat, hAne => by
    simp only [List.flatten_cons] at hflat
    by_cases hle : A.length ≤ P.length
    · have hex : ∃ R, P = A ++ R ∧ B = R ++ qs.flatten := by
        rcases List.append_eq_append_iff.mp hflat with ⟨e, hA, hq⟩ | ⟨e, hP, hB⟩
        · have he : e = [] := by
            have := congrArg List.length hA
            simp only [List.length_append] at this
            exact List.eq_nil_of_length_eq_zero (by omega)
          subst he
          simp at hA hq
          exact ⟨[], by simpa using hA.symm, by simpa using hq.symm⟩
        · exact ⟨e, hP, hB⟩
      rcases hex with ⟨R, hP, hB⟩
      refine ⟨[], P, qs, A, R, by simp, hP, hAne, by simp, hB.symm⟩
    · have hlt : P.length < A.length := by omega
      have hex : ∃ A', A = P ++ A' ∧ qs.flatten = A' ++ B := by
        rcases List.append_eq_append_iff.mp hflat with ⟨e, hA, hq⟩ | ⟨e, hP, _⟩
        · exact ⟨e, hA, hq⟩
        · have := congrArg List.length hP
          simp only [List.length_append] at this
          omega
      rcases hex with ⟨A', hA, hq⟩
      have hA'ne : A' ≠ [] := by
        intro he
        subst he
        simp at hA
        have := congrArg List.length hA
        omega
      have hqne : ∀ q ∈ qs, q ≠ [] := fun q hqm => hne q (by simp [hqm])
      rcases split_decomp_left qs A' B hqne hq hA'ne with
        ⟨xs', P', ys', L, R, hqs, hP', hLne, hleft, hright⟩
      refine ⟨P :: xs', P', ys', L, R, by simp [hqs], hP', hLne, ?_, hright⟩
      rw [List.flatten_cons, List.append_assoc, hleft, hA]

lemma split_decomp_right {α : Type*} {ps : List (List α)} {A B : List α}
    (hdec : IsPalDecomp ps (A ++ B)) (hBne : B ≠ []) :
    ∃ xs P ys L R,
      ps = xs ++ [P] ++ ys ∧
      P = L ++ R ∧
      R ≠ [] ∧
      xs.flatten ++ L = A ∧
      R ++ ys.flatten = B := by
  have hrev := isPalDecomp_reverse hdec
  rw [List.reverse_append] at hrev
  have hBrevNe : B.reverse ≠ [] := by simpa using hBne
  rcases split_decomp_left ps.reverse B.reverse A.reverse
    (fun p hp => (hrev.1 p hp).1) hrev.2 hBrevNe with
    ⟨xs', P, ys', L', R', hps, hP, hL'ne, hleft, hright⟩
  have hxs_pal : ∀ q ∈ xs', q.reverse = q := by
    intro q hq
    have hqps : q ∈ ps.reverse := by rw [hps]; simp [hq]
    exact (hrev.1 q hqps).2
  have hys_pal : ∀ q ∈ ys', q.reverse = q := by
    intro q hq
    have hqps : q ∈ ps.reverse := by rw [hps]; simp [hq]
    exact (hrev.1 q hqps).2
  have hP_pal : P.reverse = P := by
    have hPps : P ∈ ps.reverse := by rw [hps]; simp
    exact (hrev.1 P hPps).2
  refine ⟨ys'.reverse, P, xs'.reverse, R'.reverse, L'.reverse, ?_, ?_, ?_, ?_, ?_⟩
  · have := congrArg List.reverse hps
    simpa [List.reverse_append, hP_pal] using this
  · calc
      P = P.reverse := hP_pal.symm
      _ = (L' ++ R').reverse := by rw [hP]
      _ = R'.reverse ++ L'.reverse := List.reverse_append
  · simpa using hL'ne
  · calc
      ys'.reverse.flatten ++ R'.reverse
        = ys'.flatten.reverse ++ R'.reverse := by rw [flatten_reverse_of_pal ys' hys_pal]
      _ = (R' ++ ys'.flatten).reverse := (List.reverse_append).symm
      _ = A.reverse.reverse := by rw [hright]
      _ = A := List.reverse_reverse A
  · calc
      L'.reverse ++ xs'.reverse.flatten
        = L'.reverse ++ xs'.flatten.reverse := by rw [flatten_reverse_of_pal xs' hxs_pal]
      _ = (xs'.flatten ++ L').reverse := (List.reverse_append).symm
      _ = B.reverse.reverse := by rw [hleft]
      _ = B := List.reverse_reverse B

/-- Core Palindromic Triangle Inequality: `PL(A) ≤ PL(A ++ B) + PL(B)` for all lists `A, B`. -/
theorem palLen_left_le {α : Type*} :
    ∀ (N : ℕ) (A B : List α), A.length + B.length ≤ N →
      palLen A ≤ palLen (A ++ B) + palLen B := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro A B hlen
    by_cases hA : A = []
    · subst hA; simp
    by_cases hB : B = []
    · subst hB; simp
    rcases palLen_spec (A ++ B) with ⟨ps, hps_len, hps_dec⟩
    have hk_pos : 0 < ps.length := by
      rw [hps_len]
      apply palLen_pos_of_ne_nil
      simp [hA]
    by_cases hk1 : ps.length = 1
    · rcases List.length_eq_one_iff.mp hk1 with ⟨Q, hQ⟩
      subst hQ
      have hflat : Q = A ++ B := by simpa using hps_dec.2
      have hQpal : (A ++ B).reverse = A ++ B := by rw [← hflat]; exact (hps_dec.1 Q (by simp)).2
      have hrev_eq : B.reverse ++ A.reverse = A ++ B := by
        simpa [List.reverse_append] using hQpal
      have hone : palLen (A ++ B) = 1 := by rw [← hps_len]; simp
      by_cases hBA : B.length ≤ A.length
      · have hex : ∃ M, A = B.reverse ++ M ∧ A.reverse = M ++ B := by
          rcases List.append_eq_append_iff.mp hrev_eq with ⟨e, hAeq, hAreveq⟩ | ⟨e, hBrev, _⟩
          · exact ⟨e, hAeq, hAreveq⟩
          · have := congrArg List.length hBrev
            simp only [List.length_append, List.length_reverse] at this
            have he0 : e = [] := List.eq_nil_of_length_eq_zero (by omega)
            subst he0
            simp only [List.append_nil] at hBrev hrev_eq
            have hAeq : A = B.reverse := hBrev.symm
            have hAreveq : A.reverse = B := by rw [hAeq, List.reverse_reverse]
            exact ⟨[], by simpa using hAeq, by simpa using hAreveq⟩
        rcases hex with ⟨M, hAM, hArevM⟩
        have hMpal : M.reverse = M := by
          have h := congrArg List.reverse hAM
          rw [List.reverse_append, List.reverse_reverse, hArevM] at h
          exact (List.append_cancel_right h).symm
        calc
          palLen A = palLen (B.reverse ++ M) := by rw [hAM]
          _ ≤ palLen B.reverse + palLen M := palLen_append_le B.reverse M
          _ = palLen B + palLen M := by rw [palLen_reverse]
          _ ≤ palLen B + 1 := Nat.add_le_add_left (palLen_le_one_of_pal hMpal) _
          _ = palLen (A ++ B) + palLen B := by rw [hone]; omega
      · have hAB : A.length < B.length := by omega
        have hex : ∃ M, B.reverse = A ++ M ∧ B = M ++ A.reverse := by
          rcases List.append_eq_append_iff.mp hrev_eq with ⟨e, hAeq, _⟩ | ⟨e, hBrev, hBeq⟩
          · have := congrArg List.length hAeq
            simp only [List.length_append, List.length_reverse] at this
            omega
          · exact ⟨e, hBrev, hBeq⟩
        rcases hex with ⟨M, hBrevM, hBM⟩
        have hM_pal : M.reverse = M := by
          have := congrArg List.reverse hBM
          rw [List.reverse_append, List.reverse_reverse, hBrevM] at this
          exact (List.append_cancel_left this).symm
        have hA_len_pos : 0 < A.length := List.length_pos_of_ne_nil hA
        have hAM_lt : A.length + M.length < N := by
          have := congrArg List.length hBrevM
          simp only [List.length_reverse, List.length_append] at this
          omega
        have ihAM := ih (A.length + M.length) hAM_lt A M le_rfl
        have hBrev_palLen : palLen (A ++ M) = palLen B := by
          rw [← hBrevM, palLen_reverse]
        calc
          palLen A ≤ palLen (A ++ M) + palLen M := ihAM
          _ ≤ palLen B + 1 := by
            rw [hBrev_palLen]
            exact Nat.add_le_add_left (palLen_le_one_of_pal hM_pal) _
          _ = palLen (A ++ B) + palLen B := by rw [hone]; omega
    · have hk2 : 2 ≤ ps.length := by omega
      rcases split_decomp_left ps A B (fun p hp => (hps_dec.1 p hp).1) hps_dec.2 hA with
        ⟨xs, P, ys, L, R, hps, hP, hLne, hleft, hright⟩
      have hps_len_eq : xs.length + 1 + ys.length = ps.length := by
        have := congrArg List.length hps
        simp only [List.length_append, List.length_cons, List.length_nil] at this
        omega
      have hxsys_pos : 1 ≤ xs.length + ys.length := by omega
      have hxs_le : xs.length ≤ xs.flatten.length := by
        apply length_le_flatten_length
        intro q hq
        exact (hps_dec.1 q (by rw [hps]; simp [hq])).1
      have hys_le : ys.length ≤ ys.flatten.length := by
        apply length_le_flatten_length
        intro q hq
        exact (hps_dec.1 q (by rw [hps]; simp [hq])).1
      have hxy_flat_pos : 1 ≤ xs.flatten.length + ys.flatten.length := by omega
      have hflat_total : (A ++ B).length = xs.flatten.length + (L.length + R.length) + ys.flatten.length := by
        rw [← hps_dec.2, hps]
        simp [List.flatten_append, hP, List.length_append]
        omega
      have hLR_lt : L.length + R.length < N := by
        rw [List.length_append] at hflat_total
        omega
      have hA_pos : 0 < A.length := List.length_pos_of_ne_nil hA
      have hRY_lt : R.length + ys.flatten.length < N := by
        have := congrArg List.length hright
        rw [List.length_append] at this
        omega
      have ihLR := ih (L.length + R.length) hLR_lt L R le_rfl
      have ihRY := ih (R.length + ys.flatten.length) hRY_lt R ys.flatten le_rfl
      have hP_pal : P.reverse = P := (hps_dec.1 P (by rw [hps]; simp)).2
      have hP_le : palLen (L ++ R) ≤ 1 := by
        rw [← hP]
        exact palLen_le_one_of_pal hP_pal
      have hxs_pal : palLen xs.flatten ≤ xs.length := by
        have hdec : IsPalDecomp xs xs.flatten := ⟨fun q hq => hps_dec.1 q (by rw [hps]; simp [hq]), rfl⟩
        exact palLen_le_of_decomp hdec
      have hys_pal : palLen ys.flatten ≤ ys.length := by
        have hdec : IsPalDecomp ys ys.flatten := ⟨fun q hq => hps_dec.1 q (by rw [hps]; simp [hq]), rfl⟩
        exact palLen_le_of_decomp hdec
      have hA_bound : palLen A ≤ xs.length + palLen L := by
        rw [← hleft]
        exact (palLen_append_le xs.flatten L).trans (Nat.add_le_add_right hxs_pal _)
      have hR_bound : palLen R ≤ palLen B + ys.length := by
        rw [hright] at ihRY
        exact ihRY.trans (Nat.add_le_add_left hys_pal _)
      omega

theorem palLen_triangle_left {α : Type*} (A B : List α) :
    palLen A ≤ palLen (A ++ B) + palLen B :=
  palLen_left_le (A.length + B.length) A B le_rfl

theorem palLen_triangle_right {α : Type*} (A B : List α) :
    palLen B ≤ palLen (A ++ B) + palLen A := by
  have h := palLen_triangle_left B.reverse A.reverse
  simpa [palLen_reverse, ← List.reverse_append] using h

/-- Complete Negative Resolution of FORM-20735 Question 3.6.17.2:
If every prefix of `w` has palindromic length at most `n` (for `n ≥ 1`), then every factor `v`
of `w` has palindromic length at most `2 * n - 1` (strictly `< 2 * n`). -/
theorem question_3_6_17_2_upper_bound {α : Type*} {n : ℕ} (hn : 1 ≤ n) (w v : List α)
    (hw : ∀ i ≤ w.length, palLen (w.take i) ≤ n)
    (hfac : ∃ p s, p ++ v ++ s = w) :
    palLen v ≤ 2 * n - 1 := by
  by_cases hv : v = []
  · subst hv; simp
  rcases hfac with ⟨p, s, hws⟩
  have hpv_take : w.take (p.length + v.length) = p ++ v := by
    rw [← hws, ← List.length_append]
    exact List.take_left
  have hpv_le : palLen (p ++ v) ≤ n := by
    rw [← hpv_take]
    apply hw
    rw [← hws]
    simp [List.length_append]
  rcases palLen_spec (p ++ v) with ⟨ps, hps_len, hps_dec⟩
  rcases split_decomp_right hps_dec hv with
    ⟨xs, P, ys, L, R, hps, hP, _, hleft, hright⟩
  have hP_pal : P.reverse = P := (hps_dec.1 P (by rw [hps]; simp)).2
  have hP_rev_eq : R.reverse ++ L.reverse = P := by
    calc
      R.reverse ++ L.reverse = (L ++ R).reverse := (List.reverse_append).symm
      _ = P.reverse := by rw [hP]
      _ = P := hP_pal
  have hw_decomp : w = (xs.flatten ++ R.reverse) ++ (L.reverse ++ ys.flatten ++ s) := by
    calc
      w = p ++ v ++ s := hws.symm
      _ = (p ++ v) ++ s := by simp [List.append_assoc]
      _ = ps.flatten ++ s := by rw [hps_dec.2]
      _ = (xs.flatten ++ P ++ ys.flatten) ++ s := by rw [hps]; simp [List.flatten_append, List.append_assoc]
      _ = (xs.flatten ++ (R.reverse ++ L.reverse) ++ ys.flatten) ++ s := by rw [hP_rev_eq]
      _ = (xs.flatten ++ R.reverse) ++ (L.reverse ++ ys.flatten ++ s) := by simp [List.append_assoc]
  have hpref_take : w.take (xs.flatten.length + R.reverse.length) = xs.flatten ++ R.reverse := by
    conv_lhs => rw [hw_decomp]
    rw [← List.length_append, List.take_left]
  have hpref_le : palLen (xs.flatten ++ R.reverse) ≤ n := by
    rw [← hpref_take]
    apply hw
    conv_rhs => rw [hw_decomp]
    simp [List.length_append]
  have hR_le : palLen R ≤ palLen (xs.flatten ++ R.reverse) + palLen xs.flatten := by
    simpa [palLen_reverse] using palLen_triangle_right xs.flatten R.reverse
  have hxs_pal : palLen xs.flatten ≤ xs.length :=
    palLen_le_of_decomp ⟨fun q hq => hps_dec.1 q (by rw [hps]; simp [hq]), rfl⟩
  have hys_pal : palLen ys.flatten ≤ ys.length :=
    palLen_le_of_decomp ⟨fun q hq => hps_dec.1 q (by rw [hps]; simp [hq]), rfl⟩
  have hv_le : palLen v ≤ palLen R + palLen ys.flatten := by
    rw [← hright]
    exact palLen_append_le R ys.flatten
  have hps_split_len : xs.length + 1 + ys.length = ps.length := by
    have := congrArg List.length hps
    simp only [List.length_append, List.length_cons, List.length_nil] at this
    omega
  omega

theorem question_3_6_17_2_negative {α : Type*} {n : ℕ} (hn : 1 ≤ n) :
    ¬ ∃ (w v : List α), (∀ i ≤ w.length, palLen (w.take i) ≤ n) ∧
      (∃ p s, p ++ v ++ s = w) ∧ palLen v = 2 * n := by
  rintro ⟨w, v, hw, hfac, hv⟩
  have hbound := question_3_6_17_2_upper_bound hn w v hw hfac
  omega

/-! ## Sharpness for every `n ≥ 1`: construction witnessing factor palindromic length `2 * n - 1` -/

def midPart (n : ℕ) : List ℕ := (List.range (n - 1)).reverse
def rightPart (n : ℕ) : List ℕ := ((List.range n).drop 1).reverse

def witnessWord (n : ℕ) : List ℕ :=
  if n ≤ 1 then [0]
  else if n = 2 then [0, 1, 0, 2]
  else List.range n ++ midPart n ++ rightPart n

def witnessFactor (n : ℕ) : List ℕ :=
  if n ≤ 1 then [0]
  else if n = 2 then [1, 0, 2]
  else (List.range n).reverse ++ rightPart n

lemma palLen_eq_length_of_nodup {α : Type*} {w : List α} (hnodup : w.Nodup) :
    palLen w = w.length := by
  apply le_antisymm (palLen_le_length w)
  rcases palLen_spec w with ⟨ps, hlen, hps, hflat⟩
  have hunit : ∀ p ∈ ps, p.length ≤ 1 := by
    intro p hp
    rcases List.mem_iff_append.mp hp with ⟨a, b, hab⟩
    have hsplit : a.flatten ++ p ++ b.flatten = w := by
      rw [← hflat, hab]
      simp [List.flatten_append, List.append_assoc]
    have hnodup_split : (a.flatten ++ p ++ b.flatten).Nodup := by rwa [hsplit]
    have hp_nodup : p.Nodup := hnodup_split.of_append_left.of_append_right
    have hp_pal : p.reverse = p := (hps p hp).2
    match p with
    | [] => simp
    | [_] => simp
    | x :: y :: ys =>
      exfalso
      have hlast : (x :: y :: ys).getLast (by simp) = x := by
        calc
          (x :: y :: ys).getLast (by simp)
            = (x :: y :: ys).reverse.getLast (by simp) := by simp [hp_pal]
          _ = ((y :: ys).reverse ++ [x]).getLast (by simp) := by simp [List.reverse_cons]
          _ = x := by simp
      rw [List.getLast_cons (by simp)] at hlast
      have hmem : x ∈ y :: ys := hlast ▸ List.getLast_mem (by simp)
      exact (List.nodup_cons.mp hp_nodup).1 hmem
  have hsum : ∀ zs : List (List α), (∀ p ∈ zs, p.length ≤ 1) → zs.flatten.length ≤ zs.length := by
    intro zs hzs
    induction zs with
    | nil => simp
    | cons z zs' ih =>
      have hz := hzs z (by simp)
      have ih' := ih (fun q hq => hzs q (by simp [hq]))
      simp only [List.flatten_cons, List.length_append, List.length_cons]
      omega
  have := hsum ps hunit
  rw [hflat, hlen] at this
  exact this

lemma sum_le_of_length_le_one {α : Type*} :
    ∀ zs : List (List α), (∀ p ∈ zs, p.length ≤ 1) → zs.flatten.length ≤ zs.length
  | [], _ => by simp
  | z :: zs', h => by
    have hz := h z (by simp)
    have ih := sum_le_of_length_le_one zs' (fun q hq => h q (by simp [hq]))
    simp only [List.flatten_cons, List.length_append, List.length_cons]
    omega

lemma witnessFactor3_len (n : ℕ) (hn : 3 ≤ n) :
    ((List.range n).reverse ++ rightPart n).length = 2 * n - 1 := by
  simp only [rightPart, List.length_append, List.length_reverse, List.length_range, List.length_drop]
  omega

lemma witnessFactor3_get (n : ℕ) (hn : 3 ≤ n) (idx : ℕ)
    (hidx : idx < ((List.range n).reverse ++ rightPart n).length) :
    ((List.range n).reverse ++ rightPart n)[idx]'hidx =
      if idx < n then n - 1 - idx else 2 * n - 1 - idx := by
  have hlen : ((List.range n).reverse ++ rightPart n).length = 2 * n - 1 := witnessFactor3_len n hn
  by_cases h : idx < n
  · simp only [h, ↓reduceIte]
    have hleft : idx < (List.range n).reverse.length := by simpa using h
    rw [List.getElem_append_left hleft, List.getElem_reverse, List.getElem_range]
    simp only [List.length_range]
  · simp only [h, ↓reduceIte]
    have hge : (List.range n).reverse.length ≤ idx := by simp only [List.length_reverse, List.length_range]; omega
    rw [List.getElem_append_right hge]
    simp only [rightPart, List.length_reverse, List.length_range]
    rw [List.getElem_reverse, List.getElem_drop, List.getElem_range]
    simp only [List.length_drop, List.length_range]
    omega

lemma palLen_witnessFactor3 (n : ℕ) (hn : 3 ≤ n) :
    palLen ((List.range n).reverse ++ rightPart n) = 2 * n - 1 := by
  set w := (List.range n).reverse ++ rightPart n
  have hwlen : w.length = 2 * n - 1 := witnessFactor3_len n hn
  apply le_antisymm
  · rw [← hwlen]
    exact palLen_le_length w
  · rcases palLen_spec w with ⟨ps, hlen, hps, hflat⟩
    have hunit : ∀ p ∈ ps, p.length ≤ 1 := by
      intro p hp
      rcases List.mem_iff_append.mp hp with ⟨a, b, hab⟩
      have hsplit : a.flatten ++ p ++ b.flatten = w := by
        rw [← hflat, hab]
        simp [List.flatten_append, List.append_assoc]
      have hp_pal : p.reverse = p := (hps p hp).2
      by_contra hgt
      have hge2 : 2 ≤ p.length := by omega
      set i := a.flatten.length
      set j := a.flatten.length + p.length - 1
      have hsum_len : a.flatten.length + p.length + b.flatten.length = 2 * n - 1 := by
        have := congrArg List.length hsplit
        simp only [List.length_append, hwlen] at this
        omega
      have hsplit_len : (a.flatten ++ p ++ b.flatten).length = w.length := congrArg List.length hsplit
      have hi_lt : i < w.length := by omega
      have hj_lt : j < w.length := by omega
      have hp0_eq : p[0]'(by omega) = w[i]'hi_lt := by
        have hi1 : i < (a.flatten ++ p).length := by simp [i, List.length_append]; omega
        have hi2 : a.flatten.length ≤ i := le_rfl
        have hget : (a.flatten ++ p ++ b.flatten)[i]'(hsplit_len.symm ▸ hi_lt) = p[0]'(by omega) := by
          rw [List.getElem_append_left hi1, List.getElem_append_right hi2]
          congr 1; simp [i]
        symm
        convert hget using 1
        · simp [hsplit]
      have hpj_eq : p[p.length - 1]'(by omega) = w[j]'hj_lt := by
        have hj1 : j < (a.flatten ++ p).length := by simp [j, List.length_append]; omega
        have hj2 : a.flatten.length ≤ j := by simp [j]; omega
        have hget : (a.flatten ++ p ++ b.flatten)[j]'(hsplit_len.symm ▸ hj_lt) = p[p.length - 1]'(by omega) := by
          rw [List.getElem_append_left hj1, List.getElem_append_right hj2]
          congr 1; simp [j]; omega
        symm
        convert hget using 1
        · simp [hsplit]
      have hp_end_eq : p[0]'(by omega) = p[p.length - 1]'(by omega) := by
        calc
          p[0]'(by omega) = p.reverse[0]'(by simpa using (by omega : 0 < p.length)) := by simp [hp_pal]
          _ = p[p.length - 1 - 0]'(by omega) := List.getElem_reverse _
          _ = p[p.length - 1]'(by omega) := by simp
      have hwij : w[i]'hi_lt = w[j]'hj_lt := by rw [← hp0_eq, ← hpj_eq, hp_end_eq]
      rw [witnessFactor3_get n hn i hi_lt, witnessFactor3_get n hn j hj_lt] at hwij
      have h_i_lt_n : i < n ∧ n ≤ j ∧ j = i + n ∧ i ≤ n - 2 := by
        split_ifs at hwij <;> omega
      have hj_def : j = i + p.length - 1 := rfl
      have hp_len_eq : p.length = n + 1 := by omega
      have h4 : 4 ≤ p.length := by omega
      have hi1_lt : i + 1 < w.length := by omega
      have hj1_lt : j - 1 < w.length := by omega
      have hp1_eq : p[1]'(by omega) = w[i + 1]'hi1_lt := by
        have h1a : i + 1 < (a.flatten ++ p).length := by simp [i, List.length_append]; omega
        have h1b : a.flatten.length ≤ i + 1 := by simp [i]
        have hget : (a.flatten ++ p ++ b.flatten)[i + 1]'(hsplit_len.symm ▸ hi1_lt) = p[1]'(by omega) := by
          rw [List.getElem_append_left h1a, List.getElem_append_right h1b]
          congr 1; simp [i]
        symm
        convert hget using 1
        · simp [hsplit]
      have hp2_eq : p[p.length - 2]'(by omega) = w[j - 1]'hj1_lt := by
        have h2a : j - 1 < (a.flatten ++ p).length := by simp [j, List.length_append]; omega
        have h2b : a.flatten.length ≤ j - 1 := by simp [j]; omega
        have hget : (a.flatten ++ p ++ b.flatten)[j - 1]'(hsplit_len.symm ▸ hj1_lt) = p[p.length - 2]'(by omega) := by
          rw [List.getElem_append_left h2a, List.getElem_append_right h2b]
          congr 1; simp [j]; omega
        symm
        convert hget using 1
        · simp [hsplit]
      have hp_inner_eq : p[1]'(by omega) = p[p.length - 2]'(by omega) := by
        calc
          p[1]'(by omega) = p.reverse[1]'(by simpa using (by omega : 1 < p.length)) := by simp [hp_pal]
          _ = p[p.length - 1 - 1]'(by omega) := List.getElem_reverse _
          _ = p[p.length - 2]'(by omega) := by congr 1
      have hw_inner : w[i + 1]'hi1_lt = w[j - 1]'hj1_lt := by rw [← hp1_eq, ← hp2_eq, hp_inner_eq]
      rw [witnessFactor3_get n hn (i + 1) hi1_lt, witnessFactor3_get n hn (j - 1) hj1_lt] at hw_inner
      split_ifs at hw_inner <;> omega
    have := sum_le_of_length_le_one ps hunit
    rw [hflat, hlen, hwlen] at this
    exact this

theorem witnessWord_prefix_le (n : ℕ) (hn : 1 ≤ n) (i : ℕ)
    (hi : i ≤ (witnessWord n).length) :
    palLen ((witnessWord n).take i) ≤ n := by
  by_cases hn1 : n ≤ 1
  · have hn_eq : n = 1 := by omega
    subst hn_eq
    have hlen : (witnessWord 1).length = 1 := by simp [witnessWord]
    have hle : ((witnessWord 1).take i).length ≤ 1 := by simp [witnessWord]
    exact (palLen_le_length _).trans hle
  by_cases hn2 : n = 2
  · subst hn2
    simp only [witnessWord, Nat.not_le.mpr (by omega : 1 < 2), ↓reduceIte,
      List.length_cons, List.length_nil] at hi ⊢
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl
    · simp
    · exact (palLen_le_length _).trans (by simp)
    · exact (palLen_le_length _).trans (by simp)
    · have htake : ([0, 1, 0, 2] : List ℕ).take 3 = [0, 1, 0] := rfl
      rw [htake]
      exact (palLen_le_one_of_pal rfl).trans (by omega)
    · have htake : ([0, 1, 0, 2] : List ℕ).take 4 = [0, 1, 0] ++ [2] := rfl
      rw [htake]
      calc
        palLen ([0, 1, 0] ++ [2]) ≤ palLen [0, 1, 0] + palLen [2] := palLen_append_le _ _
        _ ≤ 1 + 1 := Nat.add_le_add (palLen_le_one_of_pal rfl) ((palLen_le_length _).trans (by simp))
        _ = 2 := rfl
  have hn3 : 3 ≤ n := by omega
  have hwdef : witnessWord n = List.range n ++ midPart n ++ rightPart n := by
    simp [witnessWord, hn1, hn2]
  rw [hwdef] at hi ⊢
  by_cases hi1 : i ≤ n
  · exact (palLen_le_length _).trans (by simp [List.length_take]; omega)
  have hmidlen : (midPart n).length = n - 1 := by simp [midPart]
  have hrightlen : (rightPart n).length = n - 1 := by simp [rightPart]
  have hn1_eq : (n - 1) + 1 = n := by omega
  have hrange_split : List.range n = List.range (n - 1) ++ [n - 1] := by
    conv_lhs => rw [← hn1_eq, List.range_succ]
  by_cases hi2 : i ≤ 2 * n - 1
  · set k := i - n
    set t := n - 1 - k
    have hk1 : 1 ≤ k := by omega
    have hk_le : k ≤ n - 1 := by omega
    have ht_le : t ≤ n - 2 := by omega
    have htake : (List.range n ++ midPart n ++ rightPart n).take i =
        List.range n ++ (midPart n).take k := by
      rw [List.append_assoc, List.take_append]
      have hmin : min i (List.range n).length = n := by simp [List.length_range]; omega
      rw [List.take_of_length_le (by simp [List.length_range]; omega)]
      simp only [List.length_range]
      rw [List.take_append_of_le_length (by rw [hmidlen]; omega)]
    rw [htake]
    set u := (List.range (n - 1)).drop t
    have hrange_t : List.range n = List.range t ++ u ++ [n - 1] := by
      rw [hrange_split]
      have htd : List.range (n - 1) = (List.range (n - 1)).take t ++ u := (List.take_append_drop t _).symm
      rw [List.take_range, Nat.min_eq_left (by omega)] at htd
      calc
        List.range (n - 1) ++ [n - 1] = (List.range t ++ u) ++ [n - 1] := by rw [htd]
        _ = List.range t ++ u ++ [n - 1] := rfl
    have hmid_take : (midPart n).take k = u.reverse := by
      simp only [midPart, u]
      rw [List.take_reverse]
      congr 2
      simp only [List.length_range]
      rfl
    set P := u ++ [n - 1] ++ u.reverse
    have hP_ne : P ≠ [] := by simp [P]
    have hP_pal : P.reverse = P := by simp [P, List.reverse_append, List.append_assoc]
    have hcomb : List.range n ++ (midPart n).take k = List.range t ++ P := by
      rw [hrange_t, hmid_take]
      simp [P, List.append_assoc]
    rw [hcomb]
    calc
      palLen (List.range t ++ P) ≤ palLen (List.range t) + palLen P := palLen_append_le _ _
      _ ≤ (List.range t).length + 1 := Nat.add_le_add (palLen_le_length _) (palLen_le_one_of_pal hP_pal)
      _ = t + 1 := by simp [List.length_range]
      _ ≤ n := by omega
  · have hi3 : 2 * n - 1 < i := by omega
    set P := List.range (n - 1) ++ [n - 1] ++ (List.range (n - 1)).reverse
    have hP_eq : List.range n ++ midPart n = P := by
      rw [hrange_split]
      simp [P, midPart, List.append_assoc]
    have hP_pal : P.reverse = P := by simp [P, List.reverse_append, List.append_assoc]
    rw [hP_eq, List.take_append]
    have hPlen : P.length = 2 * n - 1 := by simp [P, List.length_append, List.length_range]; omega
    rw [List.take_of_length_le (by omega)]
    calc
      palLen (P ++ (rightPart n).take (i - P.length))
        ≤ palLen P + palLen ((rightPart n).take (i - P.length)) := palLen_append_le _ _
      _ ≤ 1 + ((rightPart n).take (i - P.length)).length :=
          Nat.add_le_add (palLen_le_one_of_pal hP_pal) (palLen_le_length _)
      _ ≤ 1 + (rightPart n).length := by simp [List.length_take]
      _ = 1 + (n - 1) := by rw [hrightlen]
      _ = n := by omega

/-- Complete Sharpness Theorem: for every `n ≥ 1`, there exists a word whose prefixes all have
palindromic length at most `n`, containing a factor of palindromic length `2 * n - 1`. -/
theorem question_3_6_17_2_sharp (n : ℕ) (hn : 1 ≤ n) :
    ∃ (w v : List ℕ), (∀ i ≤ w.length, palLen (w.take i) ≤ n) ∧
      (∃ p s, p ++ v ++ s = w) ∧ palLen v = 2 * n - 1 := by
  refine ⟨witnessWord n, witnessFactor n, fun i hi => witnessWord_prefix_le n hn i hi, ?_, ?_⟩
  · by_cases hn1 : n ≤ 1
    · have : n = 1 := by omega
      subst this
      exact ⟨[], [], by simp [witnessWord, witnessFactor]⟩
    · by_cases hn2 : n = 2
      · subst hn2
        exact ⟨[0], [], by simp [witnessWord, witnessFactor]⟩
      · have hn3 : 3 ≤ n := by omega
        have hn1_eq : (n - 1) + 1 = n := by omega
        have hrange : List.range n = List.range (n - 1) ++ [n - 1] := by
          conv_lhs => rw [← hn1_eq, List.range_succ]
        refine ⟨List.range (n - 1), [], ?_⟩
        simp only [witnessWord, witnessFactor, hn1, hn2, ↓reduceIte, List.append_nil, midPart]
        rw [hrange]
        simp [List.reverse_append, List.append_assoc]
  · by_cases hn1 : n ≤ 1
    · have : n = 1 := by omega
      subst this
      simp only [witnessFactor, le_refl, ↓reduceIte]
      have := palLen_eq_length_of_nodup (by decide : ([0] : List ℕ).Nodup)
      simpa using this
    · by_cases hn2 : n = 2
      · subst hn2
        simp only [witnessFactor, Nat.not_le.mpr (by omega : 1 < 2), ↓reduceIte]
        have := palLen_eq_length_of_nodup (by decide : ([1, 0, 2] : List ℕ).Nodup)
        simpa using this
      · have hn3 : 3 ≤ n := by omega
        simp only [witnessFactor, hn1, hn2, ↓reduceIte]
        exact palLen_witnessFactor3 n hn3

end FORM20735
