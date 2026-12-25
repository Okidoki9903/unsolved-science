import Std

/-! Degree bounds for the ordinary vertex coloring game (MATH-10206).
The remaining vertices are listed explicitly. The initial legal colors
encode either an empty board or the effect of a prescribed opening. -/
namespace PaletteCensus

variable {V : Type} [DecidableEq V] {k : Nat}

abbrev Lists (V : Type) (k : Nat) := V → Fin k → Bool

def afterMove (edge : V → V → Bool) (L : Lists V k) (v : V) (c : Fin k) : Lists V k :=
  fun w d => L w d && !(edge w v && decide (d = c))

def Live (todo : List V) (L : Lists V k) : Prop :=
  ∀ v ∈ todo, ∃ c, L v c = true

/-- Alice chooses one legal continuation. A win on Bob's turn requires
a winning continuation for every legal reply. A blocked vertex ends play. -/
inductive Wins (edge : V → V → Bool) : Bool → List V → Lists V k → Prop where
  | done (t L) : Wins edge t [] L
  | alice {todo L v c} (live : Live todo L) (mem : v ∈ todo) (legal : L v c = true)
      (next : Wins edge false (todo.erase v) (afterMove edge L v c)) :
      Wins edge true todo L
  | bob {todo L} (live : Live todo L)
      (next : ∀ v ∈ todo, ∀ c, L v c = true →
        Wins edge true (todo.erase v) (afterMove edge L v c)) : Wins edge false todo L

def colors (L : Lists V k) (w : V) := (List.finRange k).filter (L w)

def Safe (edge : V → V → Bool) (todo : List V) (L : Lists V k) (w : V) :=
  (todo.filter (edge w)).length < (colors L w).length

omit [DecidableEq V] in
private theorem has_color {L : Lists V k} {w : V} (h : 0 < (colors L w).length) :
    ∃ c, L w c = true := by
  obtain ⟨c, _, hc⟩ := List.length_filter_pos_iff.mp h
  exact ⟨c, hc⟩

omit [DecidableEq V] in
private theorem colors_after (edge : V → V → Bool) (L : Lists V k) (v w : V) (c : Fin k) :
    colors (afterMove edge L v c) w =
      if edge w v then (colors L w).erase c else colors L w := by
  cases h : edge w v with
  | false =>
    apply List.filter_congr
    intro a _
    simp [afterMove, h]
  | true =>
    change _ = (colors L w).erase c
    unfold colors
    rw [List.Nodup.erase_eq_filter ((List.nodup_finRange k).filter (L w))]
    simp only [List.filter_filter]
    apply List.filter_congr
    intro a _
    by_cases eq : a = c <;> simp [afterMove, h, eq, Bool.and_comm]

omit [DecidableEq V] in
private theorem colors_loss (edge : V → V → Bool) (L : Lists V k) (v w : V) (c : Fin k) :
    (colors L w).length - 1 ≤ (colors (afterMove edge L v c) w).length := by
  rw [colors_after]
  split
  · exact List.le_length_erase
  · omega

private theorem safe_after {edge : V → V → Bool} {L : Lists V k} {todo : List V} {v w : V}
    (c : Fin k) (hv : v ∈ todo) (s : Safe edge todo L w) :
    Safe edge (todo.erase v) (afterMove edge L v c) w := by
  unfold Safe at *
  rw [← List.erase_filter, colors_after]
  split
  next adj =>
    have hm : v ∈ todo.filter (edge w) := List.mem_filter.mpr ⟨hv, adj⟩
    have pos := List.length_pos_of_mem hm
    rw [List.length_erase_of_mem hm]
    have loss := List.le_length_erase (a := c) (l := colors L w)
    omega
  next adj =>
    rw [List.erase_of_not_mem]
    · exact s
    · simp [adj]

/-- Any legal move preserves a strict surplus of colors over remaining neighbors. -/
theorem wins_of_safe (edge : V → V → Bool) (turn : Bool) (todo : List V) (L : Lists V k)
    (safe : ∀ w ∈ todo, Safe edge todo L w) : Wins edge turn todo L := by
  have live : Live todo L := fun w hw => has_color (Nat.zero_lt_of_lt (safe w hw))
  have next (v : V) (hv : v ∈ todo) (c : Fin k) :
      Wins edge (!turn) (todo.erase v) (afterMove edge L v c) :=
    wins_of_safe _ _ _ _ (fun w hw => safe_after c hv (safe w (List.mem_of_mem_erase hw)))
  cases turn with
  | false => exact .bob live (fun v hv c _ => next v hv c)
  | true =>
    cases todo with
    | nil => exact .done _ _
    | cons v vs =>
      have hv : v ∈ v :: vs := List.mem_cons_self
      obtain ⟨c, hc⟩ := live v hv
      exact .alice live hv hc (next v hv c)
termination_by todo.length
decreasing_by rw [List.length_erase_of_mem hv]; have := List.length_pos_of_mem hv; omega

private theorem alice_one (edge : V → V → Bool) (todo : List V) (nd : todo.Nodup)
    (L : Lists V k) (hub : V) (room : 0 < (colors L hub).length)
    (safe : ∀ w ∈ todo, w ≠ hub → Safe edge todo L w) : Wins edge true todo L := by
  by_cases here : hub ∈ todo
  · obtain ⟨c, hc⟩ := has_color room
    have live : Live todo L := by
      intro w hw
      by_cases eq : w = hub
      · exact eq ▸ ⟨c, hc⟩
      · exact has_color (Nat.zero_lt_of_lt (safe w hw eq))
    apply Wins.alice live here hc
    apply wins_of_safe
    intro w hw
    have ne : w ≠ hub := fun eq => nd.not_mem_erase (eq ▸ hw)
    exact safe_after c here (safe w (List.mem_of_mem_erase hw) ne)
  · exact wins_of_safe _ _ _ _ (fun w hw => safe w hw (fun eq => here (eq ▸ hw)))

/-- With Bob to play, he can remove at most one of the hub's two available colors. -/
theorem bob_one (edge : V → V → Bool) (todo : List V) (nd : todo.Nodup)
    (L : Lists V k) (hub : V) (room : 2 ≤ (colors L hub).length)
    (safe : ∀ w ∈ todo, w ≠ hub → Safe edge todo L w) : Wins edge false todo L := by
  apply Wins.bob
  · intro w hw
    by_cases eq : w = hub
    · subst w
      exact has_color (by omega)
    · exact has_color (Nat.zero_lt_of_lt (safe w hw eq))
  · intro v hv c _
    apply alice_one _ _ (nd.erase _) _ hub
    · have := colors_loss edge L v hub c
      omega
    · intro w hw ne
      exact safe_after c hv (safe w (List.mem_of_mem_erase hw) ne)


def fresh (V : Type) (k : Nat) : Lists V k := fun _ _ => true

omit [DecidableEq V] in
private theorem fresh_count (w : V) : (colors (fresh V k) w).length = k := by
  change ((List.finRange k).filter (fun _ => true)).length = k
  rw [List.length_filter_eq_length_iff.mpr (by simp), List.length_finRange]

/-- The opener has already used color c at root. Its neighbors lose c.
The list todo contains exactly the residual vertices when applied to a graph. -/
theorem prescribed_opening_one_hub (edge : V → V → Bool) (todo : List V) (nd : todo.Nodup)
    (root hub : V) (_outside : root ∉ todo) (c : Fin k) (hk : 3 ≤ k)
    (degree : ∀ w ∈ todo, w ≠ hub → (todo.filter (edge w)).length + 2 ≤ k) :
    Wins edge false todo (afterMove edge (fresh V k) root c) := by
  have avail (w : V) := colors_loss edge (fresh V k) root w c
  simp only [fresh_count] at avail
  apply bob_one _ _ nd _ hub
  · have := avail hub
    omega
  · intro w hw ne
    unfold Safe
    have := degree w hw ne
    have := avail w
    omega

/-- From an empty board Alice can handle two exceptional vertices. She colors
the first immediately, then prioritizes the second after Bob's reply. -/
theorem empty_board_two_hubs (edge : V → V → Bool) (todo : List V) (nd : todo.Nodup)
    (first second : V) (hf : first ∈ todo) (hk : 3 ≤ k)
    (degree : ∀ w ∈ todo, w ≠ first → w ≠ second → (todo.filter (edge w)).length < k) :
    Wins edge true todo (fresh V k) := by
  let c : Fin k := ⟨0, by omega⟩
  apply Wins.alice (v := first) (c := c) (fun _ _ => ⟨c, rfl⟩) hf rfl
  apply bob_one _ _ (nd.erase _) _ second
  · have h := colors_loss edge (fresh V k) first second c
    rw [fresh_count] at h
    omega
  · intro w hw ne
    have nf : w ≠ first := fun eq => nd.not_mem_erase (eq ▸ hw)
    apply safe_after c hf
    unfold Safe
    rw [fresh_count]
    exact degree w (List.mem_of_mem_erase hw) nf ne

/-- A thirteen-vertex instance. The opening vertex is none, the center is
some 0, and the opener may be adjacent to any subset of the twelve residual vertices. -/
def rootedStar (neighbors : Fin 12 → Bool) : Option (Fin 12) → Option (Fin 12) → Bool
  | none, none => false
  | none, some x | some x, none => neighbors x
  | some x, some y => decide ((x = 0 ∧ y ≠ 0) ∨ (y = 0 ∧ x ≠ 0))

theorem rooted_star_twelve (neighbors : Fin 12 → Bool) (c : Fin 4) :
    Wins (rootedStar neighbors) false ((List.finRange 12).map some)
      (afterMove (rootedStar neighbors) (fresh _ 4) none c) := by
  apply prescribed_opening_one_hub _ _ (by decide) none (some 0) (by decide) c (by decide)
  intro w hw ne
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw
  rw [List.filter_map, List.length_map]
  have leaves : ∀ j : Fin 12, j ≠ 0 →
      ((List.finRange 12).filter (fun y => decide ((j = 0 ∧ y ≠ 0) ∨
        (y = 0 ∧ j ≠ 0)))).length + 2 ≤ 4 := by decide
  exact leaves i (fun h => ne (congrArg some h))

end PaletteCensus
