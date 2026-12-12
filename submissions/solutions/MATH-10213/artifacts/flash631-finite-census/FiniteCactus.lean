import Std

namespace FiniteCactus

structure Triangle where
  a : Nat
  b : Nat
  c : Nat

def vertexCount (order : Nat) : Nat := 2 * order + 1

def hooked (order : Nat) : Bool := order % 4 == 2 || order % 4 == 3

def allowedLabel (order label : Nat) : Prop :=
  if order % 4 = 2 ∨ order % 4 = 3 then
    label ≤ 3 * order + 1 ∧ label ≠ 3 * order
  else label ≤ 3 * order

def allowedDifference (order difference : Nat) : Prop :=
  0 < difference ∧ allowedLabel order difference

instance (order difference : Nat) : Decidable (allowedDifference order difference) := by
  unfold allowedDifference allowedLabel
  split <;> infer_instance

def targetSpectrum (order : Nat) : List Nat :=
  if hooked order then List.range' 1 (3 * order - 1) ++ [3 * order + 1]
  else List.range' 1 (3 * order)

def Triangle.vertices (triangle : Triangle) : List Nat :=
  [triangle.a, triangle.b, triangle.c]

def Triangle.sides (triangle : Triangle) : List (Nat × Nat) :=
  [(triangle.a, triangle.b), (triangle.a, triangle.c), (triangle.b, triangle.c)]

def ordered (edge : Nat × Nat) : Nat × Nat :=
  if edge.1 ≤ edge.2 then edge else (edge.2, edge.1)

/-- Each unordered edge is represented by its increasing pair of vertex IDs. -/
def graphEdges (triangles : List Triangle) : List (Nat × Nat) :=
  (triangles.flatMap Triangle.sides).map ordered

def distance (a b : Nat) : Nat :=
  if a ≤ b then b - a else a - b

def vertexLabel (labels : Array Nat) (v : Nat) : Nat := labels.getD v 0

def graphSpectrum (triangles : List Triangle) (labels : Array Nat) : List Nat :=
  (graphEdges triangles).map fun (a,b) => distance (vertexLabel labels a) (vertexLabel labels b)

def checkLabel (order label : Nat) : Bool :=
  if hooked order then label ≤ 3 * order + 1 && label != 3 * order
  else label ≤ 3 * order

def checkTriangle (order : Nat) (t : Triangle) : Bool :=
  t.a < vertexCount order && t.b < vertexCount order && t.c < vertexCount order &&
  t.a != t.b && t.a != t.c && t.b != t.c

def increasing : List Nat → Bool
  | a :: b :: rest => a < b && increasing (b :: rest)
  | _ => true

def rawSpectrum (triangles : List Triangle) (labels : Array Nat) : List Nat :=
  triangles.flatMap fun t =>
    let a := vertexLabel labels t.a
    let b := vertexLabel labels t.b
    let c := vertexLabel labels t.c
    [distance a b, distance a c, distance b c]

def check (order : Nat) (triangles : List Triangle) (labels : Array Nat) : Bool :=
  triangles.length == order && labels.size == vertexCount order &&
  triangles.all (checkTriangle order) && labels.toList.all (checkLabel order) &&
  increasing labels.toList.mergeSort &&
  ((rawSpectrum triangles labels).mergeSort == targetSpectrum order)

theorem hooked_iff (order : Nat) :
    hooked order = true ↔ order % 4 = 2 ∨ order % 4 = 3 := by
  simp [hooked]

theorem checkLabel_iff (order label : Nat) :
    checkLabel order label = true ↔ allowedLabel order label := by
  by_cases h : order % 4 = 2 ∨ order % 4 = 3
  · simp [checkLabel, allowedLabel, (hooked_iff order).mpr h, h]
  · have hh : hooked order = false := by
      cases hb : hooked order with
      | false => rfl
      | true => exact (h ((hooked_iff order).mp hb)).elim
    simp [checkLabel, allowedLabel, hh, h]

theorem mem_targetSpectrum (order difference : Nat) :
    difference ∈ targetSpectrum order ↔ allowedDifference order difference := by
  unfold targetSpectrum allowedDifference allowedLabel
  split <;> rename_i h
  · have hh := (hooked_iff order).mp h
    simp only [hh, ite_true, List.mem_append, List.mem_range'_1, List.mem_singleton]
    omega
  · have hh := mt (hooked_iff order).mpr h
    simp only [hh, ite_false, List.mem_range'_1]
    omega

theorem target_no_duplicates (order : Nat) : (targetSpectrum order).Nodup := by
  unfold targetSpectrum
  split
  · rw [List.nodup_append]
    refine ⟨List.nodup_range' 1, by simp, ?_⟩
    simp
    omega
  · exact List.nodup_range' 1

theorem distance_comm (a b : Nat) : distance a b = distance b a := by
  unfold distance
  split <;> split <;> omega

theorem distance_is_absolute (a b : Nat) : distance a b = ((a : Int) - (b : Int)).natAbs := by
  unfold distance
  split <;> omega

theorem ordered_eq_iff {u v : Nat} (huv : u < v) (x y : Nat) :
    ordered (x,y) = (u,v) ↔ (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  unfold ordered
  split <;> simp only [Prod.mk.injEq] <;> omega

/-- The graph's simple edge criterion is that distinct endpoints share a row. -/
theorem graph_edge_iff (triangles : List Triangle) {u v : Nat} (huv : u < v) :
    (u,v) ∈ graphEdges triangles ↔
      ∃ t ∈ triangles, u ∈ t.vertices ∧ v ∈ t.vertices := by
  simp only [graphEdges, List.mem_map, List.mem_flatMap]
  constructor
  · rintro ⟨⟨x,y⟩, ⟨t, ht, hp⟩, he⟩
    refine ⟨t, ht, ?_⟩
    simp only [Triangle.sides, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hp
    simp only [ordered_eq_iff huv] at he
    simp only [Triangle.vertices, List.mem_cons, List.mem_nil_iff, or_false]
    grind
  · rintro ⟨t, ht, hu, hv⟩
    simp only [Triangle.vertices, List.mem_cons, List.mem_nil_iff, or_false] at hu hv
    have hside : ∃ x y, (x,y) ∈ t.sides ∧ ((x = u ∧ y = v) ∨ (x = v ∧ y = u)) := by
      simp only [Triangle.sides, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq]
      have hne : u ≠ v := by omega
      rcases hu with hu|hu|hu <;> rcases hv with hv|hv|hv <;>
        first
        | exact False.elim (hne (hu.trans hv.symm))
        | exact ⟨u,v, by grind, Or.inl ⟨rfl,rfl⟩⟩
        | exact ⟨v,u, by grind, Or.inr ⟨rfl,rfl⟩⟩
    obtain ⟨x, y, hm, he⟩ := hside
    exact ⟨(x,y), ⟨t, ht, hm⟩, (ordered_eq_iff huv x y).mpr he⟩

theorem graphSpectrum_eq_raw (triangles : List Triangle) (labels : Array Nat) :
    graphSpectrum triangles labels = rawSpectrum triangles labels := by
  have symm (x y : Nat) :
      (fun (a,b) => distance (vertexLabel labels a) (vertexLabel labels b)) (ordered (x,y)) =
      distance (vertexLabel labels x) (vertexLabel labels y) := by
    unfold ordered
    split
    · rfl
    · exact distance_comm _ _
  simp only [graphSpectrum, graphEdges, List.map_map, List.map_flatMap, rawSpectrum]
  congr
  funext t
  simp [Function.comp_def, Triangle.sides, symm]

theorem increasing_pairwise {items : List Nat} (h : increasing items = true) :
    items.Pairwise (· < ·) := by
  induction items with
  | nil => simp
  | cons a tail ih =>
    cases tail with
    | nil => simp
    | cons b rest =>
      simp only [increasing, Bool.and_eq_true, decide_eq_true_eq] at h
      have hw := ih h.2
      refine List.pairwise_cons.mpr ⟨?_, hw⟩
      intro x hx
      rcases List.mem_cons.mp hx with he | hr
      · simpa [he] using h.1
      · exact Nat.lt_trans h.1 ((List.pairwise_cons.mp hw).1 x hr)

theorem vertexLabel_eq_getElem {labels : Array Nat} {v : Nat} (h : v < labels.size) :
    vertexLabel labels v = labels[v] := by
  simp [vertexLabel, getElem?_pos labels v h]

structure ValidWitness (order : Nat) (triangles : List Triangle) (labels : Array Nat) : Prop where
  triangleCount : triangles.length = order
  labelCount : labels.size = vertexCount order
  triangleVertices : ∀ t ∈ triangles,
    t.a < vertexCount order ∧ t.b < vertexCount order ∧ t.c < vertexCount order ∧
    t.a ≠ t.b ∧ t.a ≠ t.c ∧ t.b ≠ t.c
  injective : ∀ (u v : Fin (vertexCount order)),
    vertexLabel labels u.val = vertexLabel labels v.val → u = v
  labelsAllowed : ∀ (v : Fin (vertexCount order)), allowedLabel order (vertexLabel labels v.val)
  edgesDistinct : (graphEdges triangles).Nodup
  spectrum : (graphSpectrum triangles labels).Perm (targetSpectrum order)

/-- A successful executable check certifies a strict labeling of the supplied graph. -/
theorem check_sound {order : Nat} {triangles : List Triangle} {labels : Array Nat}
    (h : check order triangles labels = true) : ValidWitness order triangles labels := by
  simp only [check, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨ht, hn⟩, hs⟩, hl⟩, hd⟩, hp⟩
  have hnodup : labels.toList.Nodup :=
    (List.mergeSort_perm _ _).nodup
      ((increasing_pairwise hd).imp fun hlt => Nat.ne_of_lt hlt)
  have hperm : (graphSpectrum triangles labels).Perm (targetSpectrum order) := by
    rw [graphSpectrum_eq_raw, ← hp]
    exact (List.mergeSort_perm _ _).symm
  have hspec := hperm.symm.nodup (target_no_duplicates order)
  have hEdges : (graphEdges triangles).Nodup := by
    have mapped := List.pairwise_map.mp hspec
    exact mapped.imp fun hne he =>
      hne (congrArg (fun (a,b) => distance (vertexLabel labels a) (vertexLabel labels b)) he)
  refine ⟨ht, hn, ?_, ?_, ?_, hEdges, hperm⟩
  · intro t hm
    have st := hs t hm
    simp only [checkTriangle, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at st
    rcases st with ⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, hab⟩, hac⟩, hbc⟩
    exact ⟨ha, hb, hc, hab, hac, hbc⟩
  · intro u v huv
    have hu : u.val < labels.size := by rw [hn]; exact u.isLt
    have hv : v.val < labels.size := by rw [hn]; exact v.isLt
    rw [vertexLabel_eq_getElem hu, vertexLabel_eq_getElem hv] at huv
    apply Fin.ext
    exact hnodup.eq_of_getElem_eq (by simpa using hu) (by simpa using hv) (by simpa using huv)
  · intro v
    have hv : v.val < labels.size := by rw [hn]; exact v.isLt
    rw [vertexLabel_eq_getElem hv]
    exact (checkLabel_iff _ _).mp (hl _ (Array.getElem_mem_toList hv))

theorem ValidWitness.edgeMultiplicity {order : Nat} {triangles : List Triangle}
    {labels : Array Nat} (h : ValidWitness order triangles labels) (d : Nat) :
    (graphSpectrum triangles labels).count d = if allowedDifference order d then 1 else 0 := by
  simp only [h.spectrum.count_eq, (target_no_duplicates order).count, mem_targetSpectrum]

theorem ValidWitness.edgeVertices {order : Nat} {triangles : List Triangle}
    {labels : Array Nat} (h : ValidWitness order triangles labels)
    {u v : Nat} (he : (u,v) ∈ graphEdges triangles) : u < v ∧ v < vertexCount order := by
  simp only [graphEdges, List.mem_map, List.mem_flatMap] at he
  obtain ⟨⟨a,b⟩, ⟨t, ht, hs⟩, heq⟩ := he
  have ht' := h.triangleVertices t ht
  simp only [Triangle.sides, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hs
  unfold ordered at heq
  split at heq <;> simp only [Prod.mk.injEq] at heq <;> grind

structure Record where
  triangles : List Triangle
  labels : Array Nat

def recordSize (order : Nat) : Nat := 5 * order + 1

def decode (order : Nat) (bytes : ByteArray) (offset : Nat) : Option Record :=
  if h : offset + recordSize order ≤ bytes.size then
    some {
      triangles := List.ofFn fun (i : Fin order) =>
        have hi : i.val < order := i.isLt
        have hb : offset + 5 * order + 1 ≤ bytes.size := by
          simpa [recordSize, Nat.add_assoc] using h
        ⟨bytes[offset + 3 * i.val]'(by omega) |>.toNat,
         bytes[offset + 3 * i.val + 1]'(by omega) |>.toNat,
         bytes[offset + 3 * i.val + 2]'(by omega) |>.toNat⟩
      labels := Array.ofFn fun (i : Fin (vertexCount order)) =>
        have hi : i.val < 2 * order + 1 := i.isLt
        have hb : offset + 5 * order + 1 ≤ bytes.size := by
          simpa [recordSize, Nat.add_assoc] using h
        bytes[offset + 3 * order + i.val]'(by omega) |>.toNat
    }
  else none

def checkAt (order : Nat) (bytes : ByteArray) (offset : Nat) : Bool :=
  match decode order bytes offset with
  | some record => check order record.triangles record.labels
  | none => false

/-- The decoder consumes triangle IDs first, followed by labels in vertex-ID order. -/
theorem decode_layout {order : Nat} {bytes : ByteArray} {offset : Nat} {r : Record}
    (h : decode order bytes offset = some r) :
    ∃ hfit : offset + recordSize order ≤ bytes.size,
      ∃ htri : r.triangles.length = order, ∃ hlab : r.labels.size = vertexCount order,
        (∀ i : Fin order, ∀ j : Fin 3,
          (r.triangles[i.val]'(by rw [htri]; exact i.isLt)).vertices[j.val]'(by
            simp [Triangle.vertices]) =
              (bytes[offset + 3 * i.val + j.val]'(by
                have hi := i.isLt
                have hj := j.isLt
                unfold recordSize at hfit
                omega)).toNat) ∧
        (∀ i : Fin (vertexCount order),
          r.labels[i.val]'(by rw [hlab]; exact i.isLt) =
            (bytes[offset + 3 * order + i.val]'(by
              have hi := i.isLt
              unfold recordSize at hfit
              unfold vertexCount at hi
              omega)).toNat) := by
  unfold decode at h
  split at h <;> rename_i hh
  · injection h with he
    subst r
    refine ⟨hh, List.length_ofFn, Array.size_ofFn, ?_, ?_⟩
    · intro i j
      simp only [List.getElem_ofFn, Triangle.vertices]
      have hj := j.isLt
      have casesJ : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
      rcases casesJ with hj | hj | hj <;> simp [hj]
    · intro i
      simp
  · contradiction

theorem checkAt_sound {order : Nat} {bytes : ByteArray} {offset : Nat}
    (h : checkAt order bytes offset = true) :
    ∃ r, decode order bytes offset = some r ∧ ValidWitness order r.triangles r.labels := by
  unfold checkAt at h
  split at h <;> rename_i he
  · exact ⟨_, he, check_sound h⟩
  · contradiction

#print axioms checkAt_sound
#print axioms decode_layout
#print axioms graph_edge_iff
#print axioms distance_is_absolute
#print axioms ValidWitness.edgeMultiplicity
#print axioms ValidWitness.edgeVertices

def header (order : Nat) : ByteArray := ByteArray.mk #[82,83,67,49,UInt8.ofNat order]

/-- Reads in chunks of 1024 records. Keep at most one partial record between reads. -/
def audit (order count : Nat) : IO Nat := do
  let source ← IO.getStdin
  let mut first := ByteArray.empty
  while first.size < 5 do
    let part ← source.read (5 - first.size).toUSize
    if part.isEmpty then break
    first := first ++ part
  unless first == header order do
    throw (IO.userError "wrong or incomplete RSC1 header")
  let size := recordSize order
  let blockSize := (size * 1024).toUSize
  let mut index := 0
  let mut tail := ByteArray.empty
  repeat
    let block ← source.read blockSize
    if block.isEmpty then break
    let bytes := if tail.isEmpty then block else tail ++ block
    let records := bytes.size / size
    for i in [:records] do
      if index >= count then
        throw (IO.userError "more records than expected")
      unless checkAt order bytes (i * size) do
        throw (IO.userError s!"invalid record {index}")
      index := index + 1
    tail := bytes.extract (size * records) bytes.size
  unless tail.isEmpty do
    throw (IO.userError s!"truncated record {index}")
  unless index == count do
    throw (IO.userError s!"expected {count} records, received {index}")
  return index

end FiniteCactus

def main (args : List String) : IO UInt32 := do
  match args with
  | [orderString, countString] =>
    match orderString.toNat?, countString.toNat? with
    | some order, some count =>
      if 0 < order && order ≤ 85 && count > 0 then
        try
          let checked ← FiniteCactus.audit order count
          IO.println s!"order={order} records={checked}"
          return 0
        catch e =>
          IO.eprintln e.toString
          return 1
      else
        IO.eprintln "order must lie in 1–85 and count must be positive"
        return 2
    | _, _ => return 2
  | _ =>
    IO.eprintln "usage: FiniteCactus ORDER EXPECTED_RECORDS < records.rsc"
    return 2
