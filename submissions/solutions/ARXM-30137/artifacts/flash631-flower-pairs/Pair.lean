import Std

namespace FlowerReduction

variable {A X G : Type}

/-- A sequence of local transitions in word order. -/
inductive WordPath (step : A → X → X → Prop) : List A → X → X → Prop where
  | nil (x : X) : WordPath step [] x x
  | cons {b : A} {word : List A} {x y z : X} :
      step b x y → WordPath step word y z → WordPath step (b :: word) x z

/-- The sum stratum after applying a word's shifts in order. -/
def wordShift (shift : A → G → G) : List A → G → G
  | [], s => s
  | b :: word, s => wordShift shift word (shift b s)

theorem wordShift_append (shift : A → G → G) (left right : List A) (s : G) :
    wordShift shift (left ++ right) s = wordShift shift right (wordShift shift left s) := by
  induction left generalizing s with
  | nil => rfl
  | cons b left ih => exact ih (shift b s)

theorem WordPath.append {step : A → X → X → Prop} {left right : List A} {x y z : X}
    (first : WordPath step left x y) (rest : WordPath step right y z) :
    WordPath step (left ++ right) x z := by
  induction first with
  | nil => exact rest
  | cons edge _ ih => exact .cons edge (ih rest)

/-- Every two distinct outputs in a stratum have two distinct predecessors
in the corresponding input stratum, allowing both predecessors to reach the same output. -/
def SuffixPair (σ : X → G) (step : A → X → X → Prop) (shift : A → G → G) : Prop :=
  ∀ b s y y', y ≠ y' → σ y = shift b s → σ y' = shift b s →
    ∃ x x', x ≠ x' ∧ σ x = s ∧ σ x' = s ∧
      (step b x y ∨ step b x y') ∧ (step b x' y ∨ step b x' y')

/-- Some two inputs in a single stratum both reach all but at most one
output in the shifted stratum. -/
def PrefixPair (σ : X → G) (step : A → X → X → Prop) (shift : A → G → G)
    (first : List A) : Prop :=
  ∃ s x x', x ≠ x' ∧ σ x = s ∧ σ x' = s ∧
    ∀ y y', y ≠ y' → σ y = wordShift shift first s → σ y' = wordShift shift first s →
      (WordPath step first x y ∧ WordPath step first x' y) ∨
      (WordPath step first x y' ∧ WordPath step first x' y')

/-- The two-predecessor bound propagates backwards through a word. -/
theorem suffixPathPair {σ : X → G} {step : A → X → X → Prop} {shift : A → G → G}
    (h : SuffixPair σ step shift) (word : List A) (s : G) (y y' : X)
    (distinct : y ≠ y') (hy : σ y = wordShift shift word s)
    (hy' : σ y' = wordShift shift word s) :
    ∃ x x', x ≠ x' ∧ σ x = s ∧ σ x' = s ∧
      (WordPath step word x y ∨ WordPath step word x y') ∧
      (WordPath step word x' y ∨ WordPath step word x' y') := by
  induction word generalizing s with
  | nil => exact ⟨y, y', distinct, hy, hy', .inl (.nil y), .inr (.nil y')⟩
  | cons b word ih =>
      obtain ⟨z, z', hzz', hz, hz', out, out'⟩ := ih (shift b s) hy hy'
      obtain ⟨x, x', hxx', hx, hx', inPath, inPath'⟩ := h b s z z' hzz' hz hz'
      have extend {a : X} (edge : step b a z ∨ step b a z') :
          WordPath step (b :: word) a y ∨ WordPath step (b :: word) a y' := by
        rcases edge with edge | edge
        · exact out.elim (fun path => .inl (.cons edge path)) (fun path => .inr (.cons edge path))
        · exact out'.elim (fun path => .inl (.cons edge path)) (fun path => .inr (.cons edge path))
      exact ⟨x, x', hxx', hx, hx', extend inPath, extend inPath'⟩

/-- A successful prefix remains successful after any sequence of extensions. -/
theorem prefixPair_append {σ : X → G} {step : A → X → X → Prop} {shift : A → G → G}
    {first suffix : List A} (suffixPair : SuffixPair σ step shift)
    (prefixPair : PrefixPair σ step shift first) : PrefixPair σ step shift (first ++ suffix) := by
  obtain ⟨s, x, x', distinct, hx, hx', common⟩ := prefixPair
  refine ⟨s, x, x', distinct, hx, hx', ?_⟩
  intro y y' hyy' hy hy'
  have shifted := wordShift_append shift first suffix s
  obtain ⟨z, z', hzz', hz, hz', finish, finish'⟩ :=
    suffixPathPair suffixPair suffix (wordShift shift first s) y y' hyy'
      (hy.trans shifted) (hy'.trans shifted)
  have join {a : X} (start : WordPath step first x a ∧ WordPath step first x' a)
      (rest : WordPath step suffix a y ∨ WordPath step suffix a y') :
      (WordPath step (first ++ suffix) x y ∧ WordPath step (first ++ suffix) x' y) ∨
      (WordPath step (first ++ suffix) x y' ∧ WordPath step (first ++ suffix) x' y') :=
    rest.elim (fun p => .inl ⟨start.1.append p, start.2.append p⟩)
      (fun p => .inr ⟨start.1.append p, start.2.append p⟩)
  exact (common z z' hzz' hz hz').elim (fun p => join p finish) (fun p => join p finish')

/-- A prefix with the common-output bound closes with any suffix that
restores the original stratum and any injective stratum-preserving seam. -/
theorem closeFromPrefix {σ : X → G} {step : A → X → X → Prop} {shift : A → G → G}
    {first suffix : List A} {τ : X → X}
    (suffixPair : SuffixPair σ step shift) (prefixPair : PrefixPair σ step shift first)
    (zero : ∀ s, wordShift shift (first ++ suffix) s = s)
    (seam_inj : Function.Injective τ) (seam_sum : ∀ x, σ (τ x) = σ x) :
    ∃ x, WordPath step (first ++ suffix) x (τ x) := by
  obtain ⟨s, x, x', distinct, hx, hx', common⟩ := prefixPair_append (suffix := suffix) suffixPair prefixPair
  have choices := common (τ x) (τ x') (fun h => distinct (seam_inj h))
    ((seam_sum x).trans (hx.trans (zero s).symm))
    ((seam_sum x').trans (hx'.trans (zero s).symm))
  exact choices.elim (fun paths => ⟨x, paths.1⟩) (fun paths => ⟨x', paths.2⟩)

/-- Only one-letter predecessor bounds and four-letter prefix bounds
are required, with the first letter distinct from the zero prescription. -/
theorem closeFromFour {σ : X → G} {step : A → X → X → Prop} {shift : A → G → G}
    {zeroLetter b₁ b₂ b₃ b₄ : A} {suffix : List A} {τ : X → X}
    (suffixPair : SuffixPair σ step shift)
    (four : ∀ a₁ a₂ a₃ a₄, a₁ ≠ zeroLetter → PrefixPair σ step shift [a₁, a₂, a₃, a₄])
    (nonzero : b₁ ≠ zeroLetter)
    (zero : ∀ s, wordShift shift (b₁ :: b₂ :: b₃ :: b₄ :: suffix) s = s)
    (seam_inj : Function.Injective τ) (seam_sum : ∀ x, σ (τ x) = σ x) :
    ∃ x, WordPath step (b₁ :: b₂ :: b₃ :: b₄ :: suffix) x (τ x) :=
  closeFromPrefix suffixPair (four b₁ b₂ b₃ b₄ nonzero) zero seam_inj seam_sum

theorem WordPath.split {step : A → X → X → Prop} (left right : List A) {x z : X}
    (path : WordPath step (left ++ right) x z) :
    ∃ y, WordPath step left x y ∧ WordPath step right y z := by
  induction left generalizing x with
  | nil => exact ⟨x, .nil x, path⟩
  | cons b left ih =>
      cases path with
      | cons edge rest =>
          obtain ⟨y, first, last⟩ := ih rest
          exact ⟨y, .cons edge first, last⟩

theorem WordPath.reflectMap {step : A → X → X → Prop} {ρ : A → A} {τ : X → X}
    (inj : Function.Injective τ) (surj : Function.Surjective τ)
    (equivariant : ∀ b x y, step (ρ b) (τ x) (τ y) → step b x y)
    (word : List A) {x y : X} (path : WordPath step (word.map ρ) (τ x) (τ y)) :
    WordPath step word x y := by
  induction word generalizing x with
  | nil =>
      have endpoints : ∀ {a b}, WordPath step [] a b → a = b := by
        intro a b p
        cases p
        rfl
      cases inj (endpoints path)
      exact .nil _
  | cons b word ih =>
      cases path with
      | @cons _ _ _ mid _ edge rest =>
          obtain ⟨u, rfl⟩ := surj mid
          exact .cons (equivariant b x u edge) (ih rest)

/-- Moving the seam past `left` reindexes precisely the letters in `left`. -/
theorem closeAtOriginalSeam {step : A → X → X → Prop} {ρ : A → A} {τ : X → X}
    {left right : List A} (inj : Function.Injective τ) (surj : Function.Surjective τ)
    (equivariant : ∀ b x y, step (ρ b) (τ x) (τ y) → step b x y)
    (closed : ∃ x, WordPath step (right ++ left.map ρ) x (τ x)) :
    ∃ x, WordPath step (left ++ right) x (τ x) := by
  obtain ⟨x, path⟩ := closed
  obtain ⟨mid, first, last⟩ := path.split right (left.map ρ)
  obtain ⟨z, rfl⟩ := surj mid
  exact ⟨z, (last.reflectMap inj surj equivariant left).append first⟩

theorem wordShift_surjective {shift : A → G → G}
    (each : ∀ b, Function.Surjective (shift b)) (word : List A) :
    Function.Surjective (wordShift shift word) := by
  induction word with
  | nil => exact fun s => ⟨s, rfl⟩
  | cons b word ih =>
      intro target
      obtain ⟨mid, hmid⟩ := ih target
      obtain ⟨s, hs⟩ := each b mid
      exact ⟨s, (congrArg (wordShift shift word) hs).trans hmid⟩

theorem wordShift_map {shift : A → G → G} {ρ : A → A}
    (same : ∀ b s, shift (ρ b) s = shift b s) (word : List A) (s : G) :
    wordShift shift (word.map ρ) s = wordShift shift word s := by
  induction word generalizing s with
  | nil => rfl
  | cons b word ih =>
      exact (ih (shift (ρ b) s)).trans (congrArg (wordShift shift word) (same b s))

theorem wordShift_rotate {shift : A → G → G} {ρ : A → A} (left right : List A)
    (each : ∀ b, Function.Surjective (shift b)) (same : ∀ b s, shift (ρ b) s = shift b s)
    (original : ∀ s, wordShift shift (left ++ right) s = s) (s : G) :
    wordShift shift (right ++ left.map ρ) s = s := by
  obtain ⟨t, ht⟩ := wordShift_surjective each left s
  have hright : wordShift shift right s = t :=
    (congrArg (wordShift shift right) ht.symm).trans
      ((wordShift_append shift left right t).symm.trans (original t))
  exact (wordShift_append shift right (left.map ρ) s).trans
    ((wordShift_map same left (wordShift shift right s)).trans
      ((congrArg (wordShift shift left) hright).trans ht))

theorem closeFromHead {σ : X → G} {step : A → X → X → Prop} {shift : A → G → G}
    {zeroLetter b : A} {tail : List A} {τ : X → X}
    (suffixPair : SuffixPair σ step shift)
    (four : ∀ a₁ a₂ a₃ a₄, a₁ ≠ zeroLetter → PrefixPair σ step shift [a₁, a₂, a₃, a₄])
    (nonzero : b ≠ zeroLetter) (len : 4 ≤ (b :: tail).length)
    (zero : ∀ s, wordShift shift (b :: tail) s = s)
    (inj : Function.Injective τ) (sum : ∀ x, σ (τ x) = σ x) :
    ∃ x, WordPath step (b :: tail) x (τ x) := by
  rcases tail with _ | ⟨b₂, _ | ⟨b₃, _ | ⟨b₄, rest⟩⟩⟩
  · exact False.elim ((by decide : ¬ 4 ≤ 1) len)
  · exact False.elim ((by decide : ¬ 4 ≤ 2) len)
  · exact False.elim ((by decide : ¬ 4 ≤ 3) len)
  · exact closeFromFour suffixPair four nonzero zero inj sum

/-- Close at the original seam even when the first nonzero prescription
occurs after an initial segment of the word. -/
theorem closeAfterRotation {σ : X → G} {step : A → X → X → Prop} {shift : A → G → G}
    {zeroLetter b : A} {left tail : List A} {τ : X → X} {ρ : A → A}
    (suffixPair : SuffixPair σ step shift)
    (four : ∀ a₁ a₂ a₃ a₄, a₁ ≠ zeroLetter → PrefixPair σ step shift [a₁, a₂, a₃, a₄])
    (nonzero : b ≠ zeroLetter) (len : 4 ≤ (left ++ b :: tail).length)
    (zero : ∀ s, wordShift shift (left ++ b :: tail) s = s)
    (inj : Function.Injective τ) (surj : Function.Surjective τ) (sum : ∀ x, σ (τ x) = σ x)
    (equivariant : ∀ c x y, step (ρ c) (τ x) (τ y) → step c x y)
    (each : ∀ c, Function.Surjective (shift c)) (same : ∀ c s, shift (ρ c) s = shift c s) :
    ∃ x, WordPath step (left ++ b :: tail) x (τ x) := by
  have lengthAppend (xs ys : List A) : (xs ++ ys).length = xs.length + ys.length := by
    induction xs with
    | nil => exact (Nat.zero_add _).symm
    | cons a xs ih =>
        exact (congrArg Nat.succ ih).trans (Nat.succ_add _ _).symm
  have lengthMap (xs : List A) : (xs.map ρ).length = xs.length := by
    induction xs with
    | nil => rfl
    | cons a xs ih => exact congrArg Nat.succ ih
  have rotatedLength : ((b :: tail) ++ left.map ρ).length = (left ++ b :: tail).length := by
    rw [lengthAppend, lengthMap, lengthAppend, Nat.add_comm]
  exact closeAtOriginalSeam inj surj equivariant
    (closeFromHead suffixPair four nonzero (rotatedLength.symm ▸ len)
      (wordShift_rotate left (b :: tail) each same zero) inj sum)

end FlowerReduction

#print axioms FlowerReduction.closeFromFour
#print axioms FlowerReduction.prefixPair_append
#print axioms FlowerReduction.closeAfterRotation
