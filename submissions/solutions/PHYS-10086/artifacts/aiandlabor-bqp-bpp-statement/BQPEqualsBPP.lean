import Mathlib

/-!
# The relation between BQP and BPP (PHYS-10086)

This file formalizes the first question of PHYS-10086: what is the relation between bounded-error
quantum polynomial time (BQP) and bounded-error probabilistic polynomial time (BPP)? It is known
that BPP ⊆ BQP, so the remaining question is whether the two classes are equal. The other two
questions in the catalog entry (BQP versus NP, and computation beyond BQP) are not addressed here.

Both classes consist of languages of binary strings. BPP uses a deterministic polynomial-time
Turing machine supplied with uniformly random bits. BQP uses polynomial-time uniform families of
quantum circuits over the universal gate set consisting of Hadamard, T and CNOT gates.

* **Sources:**
  - E. Bernstein and U. Vazirani, Quantum Complexity Theory (1997):
    <https://doi.org/10.1137/S0097539796300921>
  - Wikipedia, BQP: <https://en.wikipedia.org/wiki/BQP>
  - Wikipedia, List of unsolved problems in physics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_physics>
* **Author:** AIandLabor
* **Status:** Open problem. This file defines the statement and proves elementary properties.
  It does not settle the problem.
-/

namespace BQPVersusBPP

/-- Languages over the binary alphabet, given by their characteristic functions. -/
abbrev Language := List Bool → Bool

/-- A function on binary strings computable by a deterministic Turing machine in polynomial time. -/
def PolyTime (f : List Bool → List Bool) : Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) id f)

/-- Encode a pair of binary strings unambiguously: mark each bit of the first string,
terminate the first string, and append the second string. -/
def pair (x r : List Bool) : List Bool :=
  x.flatMap (fun b => [true, b]) ++ false :: r

/-- BPP: a deterministic polynomial-time machine, given a uniformly random string of polynomial
length, decides the language correctly with probability at least two thirds on every input. -/
def BPP : Set Language :=
  {L | ∃ p : Polynomial ℕ, ∃ A : List Bool → List Bool, PolyTime A ∧
    ∀ x : List Bool,
      (2 : ℚ) / 3 ≤
        ((Finset.univ.filter fun r : Fin (p.eval x.length) → Bool =>
          A (pair x (List.ofFn r)) = [L x]).card : ℚ) / (2 : ℚ) ^ p.eval x.length}

/-- Gates from the universal set of Hadamard, T (phase exp(i π / 4)) and CNOT gates.
Qubits are referred to by natural-number indices. -/
inductive Gate where
  | hadamard (q : ℕ)
  | phase (q : ℕ)
  | cnot (control target : ℕ)
  deriving DecidableEq

/-- A gate acts on existing qubits, and a CNOT gate has distinct control and target qubits. -/
def Gate.Valid (m : ℕ) : Gate → Prop
  | .hadamard q => q < m
  | .phase q => q < m
  | .cnot c t => c < m ∧ t < m ∧ c ≠ t

/-- A circuit for inputs of length n. It uses the n input qubits, one output qubit at index
n, and further work qubits. All non-input qubits start in state zero. -/
structure Circuit (n : ℕ) where
  ancilla : ℕ
  gates : List Gate

/-- The number of qubits used by a circuit. -/
def Circuit.width {n : ℕ} (C : Circuit n) : ℕ := n + C.ancilla + 1

/-- Computational basis states on m qubits. -/
abbrev Basis (m : ℕ) := Fin m → Bool

/-- State vectors on m qubits. -/
abbrev State (m : ℕ) := Basis m → ℂ

/-- Read a qubit; the value is irrelevant for invalid gates, which are excluded below. -/
def getBit {m : ℕ} (z : Basis m) (q : ℕ) : Bool :=
  if h : q < m then z ⟨q, h⟩ else false

/-- Set a qubit to a given value. -/
def setBit {m : ℕ} (z : Basis m) (q : ℕ) (b : Bool) : Basis m :=
  fun i => if i.val = q then b else z i

/-- The action of a single gate on amplitudes. -/
noncomputable def applyGate {m : ℕ} : Gate → State m → State m
  | .hadamard q, ψ => fun z =>
      (ψ (setBit z q false) +
        (if getBit z q then -ψ (setBit z q true) else ψ (setBit z q true))) /
        (Real.sqrt 2 : ℂ)
  | .phase q, ψ => fun z =>
      if getBit z q then (((1 : ℂ) + Complex.I) / (Real.sqrt 2 : ℂ)) * ψ z else ψ z
  | .cnot c t, ψ => fun z =>
      if getBit z c then ψ (setBit z t (!getBit z t)) else ψ z

/-- Apply the gates of a circuit in list order. -/
noncomputable def run {m : ℕ} (gs : List Gate) (ψ : State m) : State m :=
  gs.foldl (fun s g => applyGate g s) ψ

/-- The basis state containing the input followed by zeros. -/
def initial (x : List Bool) (C : Circuit x.length) : Basis C.width :=
  fun i => x[i.val]?.getD false

/-- The probability of measuring one on the output qubit after running the circuit on x. -/
noncomputable def acceptProb (x : List Bool) (C : Circuit x.length) : ℝ :=
  let ψ := run C.gates (fun z : Basis C.width => if z = initial x C then 1 else 0)
  ∑ z : Basis C.width, if getBit z x.length then Complex.normSq (ψ z) else 0

/-- Terminated unary encoding of a natural number. -/
def unary (k : ℕ) : List Bool := List.replicate k true ++ [false]

/-- Binary encoding of a gate with a two-bit opcode. -/
def Gate.encode : Gate → List Bool
  | .hadamard q => false :: false :: unary q
  | .phase q => false :: true :: unary q
  | .cnot c t => true :: false :: (unary c ++ unary t)

/-- Binary encoding of a circuit: the number of work qubits followed by the gates. -/
def Circuit.encode {n : ℕ} (C : Circuit n) : List Bool :=
  unary C.ancilla ++ C.gates.flatMap Gate.encode

/-- BQP: a family of valid quantum circuits, generated in deterministic polynomial time from the
unary input length, that decides the language with error probability at most one third. -/
def BQP : Set Language :=
  {L | ∃ C : (n : ℕ) → Circuit n, ∃ gen : List Bool → List Bool,
    PolyTime gen ∧
    (∀ n : ℕ, gen (List.replicate n true) = (C n).encode) ∧
    (∀ n : ℕ, ∀ g ∈ (C n).gates, g.Valid (C n).width) ∧
    ∀ x : List Bool,
      if L x then (2 : ℝ) / 3 ≤ acceptProb x (C x.length)
      else acceptProb x (C x.length) ≤ (1 : ℝ) / 3}

/-- Are bounded-error quantum polynomial time and bounded-error probabilistic polynomial time
the same class of languages? -/
def BQPEqualsBPP : Prop := BQP = BPP

/-! ### Sanity checks -/

/-- A circuit with no gates leaves the output qubit at zero and never accepts. -/
theorem empty_circuit_rejects (x : List Bool) (a : ℕ) :
    acceptProb x ⟨a, []⟩ = 0 := by
  classical
  unfold acceptProb
  apply Finset.sum_eq_zero
  intro z _
  by_cases hz : getBit z x.length = true
  · have hne : z ≠ initial x ⟨a, []⟩ := by
      intro heq
      subst heq
      have hlt : x.length < Circuit.width (⟨a, []⟩ : Circuit x.length) := by
        simp [Circuit.width]
      simp [getBit, hlt, initial] at hz
    simp [run, hne]
  · simp [hz]

/-- A single Hadamard gate on the output qubit makes the circuit accept with probability
one half, on every input. -/
theorem hadamard_accepts_half (x : List Bool) (a : ℕ) :
    acceptProb x ⟨a, [.hadamard x.length]⟩ = 1 / 2 := by
  classical
  let C : Circuit x.length := ⟨a, [.hadamard x.length]⟩
  let z₀ : Basis C.width := initial x C
  let z₁ : Basis C.width := setBit z₀ x.length true
  have hlt : x.length < C.width := by simp [C, Circuit.width]
  have h₀ : getBit z₀ x.length = false := by
    simp [z₀, getBit, hlt, initial]
  have h₁ : getBit z₁ x.length = true := by
    simp [z₁, getBit, hlt, setBit]
  change (∑ z : Basis C.width, if getBit z x.length then
    Complex.normSq (run C.gates (fun z : Basis C.width => if z = z₀ then 1 else 0) z)
    else 0) = 1 / 2
  rw [Finset.sum_eq_single z₁]
  · have hne : z₁ ≠ z₀ := by
      intro heq
      rw [heq, h₀] at h₁
      cases h₁
    have hs₀ : setBit z₁ x.length false = z₀ := by
      funext i
      by_cases hi : i.val = x.length
      · have : i = ⟨x.length, hlt⟩ := Fin.ext hi
        subst this
        simp [setBit]
        simpa [getBit, hlt] using h₀.symm
      · simp [z₁, setBit, hi]
    have hs₁ : setBit z₁ x.length true = z₁ := by
      funext i
      by_cases hi : i.val = x.length <;> simp [z₁, setBit, hi]
    simp only [h₁, ↓reduceIte, C, run, List.foldl_cons, List.foldl_nil, applyGate, hs₀, hs₁,
      hne, ↓reduceIte]
    simp [Complex.normSq_ofReal]
  · intro z _ hne
    by_cases hz : getBit z x.length = true
    · have hs₀ : setBit z x.length false ≠ z₀ := by
        intro heq
        apply hne
        funext i
        by_cases hi : i.val = x.length
        · have : i = ⟨x.length, hlt⟩ := Fin.ext hi
          subst this
          simp [z₁, setBit]
          simpa [getBit, hlt] using hz
        · have := congrFun heq i
          simpa [z₁, setBit, hi] using this
      have hs₁ : setBit z x.length true ≠ z₀ := by
        intro heq
        have := congrArg (fun w => getBit w x.length) heq
        simp [getBit, hlt, setBit] at this
        have h₀' := h₀
        simp [getBit, hlt] at h₀'
        rw [this] at h₀'
        cases h₀'
      simp [C, run, applyGate, hz, hs₀, hs₁]
    · simp [hz]
  · simp

/-- Every language decided deterministically in polynomial time, independently of the random
bits, belongs to BPP. -/
theorem deterministic_mem_bpp (L : Language) (A : List Bool → List Bool)
    (hA : PolyTime A) (hcorrect : ∀ x r, A (pair x r) = [L x]) : L ∈ BPP := by
  classical
  refine ⟨0, A, hA, ?_⟩
  intro x
  simp [hcorrect]
  norm_num

end BQPVersusBPP
