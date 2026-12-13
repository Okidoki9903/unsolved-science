import Mathlib

/-!
# Turing Completeness of Unique Elementary Cellular Automata (CS-10036)

The catalog and Wikipedia both ask, as a single sentence, “What is the Turing
completeness status of all unique elementary cellular automata?” This file
pins that question to the standard reading in the literature.

- **Sources:**
  - Wikipedia, List of unsolved problems in computer science:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_computer_science#Other_problems>
  - Wikipedia, Elementary cellular automaton (Wolfram codes; 88 inequivalent
    rules under reflection and complementation; Rule 110 is Turing complete):
    <https://en.wikipedia.org/wiki/Elementary_cellular_automaton>
  - Matthew Cook, *Universality in Elementary Cellular Automata*, Complex
    Systems 15 (2004), 1–40.
- **Author:** AIandLabor
- **Chosen formulation.** An *elementary cellular automaton* is a one-dimensional,
  two-state, radius-1 CA, one of Wolfram's 256 rules `0, …, 255`. Two rules are
  *equivalent* when they are equal or are obtained from each other by
  reflection (left–right mirror), complementation (swap the roles of `0` and
  `1`), or both; there are 88 inequivalent (“unique”) classes. A rule is
  *Turing complete* when it can simulate Mathlib's universal partial recursive
  function `Nat.Partrec.Code.eval`, using only primitive-recursive encodings
  and decodings of finite windows (so the CA, not the decoder, performs the
  unbounded computation). The open problem is the classification of those 88
  canonical representatives as Turing complete or not.
- **Status:** Open classification. The file records the definitions and checks
  a few cheap identities (nilpotence of rules `0` and `255`, identity rule `204`,
  the class `{110, 124, 137, 193}` of Rule 110, and that `0` and `110` are
  canonical while `124` and `255` are not). The count of 88 classes is the
  standard fact from Wikipedia; this file defines the canonical filter but does
  not compute its cardinality. It does not prove that Rule 110 is Turing
  complete, and it does not complete the classification.
-/

open Nat.Partrec (Code)

/-- Neighborhood index `4 * left + 2 * center + right`, with `true` as `1`. -/
def neighborhoodIndex (left mid right : Bool) : ℕ :=
  (if left then 4 else 0) + (if mid then 2 else 0) + (if right then 1 else 0)

/-- Wolfram output of an elementary rule on a three-cell neighborhood. -/
def ecaOutput (rule : Fin 256) (left mid right : Bool) : Bool :=
  ((rule : ℕ) / 2 ^ neighborhoodIndex left mid right) % 2 = 1

/-- One synchronous step of an elementary CA on a bi-infinite configuration. -/
def ecaStep (rule : Fin 256) (x : ℤ → Bool) : ℤ → Bool :=
  fun i => ecaOutput rule (x (i - 1)) (x i) (x (i + 1))

/-- The `i`-th Wolfram bit of a rule, `i` taken modulo `8`. -/
def ruleBit (rule : Fin 256) (i : ℕ) : ℕ :=
  ((rule : ℕ) / 2 ^ (i % 8)) % 2

lemma packRule_lt (f : ℕ → ℕ) :
    ∑ i ∈ Finset.range 8, (f i % 2) * 2 ^ i < 256 := by
  have hle : ∑ i ∈ Finset.range 8, (f i % 2) * 2 ^ i ≤ ∑ i ∈ Finset.range 8, 2 ^ i := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hi : f i % 2 ≤ 1 := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by norm_num : 0 < 2))
    calc
      (f i % 2) * 2 ^ i ≤ 1 * 2 ^ i := Nat.mul_le_mul_right _ hi
      _ = 2 ^ i := one_mul _
  have hsum : ∑ i ∈ Finset.range 8, 2 ^ i = 255 := by decide
  omega

/-- Pack eight bits `f 0, …, f 7` (each reduced modulo `2`) as a Wolfram rule. -/
def packRule (f : ℕ → ℕ) : Fin 256 :=
  ⟨∑ i ∈ Finset.range 8, (f i % 2) * 2 ^ i, packRule_lt f⟩

/-- Left–right reflection of a neighborhood index: `4l+2c+r ↦ 4r+2c+l`. -/
def reflectIndex (i : ℕ) : ℕ :=
  let l := i / 4 % 2
  let c := i / 2 % 2
  let r := i % 2
  4 * r + 2 * c + l

/-- The mirrored rule of `rule` (reflection through a vertical axis). -/
def reflectRule (rule : Fin 256) : Fin 256 :=
  packRule fun i => ruleBit rule (reflectIndex i)

/-- The complementary rule of `rule` (swap the roles of `0` and `1`).
The `i`-th bit is the negation of bit `7 - i` of the original rule. -/
def complementRule (rule : Fin 256) : Fin 256 :=
  packRule fun i => 1 - ruleBit rule (7 - i % 8)

/-- Equivalence class of an elementary rule under reflection, complementation,
and both (the Klein four-group of “trivial” geometric symmetries). -/
def ruleClass (rule : Fin 256) : Finset (Fin 256) :=
  {rule, reflectRule rule, complementRule rule, complementRule (reflectRule rule)}

theorem ruleClass_nonempty (rule : Fin 256) : (ruleClass rule).Nonempty :=
  ⟨rule, by simp [ruleClass]⟩

/-- Canonical representative: the least Wolfram code in the rule's class. -/
def canonical (rule : Fin 256) : Fin 256 :=
  (ruleClass rule).min' (ruleClass_nonempty rule)

/-- The 88 unique (inequivalent) elementary cellular automata, represented by
their least Wolfram codes. -/
def uniqueElementaryRules : Finset (Fin 256) :=
  Finset.univ.filter fun r => canonical r = r

/-- A rule is nilpotent if, after a uniform number of steps, every
configuration has collapsed to a constant configuration. -/
def IsNilpotentECA (rule : Fin 256) : Prop :=
  ∃ N : ℕ, ∃ b : Bool, ∀ x : ℤ → Bool, (ecaStep rule)^[N] x = fun _ => b

/-- Place a finite Boolean word on the non-negative cells, using a constant
background everywhere else. -/
def embed (bg : Bool) (bits : List Bool) : ℤ → Bool :=
  fun i => if 0 ≤ i then bits.getD i.toNat bg else bg

/-- The lowest `len` binary digits of `n`, as a Boolean word. -/
def bitsOf (n len : ℕ) : List Bool :=
  (List.range len).map fun i => decide ((n / 2 ^ i) % 2 = 1)

/-- Pack the window `x start, …, x (start + len - 1)` as a natural number. -/
def packWindow (x : ℤ → Bool) (start len : ℕ) : ℕ :=
  ∑ i ∈ Finset.range len, (if x (start + i) then 1 else 0) * 2 ^ i

/-- Turing completeness for an elementary CA.

The rule can simulate Mathlib's universal partial recursive function
`Nat.Partrec.Code.eval`: there is a constant background and primitive-recursive
encoders / decoders of finite windows such that, for every code `c` and input
`n`, the value of `eval c n` (if any) is exactly what the decoder reads from
some later iterate of the CA, and no value is ever decoded if `eval c n`
diverges.

Requiring the encoder and decoder to be primitive recursive (rather than
arbitrary computable functions) is essential: if they were allowed to be any
partial recursive functions, they could implement `eval` at time `0` and every
rule would be vacuously “Turing complete.” -/
def IsTuringCompleteECA (rule : Fin 256) : Prop :=
  ∃ (bg : Bool) (enc encLen : ℕ → ℕ) (dec : ℕ → Option ℕ)
    (start outLen : ℕ → ℕ),
    Primrec enc ∧ Primrec encLen ∧ Primrec dec ∧ Primrec start ∧ Primrec outLen ∧
      ∀ (c : Code) (n k : ℕ),
        k ∈ Code.eval c n ↔
          ∃ t : ℕ,
            dec
                (packWindow
                  ((ecaStep rule)^[t]
                    (embed bg
                      (bitsOf (enc (Nat.pair (Encodable.encode c) n))
                        (encLen (Nat.pair (Encodable.encode c) n)))))
                  (start t) (outLen t)) =
              some k

/-- The open classification (CS-10036): which of the 88 unique elementary rules
are Turing complete? This file does not compute the set. -/
def TuringCompleteUniqueECA : Set (Fin 256) :=
  {r | canonical r = r ∧ IsTuringCompleteECA r}

/-! ### Small, fully checked facts -/

theorem ecaOutput_zero (l m r : Bool) : ecaOutput 0 l m r = false := by
  simp [ecaOutput]

theorem ecaOutput_twoFiftyFive (l m r : Bool) :
    ecaOutput (255 : Fin 256) l m r = true := by
  have hidx : neighborhoodIndex l m r ≤ 7 := by
    unfold neighborhoodIndex
    split_ifs <;> norm_num
  have : ((255 : ℕ) / 2 ^ neighborhoodIndex l m r) % 2 = 1 := by
    have : neighborhoodIndex l m r ≤ 7 := hidx
    interval_cases neighborhoodIndex l m r <;> norm_num
  simpa [ecaOutput] using this

theorem isNilpotent_zero : IsNilpotentECA 0 := by
  refine ⟨1, false, ?_⟩
  intro x
  funext i
  simp [Function.iterate_succ, Function.iterate_zero, ecaStep, ecaOutput_zero]

theorem isNilpotent_twoFiftyFive : IsNilpotentECA (255 : Fin 256) := by
  refine ⟨1, true, ?_⟩
  intro x
  funext i
  simp [Function.iterate_succ, Function.iterate_zero, ecaStep, ecaOutput_twoFiftyFive]

/-- Rule 204 is the identity CA: the new state of a cell is its current state. -/
theorem ecaOutput_twoHundredFour (l m r : Bool) :
    ecaOutput (204 : Fin 256) l m r = m := by
  cases l <;> cases m <;> cases r <;> decide

theorem ecaStep_twoHundredFour (x : ℤ → Bool) : ecaStep (204 : Fin 256) x = x := by
  funext i
  simp [ecaStep, ecaOutput_twoHundredFour]

/-- The mirror of Rule 110 is Rule 124, as on Wikipedia's elementary-CA page. -/
theorem reflectRule_oneTen : reflectRule (110 : Fin 256) = (124 : Fin 256) := by
  decide

/-- The complement of Rule 110 is Rule 137. -/
theorem complementRule_oneTen : complementRule (110 : Fin 256) = (137 : Fin 256) := by
  decide

/-- The mirrored complement of Rule 110 is Rule 193, as on Wikipedia. -/
theorem complementRule_reflectRule_oneTen :
    complementRule (reflectRule (110 : Fin 256)) = (193 : Fin 256) := by
  decide

theorem ruleClass_oneTen :
    ruleClass (110 : Fin 256) = {(110 : Fin 256), 124, 137, 193} := by
  ext r
  simp [ruleClass, reflectRule_oneTen, complementRule_oneTen,
    complementRule_reflectRule_oneTen]
  tauto

theorem canonical_oneTen : canonical (110 : Fin 256) = (110 : Fin 256) := by
  simp [canonical, ruleClass_oneTen]

theorem canonical_zero : canonical (0 : Fin 256) = (0 : Fin 256) := by
  decide

theorem not_canonical_twoFiftyFive : canonical (255 : Fin 256) ≠ (255 : Fin 256) := by
  decide

theorem not_canonical_oneTwoFour : canonical (124 : Fin 256) ≠ (124 : Fin 256) := by
  decide

theorem mem_uniqueElementaryRules_zero : (0 : Fin 256) ∈ uniqueElementaryRules := by
  simp [uniqueElementaryRules, canonical_zero]

theorem mem_uniqueElementaryRules_oneTen : (110 : Fin 256) ∈ uniqueElementaryRules := by
  simp [uniqueElementaryRules, canonical_oneTen]

theorem not_mem_uniqueElementaryRules_oneTwoFour :
    (124 : Fin 256) ∉ uniqueElementaryRules := by
  simp [uniqueElementaryRules, not_canonical_oneTwoFour]
