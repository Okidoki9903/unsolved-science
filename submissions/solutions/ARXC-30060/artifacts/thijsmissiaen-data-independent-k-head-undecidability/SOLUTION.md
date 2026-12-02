# Resolution of Open Problem (2) on Data-Independent Multi-Head Finite Automata (`ARXC-30060`)

**Target:** `ARXC-30060` — Markus Holzer, Martin Kutrib, and Andreas Malcher, *Multi-Head Finite Automata: Characterizations, Concepts and Open Problems* (`arXiv:0906.3051v1`, Section 4.2, Open Problem 2).

**Status:** Complete, zero-`sorry`, machine-checked Lean 4.36.0 + Mathlib v4.36.0 proof (`Solution.lean`) establishing undecidability and non-semi-decidability for all standard decision problems on $k$-head data-independent (oblivious) finite automata for every $k \ge 2$ (`1DiDFA(k)`, `2DiDFA(k)`, `1DiNFA(k)`, `2DiNFA(k)`).

---

## Exact Problem Statement (`csp.tex`, lines 1025–1033)

From Section 4.2 (*Data-Independent Multi-Head Finite Automata*) of Holzer, Kutrib, and Malcher (`arXiv:0906.3051v1`):

> We close this subsection by mentioning some open problems for further research:
> (1) Determine the bounds of the conversions of one-head data-independent finite automata into one-head data-dependent deterministic, nondeterministic, and alternating finite automata and *vice versa*.
> **(2) Consider decidability and complexity questions such as equivalence, non-emptiness, etc. for $k$-head data-independent finite automata.**
> Finally, the most interesting point for research might be (3) the one-way $k$-head hierarchy for data-independent finite automata.

---

## Literature Context & Transparency

This submission provides a **complete, self-contained Lean 4 formalization** resolving the decidability and semi-decidability status of all classical decision problems for $k$-head data-independent finite automata for $k \ge 2$:

- **Background in `arXiv:0906.3051v1`:** Holzer, Kutrib, and Malcher define data-independent (oblivious) $k$-head finite automata (`1DiDFA(k)`, `2DiDFA(k)`, `1DiNFA(k)`, `2DiNFA(k)`) in Definition 5 (`csp.tex`, lines 884–889), where the position of every input head $i$ after step $t$ on input $w$ is a function $f_M(|w|, i, t)$ depending only on $i$, $t$, and $|w|$. They prove determinism equals nondeterminism via powerset construction (`Theorem 12`, `equivalence-for-di`) and observe that $k = 1$ reduces to ordinary finite automata (`csp.tex`, line 897).
- **Decidability boundary ($k = 1$ vs. $k \ge 2$):**
  - For $k = 1$, every one-way $1$-head finite automaton recognizes a regular language, so emptiness, non-emptiness, universality, equivalence, inclusion, finiteness, and infiniteness are decidable.
  - For all $k \ge 2$, even the weakest model — **one-way deterministic data-independent $k$-head finite automata (`1DiDFA(k)`)** — can verify exponentially stretched valid computation histories of a fixed universal Turing machine (`TM0`) using a speed-$1/2$ vs. speed-$1$ head trajectory. Consequently, every classical decision problem is undecidable, and all co-RE-complete problems (emptiness, universality, equivalence, inclusion, finiteness, regularity) are not even semi-decidable (`¬REPred`).
- **Scope note:** `Solution.lean` formalizes the full $k \ge 2$ undecidability and non-semi-decidability theorems across `1DiDFA(k)`, `2DiDFA(k)`, `1DiNFA(k)`, and `2DiNFA(k)` (note that `1DiDFA(k) ⊆ 2DiDFA(k)` and `1DiNFA(k) ⊆ 2DiNFA(k)` trivially, so negative results for `1DiDFA(k)` and `1DiNFA(k)` immediately apply to the two-way classes as well). Complexity bounds for $k = 1$ and $k$-head data-independent complexity trade-offs remain outside the formal Lean theorems proved here.

---

## Proof Architecture (`Solution.lean`)

All definitions and theorems live in namespace `ARXC30060` in `Solution.lean` (~5,675 lines, zero `sorry`, standard axioms `propext`, `Classical.choice`, `Quot.sound` only):

1. **Section 1 — Fixed Finite Universal `TM0` Machine (`UniversalTM0`):**
   - From Mathlib's `Nat.Partrec.Code`, `ToPartrec`, `TM2to1`, and `TM1to0`, we extract a fixed finite-state Turing machine `UnivMU : TM0.Machine UnivΓ UnivΛ` (`exists_univFinTM0`) over finite types `UnivΓ` and `UnivΛ` (`Fintype`, `DecidableEq`, `Inhabited`), together with a computable input encoder `univInput : ℕ → List UnivΓ`.
   - Theorem `univMU_eval_dom_iff` proves `(TM0.eval UnivMU (univInput e)).Dom ↔ (univPartFun e).Dom`, where `univPartFun` is shown non-computable (`univPartFun_not_computable`) and whose complement is not recursively enumerable (`univPartFun_compl_not_re`).

2. **Section 2 — Multi-Head Finite Automata (`MultiHeadAutomata`):**
   - Formalizes `MHDFA A k` and `MHNFA A k` (Definitions 1 and 5 of `arXiv:0906.3051v1`), including validity (`IsValid`), one-wayness (`IsOneWay`), data-independence (`IsDataIndependent`), total halting (`HaltsOnAll`), complementation (`MHDFA.complement`), empty automaton (`MHDFA.emptyAut`), and deterministic-to-nondeterministic embedding (`MHNFA.ofDFA`), along with `Primcodable` instances and `Computable` proofs for these constructions.

3. **Section 3 — Windowed `TM0` Simulation (`WindowTM0`):**
   - Defines finite tape windows `WinCfg Γ Λ L` (`Fin L → Cell Γ Λ`), local transition step `localNext`, and window transition relation `WinStep M c₁ c₂`.
   - Proves exact soundness and completeness (`winStep_of_step`, `step_of_winStep`, `winStep_unique`): `TM0.eval M inp` halts iff there exists a window size $L > |\text{inp}|$ and a finite trace $c_0, \dots, c_m \in \text{WinCfg}\ \Gamma\ \Lambda\ L$ starting at `mkWin L pos₀ (TM0.init inp)` and ending in a halting cell.

4. **Section 4 — Computable `1DiDFA(2)` & `1DiDFA(k)` Reduction (`OneWayDiDFA2Reduction`):**
   - For any finite `TM0` machine `M` and `inp : List Γ`, constructs `build1DiDFA2 M inp : MHDFA (EncSym Γ Λ) 2`.
   - Head 1 and Head 2 follow a **strictly data-independent** 3-phase trajectory (`phaseDirs`):
     - Phase 0: `(stay, right)` (Head 1 at `1`, Head 2 at `1 → 2`)
     - Phase 1: `(stay, right)`
     - Phase 2: `(right, right)`
     Thus Head 2 moves at speed $1$ while Head 1 moves at speed $1/2$ (on alternating steps).
   - Valid halting histories are encoded via an **exponentially stretched word** `encWord ws` of length $L \cdot 2^{m+1} - 1$ (`block_decomp`):
     - Prefix $1 \le p < L$: padding `.pad`
     - Block $j \in \{0, \dots, m\}$, indices $L \cdot 2^j \le p < L \cdot 2^{j+1}$: each cell $i \in \{0, \dots, L-1\}$ of configuration $c_j$ is repeated $2^j$ times (`encWordAt`), with alternating cell-parity (`cellCol`) and configuration-parity (`cfgCol`) bits and local left/mid/right neighborhood tags (`ConfigSym`).
   - Because block $j+1$ has double the length of block $j$, Head 1 reading block $j$ at speed $1/2$ aligns symbol-for-symbol with Head 2 reading block $j+1$ at speed $1$ (`alignOk`), while Head 2 independently verifies block-0 initialization (`initStep`) and intra-block repetition/transitions (`head2Step`).
   - Proves:
     - Structural invariants: `build1DiDFA2_valid`, `build1DiDFA2_oneWay`, `build1DiDFA2_dataIndependent`, `build1DiDFA2_haltsOnAll`.
     - Completeness & soundness: `build1DiDFA2_complete`, `build1DiDFA2_sound`.
     - Non-regularity when `M` halts on `inp` (`build1DiDFA2_not_regular`), since accepted words have exponential block structure.
     - Head-padding (`MHDFA.padHeads`) from $2$ heads to any $k \ge 2$ preserving validity, one-wayness, data-independence, halting, and language (`padHeads_computable`, `padHeads_language`).
     - Full primitive-recursive computability: `primrec_trNat`, `primrec_univInput`, `primrec_build1DiDFA2`, yielding `red1DiDFA_computable`.

5. **Section 5 — Main Undecidability & Non-Semi-Decidability Theorems (`MainUndecidability`):**
   - For every $k \ge 2$, `red1DiDFA k hk e : MHDFA UnivEncSym k` (and `red1DiNFA k hk e : MHNFA UnivEncSym k`) satisfies:
     - $L(A_k(e)) \neq \emptyset \iff (\text{univPartFun } e).\text{Dom}$ (`red1DiDFA_nonempty_iff`),
     - $L(A_k(e)) = \emptyset \iff \neg(\text{univPartFun } e).\text{Dom}$ (`red1DiDFA_empty_iff`),
     - $L(A_k(e))\text{ is infinite} \iff (\text{univPartFun } e).\text{Dom}$ (`red1DiDFA_infinite_iff`, since every halting trace can be padded to arbitrarily large window sizes $L$),
     - $L(A_k(e))\text{ is regular} \iff \neg(\text{univPartFun } e).\text{Dom}$ (`red1DiDFA_regular_iff`).
   - Together with computable complementation (`MHDFA.complement` via `HaltsOnAll`) and comparison against `MHDFA.emptyAut`, this proves for every $k \ge 2$:
     - **Non-emptiness:** `diDFA_nonemptiness_undecidable`, `diNFA_nonemptiness_undecidable` (`¬ ComputablePred`)
     - **Emptiness:** `diDFA_emptiness_not_re` (`¬ REPred`), `diDFA_emptiness_undecidable`, `diNFA_emptiness_not_re`
     - **Universality:** `diDFA_universality_not_re` (`¬ REPred`), `diDFA_universality_undecidable`, `diNFA_universality_not_re`
     - **Equivalence:** `diDFA_equivalence_not_re` (`¬ REPred`), `diDFA_equivalence_undecidable`, `diNFA_equivalence_not_re`
     - **Inclusion:** `diDFA_inclusion_not_re` (`¬ REPred`), `diDFA_inclusion_undecidable`, `diNFA_inclusion_not_re`
     - **Finiteness:** `diDFA_finiteness_not_re` (`¬ REPred`), `diDFA_finiteness_undecidable`, `diNFA_finiteness_not_re`
     - **Infiniteness:** `diDFA_infiniteness_undecidable`, `diNFA_infiniteness_undecidable` (`¬ ComputablePred`)
     - **Regularity:** `diDFA_regularity_not_re` (`¬ REPred`), `diDFA_regularity_undecidable`, `diNFA_regularity_not_re`

---

## Verification

1. **Official Lean 4 Checker:**
   ```bash
   python -X utf8 tools/lean_check.py "C:\Users\Thijs\Desktop\Projecten\unsolved-science-work\arxc-30060\Solution.lean"
   ```
   Result:
   ```text
   [PASS] C:\Users\Thijs\Desktop\Projecten\unsolved-science-work\arxc-30060\Solution.lean
      - axiom audit passed on 1486 declarations: only propext, Classical.choice, Quot.sound

   1/1 Lean file(s) passed.
   ```

2. **Concrete Reduction Smoke Check (`verify.py`):**
   Simulates the exact speed-$1/2$ vs. speed-$1$ `1DiDFA(2)` verifier construction (`phaseDirs`, `encWord`, `initStep`, `head2Step`, `alignOk`, `stepBody`) on concrete halting and looping `TM0` machines, confirming data-independent trajectories, acceptance of valid exponentially stretched traces, and rejection of corrupted traces.
