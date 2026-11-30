# ARXC-30100 — Open Problem 42 (Section 5.13, Problem 18(1) & 18(2)): Confluence and Uniqueness of Normal Forms Modulo a Single Commutation Rule

- **Problem ID**: `ARXC-30100`
- **Source**: Assaf Kfoury, *"String Rewriting Systems: Brief Introduction and Sample of Open Problems"*, [`arXiv:2608.19397v2`](https://arxiv.org/abs/2608.19397) (2026), Section 5.13, Open Problem 42 (Problem 18(1) & 18(2)).
- **Standalone Archive & CI**:
  - GitHub Repository (with `Verify Lean 4 Proof & Adversarial Traces` workflow): [`sntntHb/arxc-30100-srs-commutation-confluence`](https://github.com/sntntHb/arxc-30100-srs-commutation-confluence)
  - Zenodo Version DOI (`v1.0.0`): [`10.5281/zenodo.24695023`](https://doi.org/10.5281/zenodo.24695023)
  - Zenodo Concept DOI (all versions): [`10.5281/zenodo.24695022`](https://doi.org/10.5281/zenodo.24695022)
- **Background & Attribution**:
  - Paliath Narendran & Friedrich Otto (1988), *"Preperfectness is undecidable for Thue systems containing only length-reducing rules and a single commutation rule"*, *Information Processing Letters* 29(3):125–130.
  - Marvin L. Minsky (1961), *"Recursive Unsolvability of Post's Problem of 'Tag' and Other Topics in Theory of Turing Machines"*, *Annals of Mathematics* 74(3):437–455.
  - Merged **PR #1347** (`k-sandhu`, merged `2026-11-30T17:08:38Z`) formalized **Part (1)** using a Turing-machine reduction in Lean 4 + Mathlib (`ConfluenceCommutationUndecidable.lean`). Note that `ARXC-30100/brean0-perm-sweeper-cubic-srs-bounds` addresses Open Problem 43 (Section 5.14), whereas this submission supersedes `ARXC-30100/k-sandhu-problem18-undecidability` on Section 5.13 / Open Problem 42.
  - **What this contribution adds**:
    1. **Complete formal resolution of Open Problem 42, Part (2)** (which remained open): exact syntactic sufficient conditions preserving uniqueness of normal forms modulo $C = \{ab \leftrightarrow ba\}$, four mechanized sharpness counterexamples proving every syntactic hypothesis is necessary, and a bounded-counterexample decidability theorem (`2L^2 + 5L` peak bound) for anchored bridge-free strictly length-reducing SRSs.
    2. **Independent pure Lean 4.36.0 core (zero-import) formalization of Part (1)** via a 2-counter Minsky machine reduction (`buildSRS`), proving `Confluent (buildSRS M ++ commRules Sym.a Sym.b) ↔ ¬ Halts M` and `UniqueNormalFormsModC (buildSRS M) Sym.a Sym.b ↔ ¬ Halts M`, together with concrete 1-state halting and looping instances.

---

## Summary of Main Results

### 1. Abstract Rewriting & Equivalence Theorem (`Section 1`)
For any finite SRS $R$ satisfying `StrictlyLengthReducing R` and commutation pair $C = \{ab \leftrightarrow ba\}$:
- **`confluence_equivalences`** (`ARXC30100Problem18.lean:310`): proves the four-way equivalence
  $$\text{Confluent}(R \cup C) \iff \text{ChurchRosser}(R \cup C) \iff \text{ConfluentModC}(R, C) \iff \text{UniqueNormalFormsModC}(R, C).$$
- **`modulo_newman_length_reducing`** (`ARXC30100Problem18.lean:400`): modulo Newman's lemma reducing confluence of $R \cup C$ to joinability of modulo-$C$ critical peaks $(w_1, w_2, u, v)$ with $u \leftarrow_R w_1 \equiv_C w_2 \to_R v$.
- **`equivC_iff_blockEquiv`** (`ARXC30100Problem18.lean:732`): block decomposition characterization showing $u \equiv_C v$ iff their sequences of non-$\{a,b\}$ separators match identically and each corresponding $\{a,b\}$-block preserves exact $a$- and $b$-multiplicities.

### 2. Open Problem 42(2) — Syntactic Characterization, Sharpness & Bridge-Free Decidability (`Section 3`)
- **Syntactic Preservation (`syntactic_preservation`, line 950)**:
  If $R$ is strictly length-reducing, confluent, and every rule LHS `r.lhs` satisfies both:
  1. `BoundaryIsolated a b r.lhs` (neither first nor last symbol of `r.lhs` is `a` or `b`), and
  2. `MonochromaticAB a b r.lhs` (no adjacent `[a, b]` or `[b, a]` factor occurs inside `r.lhs`),
  then introducing $C = \{ab \leftrightarrow ba\}$ preserves `UniqueNormalFormsModC R a b` and `Confluent (R ++ commRules a b)`.
- **Exact Four-Way Sharpness (`lines 1167–1402`)**:
  Dropping any single component breaks `UniqueNormalFormsModC` even for strictly length-reducing confluent SRSs:
  - `sharpness_drop_boundary_no_a` (`R1 = [xb → y1, bz → y2, y1 z → u, x y2 → u]`, line 1167): drops `BoundaryIsolated` completely (`a` does not appear anywhere in `R1`).
  - `sharpness_drop_right_boundary` (`R2 = [ca → d, cb → e]`, line 1253): drops only right boundary isolation.
  - `sharpness_drop_left_boundary` (`R2' = [ac → d, bc → e]`, line 1293): drops only left boundary isolation.
  - `sharpness_drop_monochromatic` (`R3 = [cabd → e, cbad → f]`, line 1364): satisfies full `BoundaryIsolated`, drops only `MonochromaticAB`.
- **The `AnchoredRules` Finding & Decidable Bridge-Free Subclass**:
  We formalized `HasBridge R a b` (line 1409: `r1.lhs` ends in non-empty `{a, b}`-suffix anchored by non-`{a, b}` letter `c1`, `r2.lhs` begins with non-empty `{a, b}`-prefix anchored by non-`{a, b}` letter `c2`, sharing at least one of `a` or `b`) and `BridgeFree R a b := ¬ HasBridge R a b` (line 1415).
  Importantly, `BridgeFree` alone cannot bound non-joinable peaks if a rule has an all-`{a, b}` LHS (such a rule could pull arbitrarily many `a`/`b` letters from an outer block without an anchor). Requiring **`AnchoredRules R a b`** (`∀ r ∈ R, ¬ AllAB a b r.lhs`, line 1838) closes that gap cleanly:
  - **`bridge_free_bounded_counterexample`** (`ARXC30100Problem18.lean:1909`): For any strictly length-reducing, `AnchoredRules`, `BridgeFree` SRS $R$ with $a \neq b$, if $R \cup C$ is non-confluent then there exists a non-joinable modulo-$C$ peak $(w_1, w_2, u, v)$ with
    $$|w_1| \le 2 L^2 + 5 L \quad (L = \text{maxLhsLen}(R)).$$
  Because only finitely many words have length $\le 2L^2 + 5L$, confluence modulo $C$ (and hence `UniqueNormalFormsModC`) is decidable for all anchored, bridge-free, strictly length-reducing SRSs.
  *(Scope note: By Part (1) undecidability, general strictly length-reducing confluent SRSs without syntactic isolation or bridge-freedom cannot be reduced to a decidable subclass; hence Part (2) establishes exact syntactic preservation conditions + 4-way sharpness for general systems and identifies the anchored bridge-free decidable subclass.)*

### 3. Open Problem 42(1) — Pure Lean 4 Core Undecidability Reduction (`Section 4`)
For any 2-counter Minsky machine $M$ (`CounterMachine n`), `buildSRS M` (line 2950) encodes machine configurations as $2^x 3^y 5^t$ in unary between boundary markers `L` and `R1, R2`, guarded by trigger rules `L1 L2 a → L (head R chk)` and `a R1 R2 → Z` and a lookahead pre-check sweep `chk` ($D = 30$) ensuring divisibility by $5^2$ and coprimality to $2, 3$ from `(M.init, 0, 0)`:
- `buildSRS_strictlyLengthReducing` (line 3124): strictly length-reducing via `D + 1` bulk lookahead and `m < D`, `k < r`.
- `buildSRS_anchored` (line 3158): every rule in `buildSRS M` contains at least one non-`{a, b}` symbol; among non-sink rules, only `{trig1Rule, trig2Rule}` form a single `a`-bridge, demonstrating exact tightness at the boundary between `BridgeFree` decidability and co-RE-hardness.
- `buildSRS_confluent` (line 3834): `buildSRS M` alone is always confluent.
- `buildSRS_not_confluent_of_halts` (line 4731): if `Halts M`, commuting `a` across $b^{5^{2k+4}}$ diverges between the irreducible halting word and `[Z]`.
- `buildSRS_comm_confluent_of_not_halts` (line 6066): if `¬ Halts M`, exhaustive separator/overlap analysis (`joinable_of_sep_lt`, `joinable_of_sep_adj`, `overlap_same_rule`, `joinable_of_same_rule_same_pos`) proves confluence of `buildSRS M ++ commRules Sym.a Sym.b`.
- **`buildSRS_comm_confluence_iff_not_halts`** (line 6113) & **`buildSRS_unModC_iff_not_halts`** (line 6122):
  $$\text{Confluent}(\text{buildSRS } M \cup C) \iff \text{UniqueNormalFormsModC}(\text{buildSRS } M, C) \iff \neg \text{Halts}(M).$$
- Concrete 1-state sanity instances: `haltingMachine_not_confluent` (line 6135) and `loopingMachine_confluent` (line 6159).

---

## Theorem & Definition Index (`ARXC30100Problem18.lean`)

| Declaration | Line | Role |
|---|---:|---|
| `Step`, `Steps`, `Conv`, `Confluent`, `UniqueNormalFormsModC`, `ConfluentModC` | 38–92 | Abstract SRS & modulo-$C$ notions |
| `confluence_equivalences` | 310 | 4-way equivalence for strictly length-reducing $R$ |
| `newman_length_reducing`, `modulo_newman_length_reducing` | 357, 400 | Newman's lemma & modulo peak reduction |
| `BlockEquiv`, `equivC_iff_blockEquiv`, `equivC_mem_nonAB` | 502, 732, 756 | Canonical block equivalence modulo $\{ab \leftrightarrow ba\}$ |
| `MonochromaticAB`, `BoundaryIsolated`, `syntactic_preservation` | 797, 801, 950 | Problem 18(2) syntactic preservation theorem |
| `sharpness_drop_boundary_no_a`, `_right_boundary`, `_left_boundary`, `_monochromatic` | 1167–1364 | 4 counterexamples proving hypothesis necessity |
| `HasBridge`, `BridgeFree`, `AnchoredRules`, `bridge_free_bounded_counterexample` | 1409–1909 | Bounded peak theorem ($|w_1| \le 2L^2 + 5L$) & decidability |
| `CounterMachine`, `Halts`, `buildSRS`, `InBuildSRS` | 2735, 2779, 2950, 2974 | 2-counter Minsky SRS reduction |
| `buildSRS_strictlyLengthReducing`, `buildSRS_anchored`, `buildSRS_confluent` | 3124, 3158, 3834 | Length reduction, anchoring, and base confluence |
| `buildSRS_not_confluent_of_halts` | 4731 | Soundness of Minsky reduction |
| `overlap_same_rule`, `buildSRS_comm_confluent_of_not_halts` | 5407, 6066 | Completeness via separator & overlap analysis |
| `buildSRS_comm_confluence_iff_not_halts`, `buildSRS_unModC_iff_not_halts` | 6113, 6122 | Main Problem 18(1) equivalence theorems |
| `haltingMachine_not_confluent`, `loopingMachine_confluent` | 6135, 6159 | Concrete 1-state halting & looping witnesses |

---

## Verification & Reproduction

All checks were run locally against `leanprover/lean4:v4.36.0` (from `formal/lean-toolchain`):

1. **Direct Lean 4 compiler check** (zero errors, zero warnings):
   ```powershell
   cd unsolved-science/formal
   lean ..\..\arxc30100-problem18\ARXC30100Problem18.lean
   ```
   Result: exit code `0`, no output (zero errors, zero warnings).

2. **Full repository Lean verifier & axiom audit (`tools/lean_check.py`)**:
   ```powershell
   python unsolved-science/tools/lean_check.py arxc30100-problem18/ARXC30100Problem18.lean
   ```
   Result:
   ```text
   [PASS] /c/Users/sntnt/lefttosolve/arxc30100-problem18/ARXC30100Problem18.lean
      - axiom audit passed on 1278 declarations: only propext, Classical.choice, Quot.sound

   1/1 Lean file(s) passed.
   ```

3. **Independent Python simulation & sharpness check (`verify_construction.py`)**:
   ```powershell
   python arxc30100-problem18/verify_construction.py
   ```
   Result (exit code `0`):
   ```text
   [OK] haltingMachine (1-state halt) verified
   [OK] loopingMachine (1-state dec c1 0 0) reduces to [Z] for all 0 <= v <= 400
   [OK] Full unary SRS tests for inc1, inc2, dec1(pos/zero), dec2(pos/zero), spectator m=7 verified
   [OK] 7-state all-ops halting machine sweep-level trace verified
   [OK] tricky (1,0)-halting / (0,0)-looping machine rejected cleanly by chk
   [OK] All 4 Part (2) sharpness counterexamples verified
   ALL VERIFICATION CHECKS PASSED
   ```
