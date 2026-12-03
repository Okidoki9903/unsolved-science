# Solution Summary: ARXC-30163 — Conjecture 8.4 (`Ct3r2`) for `t = 3, r = 2` Threshold Games

## 1. Statement Formalized & Resolved

This submission provides a complete, standalone, zero-import **Lean 4.36.0** proof (no Mathlib, no unfinished placeholders, custom axioms, or kernel-bypass tactics; standard axioms `[propext, Classical.choice, Quot.sound]` only) of **Conjecture 8.4 (`Ct3r2`)** from Freixas, Freixas, and Kurz, *"Characterization of threshold functions: state of the art, some new contributions and open problems"* ([arXiv:1603.00329v2](https://arxiv.org/abs/1603.00329v2), Section 8).

Under the Carreras–Freixas invariants `ValidT3R2 n m1 m2` (`n : Vec3`, `n.c1, n.c2, n.c3 > 0`, `m1, m2 ∈ Λ(n)` shift-minimal incomparable winning coalition vectors ordered lexicographically by `(p1N, p2N)`):

1. **`ARXC30163C84.conjecture_8_4_part1`**:
   ```lean
   Weighted n m1 m2 ↔ PlayerTradeRobust n m1 m2 3
   ```
2. **`ARXC30163C84.conjecture_8_4_part2`**:
   ```lean
   (PlayerTradeRobust n m1 m2 2 ∧ ¬ PlayerTradeRobust n m1 m2 3) ↔
     (InFamily1 n m1 m2 ∨ InFamily2 n m1 m2)
   ```
3. **`ARXC30163C84.conjecture_8_4_complete`**:
   Conjunction of both equivalences for all `ValidT3R2 n m1 m2`.

There are no reduced hypotheses or side assumptions: `ValidT3R2` captures the exact `t = 3, r = 2` complete simple game class, `Weighted` uses nonnegative monotone integer weights `w1 > w2 > w3 ≥ 0` separating all `x ∈ Λ(n)`, and `PlayerTradeRobust n m1 m2 k` matches the standard individual-player `k`-trade robustness definition.

## 2. Proof Architecture (`ARXC30163Conjecture84.lean`)

1. **Player vs. Vector `k`-TR & Canonical Basis Reduction**:
   - `playerTradeRobust_iff_vectorTradeRobust`: reduces player-level profile invariance to coalitional vector sums (`sumVec3 xs = sumVec3 ys`).
   - `vectorTradeRobust2_iff_no2PsumObs`: characterizes 2-trade robustness as non-existence of a pair in `candYmax n m1 m2` (`≤ 9` vectors `candYij n m1 m2 i j`) $P$-sum dominating `{2*m1, m1+m2, 2*m2}`.
   - `feas_2d_pos_or_obs` & `feas_2d_pos_nonneg_or_obs`: constructive 2D integer feasibility vs. single/pair cross-product obstruction certificates.
2. **Exact 4-Sign-Case Classification (`classification_2TR`)**:
   - `case1_weighted`: `p2 m2 > p2 m1`, `p3 m2 > p3 m1` ⇒ `Weighted`.
   - `case2b_weighted`: `p2 m2 > p2 m1`, `p3 m2 = p3 m1` ⇒ `Weighted`.
   - `case2c_weighted`: `p2 m2 > p2 m1`, `p3 m2 < p3 m1` ⇒ `Weighted`.
   - `case2a_classification`: `p2 m2 ≤ p2 m1` (forcing `p3 m1 < p3 m2` by `¬ ShiftLe m2 m1`) splits `p1 m1 = p1 m2` (`case2a_branchA` ⇒ `Weighted`) vs. `p1 m2 < p1 m1` on the 5-element slice basis `S = [(0,0), (1,1), (2,2), (0,2), (1,2)]`:
     - Single obstruction `(2,2)` (`case2a_single_22`) yields either `Weighted` or the two exact exceptional families `InFamily1 ∨ InFamily2`.
     - Single obstructions `(0,0)`, `(1,1)`, `(0,2)`, `(1,2)` and all 25 pair obstructions (using lex slice lifts `slice_lex_u1_eps`/`slice_lex_u2_eps`, cross-product conditions `hcross`, and explicit 2-Psum contradictions) resolve cleanly to `Weighted`.
3. **Final Assembly (`Sub-block 6E`)**:
   Combines `classification_2TR` with `weighted_implies_playerTradeRobust`, `playerTradeRobust_mono`, `family1_2TR`, `family2_2TR`, `family1_not_3TR`, and `family2_not_3TR`.

## 3. Reproducible Verification

- **Lean 4.36.0 standalone build & axiom audit**:
  - Compiled `ARXC30163Conjecture84.lean` (`9,102` lines, `565,703` bytes) locally (`lean -j4 -o ...`) and in CI (`sntntHb/arxc-30163-conjecture84-threshold-games`, run `46889450072`, `4m58s`).
  - Audited all `852` declarations in `ARXC30163C84` via `Lean.collectAxioms`: `AXIOM_AUDIT_PASS decls=852` (`[propext, Classical.choice, Quot.sound]` only, no placeholders).
- **Exact rational & exhaustive Python verification (`verify_conjecture84.py`)**:
  - Exhaustive check over all `136,962` `ValidT3R2` games with `N ≤ 13`: `0` mismatches.
  - Canonical `InFamily1 ∪ InFamily2` counts for `N = 10..17`: `[0, 2, 5, 9, 14, 22, 32, 44]` (`128` instances) with verified 3-trade witnesses `[m1, m1, m1] -> [y1, y2, y3]`.
  - Adversarial and boundary trace suite: `17/17` passed.
- **Standalone repository**: https://github.com/sntntHb/arxc-30163-conjecture84-threshold-games (`v1.0.0`)
