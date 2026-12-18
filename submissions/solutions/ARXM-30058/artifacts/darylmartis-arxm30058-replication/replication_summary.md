# ARXM-30058 replication — summary

**Claim replicated:** merged solution `ARXM-30058/s66lem-cao-beer-problem-2-questions-3-9-3-10-wijsman-topology`
(PR #2906, s66lem, merged 2026-11-30): unconditional ZFC resolution of Gerald Beer's
Problem 2 and Jiling Cao's Questions 3.9, 3.10 and 4.7 on the Wijsman topology
(arXiv:1609.03119v1 / QAGT 35, 2017), for arbitrary metrizable spaces with no
separability, cardinality, or dimension restrictions:

- **Theorem 1 (Q 3.9):** for every completely metrizable $X$ and every compatible
  metric $d$, the Wijsman hyperspace $(2^X, \mathcal{T}_{W(d)})$ is strongly
  $\alpha$-favorable (a stationary winning tactic in the strong Choquet game).
- **Theorem 2 (Q 3.10 & Beer's Problem 2):** strongly $\alpha$-favorable for all
  $d$ ⟺ strongly Choquet for all $d$ ⟺ $X$ completely metrizable — the "locally
  separable" restriction of Piątkiewicz–Zsilinszky (2010) is removed.
- **Theorem 3 (Q 4.7):** if $(2^X, \mathcal{T}_{W(d)})$ is Baire for every
  compatible $d$, then $X$ is Baire.

**Duplicate check:** no other PR replicates #2906. Open PR #3768 (s66lem Lean 4
formalization superseding the same solution) and open PR #2379 (aghilliotti,
Baire Wijsman solution) are not replications; merged PR #1053 is a spec audit.

## 1. Verbatim re-run — PASS

The author's `verify.py` (copied byte-identical from `origin/main`) run with
`python3 -O -W error`: **"ALL EXACT VERIFICATIONS PASSED (Theorems 1, 2, 3 for
ARXM-30058)."** in 0.68 s.

## 2. Independent verification — 169,392 checks, all pass

`verify_arxm30058.py` was written only from `SOLUTION.md` (the proof text);
no author code was read or reused. All arithmetic is exact
(`fractions.Fraction`); seeded RNG (20261202). Methods and models are
deliberately different from the author's verifier:

- **B1 — Discrete-Balls Lemma (Lemma 2.3):** 1,468 checks on 50 fresh random
  finite metric spaces (rational line points, random tree metrics, L-infinity
  grid subsets): pairwise disjointness of $B_\rho(q, r_q)$, and $B_\rho(z, s_z/4)$
  meeting at most one ball, for every $z$.
- **B2 — Finite-Union Universal Isolation Metric (Lemma 2.5):** construction
  rebuilt from the proof on three fresh finite models (rational line, L-infinity
  grid, tree metric; 36 tuples total). For each model: all $N^3$ triangle
  inequalities exact, $d \ge \min(1, \rho)$, and the exact ball-complement
  identity $\overline{B}_d(q_{\mathbf{u}}, 1) = X \setminus U(\mathbf{u})$ for
  every tuple $\mathbf{u}$.
- **B3 — Zero-Delta Isolation Lemma (Lemma 1.1):** 90 random $\gamma$-perturbations
  on fresh finite models: $\gamma > 0$, perturbed $F' \in W$,
  $\delta_0 = \rho(p, F') > 0$, and no open ball around $p$ of radius $< \delta_0$
  meets $F'$ (the contradiction step). 90 further cases where $p$ is isolated
  in the finite model (lemma trivial).
- **B4 — Stationary winning tactic (Theorem 1):** simulated on $\mathbb{Q} \cap
  [0,2]$ with $\rho = d = |\cdot|$ (the author used $\mathbb{R}$ with an
  incomplete $\varphi$-metric). $\Delta(p, B)$ computed exactly via interval
  subtraction. Adversarial random $\beta$; 3 games × 6 rounds. Verified:
  Claim 1.2 thread continuation with exact $1/3$ contraction
  $D_{n+1} \le D_n/3$; per thread, geometric-sum confinement
  $\rho(q_l, q^*) \le \frac32 D_l$, limit region inside the hitting ball and
  the $\eta$-ball, and all rounds' missing conditions.
- **B5 — Theorem 3 witness mechanics:** empty intersection of the $\mathcal{H}_k$
  by brute-force enumeration over all nonempty $E \subseteq U^*$; 9 completed
  $F$-constructions landing in $W \cap U^+(q_{\mathbf{u}}, 1) \cap \mathcal{O}$
  with $U(\mathbf{u}) \cap M_k = \emptyset$.

Zero discrepancies. Two bugs found during the work were in my own script (tuple/Q
size accounting; $G_i$ using the wrong metric in an early draft). Both fixed; the
corrected script passes fully.

## 3. Lean leg

None — the merged submission contains no Lean file (only a §9 formalization
blueprint), so there is no Lean artifact to re-run. Repo CI passed on PR #2906.

## Verdict

**REPLICATES.** Submitted as a `replication_of` (+40 if merged).
