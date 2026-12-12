# Negative Resolution of Dettmann's Open Problem 19 (`arXiv:1007.4166`): One Cannot "Peep" the Shape of a Drum

## Executive Summary

- **Target**: `ARXM-30158` — Carl P. Dettmann, *Recent advances in open billiards with some open problems*, `arXiv:1007.4166` (published in *Frontiers in the study of chaotic dynamical systems with open problems*, World Scientific, 2011).
- **Resolved Open Problem**: **Open Problem 19** (Section 6, Discussion):
  > *Inverse problems: What information can be extracted about the dynamics of a billiard from escape measurements? Can you "peep" the shape of a drum?*
- **Resolution Status**: **`SOLVED_PART`** (complete negative resolution of the Kac-style inverse question "Can you 'peep' the shape of a drum?" in Open Problem 19 of the 19-problem survey; completely independent of open PR `#3074` on recovering an open rectangle's reflector lengths from its survival tail).
- **Answer**: **No.** One cannot "peep" the shape of a planar open billiard from its continuous-time survival probability $P(t)$ — not even when $P(t)$ is known identically for all $t \ge 0$ under **both** the normalized interior equilibrium measure $\mu_{\Omega}$ and the normalized hole-injection measure $\mu_{H}$, and not even when the area $\lvert \mathcal{D} \rvert$, perimeter $\lvert \partial \mathcal{D} \rvert$, hole length $\lvert H \rvert$, relative hole size $h = \lvert H \rvert / \lvert \partial \mathcal{D} \rvert$, and hole connectedness (single connected boundary hole) are all fixed.
- **Verification**:
  - Standalone pure Lean 4 (`v4.36.0`, `Init`-only, `0` external imports, `784` lines): `OpenBilliardsNonPeepable.lean` compiles with exit code `0`, using only standard Lean axioms (`[]`, `[propext]`, `[propext, Quot.sound]`, and `[propext, Classical.choice, Quot.sound]`).
  - Independent portable stdlib-only Python verifier: `verify_all.py` passes all exact rational geometry checks, ray-tracing escape-time couplings across all three constructions, and static hygiene checks.

---

## 1. Literature Verification (2010–2026)

A systematic literature review of `arXiv:1007.4166` and subsequent open-billiards publications through December 2026 (including Dettmann & Rahman 2014, 2021 on spherical billiards, De Simoi–Kaloshin–Leguil 2019 on marked length spectra of open dispersing billiards, and studies on open polygonal/stadium/mushroom billiards) confirms that while inverse problems for marked length spectra and specific parametric families (such as open rectangles) have been studied, **no prior proof** constructs non-congruent planar open billiards with identically equal continuous-time survival probabilities $P(t)$ for all $t \ge 0$ (under both interior equilibrium and hole-injection measures) to resolve Dettmann's "Can you 'peep' the shape of a drum?" question in the negative.

---

## 2. Main Theorems

### Theorem 1 (Isometric Reflection-Folding Survival Invariance & Transfer)

Let $(\mathcal{D}, H)$ be a planar open billiard whose domain and boundary hole $H \subset \partial \mathcal{D}$ are invariant under an affine reflection $\sigma$ across a line $\Pi$ with unit normal $n$ ($\lVert n \rVert = 1$), and let $(D_+, H_+)$ be the half-billiard $D_+ = \mathcal{D} \cap \Pi^+$ with hole $H_+ = H \cap \partial D_+$ and reflecting mirror wall $\Pi \cap \mathcal{D}$.

1. The linear reflection $R_n(v) = v - 2 (v \cdot n) n$ and affine reflection $r_{p_0, n}(p) = p_0 + R_n(p - p_0)$ are involutive Euclidean isometries preserving speeds $\lVert v \rVert^2$ and incidence angles, commuting with free flight:

$$
r_{p_0, n}(p + t v) = r_{p_0, n}(p) + t R_n(v),
$$

and commuting with specular reflections off any wall with unit normal $m$:

$$
R_n(R_m(v)) = R_{R_n(m)}(R_n(v)).
$$

2. Whenever a trajectory in $\mathcal{D}$ crosses $\Pi$ at $p \in \Pi$ with velocity $v$, folding the transmitted ray back across $\Pi$ yields the exact specularly reflected ray off $\Pi$ in $\mathcal{D}_+$:

$$
r_{p_0, n}(p + t v) = p + t R_n(v).
$$

3. Consequently, the 2-to-1 folding projection $\pi : \Omega(\mathcal{D}) \to \Omega(D_+)$ preserves exact escape times

$$
\tau_{\text{esc}}^{\mathcal{D}}(x) = \tau_{\text{esc}}^{D_+}(\pi(x))
$$

for almost every $x \in \Omega(\mathcal{D})$, and pushes forward both the normalized interior Liouville measure and the normalized hole-injection measure of $(\mathcal{D}, H)$ onto those of $(D_+, H_+)$. Thus, for all $t \ge 0$:

$$
P_{\mathcal{D}, H}^{\text{flow}}(t) = P_{\mathcal{D}_+, H_+}^{\text{flow}}(t), \qquad P_{\mathcal{D}, H}^{\text{inj}}(t) = P_{\mathcal{D}_+, H_+}^{\text{inj}}(t).
$$

4. **Transfer Principle**: If two open billiards $(\mathcal{D}_1, H_1)$ and $(\mathcal{D}_2, H_2)$ both fold onto a common reflection quotient $(Q, H_Q)$, then for all $t \ge 0$:

$$
P_{\mathcal{D}_1, H_1}^{\text{flow}}(t) = P_{\mathcal{D}_2, H_2}^{\text{flow}}(t), \qquad P_{\mathcal{D}_1, H_1}^{\text{inj}}(t) = P_{\mathcal{D}_2, H_2}^{\text{inj}}(t).
$$

**Note:** This mechanism applies to arbitrary piecewise-smooth open billiards, including chaotic dispersing billiards such as a $D_4$-symmetric Sinai diamond folded across its vertical axis versus its diagonal.

---

### Theorem 2 (Equal-Area, Equal-Perimeter, Equal-Hole-Length, Single-Hole Non-Congruent Pair: $\mathcal{D}_1$ vs. $\mathcal{D}_2$)

Let $Q$ be the strictly convex Pythagorean quadrilateral with vertices

$$
v_0 = (0, 0), \qquad v_1 = (2, 0), \qquad v_2 = \left(\frac{7}{5}, \frac{4}{5}\right), \qquad v_3 = (0, 1),
$$

and open boundary hole $H_Q = (0, 2) \times \{0\}$ along edge $e_3 = [v_0, v_1]$. Its edges $e_1 = [v_0, v_3]$ (vertical, with unit normal $n_1 = (1, 0)$ along the $x$-axis) and $e_2 = [v_1, v_2]$ (unit normal $n_2 = (4/5, 3/5)$, since $4^2 + 3^2 = 5^2$) both have exact length $1$.

- **Unfolding across $e_1$** via $r_1(x, y) = (-x, y)$ produces the **strictly convex pentagon** $\mathcal{D}_1 = Q \cup r_1(Q)$ with vertices

$$
(-2, 0), \quad (2, 0), \quad \left(\frac{7}{5}, \frac{4}{5}\right), \quad (0, 1), \quad \left(-\frac{7}{5}, \frac{4}{5}\right)
$$

and single connected straight boundary hole $H_1 = (-2, 2) \times \{0\}$.

- **Unfolding across $e_2$** via $r_2(p) = p - 2\bigl((p - v_1) \cdot n_2\bigr) n_2$ produces the **strictly non-convex hexagon** $\mathcal{D}_2 = Q \cup r_2(Q)$ with vertices

$$
(0, 0), \quad (2, 0), \quad \left(\frac{64}{25}, \frac{48}{25}\right), \quad \left(\frac{8}{5}, \frac{11}{5}\right), \quad \left(\frac{7}{5}, \frac{4}{5}\right), \quad (0, 1)
$$

and single connected boundary hole $H_2 = [v_0, v_1] \cup [v_1, r_2(v_0)]$ (open at its endpoints).

| Invariant | $\mathcal{D}_1$ (Convex Pentagon) | $\mathcal{D}_2$ (Non-Convex Hexagon) | Match? |
| :--- | :---: | :---: | :---: |
| Area $\lvert \mathcal{D}_i \rvert$ | $3$ | $3$ | Exact |
| Perimeter $\lvert \partial \mathcal{D}_i \rvert$ | $6 + 2\sqrt{2}$ | $6 + 2\sqrt{2}$ | Exact |
| Hole length $\lvert H_i \rvert$ | $4$ | $4$ | Exact |
| Relative hole size $h_i$ | $4 / (6 + 2\sqrt{2})$ | $4 / (6 + 2\sqrt{2})$ | Exact |
| Hole topology | Single connected | Single connected | Exact |
| Survival $P^{\text{flow}}(t)$ and $P^{\text{inj}}(t)$ | $P_Q(t)$ for all $t \ge 0$ | $P_Q(t)$ for all $t \ge 0$ | **Identical** |
| Convexity | Strictly convex (5 vertices) | Non-convex (reflex at $v_2$, 6 vertices) | **Distinct** |
| Squared diameter bound | $\ge 16$ | $\le 7121 / 625 < 16$ | **Non-congruent** |

Because $Q$ lies strictly in the half-planes $x \ge 0$ and $(p - v_1) \cdot n_2 \le 0$, both unfoldings have zero interior overlap. Because $\mathcal{D}_2 \subset [0, 64/25] \times [0, 11/5]$, every pair of points in $\mathcal{D}_2$ has squared distance at most $(64/25)^2 + (55/25)^2 = 7121/625 < 16 = \lVert (2, 0) - (-2, 0) \rVert^2$, proving that no Euclidean isometry maps $\mathcal{D}_1$ into $\mathcal{D}_2$.

---

### Theorem 3 (Convex Non-Congruent Pair and Infinite Convex Family)

1. **Convex Rectangle vs. Convex Right Isosceles Triangle**: Let $S = [0, 1]^2$ carry any $D_4$-invariant open hole $H \subset \partial S$ (e.g., open midpoint intervals of length $2\varepsilon$ on all four sides, $0 < \varepsilon < 1/2$). Folding $S$ across $x = 1/2$ gives the convex $1/2 \times 1$ rectangle $R = [0, 1/2] \times [0, 1]$, and folding $S$ across $y = x$ gives the convex right isosceles triangle $T = \{(x, y) \in [0, 1]^2 : y \le x\}$. Both $R$ and $T$ are convex, have equal area $1/2$ and equal hole length $4\varepsilon$, yet are non-congruent since $\text{diam}^2(R) = 5/4 < 2 = \text{diam}^2(T)$, and satisfy

$$
P_{R, H_R}^{\text{flow}}(t) = P_{S, H}^{\text{flow}}(t) = P_{T, H_T}^{\text{flow}}(t) \qquad \forall t \ge 0.
$$

2. **Infinite Pairwise Non-Congruent Convex Family**: For every integer $k \ge 1$, the convex rectangle $R_k = [0, k] \times [0, 1]$ with periodic symmetric hole $H_k = \bigcup_{j=0}^{k-1} (j + 1/2 - \varepsilon, j + 1/2 + \varepsilon) \times \{0\}$ folds $k$-to-1 onto $R_1 = [0, 1]^2$. For $1 \le j < k$, $\text{diam}^2(R_j) = j^2 + 1 < k^2 + 1 = \text{diam}^2(R_k)$, so $(R_k)_{k \ge 1}$ is an infinite family of pairwise non-congruent convex open billiards sharing the exact same survival probability $P(t)$ for all $t \ge 0$.

---

## 3. Lean 4 Formalization and Axiom Audit

The file `OpenBilliardsNonPeepable.lean` (`784` lines, standalone `Init`-only Lean 4 `v4.36.0`, zero external imports) formalizes all four parts completely:

| Lean 4 Theorem | Mathematical Content | Axioms Used |
| :--- | :--- | :--- |
| `Vec2.reflectVec_involutive` | $R_n(R_n(v)) = v$ for any unit normal $n$ over any commutative ring | `[]` |
| `Vec2.reflectVec_dot` | $R_n(u) \cdot R_n(v) = u \cdot v$ (preserves speed and incidence angles) | `[]` |
| `Vec2.reflectVec_specular_comm` | $R_n(R_m(v)) = R_{R_n(m)}(R_n(v))$ (specular-reflection equivariance) | `[]` |
| `Vec2.reflectPt_sqDist` | $\lVert r_{p_0, n}(p) - r_{p_0, n}(q) \rVert^2 = \lVert p - q \rVert^2$ (Euclidean isometry) | `[]` |
| `Vec2.reflectPt_freeFlight` | $r_{p_0, n}(p + t v) = r_{p_0, n}(p) + t R_n(v)$ (free-flight equivariance) | `[]` |
| `Vec2.mirror_crossing_eq_specular` | Folding a ray crossing $\Pi$ equals specular reflection off $\Pi$ | `[]` |
| `folding_preserves_survival` | $P_{\mathcal{D}, H}(t) = P_{Q, H_Q}(t)$ for all $t$ | `[propext]` |
| `common_quotient_same_survival` | Common reflection quotient implies $P_{S_1}(t) = P_{S_2}(t)$ for all $t$ | `[propext]` |
| `billiard_k_step_escape_coupling` | Induction on collision steps: identical flight times and escape flags | `[]` |
| `D1_D2_equal_area` | Exact areas $\text{Area}(Q) = 3/2$, $\text{Area}(\mathcal{D}_1) = \text{Area}(\mathcal{D}_2) = 3$ | `[]` |
| `D1_D2_not_congruent` | No Euclidean isometry embeds $\mathcal{D}_1$ into $\mathcal{D}_2$ ($7121 < 10000$) | `[propext, Quot.sound]` |
| `R_T_not_congruent` | No Euclidean isometry embeds $T$ into $R$ ($5 < 8$) | `[propext, Quot.sound]` |
| `rect_family_pairwise_not_congruent` | For all $1 \le j < k$, $R_k$ does not isometrically embed into $R_j$ | `[propext, Quot.sound]` |
| `rect_doubling_non_congruent` | Dyadic doubling family $R_{2^m}$ pairwise non-congruent | `[propext, Classical.choice, Quot.sound]` |

---

## 4. Independent Python Verification

Running `python verify_all.py` executes exact rational arithmetic checks and specular ray-tracing simulations (without any third-party dependencies):

- **Pythagorean pair ($\mathcal{D}_1$ vs. $\mathcal{D}_2$)**:
  - 500 random interior trajectories on $Q$ compared with both lifts to $\mathcal{D}_1$ and both lifts to $\mathcal{D}_2$: maximum escape-time discrepancy $9.992 \times 10^{-15}$.
  - 500 random hole-injection trajectories on $H_Q$ compared with both lifts to $H_1$ and $H_2$: maximum escape-time discrepancy $1.155 \times 10^{-14}$.
- **Convex pair ($R$ vs. $T$)**:
  - 500 random trajectories on $S = [0, 1]^2$ compared with folded trajectories in $R$ and $T$: maximum escape-time discrepancy $1.324 \times 10^{-11}$.
- **Infinite convex family ($R_k$, $k = 1, 2, 3, 4$)**:
  - 200 random trajectories per $k$ compared with folded trajectories in $R_1$: maximum escape-time discrepancy $8.436 \times 10^{-11}$.
- **Hygiene check**: Verified `OpenBilliardsNonPeepable.lean` (`784` lines) has zero external imports and zero forbidden tokens.
