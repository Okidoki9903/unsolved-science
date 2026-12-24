# Resolution Report: Pellicer (2012), Open Problem 13

## 1. Problem Statement and Reduction

**Reference:** Daniel Pellicer, *"Developments and open problems on chiral polytopes"*, *Ars Mathematica Contemporanea*, Vol. 5, No. 2, pp. 333–354 (2012), DOI `10.26493/1855-3974.183.8a2`, **Problem 13** (Section 5, p. 343):

> **Problem 13.** Determine whether there exist chiral tessellations of spherical space-forms.

A spherical space-form is a quotient $`S^{d-1} / N`$ of the $`(d-1)`$-sphere by a finite fixed-point-free subgroup $`N \le \mathrm{SO}(d)`$ (for $`d \ge 3`$, corresponding to abstract polytopes of rank $`d \ge 3`$; note that chiral polytopes of rank $`< 3`$ do not exist). A chiral tessellation of $`S^{d-1} / N`$ lifts to its universal cover $`S^{d-1}`$, giving a regular spherical tessellation — equivalently, a convex regular $`d`$-polytope $`\mathcal{P}`$ — whose orientation-preserving symmetry group $`\Gamma^+(\mathcal{P})`$ contains $`N`$ as a normal subgroup such that:

1. $`N \trianglelefteq \Gamma^+(\mathcal{P})`$,
2. $`N \not\trianglelefteq \Gamma(\mathcal{P})`$ (i.e., $`N`$ is not invariant under conjugation by a reflection $`\rho_0 \in \Gamma(\mathcal{P}) \setminus \Gamma^+(\mathcal{P})`$), and
3. the quotient $`\Gamma^+(\mathcal{P}) / N`$ satisfies the Schulte–Weiss intersection condition (2.5) for chiral polytopes, in particular for rank 4:
   $$
   \langle \bar{\sigma}_1, \bar{\sigma}_2 \rangle \cap \langle \bar{\sigma}_2, \bar{\sigma}_3 \rangle = \langle \bar{\sigma}_2 \rangle.
   $$

We prove the **strictly stronger theorem** that **no convex regular $`d`$-polytope ($`d \ge 3`$) has any chiral quotient at all** (without even needing to impose the geometric fixed-point-free condition on $`N`$). Consequently, **there exist no chiral tessellations of spherical space-forms in any dimension $`d \ge 3`$**.

---

## 2. Complete Case Analysis Across Schläfli's Classification

By Schläfli's classification, every convex regular $`d`$-polytope ($`d \ge 3`$) falls into one of the following families:

| Rank | Polytope | Schläfli Symbol | $`\Gamma^+(\mathcal{P})`$ | Order | Obstruction |
|---|---|---|---|---|---|
| $`d = 3`$ | Tetrahedron | $`\{3,3\}`$ | $`A_4 \le S_4`$ | 12 | Every $`N \trianglelefteq A_4`$ is normal in $`S_4`$ |
| $`d = 3`$ | Cube / Octahedron | $`\{4,3\}`$, $`\{3,4\}`$ | $`B_3^+ \le B_3`$ | 24 | $`-I \in B_3 \setminus B_3^+`$ is central; reflection conjugation is inner |
| $`d = 3`$ | Dodecahedron / Icosahedron | $`\{5,3\}`$, $`\{3,5\}`$ | $`A_5 \le A_5 \times \{\pm I\}`$ | 60 | $`-I`$ is central (and $`A_5`$ is simple) |
| $`d \ge 4`$ | $`d`$-simplex (incl. 5-cell) | $`\{3^{d-1}\}`$ | $`A_{d+1} \le S_{d+1}`$ | $`(d+1)!/2`$ | $`A_{d+1}`$ is simple ($`d+1 \ge 5`$), so $`N \in \{1, A_{d+1}\}`$ is $`S_{d+1}`$-normal |
| $`d \ge 5`$ | $`d`$-cube / $`d`$-cross-polytope | $`\{4,3^{d-2}\}`$, $`\{3^{d-2},4\}`$ | $`B_d^+ \le B_d`$ | $`2^{d-1} d!`$ | Projection $`\pi: B_d^+ \to S_d`$ + simplicity of $`A_d`$ ($`d \ge 5`$) forces every $`N \trianglelefteq B_d^+`$ to be $`\rho_0`$-invariant |
| $`d = 4`$ | 8-cell / 16-cell | $`\{4,3,3\}`$, $`\{3,3,4\}`$ | $`B_4^+ \le B_4`$ | 192 | Exactly 2 non-$`B_4`$-normal $`N \trianglelefteq B_4^+`$ (both order 8, $`\cong Q_8`$); both fail IC (intersection order 12 vs 3) |
| $`d = 4`$ | 24-cell | $`\{3,4,3\}`$ | $`F_4^+ = (2O \times_{C_2} 2O)/\{\pm(1,1)\}`$ | 576 | 13 normal subgroups total; 6 non-$`F_4`$-normal (orders 8, 8, 24, 24, 96, 96); all 6 fail IC via 4 explicit witnesses |
| $`d = 4`$ | 120-cell / 600-cell | $`\{5,3,3\}`$, $`\{3,3,5\}`$ | $`H_4^+ = (2I \times 2I)/\{\pm(1,1)\}`$ | 7200 | Simplicity of $`A_5`$ + commutator $`[i, j] = -1`$ forces $`N \in \{\ker \pi_R, \ker \pi_L\}`$ (both order 120); both fail IC via 8-letter witnesses |

### Key Structural Steps

1. **Simplicity of $`A_n`$ ($`n \ge 5`$):** Proved from first principles in pure `Init`-only Lean 4 (`Alt.alt_simple`) via 3-cycle generation, conjugacy of 3-cycles in $`A_n`$, and commutator extraction. This immediately resolves all $`d`$-simplices ($`d \ge 4`$), underpins the $`d \ge 5`$ hyperoctahedral proof, and classifies normal subgroups of $`H_4^+`$.
2. **Hyperoctahedral family $`B_d^+`$ ($`d \ge 5`$):** Using the sign-forgetting projection $`\pi: B_d^+ \to S_d`$ and $`A_d`$-simplicity, any $`N \trianglelefteq B_d^+`$ has $`\pi(N) \in \{1, A_d, S_d\}`$. If $`\pi(N) = 1`$, then $`N \le \{\pm I\}`$ or $`N`$ is the entire even sign group $`E_d`$, both $`\rho_0`$-invariant. If $`\pi(N) \ge A_d`$, taking commutators with even sign flips forces $`E_d \le N`$, whence $`N = \pi^{-1}(\pi(N))`$ is $`\rho_0`$-invariant.
3. **8-cell and 16-cell ($`B_4^+`$, order 192):** Every non-$`B_4`$-normal $`N \trianglelefteq B_4^+`$ projects to $`V_4 \le S_4`$ and has $`|N| = 8`$ (the two copies of $`Q_8`$ swapped by $`\rho_0`$). Both fail $`\langle \bar{\sigma}_1, \bar{\sigma}_2 \rangle \cap \langle \bar{\sigma}_2, \bar{\sigma}_3 \rangle = \langle \bar{\sigma}_2 \rangle`$ with explicit witnesses.
4. **24-cell ($`F_4^+`$, order 576):** Constructed explicitly via quaternions over $`\mathbb{Z}[\sqrt{2}]`$ (`2O`, order 48) and the projection $`2O \to S_4`$ (acting on the 4 cube body diagonals mod $`\pm 1`$). Any non-$`F_4`$-normal $`N \trianglelefteq F_4^+`$ contains $`-I`$ (via iterated commutators with $`Q_8 \trianglelefteq 2O`$), reducing to normal subgroups $`M \trianglelefteq (S_4 \times S_4)^+`$ not invariant under factor swap. The 4 non-swap-invariant families ($`V_4 \times 1 \le M \le A_4 \times 1`$, $`1 \times V_4 \le M \le 1 \times A_4`$, $`M = A_4 \times V_4`$, $`M = V_4 \times A_4`$) are refuted by 4 explicit short words:
   - Case A: $`w_1 = \sigma_1^2 \sigma_2 \sigma_1^2`$, $`w_2 = \sigma_2 \sigma_3^2 \sigma_2^2 \sigma_3`$.
   - Case A': $`w_1 = \sigma_1^2 \sigma_2 \sigma_1^2`$, $`w_2 = \sigma_3 \sigma_2^3 \sigma_3`$.
   - Case B: $`w_1 = \sigma_1`$, $`w_2 = \sigma_3^2`$.
   - Case B': $`w_1 = \sigma_1`$, $`w_2 = \sigma_3`$.
5. **120-cell and 600-cell ($`H_4^+`$, order 7200):** Constructed explicitly via quaternions over $`\mathbb{Z}[\varphi]`$ ($`\varphi^2 = \varphi + 1`$, `2I`, order 120) and the homomorphism $`2I \to A_5`$ given by the action on the 5 cosets of $`2T`$ in $`2I`$. By simplicity of $`A_5`$ (`Alt.alt_simple`) and the commutator $`[i, j] = -1`$, the only non-$`H_4`$-normal subgroups of $`H_4^+`$ are $`\ker \pi_R`$ and $`\ker \pi_L`$ (both of order 120). Both fail the intersection condition via the explicit 8-letter words:
   - $`\ker \pi_R`$: $`w_R = \sigma_1^3 \sigma_2^2 \sigma_1 \sigma_2^2`$ satisfies $`\pi_R(w_R) = \pi_R(\sigma_3) \notin \pi_R(\langle \sigma_2 \rangle)`$.
   - $`\ker \pi_L`$: $`w_L = \sigma_1^3 \sigma_2^2 \sigma_1^2 \sigma_2`$ satisfies $`\pi_L(w_L) = \pi_L(\sigma_3) \notin \pi_L(\langle \sigma_2 \rangle)`$.
   The dual 600-cell $`\{3,3,5\}`$ follows immediately by `SatisfiesRank4IC_dual`.

---

## 3. Lean 4 Formalization Summary

- **File:** `PellicerProblem13.lean`
- **Toolchain:** `leanprover/lean4:v4.36.0` (`Init`-only, zero external imports, zero custom axioms)
- **Main Theorem:**
  ```lean
  theorem PellicerProblem13.pellicer_problem_13 (P : ConvexRegularPolytope) :
      ¬ HasChiralQuotient P
  ```
- **Axioms verified via `#print axioms PellicerProblem13.pellicer_problem_13`:**
  `[propext, Classical.choice, Quot.sound]` (standard Lean 4 axioms only).
- **Independent Verification:** `verify_all.py` independently verifies all group constructions, Gram matrices, normal subgroup enumerations, witnesses, static hygiene rules, and Lean 4 kernel compilation.
