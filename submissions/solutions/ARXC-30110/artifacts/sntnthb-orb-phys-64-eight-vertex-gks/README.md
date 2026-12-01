# ORB-PHYS-64 (`ARXC-30110`): Complete Classification of GKS Correlation Inequalities for the Non-Uniform Eight-Vertex Model

Complete machine-checked resolution of OpenProblemBench problem **ORB-PHYS-64** (Björnberg & Lees, `arXiv:2201.00176` / *Rev. Math. Phys.* 35 (2023) 2350029, Theorem 1.1 & Remark 3.2), formalized in self-contained pure Lean 4 (`v4.36.0` core) and verified with an independent pure-stdlib Python test suite.

---

## 1. Main Theorems Proved in Lean 4

Over any Archimedean ordered field $`F`$ (instantiated concretely by `RatCore` in Lean 4) and any non-zero non-negative vertex weights $`(a, b, c, d) \in F_{\ge 0}^4 \setminus \{0\}`$:

1. **Simultaneous Necessary-and-Sufficient Characterization on Even Tori (`main_characterization_even_tori`):**
   All Björnberg–Lees Theorem 1.1 single-pair ($`A^\eta_C`$) and two-pair ($`A^{\eta,\nu}_C`$) correlation inequalities hold simultaneously for **all** even tori $`\mathbb{T}_{2m,2n}`$ ($`m, n \ge 1`$), **all** $`\eta, \nu \in \{\text{I},\dots,\text{VIII}\}`$, and **all** $`C_1, C_2 \subseteq V`$ **if and only if** $`(a, b, c, d) \in \mathcal{S}_{\mathrm{even}}`$, the exact union of **11 rays** ($`t > 0`$):
   - Uniform ray: $`(t,t,t,t)`$;
   - 4 pure single-pair rays: $`(t,0,0,0)`$, $`(0,t,0,0)`$, $`(0,0,t,0)`$, $`(0,0,0,t)`$;
   - 6 equal two-pair rays: $`(t,t,0,0)`$, $`(0,0,t,t)`$, $`(t,0,t,0)`$, $`(t,0,0,t)`$, $`(0,t,t,0)`$, $`(0,t,0,t)`$.
   - **Strictly Positive Weights (`main_characterization_strictly_positive`):** If $`a,b,c,d > 0`$, Theorem 1.1 holds across all even tori **iff** $`a = b = c = d`$.
   - **Six-Vertex Interior (`main_characterization_six_vertex`):** If $`a,b,c > 0`$ and $`d = 0`$, Theorem 1.1 always fails on some even torus.
2. **Universal Ferromagnetic Cone (`ferro_GKS_A`, `ferro_GKS_B`, `ferro_GKS_C`, `ferro_GKS_D`, `universal_duplicate_GKS`):**
   For a **fixed** target pair $`A = \{\text{I},\text{II}\}`$ (and two-pair sets containing $`A`$), duplicate-variable Ginibre expansion proves positive correlation unconditionally on **all** finite tori $`\mathbb{T}_{m,n}`$ across the full 4D ferromagnetic cone
   $$\mathcal{F}_A = \{a, b, c, d \ge 0 : a \ge \max(b,c,d),\; ab \ge cd,\; ac \ge bd,\; ad \ge bc\}$$
   (corresponding to $`K_1, K_2, K_3 \ge 0`$ in the quadratic edge-spin representation), with symmetric cones $`\mathcal{F}_B`$ on all tori and $`\mathcal{F}_C, \mathcal{F}_D`$ on even tori. *(Note: $`\mathcal{F}_A`$ is proved as a universal sufficient regime for fixed $`\eta \in A`$, complementing the simultaneous equivalence above.)*
3. **Quantum AFF Ground-State Equivalence (`aff_diagonal_equivalence`, `quantum_aff_ferro_GKS`, `quantum_aff_characterization_even_tori`):**
   Diagonal projector covariances in the Ardonne–Fendley–Fradkin / generalized toric-code ground state $`|\Psi_{a,b,c,d}\rangle`$ satisfy $`\langle Q_1 Q_2 \rangle_\Psi - \langle Q_1 \rangle_\Psi \langle Q_2 \rangle_\Psi = Z^{-2}\mathrm{Cov}_{a,b,c,d}(A_1, A_2)`$ identically, transferring both the 11-ray `↔` theorem and the ferromagnetic cones verbatim.
4. **Odd-Torus Findings & Uniform-Model Erratum (`cov_3x3_diag_equal_neg`, `uniform_exact_iff_arbitrary_torus`, `erratum_3x3_uniform_neg`):**
   On arbitrary (including odd) tori $`\mathbb{T}_{m,n}`$, only the uniform ray and 3 non-uniform rays $`(t,0,0,0),(0,t,0,0),(t,t,0,0)`$ hold unconditionally (`all_ineq_hold_on_S_all_nonuniform`); moreover, **even at uniform weights** $`(t,t,t,t)`$ on the odd torus $`\mathbb{T}_{3,3}`$, Theorem 1.1 fails for $`\eta = \text{VII}`$ on contractible $`C_1 = \{(0,0),(0,1),(1,0),(1,1)\}`$ and isolated $`C_2 = \{(2,2)\}`$ ($`Z = 1024 t^9, Z_1 = 8 t^9, Z_2 = 256 t^9, Z_{12} = 0, \mathrm{Cov} = -2048 t^{18} < 0`$) due to a global $`\mathbb{F}_2`$-homology parity obstruction.

---

## 2. Artifact Files & Verification

- [`EightVertexGKS.lean`](EightVertexGKS.lean) — Pure Lean 4 (`v4.36.0` core), 6,901 lines, **979 declarations**, zero external imports, zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only.
- [`verify_all.py`](verify_all.py) — Independent pure-stdlib Python verifier (7 suites: transfer-matrix vs brute force, 11 rays, all 5 counterexample families, $`\mathbb{T}_{3,3}`$ uniform erratum, ferromagnetic cone $`\mathcal{F}_A`$, 2,013/2,013 adversarial non-$`\mathcal{S}_{\mathrm{even}}`$ tuple certification, and quantum AFF identity).

```bash
lean EightVertexGKS.lean
python verify_all.py
```
