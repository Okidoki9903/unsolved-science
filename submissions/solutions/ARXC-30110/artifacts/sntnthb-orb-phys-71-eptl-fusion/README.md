# ORB-PHYS-71 (`ARXC-30110`): Iterated Binary Fusion vs. Direct $`m`$-Fold Fusion in $`\mathcal{E}PTL_N(\beta)`$

Complete machine-checked resolution of OpenProblemBench problem **ORB-PHYS-71** (Y. Ikhlef and A. Morin-Duchesne, [`arXiv:2509.11756`](https://arxiv.org/abs/2509.11756) / *SciPost Phys. Core* 9, 053 (2026), Section 5), proving the $`m`$-fold fusion conjecture **TRUE** in full generality for all $`m \ge 1`$ (in particular $`m = 4`$ and all $`m \ge 4`$), over any commutative ring $`R`$ and loop parameter $`\beta \in R`$, and for arbitrary families of $`\mathcal{E}PTL_N(\beta)`$-modules.

---

## 1. Main Theorems Proved in Lean 4

In [`EPTLFusion.lean`](EPTLFusion.lean) (8,548 lines, **2,435 audited declarations**, zero external imports, zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):

- **Connector Space Algebra (`BaseLRel`, `LRel`):** Formalizes $`\mathcal{L}(N', N)`$ as $`R`$-linear quotients of generator words $`\{c_{N,j}, c^\dagger_{N,j}\}`$ modulo relations `(2.5a)`–`(2.5i)`, realizing $`\Omega_N, \Omega_N^{-1}, e_{N,j}`$ and verifying annular composition associativity.
- **Part (i) — Well-Definedness of Direct $`m`$-Fold Fusion (`mFoldFusion_well_defined`):** Proves that the $`m`$-fold presentation $`\bigoplus \mathcal{L}(N, \widehat{N}_m) \otimes_R (\mathsf{M}_1(N_1) \otimes_R \cdots \otimes_R \mathsf{M}_m(N_m)) / \sim`$ modulo relations `(5.2a)`–`(5.2c)` respects left composition by $`\mathcal{L}(N', N)`$ and defines a valid family of $`\mathcal{E}PTL_N(\beta)`$-modules.
- **Part (ii) — Base Case & Inductive Isomorphism (`mFoldFusion_one`, `mFoldFusion_snoc`):**
  Constructs explicit inverse module-family homomorphisms $`\Phi : (\mathsf{M}_1 \times_f \cdots \times_f \mathsf{M}_k) \times_f B \to \mathsf{M}_1 \times_f \cdots \times_f \mathsf{M}_k \times_f B`$ and $`\Psi : \mathsf{M}_1 \times_f \cdots \times_f \mathsf{M}_k \times_f B \to (\mathsf{M}_1 \times_f \cdots \times_f \mathsf{M}_k) \times_f B`$ via the cut-tracking splitting morphism $`\rho(\lambda) \in \mathcal{L}(N_A' + N_B, N_A + N_B + 2 r(\lambda))`$ paired with compensating $`(c_0^\dagger)^{r(\lambda)}`$ action and $`m`$-fold `cChainAt` commutation (`cChainAt_snoc`, `bin_pull_cChainAt_snoc`), proving $`\Phi \circ \Psi = \mathrm{id}`$ and $`\Psi \circ \Phi = \mathrm{id}`$.
- **General $`m \ge 1`$, $`m = 4`$, and $`m \ge 4`$ Theorems (`iterated_eq_mFold`, `iterated_eq_mFold_m4`, `iterated_eq_mFold_ge4`):** Proves canonically that left-iterated binary fusion $`(((\mathsf{M}_1 \times_f \mathsf{M}_2) \times_f \mathsf{M}_3) \times_f \cdots) \times_f \mathsf{M}_m`$ is isomorphic as a family of $`\mathcal{E}PTL_N(\beta)`$-modules to `mFoldFusion [M_1, ..., M_m]`.

---

## 2. Artifact Files & Verification

- [`EPTLFusion.lean`](EPTLFusion.lean) — Pure Lean 4 (`v4.36.0` core), 8,548 lines, 2,435 audited declarations.
- [`verify_all.py`](verify_all.py) (with [`eptl_diag.py`](eptl_diag.py) and [`test_fusion_m4.py`](test_fusion_m4.py)) — Pure-stdlib exact rational/diagrammatic Python verifier (1,684 assertions passed across `(2.5a)`–`(2.5i)`, $`\rho(\lambda)`$, `cChainAt`, sparse-RREF quotient dimensions for $`m = 3,4,5`$, $`\Phi/\Psi`$ identities, and static Lean hygiene).

```bash
lean EPTLFusion.lean
python verify_all.py
```
