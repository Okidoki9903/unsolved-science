# Constructive Monomer–Topological-Defect Correspondence in the 2D Classical Dimer Model (`ORB-PHYS-60`)

This submission resolves **ORB-PHYS-60** inside **OpenProblemBench** (`ARXC-30110`, [`arXiv:2610.11118v1`](https://arxiv.org/abs/2610.11118v1)), completing the open constructive bosonization program left by Powell ([`arXiv:2606.17154`](https://arxiv.org/abs/2606.17154)) on both the **square** ($`\mathfrak{z}=4`$) and **honeycomb** ($`\mathfrak{z}=3`$) lattices.

> **Relationship to `ARXC-30110/sntnthb-orb-phys-69-sklyanin`:** The `supersedes` field is required because `sntnthb-orb-phys-69-sklyanin.json` is already merged under `ARXC-30110`. Scientifically, **ORB-PHYS-60** (monomer–topological-defect bosonization in 2D dimer models) is completely independent of **ORB-PHYS-69** (Sklyanin algebras) and does not replace it.

---

## Constructive Derivation Summary

1. **Exact Monomer Grassmann Integral & Spin-Sector Selection Rule (Criterion i):**
   Deleting $`\mathcal{M} = \mathcal{M}_A \cup \mathcal{M}_B`$ inserts $`\prod_{a=1}^{k_A} \bar\psi_{i_a} \prod_{b=1}^{k_B} \psi_{j_b}`$ into Powell's bipartite Berezin integral; $`U(1)`$ sublattice charge conservation forces exact vanishing whenever $`k_A \neq k_B`$ (including all same-sublattice pairs). When $`k_A = k_B = k`$, merging the $`\mathfrak{z}`$ odd plaquettes around each monomer produces an even puncture face for both square ($`\mathfrak{z}=4`$) and honeycomb ($`\mathfrak{z}=3`$). A dual $`\mathbb{Z}_2`$ Dirac-string branch cut $`\Gamma^*`$ inside $`[0, L_x)\times[0, L_y)`$ with $`\partial\Gamma^* = \{F_v : v\in\mathcal{M}\}\pmod 2`$ restores odd Kasteleyn parity while preserving Powell's spin-sector sum $`\frac{1}{2}\sum_{\mathbf{p}\in\{0,1\}^2}\varpi_{\mathbf{p}} Z_{\mathbf{p}}(\mathcal{M})`$ with exact interior gauge invariance and endpoint-plaquette invariance.
2. **Fujikawa Bosonization & Torus T-Duality (Criterion ii):**
   Fujikawa chiral decoupling maps the $`\pi`$-flux curl of $`\Gamma^*`$ to $`\sigma_{\mathrm{cut}}^{(q)} \leftrightarrow \Lambda^{1/4} e^{\mathrm{i}q\pi(h_L + h_R)}`$ ($`q = \pm 1`$). Multiplying by Powell's Dirac fermion insertions collapses both chiralities onto the **same** scalar magnetic vortex $`V_{-1}^m = \Lambda^{1/4} e^{-\mathrm{i}\pi \tilde{h}}`$ on $`A`$ and $`V_{+1}^m = \Lambda^{1/4} e^{+\mathrm{i}\pi \tilde{h}}`$ on $`B`$ (monodromy $`\mp 1`$, scaling dimension $`\Delta_m = 1/4`$, subleading spin-1 corrections $`\Delta = 5/4`$ giving $`O(r^{-2})`$). An exact Poisson-summation T-duality identity maps the spin-sector sum bijectively onto the dipole-shifted integer height-flux sum.
3. **Constructive Normalization & Exact Lattice Asymptotics (Criterion iii):**
   Woodbury + Fisher–Hartwig Toeplitz reduction fixes $`C_{\mathrm{sq}} = 2^{-7/12} e^{1/2} A_G^{-6} \approx 0.24737182`$ and $`C_{\mathrm{hc}} = 2^{-5/6} 3^{1/4} e^{1/2} A_G^{-6} \approx 0.27376192`$ ($`\tau = 1`$ units, $`C_{\mathrm{hc}}/C_{\mathrm{sq}} = (3/2)^{1/4}`$), matching Fisher–Stephenson $`G_m(r) \sim r^{-1/2}`$ decay and exact finite-torus enumerations.

---

## Verification

- **Lean 4.36.0 Core Formalization:** [`DimerMonomerBosonization.lean`](DimerMonomerBosonization.lean) — 913 lines, **248 audited declarations** (`[PASS]`, zero external imports, zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only).
- **Independent Python Stdlib Verifier:** [`verify_all.py`](verify_all.py) — exits `0`, verifying all 64 pairs on the $`4\times 4`$ square torus, all 144 pairs on the $`3\times 2`$ honeycomb torus, same-sublattice vanishing, gauge/endpoint/homology invariance, $`16\times 16`$ spin-sector CFT correspondence, and Woodbury/Toeplitz $`r^{-1/2}`$ asymptotics on both lattices.
