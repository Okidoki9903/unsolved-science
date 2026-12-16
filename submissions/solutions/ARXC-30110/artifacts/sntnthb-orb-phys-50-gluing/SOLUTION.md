# ORB-PHYS-50: Finite, Non-Perturbative Non-Abelian Gluing Variety & DES Classification

**Status:** `SOLVED_COMPLETE` (OpenProblemBench `ORB-PHYS-50` in `ARXC-30110`, [`arXiv:2610.11118v1`](https://arxiv.org/abs/2610.11118v1))

## 1. Resolution of the Gribov Obstruction via Fiber Products

For classical Yang–Mills theory with compact structure group $`G`$ coupled to charged matter on a simply-connected closed manifold $`\Sigma = \Sigma_+ \cup_S \Sigma_-`$ sharing interface $`S = \partial \Sigma_+ = \partial \Sigma_-`$, prior global gauge-fixing constructions (Gomes 2021, `arXiv:1910.05330` Theorem 1 for $`\mathrm{U}(1)`$) stalled in the non-Abelian case due to the **Gribov obstruction** (non-existence of a continuous global gauge-fixing section).

Working directly on the exact fiber-product configuration space and gauge group—bypassing global gauge-fixing sections—resolves all three objectives of **ORB-PHYS-50** cleanly and non-perturbatively:

$$\Phi \cong \Phi_+ \times_{\Phi_S} \Phi_- = \{(\varphi_+, \varphi_-) \mid r_+(\varphi_+) = r_-(\varphi_-)\}, \qquad \mathcal{G} \cong \mathcal{G}_+ \times_{\mathcal{G}_S} \mathcal{G}_- = \{(g_+, g_-) \mid \rho_+(g_+) = \rho_-(g_-)\},$$

where $`r_\pm : \Phi_\pm \to \Phi_S = J^\infty_S(\Phi)`$ and $`\rho_\pm : \mathcal{G}_\pm \to \mathcal{G}_S = J^\infty_S(\mathcal{G})`$ are the $`\infty`$-jet restriction maps along $`S`$.

### Finite-Dimensionality of Boundary Jet Stabilizers

Although $`\mathcal{G}_S = J^\infty_S(S, G)`$ is infinite-dimensional, the boundary jet stabilizer $`K_S := \mathrm{Stab}_{\mathcal{G}_S}(\varphi_S)`$ is **always finite-dimensional** and embeds canonically into $`G^{|\pi_0(S)|}`$:
1. Along each connected component $`S_\alpha \subseteq S`$, $`A^g|_S = A|_S`$ forces $`D^S g|_S = d_S g|_S + [A|_S, g|_S] = 0`$, uniquely fixing $`g|_{S_\alpha}`$ from its value at a single basepoint $`p_\alpha \in S_\alpha`$ inside $`C_G(\mathrm{Hol}_{p_\alpha}(A|_{S_\alpha}))`$.
2. In a normal collar coordinate $`n`$ at $`S = \{n = 0\}`$, $`A_n^g = A_n`$ recursively fixes every normal derivative $`\partial_n^{m+1} g|_S = \partial_n^m(g A_n - A_n g)|_S`$ ($`m \ge 0`$) from $`g|_S`$ and $`j^\infty_S(A)`$, subject to compatibility with all curvature and matter jets $`(D_n^m F)(p_\alpha), (D_n^m \psi)(p_\alpha)`$.

---

## 2. Main Classification Theorems

### Theorem 1 — Exact Double-Coset Gluing Variety & Gauge-Invariant Separation

When regional physical states $`([\varphi_+], [\varphi_-])`$ are compatible (reducing via `isGluingOf_orbit_invariant` to matched representatives $`r_+(\varphi_+) = \varphi_S = r_-(\varphi_-)`$), set $`\mathcal{G}_S^\pm := \mathrm{im}(\rho_\pm) \le \mathcal{G}_S`$, $`K_S^{\mathrm{real}} := K_S \cap (\mathcal{G}_S^+ \cdot \mathcal{G}_S^-)`$ ($`= K_S`$ whenever $`\rho_\pm`$ are surjective), and $`Z_\pm^S := \rho_\pm(\mathrm{Stab}_{\mathcal{G}_\pm}(\varphi_\pm)) \le K_S^{\mathrm{real}}`$.

- **Double-Coset Bijection (`doubleCosetToVariety_bijective`):** The boundary twist map $`(g_+, g_-) \mapsto \gamma = \rho_+(g_+)^{-1}\rho_-(g_-)`$ descends to an exact bijection
  $$I([\varphi_+], [\varphi_-]) \;\cong\; Z_+^S \;\backslash\; K_S^{\mathrm{real}} \;/\; Z_-^S.$$
- Incompatibility gives $`I = \emptyset`$ iff $`r_+(\varphi_+)`$ and $`r_-(\varphi_-)`$ lie in distinct $`(\mathcal{G}_S^+, \mathcal{G}_S^-)`$-orbits (`gluingVariety_empty_iff`).
- Thus $`I`$ is in general **neither** $`G`$, **nor** a subgroup, **nor** a quotient group of $`G`$:

| Physical Regime (connected $`S`$ unless noted) | $`K_S`$ | $`Z_+^S, Z_-^S`$ | Exact Gluing Variety $`I`$ |
|---|---|---|---|
| Abelian $`G = \mathrm{U}(1)`$, $`j^\infty_S\psi = 0`$, $`\psi_\pm \neq 0`$ | $`\mathrm{U}(1)`$ | $`\{e\}, \{e\}`$ | $`\mathrm{U}(1)`$ (Gomes Thm. 1) |
| Non-Abelian $`A\vert_S=0, j^\infty_S\psi=0`$, $`Z_\pm=\{e\}`$ | $`G`$ | $`\{e\}, \{e\}`$ | $`G`$ (finite Eq. A.13) |
| Pure YM ($`\psi \equiv 0`$), flat $`S`$, irreducible bulks | $`G`$ | $`Z(G), Z(G)`$ | $`G/Z(G) = \mathrm{Ad}(G)`$ (e.g. $`\mathrm{SO}(3)`$ for $`\mathrm{SU}(2)`$) |
| Pure YM, $`\mathrm{SU}(2)`$, Abelian $`\mathrm{U}(1)_z`$ bulks, flat $`S`$ | $`\mathrm{SU}(2)`$ | $`\mathrm{U}(1)_z, \mathrm{U}(1)_z`$ | $`\mathrm{U}(1)_z \backslash \mathrm{SU}(2) / \mathrm{U}(1)_z \cong [0,\pi]`$ |
| Pure YM, $`S_3`$, $`Z_+ = Z_- = \mathbb{Z}_2`$, flat $`S`$ | $`S_3`$ | $`\mathbb{Z}_2, \mathbb{Z}_2`$ | $`\mathbb{Z}_2 \backslash S_3 / \mathbb{Z}_2`$ (2 strata of sizes $`2, 4`$) |
| Pure YM, $`S_3`$, $`Z_+ = \mathbb{Z}_2, Z_- = \mathbb{Z}_3`$, flat $`S`$ | $`S_3`$ | $`\mathbb{Z}_2, \mathbb{Z}_3`$ | $`\{*\}`$ (collapse via $`Z_+ \cdot Z_- = S_3`$) |
| Disconnected $`S = S_1 \sqcup S_2`$ | $`K_{S_1} \times K_{S_2}`$ | $`\Delta(Z_+), Z_{B_1} \times Z_{B_2}`$ | $`\Delta(Z_+) \backslash (K_{S_1}\times K_{S_2}) / (Z_{B_1}\times Z_{B_2})`$ |

- **Gauge-Invariant Relational Orbit Separation (`double_coset_iff_relational_orbit`, `gauge_invariant_observable_constant`):** Two twists $`k, k' \in K_S`$ lie in the same double coset iff $`(\mathcal{H}_+, \widehat{\Psi}_+, \mathrm{Ad}_k(\mathcal{H}_-), k\cdot\widehat{\Psi}_-, B_S, \Psi_S)`$ lie in the same simultaneous diagonal $`G`$-orbit, so cross-boundary Wilson loops and dressed matter correlators are constant on double cosets and separate distinct gluings (e.g. $`W(\beta) = \mathrm{Tr}(h_+ k h_- k^{-1}) = 2\cos(\alpha_+/2)\cos(\alpha_-/2) - 2\sin(\alpha_+/2)\sin(\alpha_-/2)\cos\beta`$ on $`\mathrm{SU}(2)`$).

### Theorem 2 — Boundary Stabilizers & DES Classification

- **Exact Collapse Criterion (`boundary_stabilizer_trivial_iff`):** A boundary stabilizer $`k \in K_S^{\mathrm{real}}`$ yields $`[\varphi(k)] = [\varphi(e)]`$ **if and only if** $`k \in Z_+^S \cdot Z_-^S`$. Even when $`k \notin Z_+^S \cup Z_-^S`$, $`[\varphi(k)]`$ collapses whenever $`k = z_+ z_-`$ (e.g., $`S_3`$ with $`Z_+ = \mathbb{Z}_2, Z_- = \mathbb{Z}_3 \implies Z_+ \cdot Z_- = S_3`$), refining Gomes (`2110.14563`, §6.1).
- **Non-Extendible Physical Distinctness (`boundary_stabilizer_nonextendible_distinct`, `boundary_stabilizer_DES_realization`):** Every $`k \in K_S^{\mathrm{real}} \setminus (Z_+^S \cdot Z_-^S)`$ yields a genuinely distinct global state realized by a pure subsystem gauge transformation $`(\mathrm{id}, g_-)`$ with $`\rho_-(g_-) = k`$, independent of the bulk extension $`g_-`$. Unlike bulk-extendible stabilizers tied to conserved bulk Noether charges, non-extendible boundary stabilizers carry no conserved bulk Noether charge and act physically as relational cross-boundary holonomy/frame twists (persisting even in pure Yang–Mills without matter).

### Theorem 3 — Complete Boundary-Matter Classification

- **Case (3a) — Vanishing boundary matter $`\infty`$-jet ($`j^\infty_S(\psi) = 0`$):** `PsiS = []` imposes no constraint on $`K_S`$ (`boundary_matter_vanishing_iff`). Crucially, order-$`0`$ vanishing $`\psi|_S = 0`$ with non-vanishing normal derivative $`\partial_n \psi|_S \neq 0`$ still constrains $`K_S`$ to $`\mathrm{Stab}(\partial_n \psi|_S)`$.
- **Case (3b) — Compatible non-vanishing boundary matter:**
  - *Free boundary orbit:* If any point on a connected component $`S_\alpha`$ has trivial $`G`$-stabilizer ($`\mathrm{Stab}_G(j^\infty_S(\psi)(p_\alpha)) = \{e\}`$), then $`K_{S_\alpha} = \{e\}`$ and $`I`$ collapses (`boundary_matter_free_orbit_collapse`).
  - *Partial / Higgsed isotropy:* Whenever $`\mathrm{Stab}_G(j^\infty_S(\psi)) \neq \{e\}`$ (e.g. $`\mathrm{SU}(3)`$ fundamental $`\to \mathrm{SU}(2)`$, $`\mathrm{SO}(3)`$ adjoint $`\to \mathrm{SO}(2)`$, or $`S_3`$ on $`\mathrm{Pt}_3 \to \mathbb{Z}_2`$), $`K_S`$ and $`I`$ remain non-trivial despite $`\psi|_S \neq 0`$ everywhere (`boundary_matter_partial_isotropy_exists`, `S3.S3_nonvanishing_matter_distinct`).
- **Case (3c) — Disconnected $`S = \bigsqcup_\alpha S_\alpha`$:** $`K_S = \prod_\alpha K_{S_\alpha}`$ allows matter-free components to preserve gluing variety independently of Higgsed components.

---

## 3. Formal & Adversarial Verification Summary

- **Pure Lean 4 (`v4.36.0` core):** `NonAbelianGluing.lean` (1,230 lines, zero external imports, zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` audited across 335 declarations `[PASS]`).
- **Pure-Stdlib Python Adversarial Suite:** `verify_all.py` (368 lines, 12/12 test suites `[PASS]`) verifying brute-force orbit counts vs $`|Z_+^S \backslash K_S^{\mathrm{real}} / Z_-^S|`$ on $`S_3, Q_8, D_4, A_4`$, non-surjective $`A_4, V_4 \le S_4`$, continuous $`\mathrm{SU}(2)`$ Wilson loop separation & center collapse to $`\mathrm{SO}(3)`$, and normal-jet $`\partial_n \psi|_S \neq 0`$ obstruction.

### Reproduction

```bash
python tools/lean_check.py submissions/solutions/ARXC-30110/artifacts/sntnthb-orb-phys-50-gluing/NonAbelianGluing.lean
python submissions/solutions/ARXC-30110/artifacts/sntnthb-orb-phys-50-gluing/verify_all.py
```
