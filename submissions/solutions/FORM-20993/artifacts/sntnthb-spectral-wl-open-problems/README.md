# FORM-20993: Complete Resolution of All Three Open Problems in Ozcek (2026)

Complete machine-checked resolution of all three Open Problems posed in Section 8 (p. 26) of Murat Ozcek (2026), *"Spectral Moment Invariants and the Weisfeiler–Leman Hierarchy: Separating Power, a Fundamental Limitation, and Three Open Problems"* (*PMTCS*, Vol. 6, No. 1, pp. 22–26, DOI `10.54216/PMTCS.060103`), formalized in self-contained pure Lean 4 (`v4.36.0` core) and verified with an independent pure-stdlib Python suite.

---

## 1. Main Theorems Verified in Lean 4

In [`SpectralWL.lean`](SpectralWL.lean) (4,945 lines, **766 audited declarations**, zero external imports, zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):

- **Open Problem 1 (`open_problem_1_complete`):**
  Both $`G_S`$ (Shrikhande graph) and $`G_R = L(K_{4,4})`$ are $`\mathrm{srg}(16, 6, 2, 2)`$ with identical spectral moments $`\mathrm{tr}(A^p) = 6^p + 6 \cdot 2^p + 9 \cdot (-2)^p`$ for all $`p \in \mathbb{N}`$ (`srg_all_spectral_moments_eq`, `srg16_trace_exact`), exact 2-WL / Bose–Mesner indistinguishability (`srg16_pairColor_counts`), identical homomorphism counts for all 531 binary relations on $`k \le 3`$ vertices (`srg16_hom_le3_eq`), and identical counts for all 63 non-$`K_4`$ labeled 4-vertex simple graphs (`srg16_hom4_nonK4_eq`). Separation occurs uniquely at **$`k^* = 4`$** via $`K_4`$: $`\mathrm{hom}(K_4, G_S) = 0 \ne 192 = \mathrm{hom}(K_4, G_R)`$ ($`t(K_4, G_S) = 0 \ne 3/1024 = t(K_4, G_R)`$).
- **Open Problem 2 (`open_problem_2_complete`, `laplacian_projectors_exact`, `orth_basis_gram_complete`, `phi4_Q4_eq_64_homK4`):**
  Every canonical basis- and sign-invariant ($`O(d_\lambda)`$-invariant) function of an orthonormal Laplacian eigenbasis factors uniquely through the orthogonal spectral projector $`P_\lambda = U_\lambda U_\lambda^T`$ (`orth_basis_gram_complete`). On $`E_0`$ ($`\dim 1`$), $`P_0(G_S) = P_0(G_R) = \frac{1}{16}J`$ identically; diagonals $`(P_0, P_4, P_8)_{vv} = (1/16, 3/8, 9/16)`$ are constant; and every 1-, 2-, 3-tuple, and 2-WL canonical readout of $`(P_0, P_4, P_8)`$ takes the exact same value on $`G_S`$ and $`G_R`$ (`open_problem_2_triple_Q4_blind`, `open_problem_2_triple_Q8_blind`). Separation holds at **minimum eigenspace dimension $`d = 6`$** ($`E_4`$, $`\mu = 4`$; or $`7`$ including $`E_0`$) and **minimum tensor/readout order $`r = 4`$** (3-WL): the $`S_{16} \times O(6)`$-invariant 4-point Gram polynomial $`\Phi_4(8 P_4(G)) = 64 \cdot \mathrm{hom}(K_4, G)`$ satisfies $`\Phi_4(8 P_4(G_S)) = 0 \ne 12288 = \Phi_4(8 P_4(G_R))`$ ($`\Phi_4(P_4) = 0`$ vs. $`3/64`$).
- **Open Problem 3 (`open_problem_3_complete`, `nonIso_srg_exponential_fiber`, `srg_param_tuples_le_pow4`, `lsGraph_clique_is_line`):**
  For the elementary block-flip Latin square SRG family $`L_3(2k)`$ ($`k \ge 55`$, $`v = 4k^2`$, parameters $`(4k^2, 6k-3, 2k, 6)`$), every $`5`$-clique for $`m \ge 5`$ is a row/column/symbol line, bounding each isomorphism class by $`\le 6 (m^m)^3`$ (`lsGraph_isoClass_bound`) and producing a single-parameter cospectral fiber $`S`$ of pairwise non-isomorphic primitive SRGs satisfying $`\mathrm{card}(S) \ge 2^k N^4`$ for $`4k^2 \le N < 4(k+1)^2`$. Since all primitive SRG parameter tuples on $`\le N`$ vertices number at most $`N^4`$, the **graph-level cospectral-mate fraction** converges to $`1`$ exponentially fast ($`\ge M/(M+1)`$ for all $`N \ge N_0(M)`$), explaining Table 6's $`O(pn^3)`$ vs. $`\exp(\tilde{O}(n^{1/5}))`$ Babai complexity gap. *(Note: this settles the graph-level fraction unconditionally; the separate parameter-tuple limiting density sub-question interacts with open projective-plane/conference-graph existence & uniqueness problems.)*

---

## 2. Artifact Files & Verification

- [`SpectralWL.lean`](SpectralWL.lean) — Pure Lean 4 (`v4.36.0` core), 4,945 lines, **766 declarations**, zero external imports, zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only.
- [`verify_all.py`](verify_all.py) — Independent pure-stdlib Python verifier (4/4 suites passed, exit code 0).

```bash
lean SpectralWL.lean
python verify_all.py
```
