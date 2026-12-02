# ORB-PHYS-72 (`ARXC-30110`): Universal MPS–Bethe-State Overlap Formula for Orthogonal and Symplectic Rational Spin Chains

## Summary & Verdict

Complete **machine-checked disproofs and exact fixes** of two explicit published claims in Section 6 of Gombor (`arXiv:2505.20234`, JHEP 10 (2025) 035; also `arXiv:2410.23282`, PRL 2025), together with a pure Lean 4 formalization of the representation-independent nested $K$-matrix, quantum-minor, Cartan commutativity, spectral-shift, intra-pair $\Omega$-factor, block Gaudin factorization, Korepin uniqueness, and universal $L=4$ spin-chain transfer-matrix eigenstate certificates (**4,186 lines, 658 non-internal audited declarations, zero imports, zero `sorry`, only `[propext, Classical.choice, Quot.sound]`**).

Three residual open problems for an unconditional **all-rank** ($n \to \infty$) proof of the corrected universal overlap formula (all-rank shifted-$\alpha$ cancellation, all-rank Gaudin norm proofs for $C_n/D_n$, and Sklyanin factorization for abstract non-evaluation $\tilde{N} > 2$ singular blocks) are transparently documented below.

## Key Disproofs & Exact Corrections

1. **Counterexample 1 & Exact Fix for $Y(\mathfrak{sp}_{4m}, \mathfrak{sp}_{2m} \oplus \mathfrak{sp}_{2m})$ (Eq. (2994) of `arXiv:2505.20234`; Supp. Eq. (245) of `arXiv:2410.23282`):**
   - For $n=2, m=1$ ($Y(\mathfrak{sp}_4, \mathfrak{sp}_2 \oplus \mathfrak{sp}_2)$), $\det(\mathcal{U}_{\mathfrak{sp}_4}) = 1$, $\mathcal{U}_{\mathfrak{sp}_4}^2 = I_4$, and $\mathcal{U}_{\mathfrak{sp}_4}$ solves the full polynomial $\mathfrak{sp}_4$ reflection equation for all $u, v \in \mathbb{Z}$ (`sp4_sp2sp2_reflection_eq_all_uv`, `U_sp4_det_eq_one`).
   - On the homogeneous $L=4$ spin chain ($\kappa = 3$, $\Lambda = (4, 0)$, singlet sector $(r_1, r_2) = (4, 2)$), the vector $v_2 = |S_{12} S_{34}\rangle - |S_{14} S_{23}\rangle$ is proved in Lean 4 **universally for all spectral parameters $z \in \mathbb{Z}$ and all 256 basis states** to be an exact transfer-matrix eigenstate (`sp4_L4_v2_is_exact_eigenstate`), with exact normalized overlap squared $\langle\mathrm{MPS}|v_2\rangle^2 / (v_2^T \mathcal{R} v_2) = 16 / 40 = 2/5 \neq 0$ (`sp4_L4_v2_exact_disproof`).
   - Yet Eq. (2994) requires $r_1 = \frac{4 - 0 + 0 + 2}{2} = 3 \neq 4$ and Section 6.6.4 omits $\mathbf{G}^{(2m+1)}(z) = \tilde{\mathbf{k}}^{(m)}_{1,1}(-z) \sim \mathfrak{b}_m^{+1}$.
   - **Exact Fix:** Restoring $\mathbf{G}^{(2m+1)}(z)$ yields $\mathbf{F}^{(2m)}(z) \sim \mathfrak{b}_m^{+2}$ and the corrected selection rule (`sp4m_corrected_b_exponent`)
     $$r_{2m-1} = \frac{\Lambda_{2m-1} - \Lambda_{2m} + r_{2m-2} + 2 r_{2m}}{2},$$
     satisfied by $(r_1, r_2) = (4, 2)$ ($2\cdot 4 = 4 - 0 + 0 + 2\cdot 2 = 8$) and matching the exact overlap squared $2/5$.

2. **Counterexample 2 & Exact Fix for Chiral $\mathfrak{so}_{2n}$ One-Particle Overlap Function (Eq. (2613) of `arXiv:2505.20234`):**
   - For spinor nodes $s = n-1, n$ of $\mathfrak{so}_{2n}$ ($c = 1$), `intra_pair_omega_general` forces $\sqrt{\frac{u^2}{u^2 + 1/4}}$, refuting Eq. (2613)'s $\sqrt{\frac{u^2}{u^2 + 1}}$ (`chiral_so2n_eq2613_never_matches`).
   - On chiral $Y(\mathfrak{so}_4, \mathfrak{so}_2 \oplus \mathfrak{so}_2)$ ($L=4$, $r=(2,2)$), `so4_so2so2_reflection_eq_all_uv`, `so4_L4_v_is_exact_eigenstate`, and `so4_L4_v_exact_disproof` machine-check the full RE, universal $L=4$ eigenvector identity, true exact normalized overlap squared $1/144$ (matching $\sqrt{u^2/(u^2+1/4)}$ identically), and exact refutation of Eq. (2613) ($1/1521 \neq 1/144$, exact relative error $153/169 \approx 90.53\%$).

## Artifacts & Verification

- `MPSBetheOverlap.lean`: Pure Lean 4 (`v4.36.0`) formalization — **4,186 lines**, **658 non-internal audited declarations**, zero external imports, zero `sorry`/`admit`/`axiom`/`native_decide`, only `[propext, Classical.choice, Quot.sound]`.
  ```bash
  python tools/lean_check.py --require-compile submissions/solutions/ARXC-30110/artifacts/sntnthb-orb-phys-72-mps-bethe-overlap/MPSBetheOverlap.lean
  ```
- `verify_all.py`: Independent pure-stdlib Python verifier (Suites 1–5 (plus Part VII low-rank Gaudin isomorphism, multi-root shifted-$\alpha$, Sklyanin double-row dressing, and $\tilde{N}=3$ singular $\mathfrak{so}_3$ RE checks): exact `Fraction` YBE/RE/unitarity/crossing, nested $K$-matrices, fused $R^\circ/R^\bullet$ reductions, overlaps across all 4 families, and adversarial self-tests) — **exit 0**.

## Part VII Gap Advancements & Honest Residual Gaps

- **Part VII Advancements (`MPSBetheOverlap.lean`, 146 new definitions/theorems):** Proves arbitrary-$(L, \bar{r})$ low-rank Gaudin norm isomorphisms (`C1_gaudin_eq_A1`, `D2_gaudin_det_factorization`, `C2_gaudin_iso_B2`, `D3_gaudin_iso_A3`), rank-1 / $C_2$ `(2,1)` shifted-$\alpha$ cancellations (`rank1_two_root_coincident_pole_cancel`, `rank2_C2_r21_shifted_alpha_cancel`), universal noncommutative Sklyanin double-row RE (`sklyanin_double_row_re`, `sklyanin_double_row_re_singular_identity`), and the exact all-$(U, V, b)$ polynomial RE for the $\tilde{N}=3$ singular $\mathfrak{so}_3$ block (`so3_singular_block_re_all_uv`).
- **Remaining Open High-Rank Generalizations:**
  1. All-rank cancellation of shifted-$\alpha_s$ terms in the off-shell boundary overlap sum formula for general coupled $\mathfrak{so}_N/\mathfrak{sp}_{2n}$ at arbitrary rank $n \ge 3$.
  2. Arbitrary-rank Gaudin norm proofs ($\mathbb{C}\mathbb{B} = \Omega_{\mathfrak{g}}\det G$) for $C_n$ ($n \ge 3$) and $D_n$ ($n \ge 4$).
  3. Realizing arbitrary abstract non-evaluation singular-block modules with $\tilde{N} > 4$ in factorized $\mathbf{L}^t \mathbf{L}$ form.
