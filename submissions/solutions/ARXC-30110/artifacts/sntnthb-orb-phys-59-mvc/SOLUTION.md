# Resolution of ORB-PHYS-59 (`ARXC-30110` / OpenProblemBench): Maximum-Velocity Quantum Circuits Classification

## Scope & Relationship to `ARXC-30110`

`ARXC-30110` indexes **OpenProblemBench** (`arXiv:2610.11118v1`, `zyli0627/OpenProblemBench`), a benchmark of open research problems in mathematics and theoretical physics. While a prior dead-end note (`PR #419`) correctly observed that the meta-benchmark paper as a whole has no single monolithic claim, the individual benchmark items inside `OpenProblemBench` define crisp, literature-grounded open problems with explicit falsification/resolution criteria.

This submission formally resolves **ORB-PHYS-59** (*"Complete classification of maximum-velocity quantum circuits: the two-qubit conjecture and the general local-dimension problem"*, originally raised by Claeys and Lamacraft, *Phys. Rev. Research* 2, 033032, 2020, `arXiv:2002.07827`):

- **Part 1 ($`q = 2`$ Two-Qubit Conjecture) — COMPLETELY RESOLVED (REFUTED + EXHAUSTIVE CLASSIFICATION):**
  The Claeys–Lamacraft (2020) conjecture predicting that every $`T_1`$-admissible two-qubit gate is either dual-unitary or circuit-gauge equivalent to the kicked-XY family $`U[J]`$ is **false**. We exhibit explicit multi-parameter counterexamples (Rank-2 `U_cyc[J]` and Rank-1 $`\theta`$-deformed `U_I[J, \theta]`) proved not to be dual-unitary and not circuit-gauge equivalent to any $`U[J']`$, and derive a complete algebraic exhaustion of all $`T_1`$-admissible two-qubit gates via Cartan/KAK decomposition.
- **Part 2.3 (Dual-Unitary Complex-Hadamard Subset at $`q > 2`$) — COMPLETELY RESOLVED (NEGATIVE FOR ALL $`q > 2`$):**
  We prove unconditionally for every $`q \ge 2`$ that every Gutkin et al. (2020) complex-Hadamard dual-unitary gate satisfies $`e_p(U_{\mathrm{Gutkin}}) \ge \frac{q}{q+1}`$, whereas the dual-unitary gate $`U(\theta) = \mathrm{SWAP} \cdot \mathrm{diag}(e^{i\theta}, 1, \dots, 1)`$ has $`e_p(U(\theta)) = \frac{4(q-1)(1-\cos\theta)}{q^2(q+1)} < \frac{q}{q+1}`$ for all $`q \ge 3`$ and $`\theta \in \mathbb{R}`$.
- **Parts 2.1 & 2.2 (General $`q \ge 3`$) — PARTIAL PROGRESS (honestly scoped):**
  We establish the general-$`q`$ Kraus/completely-positive reduction of $`T_1`$, prove $`T_1`$-admissibility is both necessary and sufficient for $`v_B^+ = 1`$ on the $`n_- = 1`$ edge via an exact averaged-OTOC formula, and construct two explicit $`q^2`$-parameter non-dual-unitary, non-DU2 MVC families for every $`q \ge 3`$. Full closed-form circuit-gauge exhaustion for $`q \ge 3`$ and whether $`T_n`$ ($`n \ge 2`$) can generate $`v_B = 1`$ when $`\rho(\mathcal{T}_{11}) < 1`$ remain open.

---

## 1. General-$`q`$ Kraus / CP-Map Reduction of $`T_1`$

For $`U \in U(q^2)`$ and Hermitian orthonormal basis $`\{\sigma_\mu\}_{\mu=0}^{q^2-1}`$ ($`\sigma_0 = \mathbb{1}_q`$, $`\frac{1}{q}\mathrm{tr}(\sigma_\mu \sigma_\nu) = \delta_{\mu\nu}`$), define real Kraus matrices $`R^{(\alpha)}_{\lambda\mu} := \frac{1}{q^2}\mathrm{tr}[(\sigma_\alpha \otimes \sigma_\lambda) U^\dagger (\sigma_\mu \otimes \mathbb{1}_q) U]`$. By unitarity, the traceless block $`\mathcal{T}_{11}(W_{11}) := \sum_{\alpha=0}^{q^2-1} M_\alpha W_{11} M_\alpha^T`$ acts autonomously with $`\sum_\alpha (r_\alpha r_\alpha^T + M_\alpha^T M_\alpha) = I_{q^2-1}`$, and the averaged OTOC on the right light cone obeys

$$\frac{1}{(q^2-1)^2}\sum_{\alpha,\beta=1}^{q^2-1} C_{\alpha\beta}(t, t) = 1 - \frac{q^2}{(q^2-1)^2}\mathrm{tr}\!\left(\mathcal{T}_{11}^t(I_{q^2-1})\right) \qquad (\forall t \ge 0).$$

Thus $`\rho(\mathcal{T}_{11}) = 1`$ guarantees $`v_B^+ = 1`$ unconditionally for all $`q \ge 2`$.

---

## 2. Part 1 ($`q = 2`$): Counterexamples & Exhaustive Classification

Writing $`U = e^{i\phi}(u_1 \otimes u_2) V[J_x, J_y, J_z] (v_1 \otimes v_2)`$ with $`x = \cos^2(2J_x)`$, $`y = \cos^2(2J_y)`$, $`z = \cos^2(2J_z)`$ and $`O_R = O(u_1) O(v_2) \in SO(3)`$, any unit-eigenvalue PSD fixed point $`S = O_R \tilde{W} O_R^T \succeq 0`$ satisfies the exact Cartan trace-conservation identity:

$$y z \, S_{11} + x z \, S_{22} + x y \, S_{33} = 0.$$

Up to $`(X,Y,Z)`$ coordinate permutation, every $`T_1`$-admissible two-qubit gate falls into:
1. **Dual-Unitary:** at least two of $`(x, y, z)`$ equal $`0`$ ($`W_R = I_3`$).
2. **Class I (Rank-1 Fixed Point / $`\theta`$-Deformed Kicked-XY):** $`y = 0, z = 1`$, $`x \in (0, 1]`$, $`O_R e_2 = \pm e_1`$ (free rotation $`\theta`$ around $`e_1`$).
3. **Class II (Rank-2 Fixed Point):** $`y = 0, z = 1`$, $`x \in (0, 1)`$, $`r \ge 1 - x`$, with rank-2 fixed point $`\mathrm{diag}(0, r+x, 1-x)`$.

### Verified Counterexamples Outside the Kicked-XY Gauge Orbit
1. **Clifford-Dressed Cyclic Gate (`U_cyc[J]`, Class II at $`r = 1 - x`$):**
   $`U_{\mathrm{cyc}}[J] = (e^{-i\frac{\pi}{4}\sigma_x} e^{-i\frac{\pi}{4}\sigma_z} \otimes \mathbb{1}) \exp(i(J\sigma_x\otimes\sigma_x + \frac{\pi}{4}\sigma_y\otimes\sigma_y))`$.
   At rational $`\cos J = 3/5, \sin J = 4/5`$, Lean 4 (`MVCClassification.lean`) formally verifies unitarity (`U_cyc_unitary`), non-dual-unitarity (`U_cyc_not_dual_unitary`), exact fixed points $`W_R = \mathrm{diag}(0, 625, 576)`$ and $`W_L = \mathrm{diag}(0, 1, 1)`$, $`C^{\mathrm{cyc}}_{Y,X}(t, t) = -1`$ for all $`t \ge 1`$ (`cycStep_sum`), and
   $$\min_{\vec{\alpha}\in S^2}\max_{\vec{\beta}\in S^2} C^{\mathrm{cyc}}_{\alpha\beta}(\infty) = \frac{49}{1201} < 1 \qquad (\texttt{U\_cyc\_longtime\_bound}),$$
   whereas every non-DU kicked-XY gate $`U[J']`$ satisfies $`\min_{\alpha}\max_{\beta} C^{\mathrm{XY}}_{\alpha\beta}(\infty) = 1`$.
2. **$`\theta`$-Deformed Class I (`U_I[J, \theta]`, e.g. $`J = \pi/8, \theta = \pi/4`$):** satisfies $`\max_{\alpha}\min_{\beta} C_{\alpha\beta}(\infty) = 0 < 1`$, whereas kicked-XY has $`\max_{\alpha}\min_{\beta} C^{\mathrm{XY}}_{\alpha\beta}(\infty) = 1`$.
3. **Bidirectional Non-DU MVC:** Choosing both $`O_R = U_1 V_2`$ and $`O_L = U_2 V_1`$ in Class I yields non-DU gates with both $`v_B^+ = 1`$ and $`v_B^- = 1`$.

---

## 3. Part 2.3 ($`q > 2`$ Dual-Unitary Gap) & $`q = 3`$ Weyl-Diagonal Family

- **Universal Gutkin Bound (`gutkin_gap_all_q`, `sq_sum_le_q_mul_sum_sq`):** For every $`q \ge 2`$, complex-Hadamard dual-unitary gates satisfy $`e_p(U_{\mathrm{Gutkin}}) \ge \frac{q}{q+1}`$, while $`U(\theta) = \mathrm{SWAP} \cdot \mathrm{diag}(e^{i\theta}, 1, \dots, 1)`$ has $`e_p(U(\pi)) = \frac{8(q-1)}{q^2(q+1)} < \frac{q}{q+1}`$ for every $`q \ge 3`$ (verified explicitly at $`q=3`$ in `U_pi_q3_tr_M2_eq_49`).
- **New $`q \ge 3`$ MVC Family (`U_q3_3`):** $`U(\phi) = \mathrm{diag}(e^{i\phi(a,b)}) (F_q^\dagger \otimes F_q^\dagger)\mathrm{SWAP}\,\mathrm{CPhase}_q\,(F_q \otimes F_q)`$ is non-DU and non-DU2 yet pushes Weyl operators symmetrically ($`Z_q^k \otimes \mathbb{1} \mapsto X_q^k \otimes Z_q^k`$, verified over $`\mathbb{Z}[\omega]`$ in Lean 4 and on direct $`L=4`$ circuits in Python with $`C(t,t) = -1/2`$).

---

## 4. Verification

```bash
python tools/lean_check.py submissions/solutions/ARXC-30110/artifacts/sntnthb-orb-phys-59-mvc/MVCClassification.lean
python submissions/solutions/ARXC-30110/artifacts/sntnthb-orb-phys-59-mvc/verify_mvc_adversarial.py
```
