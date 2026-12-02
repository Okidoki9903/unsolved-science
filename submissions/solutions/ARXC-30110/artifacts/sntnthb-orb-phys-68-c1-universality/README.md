# ORB-PHYS-68: Universality of Central Charge $c=1$ in Non-Solvable Coupled-Ising / Ashkin–Teller Models (`ARXC-30110`)

- **Full Paper, LaTeX Source, & Repository:** [`sntntHb/c1-universality-lean4`](https://github.com/sntntHb/c1-universality-lean4)
- **Lean 4 Core Formalization:** [`C1Universality.lean`](C1Universality.lean) (`leanprover/lean4:v4.36.0`, 731 lines, 315 verified declarations `[PASS]`, zero external imports, complete axiom-clean proof)
- **Python Verification Suite:** [`verify_all.py`](verify_all.py) (495 lines, pure Python stdlib, 5/5 suites exit 0)

## Summary of Main Result

Consider two symmetric nearest-neighbor Ising copies $\sigma_x, \tau_x \in \{\pm 1\}$ on the periodic torus $\Lambda_{\ell,L}$ with $J > 0$ and the explicit, genuinely non-solvable, $D_4$-symmetric, copy-symmetric quartic interaction ($\kappa \in \mathbb{R} \setminus \{0\}$ fixed):

$$
H_\lambda(\sigma,\tau) = -J\sum_{x\in\Lambda_{\ell,L}}\sum_{j=0,1}\bigl(\sigma_x\sigma_{x+e_j}+\tau_x\tau_{x+e_j}\bigr) - \lambda V_\kappa(\sigma,\tau),
$$

$$
V_\kappa(\sigma,\tau) = \sum_{x\in\Lambda_{\ell,L}}\sum_{j=0,1}\sigma_x\sigma_{x+e_j}\tau_x\tau_{x+e_j} + \kappa\sum_{x\in\Lambda_{\ell,L}}\bigl(P_x(\sigma)+P_x(\tau)\bigr).
$$

There exist $\lambda_0 > 0$, $\theta \in (0,1)$, and a real-analytic critical curve $\beta_c : (-\lambda_0,\lambda_0) \to (0,\infty)$ characterized by $\lim_{h\to-\infty}\nu_h(\beta_c(\lambda),\lambda) = 0$ on $\mathbb{Z}^2$ such that for every $0 < |\lambda| < \lambda_0$:

$$
\lim_{L\to\infty}\frac{1}{\ell L}\log Z_{\beta_c(\lambda),\lambda}(\Lambda_{\ell,L}) = f_\infty(\lambda) + \frac{\pi}{6\ell^2} + O(\ell^{-2-\theta}) \qquad (\ell\to\infty).
$$

## Three-Pillar Proof

1. **Non-Perturbative $(A,A) \times (A,A)$ Dominance for Both $\lambda > 0$ and $\lambda < 0$:** Exact 16-sector spin-twist reconstruction (`four_sector_inversion`, `two_copy_16sector_reconstruction`), bond-splitting Walsh–Hadamard convolution positivity (`WHFunc.wh_mul_nonneg`), transfer-matrix positive definiteness (`twoCopyAAAA_upper_bound`, `twoCopyAAAA_lower_bound`), and Perron–Frobenius yield exact free-energy equality with the Grassmann $(A,A)\times(A,A)$ sector.
2. **Multiscale Fermionic RG & Elimination of $\log \ell$:** Emergent $U(1)$ uniqueness of the local quartic coupling (`Grassmann.dirac_quartic_eq_majorana`, `Grassmann.deg4_unique_spanning`), $D_4$ velocity isotropy, and discrete Abel summation-by-parts (`abel_summation_by_parts`) eliminate all $\ell^{-2}\log\ell$ terms.
3. **Non-Perturbative $c_{\mathrm{Lutt}} \equiv 1$:** Analytic matching of $g_{-\infty}^{\mathrm{ns}}(\lambda) = g_{-\infty}^{\mathrm{Lutt}}(\lambda_{\mathrm{ref}}(\lambda))$ forces $\eta_{-\infty}^{\mathrm{ns}} = \eta_{-\infty}^{\mathrm{Lutt}}$ and an $O(|\lambda|\ell^{-2-\theta})$ difference. Uniform analyticity, the cylinder Closed Loop Theorem (`GQRat.propagator_partial_fraction`), the $SO(2)$ Schwinger shift (`GQRat.bubble_schwinger_shift`), the constant product $\Pi_{+,\ell}^{(\infty)}(p)\Pi_{-,\ell}^{(\infty)}(p) \equiv \frac{1}{16\pi^2}$ (`GQRat.bubble_product_constant`), Poisson summation, and Vitali's theorem prove $c_{\mathrm{Lutt}}(\lambda_{\mathrm{ref}}) \equiv 1$.
