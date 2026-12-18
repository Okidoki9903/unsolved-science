# Counterexample to Lauret–Linowitz Question 8.9 (`FORM-20609`)

[![Lean 4](https://img.shields.io/badge/Lean-4.36.0-blue.svg)](https://lean-lang.org/)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)

This repository resolves in the negative **Question 8.9** from Emilio A. Lauret and Benjamin Linowitz, *The spectral geometry of hyperbolic and spherical manifolds: analogies and open problems* ([arXiv:2305.10950](https://arxiv.org/abs/2305.10950) / *New York J. Math.* 30 (2024), 682–721, Subsection 8.4, lines 2224–2228):

> **Question 8.9:** If two spherical space forms have the same length spectrum, must they be quotient commensurable?

**Answer:** **No.** We prove that the $5$-dimensional lens spaces $M_1 = L(11; 1, 2, 3) = S^5/\Gamma_1$ and $M_2 = L(11; 1, 2, 4) = S^5/\Gamma_2$ have the exact same closed geodesic length spectrum $\{2\pi k / 11 : k \ge 1\}$ (both as a set and with identical multiplicities) and identical Laplace spectra in every degree $k \ge 0$, yet are non-isometric and **not quotient commensurable**: no finite subgroup $\Gamma \le \mathrm{O}(6)$ acting freely on $S^5$ contains $\mathrm{O}(6)$-conjugates of both $\Gamma_1$ and $\Gamma_2$.

---

## Proof Summary

1. **Free actions & non-isometry (`gamma1_free`, `gamma2_free`, `prop_2_3_lens_nonisometric`, `gamma_not_conjugate_O6`):** Both cyclic groups $\Gamma_1 = \langle \gamma_1 \rangle$ and $\Gamma_2 = \langle \gamma_2 \rangle$ of order $11$ act freely on $S^5$. Signed residue exhaustion mod $11$ and irreducibility of $y^5 + y^4 - 4y^3 - 3y^2 + 3y + 1$ over $\mathbb{F}_2$ show that $\mathrm{tr}(\gamma_1) \neq \mathrm{tr}(\gamma_2^t)$ for all $t \in \mathbb{N}$, so $\gamma_1$ is not $\mathrm{O}(6)$-conjugate to any power of $\gamma_2$.
2. **Identical geodesic length spectrum & Laplace spectrum (`same_length_spectrum_set`, `same_length_spectrum_multiplicity`, `laplace_isospectral_all_k`):** Because $\{\pm 1, \pm 2, \pm 3\}$ and $\{\pm 1, \pm 2, \pm 4\}$ each form six distinct nonzero residues mod $11$, nontrivial deck closure forces every non-periodic closed geodesic to lie in one of the three coordinate planes $\mathbb{R}^2_j$ with either orientation ($6$ oriented / $3$ unoriented closed geodesics of length $2\pi k/11$ whenever $11 \nmid k$, and all unit tangent vectors closing at length $2\pi k$). Furthermore, Ikeda's Poincaré series over $\mathbb{Z}[\zeta_{11}]$ shares the exact cleared numerator $10 + 4z + 16z^2 + 4z^3 + 10z^4$.
3. **Obstruction to quotient commensurability (`not_quotient_commensurable`, `question_8_9_counterexample`):** If a finite free subgroup $\Gamma \le \mathrm{O}(6)$ contained conjugates of both $\Gamma_1$ and $\Gamma_2$, Sylow's First and Second Theorems ($p = 11$) would place conjugates of $\gamma_1$ and $\gamma_2$ into one Sylow $11$-subgroup $P \le \Gamma$. Every finite $11$-group is either cyclic or contains $(\mathbb{Z}/11\mathbb{Z})^2$ (`pgroup_cyclic_or_z11sq`), while a cyclic-shift projector argument (`free_action_no_Z11Sq`) proves no $(\mathbb{Z}/11\mathbb{Z})^2$ in $\mathrm{O}(6)$ acts freely on $S^5$. Hence $P$ is cyclic, forcing $\mathrm{O}(6)$-conjugacy of $\gamma_1$ and $\gamma_2^t$, contradiction.

---

## Repository Contents

| File | Purpose |
| :--- | :--- |
| [QuotientCommensurabilityCounterexample.lean](QuotientCommensurabilityCounterexample.lean) | Standalone pure Lean 4 (`v4.36.0`) formalization (10,243 lines, zero external imports) |
| [verify_all.py](verify_all.py) | Exact cyclotomic, length-spectrum, group-action, and hygiene verification suite (Python stdlib only) |
| [paper/lauret_linowitz_q8_9_counterexample.tex](paper/lauret_linowitz_q8_9_counterexample.tex) | Self-contained mathematical writeup |
| [lean-toolchain](lean-toolchain) | Pins `leanprover/lean4:v4.36.0` |
| [CITATION.cff](CITATION.cff), [.zenodo.json](.zenodo.json), [LICENSE](LICENSE) | Citation, Zenodo metadata, and MIT license |

---

## Lean 4 Formalization (`QuotientCommensurabilityCounterexample.lean`)

Verified directly with `leanprover/lean4:v4.36.0` (exit code `0`, zero warnings, zero external imports, zero custom axioms):

```text
'SpectralCounterexample.gamma1_free' depends on axioms: [propext, Classical.choice, Quot.sound]
'SpectralCounterexample.gamma2_free' depends on axioms: [propext, Classical.choice, Quot.sound]
'SpectralCounterexample.prop_2_3_lens_nonisometric' depends on axioms: [propext, Quot.sound]
'SpectralCounterexample.gamma_not_conjugate_O6' depends on axioms: [propext, Classical.choice, Quot.sound]
'SpectralCounterexample.same_length_spectrum_set' depends on axioms: [propext, Classical.choice, Quot.sound]
'SpectralCounterexample.same_length_spectrum_multiplicity' depends on axioms: [propext, Classical.choice, Quot.sound]
'SpectralCounterexample.laplace_isospectral_all_k' depends on axioms: [propext, Classical.choice, Quot.sound]
'SpectralCounterexample.Part6A.sylow_max_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
'SpectralCounterexample.Part6A.conj_into_sylow' depends on axioms: [propext, Classical.choice, Quot.sound]
'SpectralCounterexample.Part6A.pgroup_cyclic_or_z11sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'SpectralCounterexample.Part6B.free_action_no_Z11Sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'SpectralCounterexample.not_quotient_commensurable' depends on axioms: [propext, Classical.choice, Quot.sound]
'SpectralCounterexample.question_8_9_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## Reproducing the Checks

```bash
# 1. Verify the standalone Lean 4.36.0 formalization
elan run leanprover/lean4:v4.36.0 lean QuotientCommensurabilityCounterexample.lean

# 2. Run the exact Python verification suite (stdlib only)
python verify_all.py
```
