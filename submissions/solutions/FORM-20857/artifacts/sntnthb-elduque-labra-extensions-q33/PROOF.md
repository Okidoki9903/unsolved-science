# Technical Report: Resolution of Question 33 (`arXiv:2610.22248`)

- **Target Problem**: Question 33 (`\label{q:split}`), *Extensions in the Elduque–Labra sequence*, from I. Kaygorodov, C. Martín González, and A. Viruel, *Evolution algebras: a survey of results and a list of open problems*, `arXiv:2610.22248` (October 2026).
- **Status**: Both parts resolved over arbitrary fields of arbitrary characteristic, with standalone pure Lean 4 formalization and independent Python verification.
- **Disjointness & Novelty**: Strictly disjoint from all prior `FORM-20857` PRs (`#2287`, `#3542`, `#3615`, `#3617`, `#4215`, `#4962`, `#4970`, `#4978`, `#4983`, `#4986`) and Zenodo resolutions; web/arXiv/Zenodo literature check through December 2026 confirmed zero prior resolution.

## Formalization Summary (`Question33.lean`)

- **Toolchain**: `leanprover/lean4:v4.36.0` (`Init`-only, zero external imports).
- **Compilation**: `lean Question33.lean` exits with code `0` in ~27 seconds.
- **Line Count**: 3,683 lines.
- **Axioms**: Every main theorem uses only standard Lean 4 core axioms (`[propext, Classical.choice, Quot.sound]` or subsets thereof); zero custom axioms, zero incomplete proofs, zero kernel-bypassing tactics, zero metaprogramming extensions.

### Formalized Theorem Index

| Theorem | Role | Axioms |
| :--- | :--- | :--- |
| `Question33.perfect_aut_monomial` | Uniqueness of natural basis lines for perfect evolution algebras | `[propext, Classical.choice]` |
| `Question33.elduque_labra_exact` | Exactness of $`1 \to \mathbf{D}(A) \to \operatorname{Aut}(A) \xrightarrow{\rho} \operatorname{im}(\rho) \to 1`$ | `[propext, Quot.sound]` |
| `Question33.splitting_iff_cocycle` | Part 1: Splitting iff compatible `1`-cocycle $`\lambda \in Z^1(H, (\mathbb{k}^\times)^V)`$ | `[propext, Quot.sound]` |
| `Question33.splitting_iff_invariant_rescaling_of_free` | Part 1: For free actions, splitting iff strictly $H$-invariant diagonal rescaling | `[propext, Classical.choice, Quot.sound]` |
| `Question33.frobenius_action_necessity` | Part 2 (Necessity): Conjugation on $`\mu_{2^h - 1}(\mathbb{k})`$ factors through Frobenius $`\langle 2 \rangle`$ | `[propext, Quot.sound]` |
| `Question33.dihedral_D7_impossible` | Part 2 (Obstruction): Dihedral inversion on $`\mu_7(\mathbb{k})`$ never occurs | `[propext, Quot.sound]` |
| `Question33.direct_sum_wreath_lift` | Part 2 (Obstruction): $`B^{\oplus m}`$ forces the full wreath product $`\operatorname{Aut}(B) \wr S_m`$ | `[propext]` |
| `Question33.univEvoAlg_isPerfect` | Part 2 (Sufficiency): Explicit 4-term two-sided inverse for $`A(H, h, \alpha, c)`$ over every field | `[propext, Quot.sound]` |
| `Question33.univEvoAlg_diag_iso` | Part 2 (Sufficiency): Exact diagonal group $`\mathbf{D}(A(H, h, \alpha, c)) \cong \mu_{2^h - 1}(\mathbb{k})`$ | `[propext, Quot.sound]` |
| `Question33.univEvoAlg_graph_rigid` | Part 2 (Sufficiency): Exact digraph rigidity $`\operatorname{Aut}(\Gamma) \cong H`$ | `[propext, Classical.choice, Quot.sound]` |
| `Question33.univEvoAlg_ext_iso` | Part 2 (Sufficiency): Group extension isomorphism $`E_c \cong \operatorname{Aut}(A(H, h, \alpha, c))`$ | `[propext, Classical.choice, Quot.sound]` |
| `Question33.univEvoAlg_splits_iff_coboundary` | Part 1 & 2: $`A(H, h, \alpha, c)`$ splits iff $c$ is a `2`-coboundary | `[propext, Classical.choice, Quot.sound]` |

## Independent Computational Verification (`verify_all.py`)

`python verify_all.py` (stdlib-only, zero external dependencies) passes all checks:

- $`D_7`$ Frobenius-action obstruction: $`\{2^k \bmod 7\} = \{1, 2, 4\} \not\ni 6 \equiv -1 \pmod 7`$.
- Exact two-sided matrix inversion (`univInv * omega = I` and `omega * univInv = I`), weak connectivity, automorphism lifts, extension multiplication law, Frobenius conjugation law, exhaustive `|Aut(Gamma)| = |H|` (on small instances), and coboundary splitting status verified over exact finite fields $`\mathbb{F}_p`$ for 6 test families:
  1. $`\mathbb{Z}_9`$ (non-split central extension of $`\mathbb{Z}_3`$ by $`\mu_3`$, dim 18, $`\mathbb{F}_7`$, `|Aut(Gamma)| = 3`, `splits = False`).
  2. $`S_3`$ (split Frobenius action of $`\mathbb{Z}_2`$ on $`\mu_3`$, dim 12, $`\mathbb{F}_7`$, `|Aut(Gamma)| = 2`, `splits = True`).
  3. $`H = 1, h = 3`$ ($`\mathbf{D} = \mu_7`$, dim 6, $`\mathbb{F}_{29}`$, `|Aut(Gamma)| = 1`, `splits = True`).
  4. $`H = \mathbb{Z}_2, h = 1`$ ($`\mathbf{D} = 1`$, dim 6, $`\mathbb{F}_5`$, `|Aut(Gamma)| = 2`, `splits = True`).
  5. $`\operatorname{Heis}_3(\mathbb{F}_3)`$ (non-abelian non-split central extension of $`\mathbb{Z}_3^2`$ by $`\mu_3`$, dim 72, $`\mathbb{F}_7`$, `splits = False`).
  6. $`\mu_3 \rtimes_{\operatorname{sgn}} S_3`$ (non-abelian $H$ with non-trivial Frobenius action, dim 48, $`\mathbb{F}_7`$, `splits = True`).
