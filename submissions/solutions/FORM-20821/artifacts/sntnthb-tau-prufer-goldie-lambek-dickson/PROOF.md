# Technical Report: Resolution of Problem 11.2 (First Part) of Pandey & Pandey (2026)

## 1. Problem Identification and Openness Verification

- **Source:** R. J. Pandey and A. K. Pandey, *Purity in Module Theory and Its Relatives: A Survey of Foundations, Recent Advances and Open Problems*, *Scholars Journal of Physics, Mathematics and Statistics* **13**(10) (2026), 331–349, DOI: `https://doi.org/10.36347/sjpms.2026.v13i10.002`.
- **Target (Problem 11.2, first part):** "Call $R$ $\tau$-Prüfer if every $\tau$-torsion-free module is flat. Characterise the $\tau$-Prüfer rings for the Goldie, Lambek and Dickson torsion theories."
- **Status:** Open through December 2026 across literature, arXiv, and Zenodo; strictly disjoint from Problem 11.1, Problem 11.2 (second part on commutative finite-type $\tau$-Prüfer rings), Problem 11.9, and Problem 11.10.
- **Resolution Summary:** Exact characterization for arbitrary associative unital rings $R$ for all three torsion theories $`\tau_L, \tau_G, \tau_D`$, plus commutative integral domain specialization and four concrete separating examples, all machine-checked from first principles in pure Lean 4.

## 2. Formalization Foundations (Sections 0–5b)

`TauPruferTorsionTheories.lean` (6,217 lines) is self-contained in Lean 4 `v4.36.0` (`Init`-only, zero external imports, zero custom axioms):

| Section | Contents | Key Formalized Theorems |
| :--- | :--- | :--- |
| Section 0 | Quotient helpers (`EqvGen`, `quot_exact`, `quot_lift₂`) | `quot_exact`, `quot_lift₂` |
| Section 1 | `Ring`, `LModule`, `LinMap`, `Submodule`, `LeftIdeal`, `RightIdeal`, `TwoSidedIdeal`, `QuotientModule`, `QuotientRing`, `DirectProduct`, `FinPower`, finite sums | Quotient universal properties, scalar restriction/lifting |
| Section 2 | Equational flatness (`IsFlat`), right-ideal tensor product (`TensorProd`), tensor flatness (`IsTensorFlat`), weak global dimension $\le 1$ (`WeakGlDimLeOne`) | `isFlat_iff_isTensorFlat`, `weakGlDimLeOne_submodule_flat` |
| Section 3 | Right coherence (`RightCoherent`) and **Chase's Theorem** | `chase_theorem` |
| Section 4 | **Zorn's Lemma**, injectivity (`IsInjective`), and **Baer's Criterion** | `zorn_subset`, `baer_criterion` |
| Section 5 | Flatness descent/ascent along $R \twoheadrightarrow R/I$ | `restrict_flat_implies_quot_flat`, `quot_flat_implies_restrict_flat` |
| Section 5b | $\mathbb{Q}/\mathbb{Z}$ (`QModZ`), Pontryagin-style coinduction (`CoInd`), and **Existence of Injective Hulls** (`injHull`) in the same universe `u` | `exists_injective_hull` |

## 3. Main Theorems (Sections 6–8)

### Theorem 1 — Lambek Torsion Theory (`lambek_prufer_iff`)

A left $R$-module $M$ is Lambek torsion-free (`IsLambekTF M`) if it embeds into a direct product of copies of $`E({}_R R)`$ (equivalently, $`\operatorname{Hom}_R(T, E({}_R R)) = 0 \implies \operatorname{Hom}_R(T, M) = 0`$, proved in `isLambekTF_iff_orthogonal`).

$$\text{IsLambekPrufer } R \iff \operatorname{WeakGlDimLeOne}(R) \;\land\; \operatorname{RightCoherent}(R) \;\land\; \operatorname{IsFlat}(E({}_R R)).$$

*Proof sketch:*
- ($\Rightarrow$) Every left ideal $`I \le_L R`$ embeds in $`R \hookrightarrow E({}_R R)`$ so is $`\tau_L`$-torsion-free, hence flat, giving $\operatorname{w.gl.dim}(R) \le 1$. Every direct product $R^\iota$ embeds in $`E({}_R R)^\iota`$, hence is flat; by Chase's theorem (`chase_theorem`), $R$ is right coherent. Finally $`E({}_R R)`$ itself is $`\tau_L`$-torsion-free, hence flat.
- ($\Leftarrow$) If $M$ is $`\tau_L`$-torsion-free, then $`M \hookrightarrow \prod_{i \in \iota} E({}_R R)`$. Since $R$ is right coherent and $`E({}_R R)`$ is flat, $`\prod_{i \in \iota} E({}_R R)`$ is flat by Chase's theorem. Since $\operatorname{w.gl.dim}(R) \le 1$, every submodule of a flat module is flat (`weakGlDimLeOne_submodule_flat`), so $M$ is flat.

### Theorem 2 — Goldie Torsion Theory (`goldie_prufer_iff`)

A left $R$-module $M$ is Goldie torsion-free (`IsNonsingular M`) iff every element with essential left annihilator is zero. Let $`Z_2(R) = \text{goldieRadical } R`$ be the second singular ideal (two-sided, annihilating every nonsingular module by `goldieRadical_kills_nonsingular`), and let $`\bar{R} = R / Z_2(R)`$ (which is left nonsingular by `quot_goldieRadical_left_nonsingular`).

$$\text{IsGoldiePrufer } R \iff \operatorname{IsFlat}_R(\bar{R}) \;\land\; \operatorname{WeakGlDimLeOne}(\bar{R}) \;\land\; \operatorname{RightCoherent}(\bar{R}) \;\land\; \operatorname{IsFlat}_{\bar{R}}(E({}_{\bar{R}} \bar{R})).$$

*Proof sketch:*
Since $`Z_2(R)`$ kills every nonsingular $R$-module and nonsingularity is preserved and reflected by scalar restriction along $R \twoheadrightarrow \bar{R}$ (`nonsingular_restrict_iff`), the Goldie torsion-free $R$-modules are precisely the nonsingular $\bar{R}$-modules. Over the left nonsingular ring $\bar{R}$, nonsingularity coincides with Lambek torsion-freeness (`nonsingular_iff_lambekTF_of_left_nonsingular`). Combining this with quotient flatness descent/ascent (Section 5) and Theorem 1 yields the exact characterization.

**Corollaries:**
- `lambek_implies_goldie`: $\operatorname{IsLambekPrufer}(R) \implies \operatorname{IsGoldiePrufer}(R)$ for all rings $R$.
- `nonsingular_goldie_iff_lambek`: If $`Z({}_R R) = 0`$, then $\operatorname{IsGoldiePrufer}(R) \iff \operatorname{IsLambekPrufer}(R)$.

### Theorem 3 — Dickson Torsion Theory (`dickson_prufer_iff_injective`, `dickson_prufer_iff`)

A left $R$-module $M$ is Dickson torsion-free (`HasZeroSocle M`) iff $M$ contains no simple submodule. Let $`\tau_D(R) = \text{dicksonRadical } R = \bigcap \{K \le_L R : \operatorname{Soc}(R/K) = 0\}`$ (a two-sided ideal annihilating every socle-free module by `dicksonRadical_kills_zeroSocle`), and let $`\bar{R} = R / \tau_D(R)`$ (which has $\operatorname{Soc}(\bar{R}) = 0$ by `quot_dicksonRadical_zeroSocle`).

- **Injective form (`dickson_prufer_iff_injective`):**

  $$\text{IsDicksonPrufer } R \iff \operatorname{IsFlat}_R(\bar{R}) \;\land\; \operatorname{WeakGlDimLeOne}(\bar{R}) \;\land\; (\forall E,\; \operatorname{IsInjective}_{\bar{R}}(E) \to \operatorname{HasZeroSocle}(E) \to \operatorname{IsFlat}_{\bar{R}}(E)).$$

- **Cyclic-hull / Chase form (`dickson_prufer_iff`):**

  $$\text{IsDicksonPrufer } R \iff \operatorname{IsFlat}_R(\bar{R}) \;\land\; \operatorname{WeakGlDimLeOne}(\bar{R}) \;\land\; \operatorname{RightCoherent}(\bar{R}) \;\land\; (\forall K \le_L \bar{R},\; \operatorname{Soc}(\bar{R}/K) = 0 \to \operatorname{IsFlat}_{\bar{R}}(E({}_{\bar{R}} \bar{R}/K))).$$

**Corollary:** `zero_socle_dickson_implies_goldie`: If $`\operatorname{Soc}({}_R R) = 0`$, then $\operatorname{IsDicksonPrufer}(R) \implies \operatorname{IsGoldiePrufer}(R)$.

### Theorem 4 — Commutative Integral Domain Criterion (`comm_domain_dickson_prufer_iff`)

Let $R$ be a commutative integral domain that is not a field (`HasZeroSocle R.selfLModule`). Then:

$$\text{IsDicksonPrufer } R \iff \operatorname{WeakGlDimLeOne}(R) \;\land\; (\forall I \le_L R,\; 1 \notin I \to I \ne 0 \to \neg \operatorname{HasZeroSocle}(R/I)).$$

Thus Dedekind domains are $`\tau_D`$-Prüfer (every proper nonzero quotient is Artinian and hence has nonzero socle), whereas a rank-2 valuation domain $V$ is $`\tau_L`$- and $`\tau_G`$-Prüfer (being a Prüfer domain) yet **not** $`\tau_D`$-Prüfer (if $P$ is the height-1 prime, $V/P$ is a 1D valuation domain, so $\operatorname{Soc}(V/P) = 0$).

## 4. Separating Examples (Section 9)

All four examples are constructed explicitly in Lean 4 and independently verified in Python (`verify_all.py`):

| Ring | Lean Name | Left Nonsingular? | $`\tau_L`$-Prüfer? | $`\tau_G`$-Prüfer? | $`\tau_D`$-Prüfer? | Role |
| :--- | :--- | :---: | :---: | :---: | :---: | :--- |
| $`\mathbb{F}_2`$ | `F2` | Yes | **Yes** | **Yes** | **Yes** | Baseline field |
| $\mathbb{Z}/4\mathbb{Z}$ | `ZMod4` | No ($`Z_2 = R`$) | **No** | **Yes** | **Yes** | Separates $`\tau_G`$ from $`\tau_L`$ |
| 9-dim $`\mathbb{F}_2`$-algebra of commutative square quiver | `CommSqAlg` | **Yes** ($Z = 0$) | **No** | **No** | **Yes** | Separates $`\tau_D`$ from $`\tau_G, \tau_L`$ even with $Z(R) = 0$ |
| $\mathbb{Z} \ltimes \mathbb{Z}/2\mathbb{Z}$ | `ZTrivZ2` | No ($\bar{R} \cong \mathbb{Z}$) | **No** | **No** | **No** | Proves flatness of $\bar{R}$ over $R$ is strictly necessary |

## 5. Axiom Audit and Verification Summary

Compiling `TauPruferTorsionTheories.lean` with Lean 4 `v4.36.0` exits with code `0`, **0 errors**, **0 warnings**, and all 26 audited theorems depend exclusively on subsets of `[propext, Classical.choice, Quot.sound]`:

- `TauPrufer.isFlat_iff_isTensorFlat`: `[propext, Classical.choice, Quot.sound]`
- `TauPrufer.weakGlDimLeOne_submodule_flat`: `[propext, Classical.choice, Quot.sound]`
- `TauPrufer.chase_theorem`: `[Classical.choice, Quot.sound]`
- `TauPrufer.baer_criterion`: `[propext, Classical.choice, Quot.sound]`
- `TauPrufer.exists_injective_hull`: `[propext, Classical.choice, Quot.sound]`
- `TauPrufer.lambek_prufer_iff`: `[propext, Classical.choice, Quot.sound]`
- `TauPrufer.goldie_prufer_iff`: `[propext, Classical.choice, Quot.sound]`
- `TauPrufer.lambek_implies_goldie`: `[propext, Classical.choice, Quot.sound]`
- `TauPrufer.nonsingular_goldie_iff_lambek`: `[propext, Classical.choice, Quot.sound]`
- `TauPrufer.dickson_prufer_iff_injective`: `[propext, Classical.choice, Quot.sound]`
- `TauPrufer.dickson_prufer_iff`: `[propext, Classical.choice, Quot.sound]`
- `TauPrufer.zero_socle_dickson_implies_goldie`: `[propext, Classical.choice, Quot.sound]`
- `TauPrufer.comm_domain_dickson_prufer_iff`: `[propext, Classical.choice, Quot.sound]`
- `TauPrufer.f2_lambek_prufer`, `f2_goldie_prufer`, `f2_dickson_prufer`: `[propext, Classical.choice, Quot.sound]`
- `TauPrufer.zmod4_goldie_prufer`: `[propext, Quot.sound]`
- `TauPrufer.zmod4_dickson_prufer`, `zmod4_not_lambek_prufer`: `[propext, Classical.choice, Quot.sound]`
- `TauPrufer.commSqAlg_left_nonsingular`: `[propext]`
- `TauPrufer.commSqAlg_dickson_prufer`, `commSqAlg_not_goldie_prufer`, `commSqAlg_not_lambek_prufer`: `[propext, Classical.choice, Quot.sound]`
- `TauPrufer.zTrivZ2_not_dickson_prufer`: `[propext, Quot.sound]`
- `TauPrufer.zTrivZ2_not_goldie_prufer`, `zTrivZ2_not_lambek_prufer`: `[propext, Classical.choice, Quot.sound]`

Running `python verify_all.py` passes all 4 independent computational ring checks, the static banned-token/import/toolchain audit across all files in the directory, and live Lean 4 compilation with exit code `0`.
