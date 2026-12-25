# Technical Report: FORM-20821 Problem 11.7 Question 1

## 1. Problem Identification & Novelty Check

- **Source:** R. J. Pandey & A. K. Pandey, *"Purity in Module Theory and Its Relatives: A Survey of Foundations, Recent Advances and Open Problems"*, *Scholars Journal of Physics, Mathematics and Statistics* **13**(10) (2026), 331–349, DOI `10.36347/sjpms.2026.v13i10.002`.
- **Target:** Problem 11.7, Question 1 (Section 11, pp. 344–345):
  > For a proper class $`\mathcal{P}`$, call $`M`$ $`\mathcal{P}`$-direct-injective if every $`\mathcal{P}`$-submodule of $`M`$ that is isomorphic to a direct summand of $`M`$ is a direct summand. *For which pairs $`(R, \mathcal{P})`$ is every $`\mathcal{P}`$-direct-injective module $`\mathcal{P}`$-injective?*
- **Motivation highlighted in the survey (p. 345):**
  > *"Even for Cohn purity it is not clear whether rings over which every pure-direct-injective module is pure-injective must be pure-semisimple. Over a left Noetherian ring every finitely generated module is pure-direct-injective, so any module witnessing the difference has to be infinitely generated."*
- **Novelty verification:** Checked GitHub PRs on `Okidoki9903/unsolved-science` (PR `#4999` resolved Problem 11.7 Question 2 only) and literature searches through December 2026 across `arxiv.org`, `zenodo.org`, and `saspublishers.com`. No prior resolution of Problem 11.7 Question 1 exists.

## 2. Status Summary (`SOLVED_PART`)

We provide a **complete, loophole-free resolution** of:
1. The **Cohn-purity question over all commutative Noetherian rings**: For a commutative Noetherian ring $`R`$, every pure-direct-injective (pure-C2) $`R`$-module is pure-injective if and only if $`R`$ is pure-semisimple (equivalently, an Artinian principal ideal ring).
2. The *classical case ($`\mathcal{P} = \mathrm{All}`$) over all rings* (commutative or noncommutative): Every C2 right $`R`$-module is injective if and only if $`R`$ is semisimple (eliminating non-semisimple QI-rings such as Cozzens domains via maximal essential submodules of indecomposable injectives).
3. **General proper-class structural theorems** valid over all rings $`R`$ (including dropping the Noetherian hypothesis from the finitely-presented pure-C2 lemma, quotient inheritance for equational Cohn purity, and the universal fully-invariant $`\mathcal{P}`$-submodule machine).

**Honest scope boundary:** The general noncommutative Cohn-purity case (arbitrary non-Noetherian or noncommutative semiperfect rings) and the classification over completely arbitrary proper classes $`\mathcal{P}`$ remain open in full generality.

## 3. Mathematical Results & Proof Architecture

### 3.1. General Proper-Class Machine
For any ring $`R`$ and proper class $`\mathcal{P}`$:
- $`\mathcal{P}\text{-injective} \implies \mathcal{P}\text{-quasi-injective} \implies \mathcal{P}\text{-direct-injective}`$ (`pInjective_implies_pQuasiInjective`, `pQuasiInjective_implies_pDirectInjective`).
- **Universal Machine** (`fullyInvariant_pSubmodule_is_pDirectInjective_not_pInjective`): If $`E`$ is $`\mathcal{P}`$-injective and $`i : M \hookrightarrow E`$ is a non-split, fully invariant $`\mathcal{P}`$-monomorphism, then $`M`$ is $`\mathcal{P}`$-quasi-injective (hence $`\mathcal{P}`$-direct-injective) and not $`\mathcal{P}`$-injective.
- *Indecomposable $`\mathcal{P}`$-co-Hopfian criterion* (`indecomposable_pCoHopfian_is_pDirectInjective`): Every indecomposable module in which every $`\mathcal{P}`$-monomorphism $`M \to M`$ is surjective is $`\mathcal{P}`$-direct-injective.

### 3.2. Classical Case ($`\mathcal{P} = \mathrm{All}`$)
If every C2 right $`R`$-module is injective, then $`R`$ is a right QI-ring (hence right Noetherian and a right V-ring by Byrd/Kurshan). If $`R`$ is not semisimple, there exists an indecomposable injective module $`E`$ that is not simple; since $`R`$ is a V-ring, $`E`$ has a proper essential maximal submodule $`M \subsetneq E`$ with $`E/M`$ simple. By `maximalSubmodule_indecomposableInjective_C2_not_injective`, every monomorphism $`g : M \to M`$ extends to an automorphism $`\varphi : E \xrightarrow{\sim} E`$, which by simplicity of $`E/M`$ restricts to an automorphism of $`M`$. Thus $`M`$ is indecomposable co-Hopfian (hence C2) and not injective — contradiction.

### 3.3. Universal Finitely-Presented Pure-C2 Theorem & Quotient Inheritance
- **Universal Finitely-Presented Theorem** (`fp_is_pureDirectInjective`): Over **any** ring $`R`$ (without any Noetherian assumption), if $`M`$ is finitely presented and $`A \le M`$ is a pure submodule isomorphic to a direct summand $`D`$ of $`M`$, then $`D`$ (hence $`A`$) is finitely generated, so $`M/A`$ is finitely presented (`quotient_fp_by_fg_is_fp`). By equational purity implying (P2) (`eqPure_implies_P2`), $`0 \to A \to M \to M/A \to 0`$ splits. Thus every finitely presented module is pure-C2.
- **Quotient Inheritance** (`quotient_pure_iff`, `quotient_inheritance_counterexample`): For any ring surjection $`\pi : R \twoheadrightarrow S`$, equational purity (P3), pure-C2, and pure-injectivity on $`S`$-modules coincide over $`R`$ and over $`S`$.

### 3.4. Complete Resolution for Commutative Noetherian Rings ($`\mathcal{P} = \mathrm{Cohn}`$)
Let $`R`$ be commutative Noetherian with every pure-C2 $`R`$-module pure-injective. By `fp_is_pureDirectInjective`, $`R`$ itself is pure-injective, hence a finite product of complete local Noetherian rings $`(R_i, \mathfrak{m}_i)`$. By quotient inheritance, each factor $`(R, \mathfrak{m})`$ with residue field $`k = R/\mathfrak{m}`$ inherits the property:
1. *Ruling out $`\dim_k(\mathfrak{m}/\mathfrak{m}^2) \ge 2`$ (`artinian_M_is_C2`, `artinian_M_pureC2_not_pureInjective`):*
   Modding out $`\mathfrak{m}^2`$ and all but two basis elements of $`\mathfrak{m}/\mathfrak{m}^2`$ yields a ring surjection $`R \twoheadrightarrow R_k := k[x, y]/(x^2, xy, y^2)`$. Over $`R_k`$, take any separating family of field extensions $`K_n = k[t]/(p_n(t))`$ (distinct monic irreducibles $`p_n \in k[t]`$, which exist over every field $`k`$), and form $`S_n = K_n \times K_n`$ with $`(a, b, c) \cdot (u, v) = (a u,\, a v + b u + c t_n u)`$. Let $`M = \bigoplus_{n \in \mathbb{N}} S_n`$ and $`P = \prod_{n \in \mathbb{N}} S_n`$.
   - Every endomorphism $`\varphi \in \operatorname{End}_{R_k}(M)`$ satisfies $`(\varphi(x))_n^{(1)} = \lambda_n x_n^{(1)}`$ for $`\lambda_n \in K_n`$, and kills $`0 \times K_m`$ off the diagonal (`directSumReg_end_structure`).
   - For any direct summand $`D`$ of $`M`$ (with idempotent $`e = i_D \circ p_D`$) and any monomorphism $`f : D \to M`$, let $`J = \{n : \lambda_n(e) = 1\}`$. Then $`\lambda_n(h) \ne 0`$ for all $`n \in J`$, and the scaled off-diagonal radical part $`N_{\mathrm{scaled}}`$ satisfies $`N_{\mathrm{scaled}}^2 = 0`$. Hence $`r_M = (I - N_{\mathrm{scaled}}) \circ U^{-1} \circ \pi_J`$ yields an exact retraction $`r = \alpha^{-1} \circ p_D \circ r_M`$ with $`r \circ f = \operatorname{id}_D`$. Thus $`M`$ is **C2** (hence **pure-C2**).
   - The inclusion $`\iota : M \hookrightarrow P`$ is equationally pure (`artinian_iota_is_pure`) and does not split (`artinian_iota_not_splits`): any retraction $`r : P \to M`$ forces the first coordinate of $`(r(w))_n`$ to equal $`w_n^{(1)}`$ for every $`n`$ (by invertibility of $`p_n(t_m)`$ on $`K_m`$ for $`m \ne n`$), so $`r((1, 0)_n)`$ has infinite support, contradiction.
2. *Ruling out non-nilpotent principal $`\mathfrak{m} = (\pi)`$ (`dvr_T_not_splits`, `dvr_T_pureC2_not_pureInjective`):*
   If $`\dim_k(\mathfrak{m}/\mathfrak{m}^2) \le 1`$, then $`\mathfrak{m} = (\pi)`$ is principal by Nakayama's lemma. If $`\pi`$ is not nilpotent, Krull's intersection theorem makes $`(R, \pi)`$ a complete DVR. Let $`E = \widehat{\bigoplus_{n \ge 1} R/\pi^n R}`$ (formalized as the module `NullSeqMod` of $`\pi`$-adic null sequences) and $`T = t(E)`$ (`TorsionSubmod`).
   - $`T`$ is fully invariant in $`E`$ (`dvr_T_fullyInvariant`) and $`\pi`$-pure in $`E`$ (`dvr_T_piPure`).
   - The explicit null sequence $`u(2k) = \pi^k \cdot 1_{2k}`$, $`u(2k+1) = 0`$ lies in $`E \setminus T`$ (`dvrWitness_not_torsion`), and $`T \hookrightarrow E`$ does not split (`dvr_T_not_splits`) by $`\pi`$-adic separation.
   - Since $`E`$ is pure-injective and $`T`$ is pure in $`E`$ over a complete DVR, the universal machine yields that $`T`$ is pure-quasi-injective (hence pure-C2) and not pure-injective.
3. **Conclusion (`complete_local_noetherian_pureC2_obstructions`):**
   Both obstructions are excluded, so $`\mathfrak{m} = (\pi)`$ is principal and nilpotent; hence every local factor $`R_i`$ is a local Artinian principal ideal ring, and $`R`$ is an Artinian PIR (equivalently, pure-semisimple).

## 4. Formal Verification Summary

- **File:** `RelativeDirectInjectivity.lean` (`leanprover/lean4:v4.36.0`, `Init`-only, zero external imports).
- **Compilation:** Passes with exit code `0`, zero errors, zero warnings.
- **Axiom Audit (`#print axioms`):**
  - `fullyInvariant_pSubmodule_is_pDirectInjective_not_pInjective`: no axioms
  - `maximalSubmodule_indecomposableInjective_C2_not_injective`: `[Classical.choice]`
  - `fp_is_pureDirectInjective`: `[propext, Classical.choice, Quot.sound]`
  - `quotient_inheritance_counterexample`: `[Classical.choice, Quot.sound]`
  - `artinian_M_is_C2`: `[propext, Classical.choice, Quot.sound]`
  - `artinian_M_pureC2_not_pureInjective`: `[propext, Classical.choice, Quot.sound]`
  - `dvr_T_not_splits`: `[propext, Classical.choice, Quot.sound]`
  - `dvr_T_pureC2_not_pureInjective`: `[propext, Classical.choice, Quot.sound]`
  - `complete_local_noetherian_pureC2_obstructions`: `[propext, Classical.choice, Quot.sound]`
- **Independent Python Verification:** `python verify_all.py` confirms `ALL CHECKS PASSED`.
