# Technical Report: Resolution of the C2/D2 Reduction Question in Problem 11.7 of Pandey & Pandey (2026)

## 1. Problem Identification and Novelty Audit

- **Source:** R. J. Pandey and A. K. Pandey, *"Purity in Module Theory and Its Relatives: A Survey of Foundations, Recent Advances and Open Problems"*, *Scholars Journal of Physics, Mathematics and Statistics* 13(10) (2026), 331窶・49, DOI `10.36347/sjpms.2026.v13i10.002`.
- **Target:** Problem 11.7 (*Direct-Injectivity Relative to a Proper Class*), verbatim statement (pp. 344窶・45):
  > For a proper class $\mathcal{P}$, call $M$ $\mathcal{P}$-direct-injective if every $\mathcal{P}$-submodule of $M$ that is isomorphic to a direct summand of $M$ is a direct summand, and define $\mathcal{P}$-direct-projective dually. For which pairs $(R, \mathcal{P})$ is every $\mathcal{P}$-direct-injective module $\mathcal{P}$-injective? When do the two notions reduce to the classical C2 and D2 conditions?
- **Scope:** This work completely resolves the second standalone question of Problem 11.7 ("When do the two notions reduce to the classical C2 and D2 conditions?"). The first question ("For which pairs $(R, \mathcal{P})$ is every $\mathcal{P}$-direct-injective module $\mathcal{P}$-injective?") remains open (as noted by Pandey & Pandey on p. 345, even for Cohn purity it is not known whether such rings must be pure-semisimple).
- **Literature and Novelty Audit (through December 2026):** Systematic web searches and targeted searches on `site:arxiv.org` and `site:zenodo.org` for `"P-direct-injective"`, `"pure-direct-injective"`, `"pure-direct-projective"`, `"direct-injective"` + `"proper class"`, and `"Problem 11.7"` + `"Pandey"` found zero prior proofs or counterexamples resolving the C2/D2 reduction question for general proper classes. Prior literature (Maurya窶泥as窶鄭lagﾃｶz 2022, Alizade窶典oksoy 2024, Maurya窶典oksoy 2022) studied pure-C2, pure-D2, and copure-C2 separately without establishing the general proper-class reduction criterion or the asymmetry phenomenon.

## 2. Mathematical Resolution

Let $R$ be an associative unital ring and $\mathcal{P}$ a proper class of short exact sequences in $R$-Mod (closed under isomorphisms, containing all split sequences, closed under composition of $\mathcal{P}$-monomorphisms and $\mathcal{P}$-epimorphisms, and satisfying mono-cancellation and epi-cancellation).

### 2.1 General C2 and D2 Reduction Theorems

**Theorem 1 (C2 Reduction).** Let $R$ be any ring and $\mathcal{P}$ a proper class in $R$-Mod.

1. Every $\mathcal{P}$-injective module is $\mathcal{P}$-direct-injective (`pInjective_isPDirectInjective`).
2. If every $\mathcal{P}$-direct-injective left $R$-module is C2, then every $\mathcal{P}$-injective left $R$-module is injective (`pDirectInjective_eq_C2_imp_pInjective_eq_injective`).
   - *Proof:* Let $Q$ be $\mathcal{P}$-injective, and embed $Q \hookrightarrow E$ into an injective left $R$-module $E$ (constructed via the coinduced module $`\operatorname{Hom}_{\mathbb{Z}}(R, D)`$ for a divisible abelian group $D \supseteq Q$, proved injective by Baer's criterion over $\mathbb{Z}$). Then $Q \oplus E$ is $\mathcal{P}$-injective, hence $\mathcal{P}$-direct-injective, hence C2 by hypothesis. The submodule $0 \oplus Q \le Q \oplus E$ is isomorphic to the direct summand $Q \oplus 0$, so $0 \oplus Q$ is a direct summand of $Q \oplus E$, whence $Q$ is a direct summand of $E$ and therefore injective.
3. If $\mathcal{P}$ has enough $\mathcal{P}$-injectives (in particular, for every injectively cogenerated proper class `injCogen_hasEnoughPInjectives`, which by Remark 4.5 of Pandey & Pandey includes every $\mathcal{S}$-flatly pure / tensor-type purity), then:

$$
(\forall M,\ M \text{ is } \mathcal{P}\text{-direct-injective} \implies M \text{ is C2}) \iff \mathcal{P} = \mathrm{All}.
$$

**Theorem 2 (D2 Reduction).** Let $R$ be any ring and $\mathcal{P}$ a proper class in $R$-Mod.

1. Every $\mathcal{P}$-projective module is $\mathcal{P}$-direct-projective (`pProjective_isPDirectProjective`).
2. If every $\mathcal{P}$-direct-projective left $R$-module is D2, then every $\mathcal{P}$-projective left $R$-module is projective (`pDirectProjective_eq_D2_imp_pProjective_eq_projective`).
   - *Proof:* Let $X$ be $\mathcal{P}$-projective, and choose a free presentation $\pi : F \twoheadrightarrow X$. Then $X \oplus F$ is $\mathcal{P}$-projective, hence $\mathcal{P}$-direct-projective, hence D2 by hypothesis. The kernel $N = \ker(X \oplus F \xrightarrow{0 \oplus \pi} X)$ satisfies $(X \oplus F)/N \cong X \cong X \oplus 0$, so $N$ is a direct summand of $X \oplus F$, yielding a section of $\pi$ and showing $X$ is projective.
3. If $\mathcal{P}$ has enough $\mathcal{P}$-projectives (in particular, for every projectively generated proper class `projGen_hasEnoughPProjectives`), then:

$$
(\forall M,\ M \text{ is } \mathcal{P}\text{-direct-projective} \implies M \text{ is D2}) \iff \mathcal{P} = \mathrm{All}.
$$

**Theorem 3 (Simultaneous Reduction for All Test-Module Purities).** If $\mathcal{P}$ has either enough $\mathcal{P}$-injectives or enough $\mathcal{P}$-projectives (which covers every projectively generated and every injectively cogenerated / tensor-type purity in Pandey & Pandey 2026), then both notions simultaneously reduce to classical C2 and D2 if and only if $\mathcal{P} = \mathrm{All}$ (`both_reduction_iff_all`).

### 2.2 Sharp Asymmetry Counterexample over $`\mathbb{Z}_{(2)}`$

A natural question is whether individual C2 reduction already forces $\mathcal{P} = \mathrm{All}$ for arbitrary (e.g., projectively generated) proper classes without enough $\mathcal{P}$-injectives. We prove the answer is **no**.

**Theorem 4 (Sharp Asymmetry).** Let $`R = \mathbb{Z}_{(2)} = \{a/b \in \mathbb{Q} : 2 \nmid b\}`$, and let $`\mathcal{P}_{\mathbb{Q}}`$ be the proper class on $`\mathbb{Z}_{(2)}`$-Mod projectively generated by the fraction field $\mathbb{Q}$. Then:

1. **Proper containment (`P_Q_ne_all`):** $`\mathcal{P}_{\mathbb{Q}} \subsetneq \mathrm{All}`$, since $\mathbb{Q}$ is $2$-divisible while $`\mathbb{Z}_{(2)}`$ has no nonzero $2$-divisible elements, so no free presentation $F \twoheadrightarrow \mathbb{Q}$ lies in $`\mathcal{P}_{\mathbb{Q}}`$.
2. **D2 reduction fails (`P_Q_d2_fails`):** There exists a $`\mathcal{P}_{\mathbb{Q}}`$-direct-projective $`\mathbb{Z}_{(2)}`$-module that is not D2 (by Theorem 2 and (1)).
3. **C2 reduction holds (`P_Q_c2_holds`):** Every $`\mathcal{P}_{\mathbb{Q}}`$-direct-injective $`\mathbb{Z}_{(2)}`$-module $M$ is C2.
   - *Proof outline:*
     - Every bounded submodule ($2^k N = 0$) is a $`\mathcal{P}_{\mathbb{Q}}`$-submodule via the direct lift $`\tilde{f}(q) = 2^k m_q`$ where $`m_q + N = f(q / 2^k)`$ (`bounded_isPQSubmodule`).
     - Direct summands inherit $`\mathcal{P}_{\mathbb{Q}}`$-direct-injectivity (`pDirectInjective_of_summand`), and every torsion-free $`\mathcal{P}_{\mathbb{Q}}`$-direct-injective module is $2$-divisible (`torsionFree_pDirectInjective_divisible`).
     - Decompose $M = D \oplus L$ where $D$ is the largest $2$-divisible submodule (injective by Baer's criterion over $`\mathbb{Z}_{(2)}`$, `divisibleZ2_isInjective`) and $L$ is reduced.
     - If $L \neq 0$, then $L$ has torsion, hence contains a cyclic direct summand $`C \cong \mathbb{Z}_{(2)}/(2^a)`$ ($a \ge 1$) of finite height (`reduced_has_cyclic_summand`). Using boundedness of cyclic submodules to rule out elements of order $2^{a+1}$ and elements of $T(L)[2]$ of height $< a - 1$, $T(L)$ is $2^a$-bounded and homogeneous ($`T(L)[2] \subseteq 2^{a-1} T(L)`$), hence relatively injective among $2^a$-bounded modules (`homog_bounded_extends`). Thus $T(L)$ splits off $L$ with torsion-free reduced complement $0$, so $L = T(L)$ (`reduced_pDirectInjective_structure`).
     - Furthermore $D$ must be torsion-free (otherwise $D$ contains a copy of $`\mathbb{Z}_{(2)}/(2^a)`$ inside $2D \subseteq 2M$, contradicting $`\mathcal{P}_{\mathbb{Q}}`$-direct-injectivity).
     - Any submodule $N \le M = D \oplus L$ isomorphic to a direct summand $K$ of $M$ splits as $`N = D_N \oplus T_N`$ with $`D_N \le D`$ divisible (hence a summand of $D$) and $`T_N \le L`$ homogeneous $2^a$-bounded (hence a summand of $L$ by `homog_bounded_extends`), so $N$ is a direct summand of $M$.

## 3. Lean 4 Formalization Summary

- **File:** `RelativeDirectInjective.lean` (5,129 lines, Lean `v4.36.0`, `Init`-only, zero external imports).
- **Compilation:** `lean RelativeDirectInjective.lean` exits with code `0`, `0` errors, `0` warnings.
- **Built from first principles:**
  - `zorn_subset` (Bourbaki窶展itt / Zorn's lemma from `Classical.choice`)
  - `RingData`, `ModData`, `LinMap`, `LinEquiv`, `Submodule`, `subMod`, `QuotMod`, `ProdMod`, `SES`, `SESIso`, `IsSplitSES`, `IsDirectSummand`
  - `ProperClass` (full Buchsbaum窶鉄klyarenko axioms), `allProperClass`, `projGenClass`, `injCogenClass`
  - `FinSupp`, `finSupp_isProjective`, `exists_projective_surj`, `RatQ`, `divisible_isInjectiveZ`, `CoindMod`, `coindMod_isInjective`, `exists_injective_embedding`
  - `ZLoc2`, `z2_factor_pow2`, `z2_not_two_divisible`, `QMod`, `P_Q`, `bounded_isPQSubmodule`, `divisibleZ2_isInjective`, `homog_bounded_extends`, `reduced_has_cyclic_summand`, `reduced_pDirectInjective_structure`

### Verified Main Theorems and Axiom Audit

| Theorem | Statement Summary | `#print axioms` |
|---|---|---|
| `RelativeDirectInjective.pDirectInjective_eq_C2_imp_pInjective_eq_injective` | $\mathcal{P}$-C2 = C2 $\implies$ every $\mathcal{P}$-injective is injective | `[propext, Classical.choice, Quot.sound]` |
| `RelativeDirectInjective.c2_reduction_iff_all` | With enough $\mathcal{P}$-injectives, $\mathcal{P}$-C2 = C2 $\iff \mathcal{P} = \mathrm{All}$ | `[propext, Classical.choice, Quot.sound]` |
| `RelativeDirectInjective.pDirectProjective_eq_D2_imp_pProjective_eq_projective` | $\mathcal{P}$-D2 = D2 $\implies$ every $\mathcal{P}$-projective is projective | `[propext, Classical.choice, Quot.sound]` |
| `RelativeDirectInjective.d2_reduction_iff_all` | With enough $\mathcal{P}$-projectives, $\mathcal{P}$-D2 = D2 $\iff \mathcal{P} = \mathrm{All}$ | `[propext, Classical.choice, Quot.sound]` |
| `RelativeDirectInjective.both_reduction_iff_all` | With enough $\mathcal{P}$-injectives or $\mathcal{P}$-projectives, ($\mathcal{P}$-C2 = C2 $\wedge$ $\mathcal{P}$-D2 = D2) $\iff \mathcal{P} = \mathrm{All}$ | `[propext, Classical.choice, Quot.sound]` |
| `RelativeDirectInjective.projGen_hasEnoughPProjectives` | Every projectively generated proper class has enough $\mathcal{P}$-projectives | `[propext, Classical.choice, Quot.sound]` |
| `RelativeDirectInjective.injCogen_hasEnoughPInjectives` | Every injectively cogenerated proper class has enough $\mathcal{P}$-injectives | `[propext, Classical.choice, Quot.sound]` |
| `RelativeDirectInjective.P_Q_ne_all` | $`\mathcal{P}_{\mathbb{Q}} \subsetneq \mathrm{All}`$ over $`\mathbb{Z}_{(2)}`$ | `[propext, Classical.choice, Quot.sound]` |
| `RelativeDirectInjective.P_Q_d2_fails` | $`\mathcal{P}_{\mathbb{Q}}`$-direct-projective does not reduce to D2 over $`\mathbb{Z}_{(2)}`$ | `[propext, Classical.choice, Quot.sound]` |
| `RelativeDirectInjective.P_Q_c2_holds` | Every $`\mathcal{P}_{\mathbb{Q}}`$-direct-injective $`\mathbb{Z}_{(2)}`$-module is C2 | `[propext, Classical.choice, Quot.sound]` |

## 4. Independent Python Verification

`verify_all.py` (Python 3 standard library only) executes live Lean 4 compilation, verifies `#print axioms` output and zero warnings/errors, independently tests $`\mathbb{Z}_{(2)}`$ 2-adic valuation factoring, finite $`\mathbb{Z}_{(2)}`$-module C2/D2 classification on homogeneous vs. inhomogeneous bounded 2-groups, and the bounded-submodule lift construction, and runs static hygiene and GFM math checks across all deliverables.
