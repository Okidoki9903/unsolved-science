# Technical Report — FORM-20122 (Nichita 2012, Section 4 Open Problem)

## 1. Problem Identification & Anti-Loophole Specification

- **Source paper**: Florin F. Nichita, "Introduction to the Yang-Baxter Equation with Open Problems", *Axioms*, Vol. 1, No. 1, pp. 33–37 (2012), DOI `10.3390/axioms1010033`.
- **Exact open problem (Section 4, p. 36)**:
  > *"the study of solutions derived from relations for other non-linear equations from Quantum Group Theory. For example, these equations might be: Pentagonal equation, Long equation, Frobenius-separability equation (see [4]) or Yang-Baxter systems (which were introduced in [20])."*
- **Construction (Formula (4), p. 34)**: Given a set $`A`$ and a binary relation $`R \subseteq A \times A`$, define $`S_R : A \times A \to A \times A`$ by
  $$S_R(u, v) = \begin{cases} (u, v) & \text{if } (u, v) \in R, \\ (v, u) & \text{if } (u, v) \notin R. \end{cases}$$
- **Spec-audit alignment (`FORM-20122-B1`, PR #1050)**: Rather than attacking the vague survey umbrella ("full classification of all YBE solutions") or relying on degenerate finite projections, we resolve the concrete, sharply posed Section 4 research problem in full generality for arbitrary sets $`A`$ (finite or infinite), covering all four explicitly named quantum-group equations in both standard and dual/braid/QYBE forms, and proving explicit non-triviality witnesses including a bijective involutive Yang-Baxter system.

## 2. Literature Verification (Through December 2026)

A systematic check was performed across:
1. All 36 citing works of Nichita (2012) indexed by OpenAlex (`W2073669412`).
2. arXiv, Zenodo, and journal databases for combinations of `"derived from relations"`, `"binary relation"`, `"Hobby"`, `"Nichita"`, `"pentagon equation"`, `"Long equation"`, `"Frobenius-separability equation"`, and `"Yang-Baxter systems"`.

While set-theoretic solutions of the Pentagon equation (Colazzo–Jespers–Kubat 2020; Catino–Mazzotta–Stefanelli 2020; Colazzo et al. 2024) and Frobenius-separability equation (Jespers et al. 2023) have been studied via semigroups and Kimura semigroups, no prior work through December 2026 characterizes relation-derived maps $`S_R`$ (Formula (4) of Nichita 2012) for the Pentagonal equation, Long equation, Frobenius-separability equation, or Yang-Baxter systems.

## 3. Complete Mathematical Characterization

Let $`\alpha`$ be an arbitrary type with decidable equality and decidable binary relations, and let $`T(u,v) = (v,u)`$ denote the twist map.

### Theorem 1 — Pentagonal Equation
For any binary relation $`R`$ on $`\alpha`$:
- Standard Pentagon $`S_{23} \circ S_{13} \circ S_{12} = S_{12} \circ S_{23}`$ holds for $`S_R`$ iff $`S_R = \mathrm{id}`$ (equivalently, $`\forall u \neq v,\; R(u,v)`$).
- Reversed Pentagon $`S_{12} \circ S_{13} \circ S_{23} = S_{23} \circ S_{12}`$ holds for $`S_R`$ iff $`S_R = \mathrm{id}`$.

*Proof idea*: If $`u \neq v`$ and $`\neg R(u,v)`$, evaluating the standard Pentagon equation on $`(u, v, v)`$ yields $`(v, v, u) = (v, u, v)`$, a contradiction; evaluating the reversed Pentagon equation on $`(u, u, v)`$ yields $`(v, u, u) = (u, v, u)`$, a contradiction.

### Theorem 2 — Long Equation
For any binary relation $`R`$ on $`\alpha`$:
- $`S_{12} \circ S_{23} = S_{23} \circ S_{12}`$ holds for $`S_R`$ iff $`S_R = \mathrm{id}`$.
- $`S_{12} \circ S_{13} = S_{13} \circ S_{12}`$ holds for $`S_R`$ iff $`S_R = \mathrm{id}`$.
- Hence the full Long equation holds for $`S_R`$ iff $`S_R = \mathrm{id}`$.

### Theorem 3 — Frobenius-Separability (FS) Equation
For any binary relation $`R`$ on $`\alpha`$:
- Standard FS $`S_{12} \circ S_{23} = S_{23} \circ S_{13} = S_{13} \circ S_{12}`$ holds for $`S_R`$ iff $`S_R = \mathrm{id}`$ or $`S_R = T`$.
- Dual FS $`S_{23} \circ S_{12} = S_{13} \circ S_{23} = S_{12} \circ S_{13}`$ holds for $`S_R`$ iff $`S_R = \mathrm{id}`$ or $`S_R = T`$.

*Proof idea*: A single off-diagonal non-edge $`\neg R(u,v)`$ ($`u \neq v`$) forces symmetry $`\neg R(v,u)`$ via $`(u,v,v)`$ (resp. $`(u,v,u)`$), and then spreads via $`(u,v,w)`$ to force $`\neg R(u,w)`$ and $`\neg R(v,w)`$ for every third element $`w`$, collapsing $`S_R`$ to $`T`$.

### Theorem 4 — Set-Theoretic Yang-Baxter Equation (Braid & QYBE)
For a reflexive relation $`R`$ on $`\alpha`$, $`S_R`$ satisfies the braid YBE iff `HobbyNichitaCond R` holds:
1. $`R \cup R^{\mathrm{op}}`$ is transitive (hence an equivalence relation), and
2. $`R^c`$ is transitive on each equivalence class of $`R \cup R^{\mathrm{op}}`$ (hence a strict partial order on each class).

Defining the reflexive twist-complement $`R^\star(u,v) \iff (u = v \lor \neg R(v,u))`$, we prove $`S_{R^\star} = S_R \circ T`$, giving the exact duality $`\mathrm{QYBE}(S_R) \iff \mathrm{BraidYBE}(S_{R^\star}) \iff \mathrm{HobbyNichitaCond}(R^\star)`$.

### Theorem 5 — Complete Classification of Relation-Derived Yang-Baxter Systems
For reflexive binary relations $`W, X`$ on $`\alpha`$, the coupled braid equation
$$W_{12} \circ X_{23} \circ X_{12} = X_{23} \circ X_{12} \circ W_{23}$$
holds for $`(S_W, S_X)`$ **if and only if** `WXCond W X` holds:
- **(Sub)** $`X \subseteq W`$;
- For all pairwise distinct $`a, b, c \in \alpha`$:
  - **(WX1)** $`X(a,b) \land W(b,c) \land \neg X(b,c) \implies W(a,c)`$;
  - **(WX2)** $`X(a,b) \land \neg W(b,c) \land W(a,c) \implies X(a,c) \land X(c,b)`$;
  - **(WX3)** $`X(a,c) \land \neg X(a,b) \implies (W(b,c) \iff W(b,a))`$;
  - **(WX4)** $`X(a,c) \land \neg X(a,b) \land \neg W(b,c) \implies \neg X(c,b)`$.

Via conjugation by the coordinate-reversal involution $`\rho(a,b,c) = (c,b,a)`$, we prove exact opposite-relation duality:
$$\mathrm{BraidXZ}(S_X, S_Z) \iff \mathrm{BraidWX}(S_{Z^{\mathrm{op}}}, S_{X^{\mathrm{op}}}) \iff \mathrm{WXCond}(Z^{\mathrm{op}}, X^{\mathrm{op}}).$$

Combining Theorems 4 and 5 gives the complete relational characterization of both braid-form (`braidYBSystem_iff`) and QYBE-form (`qYBSystem_iff`) relation-derived Yang-Baxter systems, together with the common-class decomposition corollary $`X \subseteq W \cap Z`$ (`ybSystem_subset_inter`).

### Non-Triviality Witnesses
Unlike Pentagon, Long, and FS (which collapse to $`\{\mathrm{id}\}`$ or $`\{\mathrm{id}, T\}`$), relation-derived Yang-Baxter systems are genuinely rich:
1. On `Fin 3`, there are 1,513 reflexive braid Yang-Baxter systems (29 YBE relations, 229 valid WX pairs, and 35 non-YBE relations $`X`$ participating in valid WXZ systems). We formalize an explicit witness (`witness3_is_braidYBSystem`, `witness3_X_not_YBE`, `witness3_pairwise_distinct`) with pairwise distinct maps where $`S_{R_X}`$ fails the YBE.
2. On `Fin 4`, we formalize an explicit **bijective, involutive** (symmetric-relation) braid Yang-Baxter system (`witness4_is_braidYBSystem`, `witness4_all_involutive`, `witness4_nontrivial_distinct`) where $`S_{R_W}, S_{R_X}, S_{R_Z}`$ are pairwise distinct and none equals $`\mathrm{id}`$ or $`T`$.

## 4. Lean 4 Formalization & Independent Verification Audit

- **Toolchain**: `leanprover/lean4:v4.36.0` (standalone `Init`-only, zero imports).
- **File**: `RelationQuantumEquations.lean` (compiled with 0 errors, 0 warnings).
- **Axiom audit (`#print axioms`)**: All 16 main theorems depend exclusively on subsets of `[propext, Classical.choice, Quot.sound]`; in particular `braidYBE_iff_hobbyNichita`, `braidWX_iff_wxCond`, `braidXZ_iff_braidWX_op`, `braidYBSystem_iff`, `ybSystem_subset_inter`, and all four witness theorems depend only on `[propext]`.
- **Independent Python verification (`verify_all.py`)**: Exhaustively checked all 16 relations on $`n=2`$ and all 512 relations on $`n=3`$ for Pentagon/Long/FS, all $`4^2 = 16`$ and $`64^2 = 4096`$ reflexive pairs for YBE/QYBE/WX/XZ, and the `Fin 4` involutive witness, plus static hygiene and Lean compilation checks. Result: `ALL CHECKS PASSED`.
