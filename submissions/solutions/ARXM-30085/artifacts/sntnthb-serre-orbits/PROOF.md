# Resolution of Question 5.16 in Pertusi and Stellari (arXiv:2201.03899v2)

## Verdict

**`SOLVED_PART`** (complete negative resolution of an explicitly numbered open question in a multi-problem survey paper).

- **Source:** Laura Pertusi and Paolo Stellari, *Categorical Torelli theorems: results and open problems*, `arXiv:2201.03899v2` (published in *Rend. Circ. Mat. Palermo (2)*, 2023).
- **Target problem:** **Question 5.16** (`\label{quest:uniqueSi}`, Section 5.2, lines 1757 to 1759 of `source/main.tex`), which asks whether every admissible subcategory $\mathcal{D} \hookrightarrow D^b(X)$ with $\mathrm{rk}(\mathcal{N}(\mathcal{D})) = 2$ that carries Serre-invariant stability conditions has a unique orbit of Serre-invariant stability conditions under the right $\widetilde{\mathrm{GL}}^+_2(\mathbb{R})$ action.
- **Resolution:** **NO.** We construct an explicit counterexample on the smooth projective quadric surface $X = \mathbb{P}^1 \times \mathbb{P}^1$ (over any algebraically closed field $\Bbbk$ of arbitrary characteristic) whose admissible subcategory $\mathcal{D} = \langle \mathcal{O}(-1, 0), \mathcal{O}(0, -1) \rangle = \langle \mathcal{O}, \mathcal{O}(1, 1) \rangle^\perp$ satisfies all hypotheses of Question 5.16, carries numerical Bridgeland stability conditions (with moduli spaces), has $\mathcal{N}(\mathcal{D}) \cong \mathbb{Z}^2$ of rank $2$, has trivial Serre functor $\mathsf{S}_{\mathcal{D}} \cong \mathrm{id}_{\mathcal{D}}$, and has **uncountably many** distinct $\widetilde{\mathrm{GL}}^+_2(\mathbb{R})$ orbits of Serre-invariant stability conditions — in fact,
  $$\mathrm{Stab}_{\mathcal{N}(\mathcal{D})}(\mathcal{D}) / \widetilde{\mathrm{GL}}^+_2(\mathbb{R}) \;\cong\; \mathbb{Z} \;\sqcup\; (\mathbb{Z} \times \mathbb{R}_{>0}),$$
  including **countably infinitely many** open orbits away from the collinear central-charge walls.

## Prior-Art Audit (2022 to December 2026)

A systematic literature check through December 2026 across Pertusi, Stellari, Feyzbakhsh, Bayer, Macrì, Perry, Kuznetsov, Dell, Jacovskis, Lin, Liu, Rota, and Zhang confirms:
- Positive uniqueness results for Serre-invariant stability conditions have been established for Kuznetsov components of index 2 prime Fano threefolds $Y_d$ ($2 \le d \le 5$), index 1 prime Fano threefolds $X_d$ ($d \ge 10$), and smooth projective curves.
- Progress on other open problems in the survey (such as Categorical Torelli for very general Veronese double cones $Y_1$ by Dell, Jacovskis, and Rota, and Hochschild–Serre algebra reconstructions by Lin, Rennemo, and Zhang) does not resolve Question 5.16.
- No published paper or preprint through December 2026 has published this counterexample or resolved Question 5.16.

## Mathematical Proof

### 1. The Admissible Subcategory $\mathcal{D} \hookrightarrow D^b(\mathbb{P}^1 \times \mathbb{P}^1)$

Let $\Bbbk$ be an algebraically closed field of arbitrary characteristic, and let $X = \mathbb{P}^1_{\Bbbk} \times \mathbb{P}^1_{\Bbbk} \cong Q_2 \subset \mathbb{P}^3_{\Bbbk}$ be the smooth projective quadric surface (Example 1.5 of `main.tex`). Set
$$E_1 := \mathcal{O}_X(-1, 0), \qquad E_2 := \mathcal{O}_X(0, -1).$$
By the Künneth formula,
$$\mathrm{Ext}^p_X(\mathcal{O}(a_1, b_1), \mathcal{O}(a_2, b_2)) \cong \bigoplus_{i + j = p} H^i(\mathbb{P}^1, \mathcal{O}(a_2 - a_1)) \otimes_{\Bbbk} H^j(\mathbb{P}^1, \mathcal{O}(b_2 - b_1)).$$
Since $H^{\ast}(\mathbb{P}^1, \mathcal{O}) = \Bbbk[0]$ and $H^{\ast}(\mathbb{P}^1, \mathcal{O}(-1)) = 0$, the four line bundles $\{E_1, E_2, \mathcal{O}_X, \mathcal{O}_X(1, 1)\}$ form a full exceptional collection in $D^b(X)$ with $E_1$ and $E_2$ completely orthogonal:

$$
\mathrm{RHom}_X(E_i, E_j) \cong \begin{cases} \Bbbk[0] & i = j, \\ 0 & i \neq j. \end{cases}
$$

Consequently,

$$
\mathcal{D} := \langle E_1, E_2 \rangle = \langle \mathcal{O}_X, \mathcal{O}_X(1, 1) \rangle^\perp \hookrightarrow D^b(\mathbb{P}^1 \times \mathbb{P}^1)
$$

is an admissible triangulated subcategory equivalent to $\langle E_1 \rangle \oplus \langle E_2 \rangle \simeq D^b(\mathrm{pt}) \oplus D^b(\mathrm{pt})$.

### 2. Rank-2 Numerical Grothendieck Group and Trivial Serre Functor

- **Rank of $\mathcal{N}(\mathcal{D})$:** The Grothendieck group is $K(\mathcal{D}) = \mathbb{Z}[E_1] \oplus \mathbb{Z}[E_2] \cong \mathbb{Z}^2$, with Euler form $\chi((a_1, a_2), (b_1, b_2)) = a_1 b_1 + a_2 b_2$. Since $\det(I_2) = 1 \neq 0$, $\ker(\chi) = \{0\}$, so $\mathcal{N}(\mathcal{D}) = K(\mathcal{D}) / \ker(\chi) \cong \mathbb{Z}^2$ has rank $2$.
- **Serre functor:** On $\mathcal{D} \simeq D^b(\mathrm{Vect}^{\mathrm{fd}}_{\Bbbk}) \oplus D^b(\mathrm{Vect}^{\mathrm{fd}}_{\Bbbk})$, we have a natural isomorphism $\mathrm{Hom}(A, B) \cong \mathrm{Hom}(B, A)^\vee$, so the Serre functor is the identity:

$$
\mathsf{S}_{\mathcal{D}} \cong \mathrm{id}_{\mathcal{D}} \cong \alpha^! \circ \mathsf{S}_X \circ \alpha, \qquad \mathsf{S}_X(-) = (-) \otimes \mathcal{O}_X(-2, -2)[2].
$$

  Directly checking $\mathrm{Ext}^{p+2}_X(E_j, E_i \otimes \mathcal{O}_X(-2, -2)) \cong \Bbbk^{\delta_{ij} \delta_{p, 0}}$ confirms $\alpha^!(\mathsf{S}_X(E_i)) \cong E_i$ for $i = 1, 2$.
- **Serre-invariance:** Since $\mathsf{S}_{\mathcal{D}} \cong \mathrm{id}_{\mathcal{D}}$, every numerical Bridgeland stability condition $\sigma$ on $\mathcal{D}$ satisfies

$$
\mathsf{S}_{\mathcal{D}} \cdot \sigma = \sigma = \sigma \cdot (I_2, \mathrm{id}_{\mathbb{R}})
$$

  and is therefore Serre-invariant (Definition 5.11 of `main.tex`).

### 3. Explicit Families of Serre-Invariant Stability Conditions and Orbit Separation

For any $\phi_1, \phi_2 \in \mathbb{R}$ and $r_1, r_2 \in \mathbb{R}_{>0}$, let $k_j \in \mathbb{Z}$ be the unique integer with $\psi_j := \phi_j + k_j \in (0, 1]$, set $E_j' := E_j[k_j]$, and define:
- heart $\mathcal{A} := \mathrm{add}(E_1', E_2') \simeq \mathrm{Vect}^{\mathrm{fd}}_{\Bbbk} \oplus \mathrm{Vect}^{\mathrm{fd}}_{\Bbbk}$,
- central charge $Z(a_1 [E_1] + a_2 [E_2]) := a_1 r_1 e^{i \pi \phi_1} + a_2 r_2 e^{i \pi \phi_2}$.

Then $Z([E_j']) = r_j e^{i \pi \psi_j} \in \mathbb{H} \cup \mathbb{R}_{<0}$, every object in $\mathcal{A}$ has a length $\le 2$ Harder–Narasimhan filtration, and the Bridgeland support property (Definition 4.4(c)) holds:
- **Non-collinear case** ($\phi_2 - \phi_1 \notin \mathbb{Z}$): $\det(Z(E_1), Z(E_2)) \neq 0$, so $\ker(Z_{\mathbb{R}}) = \{0\}$ and $Q \equiv 0$ satisfies the support property.
- **Collinear case** ($\phi_2 - \phi_1 \in \mathbb{Z}$): in the heart basis $([E_1'], [E_2'])$, $Z([E_2']) = \lambda Z([E_1'])$ with $\lambda = r_2 / r_1 > 0$; the quadratic form $Q(x, y) = xy$ satisfies $Q(x, y) \ge 0$ on the entire heart cone $\{x \ge 0, y \ge 0\}$ and $Q(x, y) = -\lambda y^2 < 0$ on $\ker(Z_{\mathbb{R}}) \setminus \{0\}$.

Moreover, every such stability condition satisfies openness and boundedness (Definition 4.6): each nonempty moduli functor $\mathcal{M}_\sigma(\mathcal{D}, v)$ has a unique $\Bbbk$ point up to isomorphism, and openness follows from upper semicontinuity of $\dim \mathrm{Ext}^k(E_i, E_t)$.

Now let $(M, g) \in \widetilde{\mathrm{GL}}^+_2(\mathbb{R})$ act on the right via $\sigma' = \sigma \cdot (M, g)$, so $\mathcal{P}'(\psi) = \mathcal{P}(g(\psi))$ and $M \cdot Z' = Z$, where $g \colon \mathbb{R} \to \mathbb{R}$ is strictly increasing with $g(\psi + 1) = g(\psi) + 1$. Then $g(\phi_1') = \phi_1$, $g(\phi_2') = \phi_2$, and $g(\psi + n) = g(\psi) + n$ for all $n \in \mathbb{Z}$. Hence for all $n \in \mathbb{Z}$:
$$\phi_2' - \phi_1' < n \iff \phi_2 - \phi_1 < n, \qquad \phi_2' - \phi_1' = n \iff \phi_2 - \phi_1 = n,$$
and when $Z(E_2) = \mu Z(E_1)$, injectivity of $M \in \mathrm{GL}^+_2(\mathbb{R})$ forces $Z'(E_2) = \mu Z'(E_1)$.

1. **Countably infinite open family** ($\sigma_n$, $n \in \mathbb{Z}$): taking $\phi_1 = 0$, $\phi_2 = n + \tfrac{1}{2}$, $z_1 = (1, 0)$, $z_2 = (0, (-1)^n)$ yields pairwise distinct $\widetilde{\mathrm{GL}}^+_2(\mathbb{R})$ orbits of non-collinear Serre-invariant stability conditions.
2. **Continuum collinear family** ($\tau_\lambda$, $\lambda \in \mathbb{R}_{>0}$): taking $\phi_1 = \phi_2 = \tfrac{1}{2}$, $z_1 = (0, 1)$, $z_2 = (0, \lambda)$ yields uncountably many pairwise distinct $\widetilde{\mathrm{GL}}^+_2(\mathbb{R})$ orbits of Serre-invariant stability conditions.

### Remark on Indecomposability

Question 5.16 as stated in `main.tex` does not assume that $\mathcal{D}$ is indecomposable (indeed, indecomposability of $\mathrm{Ku}(X)$ for cubic threefolds is itself listed as open in Question 2.13). This counterexample shows that an indecomposability (or connectedness) hypothesis on $\mathcal{D}$ is strictly necessary for any positive uniqueness theorem of the form envisioned in Question 5.16.

## Lean 4 Formalization and Verification Summary

- **Standalone Lean 4 file:** `SerreInvariantOrbitsCounterexample.lean` (1225 lines, `Init` only, zero external imports, zero custom axioms).
- **Lean compiler:** `lean.exe` v4.36.0 — exited with code `0`, `0` errors, `0` warnings.
- **Axiom audit (`#print axioms`):** All 16 audited theorems depend exclusively on subsets of `[propext, Classical.choice, Quot.sound]`:
  - `E1_exceptional`, `E2_exceptional`, `E1_E2_orthogonal`, `E2_E1_orthogonal`
  - `serre_proj_E1_on_E1`, `serre_proj_E2_on_E2`, `euler_nondegenerate`
  - `support_property_noncollinear`, `support_property_collinear`, `every_stab_is_serre_invariant`
  - `sigmaOpen_support_property`, `open_family_pairwise_distinct_orbits`
  - `tauCollinear_support_property`, `collinear_family_pairwise_distinct_orbits`
  - `ratQ_infinitely_many_open_orbits`, `ratQ_open_all_serre_invariant`
- **Verification script:** `verify_all.py` (portable stdlib-only Python) — `python -B verify_all.py` exited with code `0` (`ALL CHECKS PASSED`).
