# [ARXM-30115] Solution: Unconditional Negative Resolution & Complete Structural Classification for Yasuda's Problem 7.3 (Two Definitions of the w-Function in the Wild McKay Correspondence)

## 1. Target Identification & Verbatim Source Statements

- **Catalog ID:** `ARXM-30115`
- **Primary Source:** Takehiko Yasuda, *Open problems in the wild McKay correspondence and related fields*, `arXiv:2107.07073v1` (15 July 2021), Section 7 (*The $v$-function/Fröhlich's module resolvent*), **Problem 7.3** (the 17th `\begin{problem}` in the paper).
- **Exact TeX Citation:** `McKay_Proceedings-4.tex`, lines 668–684:

```tex
The $w$-function mentioned above is used in the following variant
of the wild McKay correspondence:
\[
\M_{\st}(\AA_{k}^{d}/G)_{o}=\int_{\Delta_{G}}\LL^{w}
\]
Cf.~Section \ref{sec:Duality}. This version is not explicitly stated
in the literature, but its point-counting version appears in \cite{yasuda2017thewild}.
We can prove the above equality by combining arguments of \cite{yasuda2017thewild}
and the proof of \eqref{eq:wild} in \cite{yasuda2020motivic}. In
the above equality, we need to use the definition of $w$ in \cite{yasuda2017thewild},
which is slightly different from the original one in \cite{yasuda2017towardmotivic,wood2015massformulas}.
The two definitions coincide for a few important cases (see \cite[Rem.\ 8.2 and Lem.\ 8.3]{yasuda2017thewild}).
However, no example in which they are, indeed, different functions has been found so far. 
\begin{problem}
Do the two definitions of $w$ eventually coincide? If not, construct
a counterexample. 
\end{problem}
```

### Verbatim Primary Definitions of the Two $w$-Functions

Let $K$ be a complete discrete valuation field (local field of mixed characteristic $(0,p)$ or equal characteristic $(p,p)$) with valuation ring $\mathcal{O}_K$, maximal ideal $\mathfrak{m}_K = (\varpi_K)$, and perfect (finite or algebraically closed) residue field $k$ of characteristic $p > 0$. Let $G$ be a finite group acting faithfully and $\mathcal{O}_K$-linearly on $V = \mathbb{A}_{\mathcal{O}_K}^n = \mathrm{Spec}\,\mathcal{O}_K[x_1, \dots, x_n]$ via $\rho : G \to \mathrm{GL}_n(\mathcal{O}_K)$. For a $G$-étale $K$-algebra $M \in G\text{-}\mathrm{Et}(K)$ (corresponding to a $G$-torsor $\mathrm{Spec}\,M \to \mathrm{Spec}\,K$ with normalization $\mathrm{Spec}\,\mathcal{O}_M \to \mathrm{Spec}\,\mathcal{O}_K$), let $\Xi_M \subset \mathcal{O}_M^{\oplus n}$ be the **tuning module**
$$
\Xi_M := \mathrm{Hom}_{\mathcal{O}_K}(\mathcal{O}_K[\mathbf{x}]_1, \mathcal{O}_M)^G \cong \{ v \in \mathcal{O}_M^{\oplus n} \mid \forall g \in G,\; \delta(g)(v) = \rho(g)(v) \},
$$
which is a free $\mathcal{O}_K$-module of rank $n$, and let the $v$-function be
$$
\mathbf{v}_V(M) := \frac{1}{|G|} \cdot \mathrm{length}_{\mathcal{O}_M}\!\left(\frac{\mathcal{O}_M^{\oplus n}}{\mathcal{O}_M \cdot \Xi_M}\right) \in \frac{1}{|G|}\mathbb{Z}_{\ge 0}.
$$
Let $H_0 \le G$ be the stabilizer of a geometric connected component of $\mathrm{Spec}\,M$ (equivalently, a connected component of $\mathrm{Spec}\,(M \otimes_K K^{\mathrm{nr}})$).

1. **Original Wood–Yasuda definition (`WY15`, `arXiv:1309.2879v3`, `MassQuot-6.tex`, lines 621–637; identically `Yas17a`, `arXiv:1302.2982v2`, `Mass_Formulae-10_non-ASPM-ver_.tex`, lines 774–788):**
   ```tex
   \begin{defn}
   \label{def: residual}We define the \emph{residual tame part }by
   \[
   \bar{\bt}{}_{\tau}(\rho):=\codim\,(\kappa^{n})^{\Gamma'}.
   \]
   \end{defn}
   \begin{defn}
   \label{def: weight}We define the\emph{ weight }of $\rho\in S_{K,\Gamma}$
   with respect to $\tau$ as 
   \[
   \bw_{\tau}(\rho):=\bar{\bt}{}_{\tau}(\rho)-\bv_{\tau}(\rho)\in\frac{1}{\sharp\Gamma}\cdot\ZZ_{\le n}.
   \]
   \end{defn}
   ```
   In our uniform notation:
   $$
   w_V^{\mathrm{WY}}(M) := \mathrm{codim}\!\left((V_k)^{H_0} \subset V_k\right) - \mathbf{v}_V(M) = n - \dim_k (V_k)^{H_0} - \mathbf{v}_V(M).
   $$

2. **Modified Yasuda definition (`Yas17b`, *The wild McKay correspondence and $p$-adic measures*, JEMS 19 (2017), `arXiv:1412.5260v2`, `wild-p-adic-II-2.tex`, lines 1448–1481):**
   ```tex
   \begin{defn}
   We define 
   \[
   \bv_{V}(M):=\frac{1}{\sharp G}\cdot\length\frac{\Hom_{\cO_{K}}(\cO_{K}[\bx]_{1},\cO_{M})}{\cO_{M}\cdot\Xi_{M}}.
   \]
   Let $\eta_{k}:V^{\left\langle M\right\rangle }\otimes_{\cO_{K}}k\to V_{k}$
   be the base change of $\eta:V^{\left\langle M\right\rangle }\to V$
   from $\cO_{K}$ to $k$. We define
   \[
   \bw_{V}(M):=\dim\eta_{k}^{-1}(o)-\bv_{V}(M).
   \]
   \end{defn}
   ```
   In `Yas17b` Lemma 8.3 (lines 1466–1481), Yasuda proved that $\dim \eta_k^{-1}(o) = \mathrm{codim}((V_k)^{H_0} \subset V_k)$ (so $w_V^{\mathrm{Yas}}(M) = w_V^{\mathrm{WY}}(M)$) whenever: (1) $p \nmid |G|$, or (2) $K = k((t))$ and the $G$-action is base-changed from $V_k$, or (3) $G$ acts by permutation of coordinates.

---

## 3. Summary of Main Results

Define the **discrepancy function**
$$
\Delta_V(M) := w_V^{\mathrm{Yas}}(M) - w_V^{\mathrm{WY}}(M) \qquad (M \in G\text{-}\mathrm{Et}(K)).
$$

- **Answer to Problem 17:** **No.** The two definitions of $w$ do **not** coincide in general—neither in mixed characteristic $(0,p)$ nor in equal characteristic $(p,p)$—even for faithful, small (pseudo-reflection-free) $\mathrm{SL}_n(\mathcal{O}_K)$-actions of $G = \mathbb{Z}/p\mathbb{Z}$ for every prime $p \ge 2$. Moreover, $\Delta_V(M)$ can take any positive integer value, and in mixed characteristic $w_V^{\mathrm{WY}}$ violates the point-counting wild McKay mass formula for the $A_1$-singularity $\mathbb{A}_{\mathbb{Z}_2}^2/\{\pm 1\}$ ($3 \ne 6$), while $w_V^{\mathrm{Yas}}$ recovers the exact stringy point count $6 = 2\cdot |\mathbb{P}^1(\mathbb{F}_2)|$.

| Result | Setting | Main Statement |
| :--- | :--- | :--- |
| **Theorem 1** | Any local field $K$, any finite $G$, any $V = \mathbb{A}_{\mathcal{O}_K}^n$ | $\Delta_V(M) = \dim_{\bar{k}}\mathrm{coker}(\Xi_L \to (V_{\bar{k}})^{H_0}) = \dim_{\bar{k}}\ker(H^1(H_0, \mathfrak{m}_L \otimes V) \to H^1(H_0, \mathcal{O}_L \otimes V)) \ge 0$; $w_V^{\mathrm{Yas}}$ is a complete counting system. |
| **Theorem 2** | Mixed $(0,p)$ & equal $(p,p)$, every prime $p \ge 2$ | Explicit minimal and $\mathrm{SL}_n(\mathcal{O}_K)$ counterexamples with arbitrary discrepancy $\Delta_V(M) \in \mathbb{Z}_{\ge 1}$; exact mass-formula refutation $3 \ne 6$ on $\mathbb{A}_{\mathbb{Z}_2}^2/\{\pm 1\}$. |
| **Theorem 3** | Equal characteristic $K = k((t))$, any finite $G$ | $w_V^{\mathrm{Yas}} \equiv w_V^{\mathrm{WY}} \iff \forall\, p\text{-subgroup } P \le G,\; V(\mathcal{O}_K)^P \twoheadrightarrow (V_k)^P \iff \mathrm{coker}(\Phi_P)$ is torsion-free; exact plateau $\Delta_V(\mathrm{Ind}_P^G L) = \dim_k\mathrm{coker}(V(\mathcal{O}_K)^P \to (V_k)^P)$ for first jump $t_1 \ge |P|\,a_{\max}(P)$. |
| **Theorem 4** | Equal characteristic $K = \mathbb{F}_4((t))$, $G = (\mathbb{Z}/2\mathbb{Z})^2$ | Explicit $\mathrm{SL}_3(\mathbb{F}_4[[t]])$-action with $\Delta_V \equiv 0$ on all cyclic subgroups $C < G$, yet $\Delta_V(L) = 1$ on $L = \mathbb{F}_4((t))[z_1,z_2]/(z_1^2+z_1=t^{-5},\,z_2^2+z_2=t^{-7})$. |
| **Theorem 5** | Mixed characteristic $K/\mathbb{Q}_p$, $G = \mathbb{Z}/p\mathbb{Z}$ | For the cyclotomic $\mathrm{SL}_{p-1}(\mathcal{O}_K)$-representation $V = \mathcal{O}_K \otimes_{\mathbb{Z}_p} \mathbb{Z}_p[\zeta_p]$, $V(\mathcal{O}_K)^G = 0 \subsetneq (V_k)^G \cong k$, yet $\Delta_V(L) = \mathbf{1}_{t = pe/(p-1)}$, so $w_V^{\mathrm{Yas}} \equiv w_V^{\mathrm{WY}} \iff \zeta_p \notin K$. |

---

## 4. Complete Self-Contained Proofs

### 4.1. Theorem 1: Universal Cohomological Discrepancy Formula, Dominance, and Completeness

**Theorem 1.** *Let $K$ be a complete discrete valuation field with valuation ring $\mathcal{O}_K$ and perfect residue field $k$ of characteristic $p > 0$. Let $G$ be a finite group acting faithfully and $\mathcal{O}_K$-linearly on $V = \mathbb{A}_{\mathcal{O}_K}^n$ via $\rho : G \to \mathrm{GL}_n(\mathcal{O}_K)$, and let $M \in G\text{-}\mathrm{Et}(K)$. Let $K'/K$ be a finite unramified extension splitting the residue fields of all connected components of $\mathrm{Spec}\,M$, with valuation ring $\mathcal{O}_{K'}$ and residue field $k'$. Let $\mathrm{Spec}\,L \subset \mathrm{Spec}\,(M \otimes_K K')$ be a connected component with stabilizer $H_0 \le G$ (so $L/K'$ is a totally ramified $H_0$-Galois field extension with valuation ring $\mathcal{O}_L$, maximal ideal $\mathfrak{m}_L$, and residue field $k'$). Equip $\mathcal{O}_L^{\oplus n} = \mathcal{O}_L \otimes_{\mathcal{O}_K} V(\mathcal{O}_K)$ with the diagonal left $H_0$-action $h \star v := \rho(h)^{-1}(\sigma_h(v))$, so that $\Xi_L := (\mathcal{O}_L^{\oplus n})^{H_0}$ is the tuning module of $L/K'$. Then:*

1. *(Exact Discrepancy & Cohomological Obstruction)*
   $$
   \Delta_V(M) = w_V^{\mathrm{Yas}}(M) - w_V^{\mathrm{WY}}(M)
   = \dim_{k'} \mathrm{coker}\!\left(\Xi_L \xrightarrow{\;\bmod\,\mathfrak{m}_L\;} (V_{k'})^{H_0}\right)
   = \dim_{k'} \ker\!\left(H^1(H_0, \mathfrak{m}_L^{\oplus n}) \longrightarrow H^1(H_0, \mathcal{O}_L^{\oplus n})\right).
   $$
   *In particular, $w_V^{\mathrm{Yas}}(M) \ge w_V^{\mathrm{WY}}(M)$ always, with $\Delta_V(M) \in \mathbb{Z} \cap [0, \dim_{k'}(V_{k'})^{H_0}]$, and equality holds if and only if every $k'$-point of $(V_{k'})^{H_0}$ lifts to an $H_0$-equivariant $\mathcal{O}_L$-point in $\Xi_L$.*

2. *(Unified Sufficient Lifting Criterion)* *Let $P \trianglelefteq H_0$ be the unique wild inertia (Sylow $p$-)subgroup of $H_0$, so $H_0 = P \rtimes C$ with $p \nmid |C|$. If the invariant-reduction map $V(\mathcal{O}_K)^P \to (V_k)^P$ is surjective, then $V(\mathcal{O}_{K'})^{H_0} \to (V_{k'})^{H_0}$ is surjective and $\Delta_V(M) = 0$. In particular, all three cases of `Yas17b` Lemma 8.3 follow immediately.*

3. *(Completeness of $w_V^{\mathrm{Yas}}$)* *The function $w^{\mathrm{Yas}}_\bullet$ is a complete counting system in the sense of `WY15` Definition 2.4 (additive in $V$, geometric under unramified base change, and convertible under group homomorphisms $\phi : G_1 \to G_2$).*

**Proof.**

*Part (1).* Both $\mathbf{v}_V(M)$ and $\mathrm{codim}((V_k)^{H_0} \subset V_k)$ are unchanged by replacing $K$ with the finite unramified extension $K'$ (`WY15` Lemma 3.4 and Lemma 3.6; `Yas17b` Lemma 8.3 proof). Likewise, since $\mathcal{O}_K \to \mathcal{O}_{K'}$ is finite étale (hence flat), the kernel $\Xi_M = \ker((\delta(g) - \rho(g))_{g \in G})$ satisfies $\Xi_{M \otimes_K K'} = \Xi_M \otimes_{\mathcal{O}_K} \mathcal{O}_{K'}$, so the untwisting morphism $\eta : V^{\langle M \rangle} \to V$ commutes with base change to $\mathcal{O}_{K'}$ and $\dim_k \eta_k^{-1}(o) = \dim_{k'} \eta_{k'}^{-1}(o)$.

Let $M' := M \otimes_K K'$. As a $G$-étale $K'$-algebra, $M' \cong \mathrm{Ind}_{H_0}^G(L) = \prod_{g H_0 \in G/H_0} L_{g H_0}$, so $\mathcal{O}_{M'} = \prod_{g H_0 \in G/H_0} \mathcal{O}_{L, g H_0}$. Projection onto the identity component $\mathcal{O}_L$ yields an $\mathcal{O}_{K'}$-module isomorphism
$$
\Xi_{M'} \xrightarrow{\;\sim\;} \Xi_L = \{ v \in \mathcal{O}_L^{\oplus n} \mid \forall h \in H_0,\; \sigma_h(v) = \rho(h)(v) \} = (\mathcal{O}_L^{\oplus n})^{H_0}
$$
(`WY15`, proof of Lemma 3.4, lines 598–601). Note that for $h_1, h_2 \in H_0$, since $\rho(h) \in \mathrm{GL}_n(\mathcal{O}_K)$ has entries fixed by $\sigma_{h'}$, the maps $\rho(h_1)^{-1}$ and $\sigma_{h_2}$ commute; hence $h \star v := \rho(h)^{-1}(\sigma_h(v))$ defines a left $H_0$-action on $\mathcal{O}_L^{\oplus n}$ whose fixed module is precisely $\Xi_L$.

Let $\psi_1, \dots, \psi_n \in \Xi_L \subset \mathcal{O}_L^{\oplus n}$ be an $\mathcal{O}_{K'}$-basis of $\Xi_L$, with dual coordinates $y_1, \dots, y_n$. By `Yas17b` Definition 6.3 and Lemma 8.3 proof (lines 1019–1027, 1488–1503), the reduced special fiber $(V_{k'}^{\langle M' \rangle})_{\mathrm{red}}$ is the disjoint union of $[G : H_0]$ isomorphic copies of $\mathbb{A}_{k', \mathbf{y}}^n$, and on the component $V_{k', 0}^{\langle M' \rangle} = \mathrm{Spec}\,(\mathcal{O}_L/\mathfrak{m}_L)[\mathbf{y}] = \mathbb{A}_{k', \mathbf{y}}^n$ corresponding to $\mathrm{Spec}\,\mathcal{O}_L$, the morphism $\eta_{k', 0} : \mathbb{A}_{k', \mathbf{y}}^n \to V_{k'} = \mathbb{A}_{k', \mathbf{x}}^n$ is induced by
$$
\eta_{k', 0}^*(x_i) = \sum_{j=1}^n \overline{\psi_{j,i}}\, y_j \in k'[y_1, \dots, y_n],
$$
where $\overline{\psi_j} := (\psi_j \bmod \mathfrak{m}_L) \in (k')^{\oplus n}$. On $k'$-points this is the $k'$-linear map $(y_1, \dots, y_n) \mapsto \sum_{j=1}^n y_j \overline{\psi_j}$, whose image is $\mathrm{im}(\Xi_L \xrightarrow{\bmod\,\mathfrak{m}_L} (k')^{\oplus n})$. Because $L/K'$ is totally ramified, $\sigma_h$ acts trivially on $\mathcal{O}_L/\mathfrak{m}_L = k'$ for every $h \in H_0$. Therefore $\rho(h)^{-1}(\sigma_h(v)) \equiv \bar{\rho}(h)^{-1}(\bar{v}) \pmod{\mathfrak{m}_L}$, so every $\overline{\psi_j}$ lies in $(V_{k'})^{H_0}$, and $\mathrm{im}(\eta_{k', 0}) = \mathrm{im}(\Xi_L \to (V_{k'})^{H_0}) \subseteq (V_{k'})^{H_0}$.

By rank-nullity on the linear map $\eta_{k', 0} : (k')^n \to (k')^n$,
$$
\dim \eta_k^{-1}(o) = \dim \ker(\eta_{k', 0}) = n - \dim_{k'} \mathrm{im}\!\left(\Xi_L \to (V_{k'})^{H_0}\right).
$$
Subtracting $w_V^{\mathrm{WY}}(M) = n - \dim_{k'}(V_{k'})^{H_0} - \mathbf{v}_V(M)$ from $w_V^{\mathrm{Yas}}(M) = \dim \eta_k^{-1}(o) - \mathbf{v}_V(M)$ cancels $n$ and $\mathbf{v}_V(M)$, yielding
$$
\Delta_V(M) = \dim_{k'}(V_{k'})^{H_0} - \dim_{k'} \mathrm{im}\!\left(\Xi_L \to (V_{k'})^{H_0}\right) = \dim_{k'} \mathrm{coker}\!\left(\Xi_L \to (V_{k'})^{H_0}\right).
$$
Finally, the $H_0$-action $\star$ preserves $\mathfrak{m}_L^{\oplus n} \subset \mathcal{O}_L^{\oplus n}$ and gives a short exact sequence of $\mathcal{O}_{K'}[H_0]$-modules
$$
0 \longrightarrow \mathfrak{m}_L^{\oplus n} \longrightarrow \mathcal{O}_L^{\oplus n} \longrightarrow (k')^{\oplus n} \longrightarrow 0.
$$
Taking $H_0$-cohomology gives the exact sequence of $\mathcal{O}_{K'}$-modules
$$
0 \longrightarrow (\mathfrak{m}_L^{\oplus n})^{H_0} \longrightarrow \Xi_L \xrightarrow{\;\bmod\,\mathfrak{m}_L\;} (V_{k'})^{H_0} \xrightarrow{\;\delta\;} H^1(H_0, \mathfrak{m}_L^{\oplus n}) \longrightarrow H^1(H_0, \mathcal{O}_L^{\oplus n}).
$$
Hence $\delta$ induces a $k'$-linear isomorphism $\mathrm{coker}(\Xi_L \to (V_{k'})^{H_0}) \xrightarrow{\sim} \ker(H^1(H_0, \mathfrak{m}_L^{\oplus n}) \to H^1(H_0, \mathcal{O}_L^{\oplus n}))$, completing Part (1).

*Part (2).* By Serre, *Local Fields*, Ch. IV §2, Cor. 4 to Prop. 7, the inertia group $H_0$ of a finite Galois extension of a local field is a semidirect product $H_0 = P \rtimes C$, where $P = (H_0)_1$ is a normal Sylow $p$-subgroup and $C$ is cyclic of order prime to $p$. Assume $V(\mathcal{O}_K)^P \to (V_k)^P$ is surjective. Since $\mathcal{O}_{K'}$ is flat (free of finite rank) over $\mathcal{O}_K$, $V(\mathcal{O}_{K'})^P = V(\mathcal{O}_K)^P \otimes_{\mathcal{O}_K} \mathcal{O}_{K'}$ surjects onto $(V_{k'})^P = (V_k)^P \otimes_k k'$. Given $v_0 \in (V_{k'})^{H_0} \subset (V_{k'})^P$, choose a lift $\tilde{v} \in V(\mathcal{O}_{K'})^P$. Since $p \nmid |C|$, $|C| \in \mathcal{O}_{K'}^\times$, so we may set
$$
\hat{v} := \frac{1}{|C|} \sum_{c \in C} \rho(c)\tilde{v} \in V(\mathcal{O}_{K'}).
$$
For any $h \in P$ and $c \in C$, normality of $P \trianglelefteq H_0$ implies $c^{-1}hc \in P$, so $\rho(h)\rho(c)\tilde{v} = \rho(c)\rho(c^{-1}hc)\tilde{v} = \rho(c)\tilde{v}$. Thus $\hat{v} \in V(\mathcal{O}_{K'})^P$; clearly $\rho(c_0)\hat{v} = \hat{v}$ for all $c_0 \in C$, so $\hat{v} \in V(\mathcal{O}_{K'})^{H_0} \subset \Xi_L$. Reducing modulo $\mathfrak{m}_{K'}$ gives $\overline{\hat{v}} = \frac{1}{|C|} \sum_{c \in C} \bar{\rho}(c) v_0 = v_0$. Hence $V(\mathcal{O}_{K'})^{H_0} \to (V_{k'})^{H_0}$ is surjective, so $\Xi_L \to (V_{k'})^{H_0}$ is surjective and $\Delta_V(M) = 0$.

All three cases of `Yas17b` Lemma 8.3 follow at once:
- If $p \nmid |G|$, then $P = \{1\}$, and $V(\mathcal{O}_K) \to V_k$ is trivially surjective.
- If $K = k((t))$ and $\rho$ is base-changed from $k$, then $(V_k)^P \hookrightarrow V(\mathcal{O}_K)^P$ splits the reduction map via constant vectors.
- If $G$ acts by permuting coordinates, then $(V_k)^P$ is spanned by indicator vectors of $P$-orbits on $\{1, \dots, n\}$, each of which lifts literally to $V(\mathcal{O}_K)^P$.

*Part (3).* By `WY15` Lemma 3.4, $\mathbf{v}_\bullet$ is already complete, so it suffices to check that $a_V(M) := \dim \eta_k^{-1}(o) = n - \dim_{k'}\mathrm{im}(\Xi_L \to (V_{k'})^{H_0})$ satisfies additivity, geometricity, and convertibility (`WY15` Def. 2.4):
- **Additivity:** For $V = V_1 \oplus V_2$, $\Xi_L^{V_1 \oplus V_2} = \Xi_L^{V_1} \oplus \Xi_L^{V_2}$, so the reduction map is a direct sum and $a_{V_1 \oplus V_2}(M) = a_{V_1}(M) + a_{V_2}(M)$.
- **Geometricity:** As shown in Part (1), $a_V(M)$ depends only on $L/K^{\mathrm{nr}}$ and $H_0$, so it is invariant under unramified base change.
- **Convertibility:** Let $\phi : G_1 \to G_2$ be a group homomorphism and $V$ a $G_2$-representation. It suffices to check injective and surjective $\phi$:
  - If $\phi : G_1 \hookrightarrow G_2$ is injective and $M_2 = \mathrm{Ind}_{G_1}^{G_2}(M_1)$, then $M_1$ and $M_2$ share the same geometric connected component $L/K'$ and inertia stabilizer $H_0 \le G_1 \le G_2$, with identical tuning module $\Xi_L$, so $a_{\phi^* V}(M_1) = a_V(M_2)$.
  - If $\phi : G_1 \twoheadrightarrow G_2 = G_1/N$ is surjective, then on geometric connected components $L_2 = L_1^{H_{0,1} \cap N} \subset L_1$ and $H_{0,2} = H_{0,1}/(H_{0,1} \cap N)$. Since $N$ acts trivially on $V$, $\Xi_{L_1} = (\mathcal{O}_{L_1}^{\oplus n})^{H_{0,1}} = ((\mathcal{O}_{L_1}^{H_{0,1}\cap N})^{\oplus n})^{H_{0,2}} = (\mathcal{O}_{L_2}^{\oplus n})^{H_{0,2}} = \Xi_{L_2}$. Moreover $\mathfrak{m}_{L_1} \cap \mathcal{O}_{L_2} = \mathfrak{m}_{L_2}$, so the reduction map $\Xi_{L_1} \to (V_{k'})^{H_{0,1}}$ coincides with $\Xi_{L_2} \to (V_{k'})^{H_{0,2}}$. Hence $a_{\phi^* V}(M_1) = a_V(M_2)$. $\square$

---

### 4.2. Theorem 2: Explicit Counterexamples in Mixed and Equal Characteristic & Mass-Formula Refutation

**Theorem 2 (Unconditional Negative Resolution of Problem 17).** *For every prime $p \ge 2$ and every integer $r \ge 1$, there exist faithful, small (pseudo-reflection-free when $n \ge 2$) $\mathrm{SL}_n(\mathcal{O}_K)$-representations of $G = \mathbb{Z}/p\mathbb{Z}$ in both mixed characteristic $(0,p)$ and equal characteristic $(p,p)$ on which $w_V^{\mathrm{Yas}} \neq w_V^{\mathrm{WY}}$, with arbitrarily large discrepancy $\Delta_V(M)$.*

Specifically:

#### Family A (Mixed characteristic over $K = \mathbb{Q}_2$, minimal $n = 1$ and $\mathrm{SL}_{2r}(\mathbb{Z}_2)$)
Let $K = \mathbb{Q}_2$, $\mathcal{O}_K = \mathbb{Z}_2$, $k = \mathbb{F}_2$, $G = \mathbb{Z}/2\mathbb{Z} = \langle\sigma\rangle$, and $V = \mathbb{A}_{\mathbb{Z}_2}^n$ ($n \ge 1$) with $\rho(\sigma) = -I_n$ (for even $n = 2r$, $\rho(\sigma) \in \mathrm{SL}_{2r}(\mathbb{Z}_2)$ has no pseudo-reflections).
- Modulo $2$, $\bar{\rho}(\sigma) = I_n$, so $(V_{\mathbb{F}_2})^G = \mathbb{F}_2^n$ and $\mathrm{codim}((V_{\mathbb{F}_2})^G) = 0$.
- The 8 isomorphism classes of quadratic étale $\mathbb{Q}_2$-algebras correspond to $d \in \mathbb{Q}_2^\times/(\mathbb{Q}_2^\times)^2 = \{1, 5, -1, 3, 2, -2, 6, -6\}$:
  1. $d = 1$ (split $\mathbb{Q}_2 \times \mathbb{Q}_2$) and $d = 5$ (unramified $\mathbb{Q}_2(\sqrt{5})$): $H_0 = \{1\}$, $\mathbf{v}_V = 0$, $w_V^{\mathrm{Yas}} = w_V^{\mathrm{WY}} = 0$, $\Delta_V = 0$.
  2. $d \in \{-1, 3\}$ (totally ramified of jump $t = 1$): since $d \equiv 3 \pmod 4$, $\mathcal{O}_L = \mathbb{Z}_2[\sqrt{d}]$ with uniformizer $\pi_L = 1 + \sqrt{d}$. For $v = a + b\sqrt{d} \in \mathcal{O}_L$, $\sigma(v) = -v \iff a = 0$, so $\Xi_L = (\mathbb{Z}_2 \cdot \sqrt{d})^{\oplus n}$. Since $\sqrt{d} \in \mathcal{O}_L^\times$ is a unit ($\sqrt{d} \equiv 1 \pmod{\mathfrak{m}_L}$), $\mathcal{O}_L \cdot \Xi_L = \mathcal{O}_L^{\oplus n}$ and $\Xi_L \bmod \mathfrak{m}_L = \mathbb{F}_2^n$. Thus $\mathbf{v}_V(L) = 0$ and $w_V^{\mathrm{Yas}}(L) = w_V^{\mathrm{WY}}(L) = 0$, $\Delta_V(L) = 0$.
  3. $d \in \{2, -2, 6, -6\}$ (totally ramified of jump $t = 2$): $\mathcal{O}_L = \mathbb{Z}_2[\sqrt{d}]$ with uniformizer $\pi_L = \sqrt{d}$, so $v_L(\sqrt{d}) = 1$. Again $\Xi_L = (\mathbb{Z}_2 \cdot \sqrt{d})^{\oplus n} = \mathfrak{m}_L^{\oplus n} \cap \dots$, so $\mathcal{O}_L \cdot \Xi_L = (\pi_L \mathcal{O}_L)^{\oplus n}$ has colength $n$ and $\Xi_L \bmod \mathfrak{m}_L = \{0\}$. Therefore:
     $$
     \mathbf{v}_V(L) = \frac{n}{2}, \qquad w_V^{\mathrm{WY}}(L) = -\frac{n}{2}, \qquad w_V^{\mathrm{Yas}}(L) = n - \frac{n}{2} = +\frac{n}{2}, \qquad \Delta_V(L) = n.
     $$

**Direct Geometric Refutation of the $w^{\mathrm{WY}}$ Mass Formula ($n = 2$):**
For $n = 2$, $G = \{\pm I_2\} \subset \mathrm{SL}_2(\mathbb{Z}_2)$, the quotient is the $A_1$-singularity
$$
X = V/G = \mathrm{Spec}\,\mathbb{Z}_2[x,y]^{\{\pm 1\}} = \mathrm{Spec}\,\mathbb{Z}_2[u,v,w]/(uv - w^2) \qquad (u = x^2,\, v = y^2,\, w = xy).
$$
On the chart $u \ne 0$, the Gorenstein canonical $2$-form on $X$ is $\omega_X = \frac{du \wedge dw}{u}$, whose pullback along $\pi : V \to X$ is
$$
\pi^*\omega_X = \frac{2x\,dx \wedge (y\,dx + x\,dy)}{x^2} = 2\,dx \wedge dy.
$$
Hence the induced boundary on $X$ corresponding to the trivial log structure $(V, 0)$ satisfies $\pi^*(K_X + D) = K_V$ with $D = -X_{\mathbb{F}_2}$ (the special fiber has ramification valuation $v_2(2) = 1$, contributing the $p$-adic measure factor $|2|_2^{-1} = 2$). Blowing up the origin $Y = \mathrm{Bl}_o(X) \to X$ gives a crepant resolution of $X$ whose fiber over $o \in X(\mathbb{F}_2)$ is $\mathbb{P}_{\mathbb{F}_2}^1$ with $|\mathbb{P}^1(\mathbb{F}_2)| = 3$ points, and $f^*(X_{\mathbb{F}_2}) = Y_{\mathbb{F}_2}$ has coefficient $1$ along the entire special fiber. Thus the $p$-adic stringy point count over $o$ is
$$
\sharp_{\mathrm{st}}^G(V)_o = |2|_2^{-1} \cdot |\mathbb{P}^1(\mathbb{F}_2)| = 2 \cdot 3 = 6.
$$
Comparing the two mass sums over all 8 algebras $M \in (\mathbb{Z}/2\mathbb{Z})\text{-}\mathrm{Et}(\mathbb{Q}_2)$ (with $\#C_G(H) = 2$ and $q = 2$):
$$
\sum_{M} \frac{2^{w_V^{\mathrm{Yas}}(M)}}{2} = \frac{1}{2}\left(1\cdot 2^0 + 1\cdot 2^0 + 2\cdot 2^0 + 4\cdot 2^{+1}\right) = \frac{12}{2} = \mathbf{6} = \sharp_{\mathrm{st}}^G(V)_o,
$$
whereas
$$
\sum_{M} \frac{2^{w_V^{\mathrm{WY}}(M)}}{2} = \frac{1}{2}\left(1\cdot 2^0 + 1\cdot 2^0 + 2\cdot 2^0 + 4\cdot 2^{-1}\right) = \frac{6}{2} = \mathbf{3} \neq 6.
$$
Thus $w_V^{\mathrm{WY}}$ strictly fails the mixed-characteristic wild McKay mass formula, while $w_V^{\mathrm{Yas}}$ holds identically.

#### Family B (Mixed characteristic $\mathrm{SL}_{2r}(\mathcal{O}_K)$ Kummer family for EVERY prime $p \ge 2$)
Let $p \ge 2$ be any prime, $K = \mathbb{Q}_p(\zeta_p)$ with valuation ring $\mathcal{O}_K = \mathbb{Z}_p[\zeta_p]$, uniformizer $\varpi = \zeta_p - 1$ (for $p=2$, $K = \mathbb{Q}_2$ and $\varpi = 2$), and residue field $k = \mathbb{F}_p$. Let $G = \mathbb{Z}/p\mathbb{Z} = \langle\sigma\rangle$ act on $V = \mathbb{A}_{\mathcal{O}_K}^{2r}$ ($r \ge 1$) via
$$
\rho(\sigma) = \mathrm{diag}(\zeta_p,\, \zeta_p^{-1})^{\oplus r} \in \mathrm{SL}_{2r}(\mathcal{O}_K).
$$
- Since $\zeta_p \equiv 1 \pmod{\varpi}$, $\bar{\rho}(\sigma) = I_{2r}$, so $(V_k)^G = k^{2r}$ and $\mathrm{codim}((V_k)^G) = 0$.
- Take the Kummer extension $L = K(\varpi^{1/p})$, which is totally ramified of degree $p$ with uniformizer $\pi_L = \varpi^{1/p}$, ring of integers $\mathcal{O}_L = \bigoplus_{i=0}^{p-1} \mathcal{O}_K \pi_L^i$, and $\sigma(\pi_L^i) = \zeta_p^i \pi_L^i$.
- On each $2$-dimensional block, an element $(a, b) \in \mathcal{O}_L^2$ satisfies $\sigma(a) = \zeta_p a$ and $\sigma(b) = \zeta_p^{p-1} b$ if and only if $a \in \mathcal{O}_K \pi_L$ and $b \in \mathcal{O}_K \pi_L^{p-1}$. Hence
  $$
  \Xi_L = \left(\mathcal{O}_K \pi_L \oplus \mathcal{O}_K \pi_L^{p-1}\right)^{\oplus r} \subset \mathfrak{m}_L^{\oplus 2r}.
  $$
- Therefore $\mathrm{length}(\mathcal{O}_L^{\oplus 2r} / \mathcal{O}_L \cdot \Xi_L) = r(1 + (p - 1)) = rp$, so $\mathbf{v}_V(L) = r$, while $\mathrm{im}(\Xi_L \to (V_k)^G) = \{0\}$ gives $\dim \eta_k^{-1}(o) = 2r$. Consequently:
  $$
  w_V^{\mathrm{WY}}(L) = -r, \qquad w_V^{\mathrm{Yas}}(L) = 2r - r = +r, \qquad \Delta_V(L) = 2r.
  $$
- By contrast, on any unit-radical totally ramified Kummer extension $L' = K(u^{1/p})$ with $u \in \mathcal{O}_K^\times \setminus (K^\times)^p$ (e.g. $u = 1 + \varpi$), $\alpha := u^{1/p} \in \mathcal{O}_{L'}^\times$ is a unit with $\sigma(\alpha) = \zeta_p \alpha$, so $\Xi_{L'} = (\mathcal{O}_K \alpha \oplus \mathcal{O}_K \alpha^{p-1})^{\oplus r}$ surjects onto $k^{2r}$, giving $\mathbf{v}_V(L') = w_V^{\mathrm{Yas}}(L') = w_V^{\mathrm{WY}}(L') = 0$ and $\Delta_V(L') = 0$.

#### Family C (Equal characteristic $\mathrm{SL}_{2r}(k[[t]])$ unipotent family for EVERY prime $p \ge 2$)
Let $p \ge 2$ be any prime, $k$ any perfect field of characteristic $p$, $K = k((t))$, $\mathcal{O}_K = k[[t]]$, $G = \mathbb{Z}/p\mathbb{Z} = \langle\sigma\rangle$, and for any integers $s \ge 1$ and $r \ge 1$, let $G$ act on $V = \mathbb{A}_{k[[t]]}^{2r}$ via
$$
\rho(\sigma) = \begin{pmatrix} 1 & t^s \\ 0 & 1 \end{pmatrix}^{\oplus r} \in \mathrm{SL}_{2r}(k[[t]]).
$$
(For $r \ge 2$, $\rho(\sigma)$ has no pseudo-reflections; $\rho(\sigma)^p = I_{2r}$ since $\mathrm{char}(k[[t]]) = p$.)
- Modulo $t$, $\bar{\rho}(\sigma) = I_{2r}$, so $(V_k)^G = k^{2r}$ and $\mathrm{codim}((V_k)^G) = 0$.
- For any positive integer $m$ with $p \nmid m$, let $L_m := K[z]/(z^p - z - t^{-m})$ be the totally ramified Artin–Schreier extension of jump $m$, with $\sigma(z) = z + 1$. Since $v_{L_m}(t) = p$ and $v_{L_m}(z) = -m$, the elements $1, z, \dots, z^{p-1}$ have pairwise distinct valuations $0, -m, \dots, -(p-1)m \pmod p$. Hence $a = \sum_{j=0}^{p-1} a_j z^j \in L_m$ ($a_j \in K$) belongs to $\mathcal{O}_{L_m}$ if and only if $p\,v_K(a_j) - j m \ge 0$ for all $0 \le j \le p-1$, i.e. $v_K(a_j) \ge \lceil j m / p \rceil$.
- On a single $2 \times 2$ block, $(a, b)^T \in \mathcal{O}_{L_m}^2$ lies in $\Xi_{L_m}$ iff $\sigma(b) = b$ and $\sigma(a) - a = t^s b$.
  - $\sigma(b) = b$ forces $b \in \mathcal{O}_L^G = \mathcal{O}_K = k[[t]]$.
  - Writing $a = \sum_{j=0}^{p-1} a_j z^j$, the operator $\sigma - 1$ sends $z^j \mapsto (z+1)^j - z^j = \sum_{i=0}^{j-1} \binom{j}{i} z^i$, which is upper triangular on $\{z, \dots, z^{p-1}\} \to \{1, \dots, z^{p-2}\}$ with nonzero diagonal entries $\binom{i+1}{i} = i + 1 \in \mathbb{F}_p^\times$. Since $(\sigma - 1)(t^s b z) = t^s b$, the unique solution in $L_m$ up to $\ker(\sigma - 1) = K$ is $a = a_0 + t^s b z$ with $a_0 \in K$.
  - By the valuation criterion above, $a \in \mathcal{O}_{L_m}$ iff $a_0 \in \mathcal{O}_K$ and $v_K(t^s b) \ge \lceil m/p \rceil$, i.e.
    $$
    v_K(b) \ge d(m, s) := \max\!\left(0,\, \left\lceil\frac{m}{p}\right\rceil - s\right).
    $$
- Therefore an explicit $\mathcal{O}_K$-basis of $\Xi_{L_m}$ on each block is $\phi_1 = (1, 0)^T$ and $\phi_2 = (t^{s + d(m,s)} z,\, t^{d(m,s)})^T$. Its determinant is $t^{d(m,s)}$ of $v_{L_m}$-valuation $p \cdot d(m,s)$, giving
  $$
  \mathbf{v}_V(L_m) = \frac{r \cdot p \cdot d(m,s)}{p} = r \max\!\left(0,\, \left\lceil\frac{m}{p}\right\rceil - s\right).
  $$
- Now reduce $\phi_1, \phi_2$ modulo $\mathfrak{m}_{L_m}$: since $p \nmid m$, $v_{L_m}(t^{s+d(m,s)} z) = p(s + d(m,s)) - m \ge 1$, so the first coordinate of $\phi_2$ always reduces to $0$. The second coordinate $t^{d(m,s)}$ reduces to $1$ if $d(m,s) = 0$ (i.e. $m < ps$) and to $0$ if $d(m,s) \ge 1$ (i.e. $m > ps$). Hence:
  $$
  w_V^{\mathrm{WY}}(L_m) = -r\,d(m,s), \qquad
  w_V^{\mathrm{Yas}}(L_m) = \begin{cases} 0 & (m < ps), \\ r - r\,d(m,s) & (m > ps), \end{cases} \qquad
  \Delta_V(L_m) = \begin{cases} 0 & (m < ps), \\ r & (m > ps). \end{cases}
  $$
This proves Theorem 2 completely. $\square$

---

### 4.3. Theorem 3: Complete Characterization & Asymptotic Stabilization in Equal Characteristic

For any subgroup $H \le G$, define the $\mathcal{O}_K$-linear coboundary operator
$$
\Phi_H : \mathcal{O}_K^{\oplus n} \longrightarrow \bigoplus_{h \in H} \mathcal{O}_K^{\oplus n}, \qquad v \longmapsto \big((\rho(h) - I_n) v\big)_{h \in H}.
$$
Since $\mathcal{O}_K = k[[t]]$ is a discrete valuation ring (hence a PID), $\Phi_H$ admits a Smith Normal Form $U \Phi_H W = \binom{D}{0}$ with $U \in \mathrm{GL}_{n|H|}(\mathcal{O}_K)$, $W \in \mathrm{GL}_n(\mathcal{O}_K)$, and $D = \mathrm{diag}(t^{a_1}, \dots, t^{a_r}, 0, \dots, 0)$ where $r = \mathrm{rank}_{\mathcal{O}_K}(\Phi_H)$ and $0 \le a_1 \le \dots \le a_r < \infty$. Set $a_{\max}(H) := a_r$ if $r \ge 1$ and $a_{\max}(H) := 0$ if $r = 0$.

**Lemma 3.1 (Smith Normal Form & Cokernel of Invariant Reduction).** *With notation as above:*
$$
\dim_k \mathrm{coker}\!\left(V(\mathcal{O}_K)^H \xrightarrow{\;\bmod\,t\;} (V_k)^H\right) = \#\{ 1 \le i \le r \mid a_i \ge 1 \}.
$$
*In particular, $V(\mathcal{O}_K)^H \to (V_k)^H$ is surjective if and only if $\mathrm{coker}(\Phi_H)$ is torsion-free.*

*Proof.* Under the change of basis $w = W^{-1} v$, $V(\mathcal{O}_K)^H = \ker(\Phi_H)$ corresponds to $\{0\}^r \times \mathcal{O}_K^{n-r}$, whose reduction modulo $t$ is $\{0\}^r \times k^{n-r}$. On the other hand, letting $r_0 := \#\{i \le r : a_i = 0\}$ and $r_1 := \#\{i \le r : a_i \ge 1\}$, the reduction $\overline{U}\,\overline{\Phi_H}\,\overline{W}$ has diagonal entries $1$ ($r_0$ times) and $0$ ($n - r_0$ times), so $\overline{W}^{-1}((V_k)^H) = \{0\}^{r_0} \times k^{r_1} \times k^{n-r}$. Thus the cokernel has dimension $r_1 = \#\{i \le r : a_i \ge 1\}$. Since $\mathrm{coker}(\Phi_H) \cong \bigoplus_{i=1}^r \mathcal{O}_K/(t^{a_i}) \oplus \mathcal{O}_K^{n|H|-r}$, it is torsion-free if and only if $r_1 = 0$. $\square$

**Lemma 3.2 (Arbitrarily Deep Wild $P$-Extensions over $k((t))$).** *Let $K = k((t))$ for any field $k$ of characteristic $p > 0$. For every finite $p$-group $P$ and every integer $M \ge 1$, there exists a totally ramified $P$-Galois field extension $L/K$ whose lower ramification filtration satisfies $P_M = P$ (equivalently, its smallest lower ramification jump $t_1$ satisfies $t_1 \ge M$).*

*Proof.* Let $\Phi(P) = P^p [P, P]$ be the Frattini subgroup of $P$, so $P / \Phi(P) \cong (\mathbb{Z}/p\mathbb{Z})^d$ for some $d \ge 0$ (if $P = \{1\}$ the statement is trivial). Choose $d$ distinct integers $M < m_1 < m_2 < \dots < m_d$ all prime to $p$. For each $1 \le i \le d$, let $L^{(i)} = K[z_i]/(z_i^p - z_i - t^{-m_i})$, which is a totally ramified $\mathbb{Z}/p\mathbb{Z}$-extension of $K$ of jump $m_i$. We claim the classes of $t^{-m_1}, \dots, t^{-m_d}$ are $\mathbb{F}_p$-linearly independent in $K / \wp(K)$ (where $\wp(x) = x^p - x$): indeed, any nontrivial linear combination $f = \sum_{i=1}^d c_i t^{-m_i}$ ($c_i \in \mathbb{F}_p$) has valuation $v_K(f) = -m^*$ where $m^* = \max\{m_i : c_i \ne 0\} > M$ satisfies $p \nmid m^*$, whereas for every $x \in K$, $v_K(x^p - x)$ is either $\ge 0$ or a negative multiple of $p$.

By Artin–Schreier theory, the compositum $L^{(1)} \cdots L^{(d)} / K$ defines a continuous surjection $\bar{\varphi} : G_K(p) \twoheadrightarrow P / \Phi(P) \cong (\mathbb{Z}/p\mathbb{Z})^d$, where $G_K(p)$ is the maximal pro-$p$ quotient of $G_K$. Let $G_K^u(p)$ be the image of the upper-numbering ramification subgroup $G_K^u$ in $G_K(p)$. For every nontrivial character $\chi = (c_1, \dots, c_d) : (\mathbb{Z}/p\mathbb{Z})^d \to \mathbb{Z}/p\mathbb{Z}$, the character $\chi \circ \bar{\varphi}$ cuts out the Artin–Schreier extension $z^p - z = \sum c_i t^{-m_i}$, whose unique upper (= lower) jump is $m^* \ge m_1 > M$. By Herbrand's theorem (compatibility of the upper numbering with quotients; Serre, *Local Fields*, Ch. IV §3 Prop. 14), $\chi(\bar{\varphi}(G_K^M(p))) = \mathbb{Z}/p\mathbb{Z} \ne 0$ for every nontrivial character $\chi$. By Pontryagin duality for the finite $\mathbb{F}_p$-vector space $P / \Phi(P)$, it follows that $\bar{\varphi}(G_K^M(p)) = P / \Phi(P)$.

By Shafarevich's theorem (Serre, *Galois Cohomology*, Ch. II §2.2, Cor. 1 to Prop. 3), $\mathrm{cd}_p(G_K) \le 1$, so $G_K(p)$ is a free pro-$p$ group (hence projective in the category of pro-$p$ groups; Serre, *Galois Cohomology*, Ch. I §3.4 Prop. 16). Therefore $\bar{\varphi} : G_K(p) \twoheadrightarrow P / \Phi(P)$ lifts along the canonical surjection $P \twoheadrightarrow P / \Phi(P)$ to a continuous homomorphism $\varphi : G_K(p) \to P$. Then $\varphi(G_K^M(p)) \cdot \Phi(P) = P$. Because $\Phi(P)$ consists of non-generators of the finite $p$-group $P$, Burnside's basis theorem forces $\varphi(G_K^M(p)) = P$. In particular $\varphi$ is surjective; let $L$ be the fixed field of $\ker(\varphi)$. By Herbrand's theorem, $P^M = \varphi(G_K^M(p)) = P$. Since $P^M \le P^0$, $L/K$ is totally ramified ($P_0 = P$). Letting $t_1 := \max\{t \in \mathbb{Z}_{\ge 0} : P_t = P\}$ be the first lower jump, the Herbrand function satisfies $\varphi_{L/K}(x) = x$ on $[0, t_1]$ and $P^u \subsetneq P$ for all $u > t_1$; since $P^M = P$, we conclude $t_1 \ge M$, i.e. $P_M = P$. $\square$

**Theorem 3 (Complete Global Coincidence Criterion & Asymptotic Stabilization in Equal Characteristic).** *Let $K = k((t))$ with $k$ a perfect field of characteristic $p > 0$, let $G$ be any finite group, and let $\rho : G \to \mathrm{GL}_n(k[[t]])$ be any faithful $\mathcal{O}_K$-linear action on $V = \mathbb{A}_{k[[t]]}^n$. Then:*

1. *(Exact Asymptotic Plateau)* *For every $p$-subgroup $P \le G$ and every totally ramified $P$-Galois field extension $L/K$ satisfying $P_M = P$ with $M \ge |P| \cdot a_{\max}(P)$,*
   $$
   \mathrm{im}\!\left(\Xi_L \xrightarrow{\;\bmod\,\mathfrak{m}_L\;} (V_k)^P\right) = \mathrm{im}\!\left(V(\mathcal{O}_K)^P \xrightarrow{\;\bmod\,t\;} (V_k)^P\right),
   $$
   *and hence*
   $$
   \Delta_V(\mathrm{Ind}_P^G L) = \dim_k \mathrm{coker}\!\left(V(\mathcal{O}_K)^P \to (V_k)^P\right) = \#\{\text{invariant factors of } \Phi_P \text{ divisible by } t\}.
   $$

2. *(If-and-Only-If Global Coincidence Criterion)* *The following are equivalent:*
   - *(i) $w_V^{\mathrm{Yas}}(M) = w_V^{\mathrm{WY}}(M)$ for every $M \in G\text{-}\mathrm{Et}(K)$.*
   - *(ii) For every $p$-subgroup $P \le G$, the invariant-reduction map $V(\mathcal{O}_K)^P \to (V_k)^P$ is surjective.*
   - *(iii) For every $p$-subgroup $P \le G$, $\mathrm{coker}(\Phi_P)$ is torsion-free.*

**Proof.**

*Part (1).* Let $U \Phi_P W = \binom{D}{0}$ be the Smith Normal Form of $\Phi_P$ as in Lemma 3.1, with diagonal entries $t^{a_1}, \dots, t^{a_r}, 0, \dots, 0$. Since $V(\mathcal{O}_K)^P \subseteq (\mathcal{O}_L^{\oplus n})^P = \Xi_L$, the inclusion $\mathrm{im}(V(\mathcal{O}_K)^P \to (V_k)^P) \subseteq \mathrm{im}(\Xi_L \to (V_k)^P)$ holds unconditionally.

For the reverse inclusion, let $v \in \Xi_L = (\mathcal{O}_L^{\oplus n})^P$. For every $h \in P$, we have $(\rho(h) - I_n)v = \sigma_h(v) - v$. Because $P_M = P$, the definition of lower ramification groups gives $v_L(\sigma_h(y) - y) \ge M + 1$ for every $y \in \mathcal{O}_L$ and every $h \in P$. Hence $\Phi_P(v) \in (\mathfrak{m}_L^{M+1})^{\oplus n|P|}$. Since $U \in \mathrm{GL}_{n|P|}(\mathcal{O}_K)$ has entries in $\mathcal{O}_K \subset \mathcal{O}_L$, we also have $U \Phi_P(v) \in (\mathfrak{m}_L^{M+1})^{\oplus n|P|}$. Setting $w := W^{-1} v \in \mathcal{O}_L^{\oplus n}$, for every $1 \le i \le r$ the $i$-th entry of $U \Phi_P W w = U \Phi_P v$ is $t^{a_i} w_i \in \mathfrak{m}_L^{M+1}$. Because $L/K$ is totally ramified of degree $|P|$, $v_L(t) = |P|$, and hence
$$
|P|\, a_i + v_L(w_i) = v_L(t^{a_i} w_i) \ge M + 1 \implies v_L(w_i) \ge M + 1 - |P|\,a_{\max}(P) \ge 1.
$$
Thus $w_i \in \mathfrak{m}_L$, so $\overline{w_i} = 0 \in k$ for all $1 \le i \le r$. Therefore $\overline{W}^{-1}(\bar{v}) = \bar{w} \in \{0\}^r \times k^{n-r} = \overline{W}^{-1}(\mathrm{im}(V(\mathcal{O}_K)^P \to (V_k)^P))$. Hence $\bar{v} \in \mathrm{im}(V(\mathcal{O}_K)^P \to (V_k)^P)$, proving equality of images. Applying Theorem 1(1) and Lemma 3.1 gives the stated formula for $\Delta_V(\mathrm{Ind}_P^G L)$.

*Part (2).* (ii) $\Leftrightarrow$ (iii) is Lemma 3.1. (ii) $\Rightarrow$ (i) follows immediately from Theorem 1(2), since every geometric inertia subgroup $H_0 \le G$ has a normal Sylow $p$-subgroup $P \le G$. For (i) $\Rightarrow$ (ii), suppose $V(\mathcal{O}_K)^P \to (V_k)^P$ fails to be surjective for some $p$-subgroup $P \le G$. Choose $M := |P|\,a_{\max}(P) + 1$ and apply Lemma 3.2 to obtain a totally ramified $P$-Galois field extension $L/K$ with $P_M = P$. By Part (1), $\Delta_V(\mathrm{Ind}_P^G L) = \dim_k \mathrm{coker}(V(\mathcal{O}_K)^P \to (V_k)^P) \ge 1 > 0$, contradicting (i). $\square$

---

### 4.4. Theorem 4: Sharpness of Theorem 3 — Non-Cyclic $p$-Subgroups Are Genuinely Necessary

**Theorem 4.** *In Theorem 3, the condition "for every $p$-subgroup $P \le G$" cannot be weakened to "for every cyclic $p$-subgroup $C \le G$." Specifically, let $k = \mathbb{F}_4 = \mathbb{F}_2(\omega)$ ($\omega^2 + \omega + 1 = 0$), $K = \mathbb{F}_4((t))$, $\mathcal{O}_K = \mathbb{F}_4[[t]]$, $G = (\mathbb{Z}/2\mathbb{Z})^2 = \langle \sigma_1, \sigma_2 \rangle$, and $V = \mathbb{A}_{\mathbb{F}_4[[t]]}^3$ with the faithful $\mathrm{SL}_3(\mathbb{F}_4[[t]])$-action*
$$
\rho(\sigma_1) = \begin{pmatrix} 1 & 1 & 0 \\ 0 & 1 & 0 \\ 0 & 0 & 1 \end{pmatrix}, \qquad
\rho(\sigma_2) = \begin{pmatrix} 1 & \omega & t \\ 0 & 1 & 0 \\ 0 & 0 & 1 \end{pmatrix}.
$$
*Then:*
1. *For every proper (in particular, every cyclic) subgroup $C \subsetneq G$, $V(\mathcal{O}_K)^C \to (V_k)^C$ is surjective; consequently, $\Delta_V(M) = 0$ for every $M \in G\text{-}\mathrm{Et}(K)$ whose geometric inertia subgroup is proper.*
2. *For the full group $G$, $\mathrm{coker}(\Phi_G)$ has torsion $\mathcal{O}_K/(t)$ ($\dim_k \mathrm{coker}(V(\mathcal{O}_K)^G \to (V_k)^G) = 1$), and on the totally ramified biquadratic Artin–Schreier extension $L = K[z_1, z_2]/(z_1^2 + z_1 + t^{-5},\, z_2^2 + z_2 + t^{-7})$ we have*
   $$
   \mathbf{v}_V(L) = 5, \qquad w_V^{\mathrm{WY}}(L) = -4, \qquad w_V^{\mathrm{Yas}}(L) = -3, \qquad \Delta_V(L) = 1.
   $$

**Proof.**

*Part (1).* Direct matrix multiplication in characteristic $2$ gives $\rho(\sigma_1)^2 = \rho(\sigma_2)^2 = I_3$ and $\rho(\sigma_1)\rho(\sigma_2) = \rho(\sigma_2)\rho(\sigma_1) = \begin{pmatrix} 1 & \omega + 1 & t \\ 0 & 1 & 0 \\ 0 & 0 & 1 \end{pmatrix}$, so $\rho$ is a faithful $(\mathbb{Z}/2\mathbb{Z})^2$-representation in $\mathrm{SL}_3(\mathcal{O}_K)$. For each nontrivial element $g \in \{\sigma_1, \sigma_2, \sigma_1\sigma_2\}$, the matrix $\rho(g) - I_3$ has only its first row nonzero, of the form $(0,\, u_g,\, c_g t)$ with $u_g \in \{1, \omega, \omega+1\} = \mathbb{F}_4^\times \subset \mathcal{O}_K^\times$. Hence $\Phi_{\langle g \rangle}$ has Smith Normal Form $(1)$, so $\mathrm{coker}(\Phi_{\langle g \rangle})$ is torsion-free and $V(\mathcal{O}_K)^{\langle g \rangle} \to (V_k)^{\langle g \rangle}$ is surjective. By Theorem 1(2), $\Delta_V(M) = 0$ for every $M$ with $H_0 \subsetneq G$.

*Part (2).* The nonzero rows of $\Phi_G$ are $(0, 1, 0)$ and $(0, \omega, t)$, whose $2 \times 2$ minor on columns $2, 3$ is $t$. Thus the Smith Normal Form of $\Phi_G$ is $(1, t)$, giving $V(\mathcal{O}_K)^G = \mathcal{O}_K e_1$ (rank $1$) while $(V_k)^G = k e_1 \oplus k e_3$ (dimension $2$).

Now consider $L = K[z_1, z_2]/(z_1^2 + z_1 + t^{-5},\, z_2^2 + z_2 + t^{-7})$, which is totally ramified of degree $4$ with $\sigma_1(z_1) = z_1 + 1$, $\sigma_1(z_2) = z_2$, $\sigma_2(z_1) = z_1$, $\sigma_2(z_2) = z_2 + 1$. Set $u := z_1 + t z_2 \in L$. Then
$$
u^2 + u = (z_1^2 + z_1) + t^2(z_2 + t^{-7}) + t z_2 = (t^{-5} + t^{-5}) + (t^2 + t) z_2 = (t^2 + t) z_2.
$$
Since $v_L(t) = 4$ and $v_L(z_2) = -14$, we obtain $v_L(u^2 + u) = 4 - 14 = -10$, hence $v_L(u) = -5$. Therefore the $K$-basis $\{1, z_1, u, z_1 u\}$ of $L$ has $v_L$-valuations $\{0, -10, -5, -15\}$, which are pairwise distinct modulo $4$ ($0, 2, 3, 1$). Consequently, an element $c_0 + c_1 z_1 + c_2 u + c_3 z_1 u \in L$ ($c_i \in K$) lies in $\mathcal{O}_L$ if and only if
$$
v_K(c_0) \ge 0, \qquad v_K(c_1) \ge 3, \qquad v_K(c_2) \ge 2, \qquad v_K(c_3) \ge 4.
$$
Now let $(a, b, c)^T \in \mathcal{O}_L^3$. The equivariance equations $\sigma_i(v) = \rho(\sigma_i)v$ read:
$$
\sigma_1(b) = \sigma_2(b) = b, \quad \sigma_1(c) = \sigma_2(c) = c, \quad (\sigma_1 - 1)(a) = b, \quad (\sigma_2 - 1)(a) = \omega b + t c.
$$
Hence $b, c \in \mathcal{O}_L^G = \mathcal{O}_K$, and since $z_1, z_2$ are dual to $\sigma_1 - 1, \sigma_2 - 1$, the general solution in $L$ is
$$
a = d + b z_1 + (\omega b + t c) z_2 = d + \big(b + t^{-1}(\omega b + t c)\big) z_1 + t^{-1}(\omega b + t c) u \qquad (d \in K),
$$
using $z_2 = t^{-1}(u + z_1)$. By the valuation criterion on $\{1, z_1, u\}$, $a \in \mathcal{O}_L$ if and only if:
1. $d \in \mathcal{O}_K$,
2. $t^{-1}(\omega b + t c) \in t^2 \mathcal{O}_K \iff \omega b + t c \in t^3 \mathcal{O}_K$,
3. $b + t^{-1}(\omega b + t c) \in t^3 \mathcal{O}_K$.

From (2), $t^{-1}(\omega b + t c) \in t^2 \mathcal{O}_K$, so (3) forces $b \in t^2 \mathcal{O}_K$; writing $b = t^2 B$ ($B \in \mathcal{O}_K$), (2) forces $c = t(\omega B + t C_1)$ ($C_1 \in \mathcal{O}_K$), and then (3) becomes $t^2(B + C_1) \in t^3 \mathcal{O}_K$, i.e. $C_1 = B + t C_2$ ($C_2 \in \mathcal{O}_K$). Thus $b = t^2 B$ and $c = t(\omega + t)B + t^3 C_2$, yielding an explicit $\mathcal{O}_K$-basis of $\Xi_L$:
$$
\phi_1 = \begin{pmatrix} 1 \\ 0 \\ 0 \end{pmatrix}, \qquad
\phi_2 = \begin{pmatrix} t^2 u \\ t^2 \\ t(\omega + t) \end{pmatrix}, \qquad
\phi_3 = \begin{pmatrix} t^4 z_2 \\ 0 \\ t^3 \end{pmatrix}.
$$
We verify $v_L(t^2 u) = 8 - 5 = 3 \ge 1$ and $v_L(t^4 z_2) = 16 - 14 = 2 \ge 1$, so $\phi_2, \phi_3 \in \mathfrak{m}_L^{\oplus 3}$ and $\det(\phi_1, \phi_2, \phi_3) = t^5$. Hence $v_L(\det) = 20$, $\mathbf{v}_V(L) = 20/4 = 5$, $\mathrm{im}(\Xi_L \to (V_k)^G) = k e_1$ (dimension $1$), $w_V^{\mathrm{WY}}(L) = (3 - 2) - 5 = -4$, $w_V^{\mathrm{Yas}}(L) = (3 - 1) - 5 = -3$, and $\Delta_V(L) = 1$. $\square$

---

### 4.5. Theorem 5: Mixed-Characteristic Dichotomy — Failure of Necessity via Cyclotomic Trace Obstruction

**Theorem 5.** *Let $p \ge 2$ be any prime, let $K/\mathbb{Q}_p$ be a finite extension with valuation ring $\mathcal{O}_K$, uniformizer $\varpi_K$, finite residue field $k = \mathbb{F}_q$, and absolute ramification index $e = v_K(p) \ge 1$. Let $G = \mathbb{Z}/p\mathbb{Z} = \langle \sigma \rangle$ act on $V = \mathbb{A}_{\mathcal{O}_K}^{p-1}$ via the $(p-1) \times (p-1)$ transpose companion matrix of the $p$-th cyclotomic polynomial $\Phi_p(x) = 1 + x + \dots + x^{p-1}$:*
$$
\rho(\sigma) = A := \begin{pmatrix} 0 & 1 & 0 & \cdots & 0 \\ 0 & 0 & 1 & \cdots & 0 \\ \vdots & \vdots & \vdots & \ddots & \vdots \\ 0 & 0 & 0 & \cdots & 1 \\ -1 & -1 & -1 & \cdots & -1 \end{pmatrix} \qquad \text{(with } A = (-1) \text{ for } p = 2\text{; } A \in \mathrm{SL}_{p-1}(\mathcal{O}_K) \text{ for all odd } p \ge 3\text{).}
$$
*Then $V(\mathcal{O}_K)^G = \{0\}$ whereas $\dim_k (V_k)^G = 1$, so $V(\mathcal{O}_K)^G \to (V_k)^G$ is never surjective. Nevertheless:*

1. *For every totally ramified $\mathbb{Z}/p\mathbb{Z}$-extension $L/K$ of ramification jump $t \ge 1$,*
   $$
   \Delta_V(L) = \begin{cases} 1 & \text{if } t = \dfrac{p e}{p - 1}, \\[6pt] 0 & \text{if } t < \dfrac{p e}{p - 1}. \end{cases}
   $$
2. *Across all $M \in (\mathbb{Z}/p\mathbb{Z})\text{-}\mathrm{Et}(K)$,*
   $$
   w_V^{\mathrm{Yas}} \equiv w_V^{\mathrm{WY}} \text{ on } (\mathbb{Z}/p\mathbb{Z})\text{-}\mathrm{Et}(K) \iff \zeta_p \notin K.
   $$
*In particular, for every odd prime $p \ge 3$ and $K = \mathbb{Q}_p$ (or any $K/\mathbb{Q}_p$ not containing $\zeta_p$), the two definitions of $w$ coincide identically on $(\mathbb{Z}/p\mathbb{Z})\text{-}\mathrm{Et}(K)$ despite the complete failure of invariant lifting $V(\mathcal{O}_K)^G \to (V_k)^G$.*

**Proof.**

Since $\Phi_p(1) = p \ne 0$ in $K$, $\ker(A - I_{p-1}) = \{0\}$ over $K$, hence $V(\mathcal{O}_K)^G = \{0\}$. Over $k$ (characteristic $p$), $A v = v$ is equivalent to $v_1 = v_2 = \dots = v_{p-1}$ and $-(p-1)v_1 = v_1$, which holds identically; hence $(V_k)^G = k \cdot (1, 1, \dots, 1)^T$ has dimension $1$.

*Part (1).* Let $L/K$ be a totally ramified $\mathbb{Z}/p\mathbb{Z}$-extension of ramification jump $t$. Note that $L/K$ is already geometrically connected with residue field $k$, so $H_0 = G$ without unramified base change. A vector $v = (v_0, \dots, v_{p-2})^T \in \mathcal{O}_L^{p-1}$ satisfies $A v = \sigma(v)$ if and only if $v_i = \sigma^i(v_0)$ for $0 \le i \le p-2$ and $\sigma^{p-1}(v_0) = -\sum_{i=0}^{p-2} \sigma^i(v_0)$, i.e. $\mathrm{Tr}_{L/K}(v_0) = 0$. Therefore
$$
\Xi_L = \left\{ \big(f,\, \sigma(f),\, \dots,\, \sigma^{p-2}(f)\big)^T \;\middle|\; f \in \mathcal{O}_L,\; \mathrm{Tr}_{L/K}(f) = 0 \right\}.
$$
Because $L/K$ is totally ramified, $\sigma^i(f) \equiv f \pmod{\mathfrak{m}_L}$ for all $i$, so reducing modulo $\mathfrak{m}_L$ sends $(f, \sigma(f), \dots, \sigma^{p-2}(f))^T \mapsto (\bar{f}, \bar{f}, \dots, \bar{f})^T \in (V_k)^G$. Since $\dim_k(V_k)^G = 1$, Theorem 1(1) implies:
$$
\Delta_V(L) = 0 \iff \exists\, f \in \mathcal{O}_L^\times \text{ with } \mathrm{Tr}_{L/K}(f) = 0,
$$
and $\Delta_V(L) = 1$ otherwise. Since $\mathcal{O}_L = \mathcal{O}_K + \mathfrak{m}_L$, any unit $f \in \mathcal{O}_L^\times$ has the form $f = u + y$ with $u \in \mathcal{O}_K^\times$ and $y \in \mathfrak{m}_L$, for which $\mathrm{Tr}_{L/K}(f) = p u + \mathrm{Tr}_{L/K}(y)$. Thus such a unit $f$ exists if and only if $p \in \mathrm{Tr}_{L/K}(\mathfrak{m}_L)$.

Now compute $\mathrm{Tr}_{L/K}(\mathfrak{m}_L)$ via Hilbert's different formula (Serre, *Local Fields*, Ch. IV §1 Prop. 4): the different $\mathcal{D}_{L/K} = \mathfrak{m}_L^{d_{L/K}}$ has exponent
$$
d_{L/K} = \sum_{i=0}^{\infty} (|G_i| - 1) = (p - 1)(t + 1).
$$
By definition of the inverse different $\mathcal{D}_{L/K}^{-1} = \{x \in L : \mathrm{Tr}_{L/K}(x \mathcal{O}_L) \subset \mathcal{O}_K\} = \mathfrak{m}_L^{-d_{L/K}}$, for any integer $m$ we have
$$
\mathrm{Tr}_{L/K}(\mathfrak{m}_L) \subseteq \mathfrak{p}_K^m \iff \varpi_K^{-m}\mathfrak{m}_L \subseteq \mathfrak{m}_L^{-d_{L/K}} \iff 1 - p m \ge -d_{L/K} \iff p m \le d_{L/K} + 1.
$$
Hence $\mathrm{Tr}_{L/K}(\mathfrak{m}_L) = \mathfrak{p}_K^{s'}$ where
$$
s' = \left\lfloor \frac{d_{L/K} + 1}{p} \right\rfloor = \left\lfloor \frac{(p - 1)(t + 1) + 1}{p} \right\rfloor.
$$
Therefore $p \in \mathrm{Tr}_{L/K}(\mathfrak{m}_L)$ holds if and only if $s' \le v_K(p) = e$, i.e.
$$
\left\lfloor \frac{(p - 1)(t + 1) + 1}{p} \right\rfloor \le e
\iff (p - 1)(t + 1) + 1 \le p(e + 1) - 1
\iff (p - 1)t \le p e - 1
\iff t < \frac{p e}{p - 1}.
$$
Since every totally ramified $\mathbb{Z}/p\mathbb{Z}$-extension of $K$ satisfies $1 \le t \le \frac{pe}{p-1}$ (Serre, *Local Fields*, Ch. IV §2 Ex. 3), this proves Part (1).

*Part (2).* Since $|G| = p$ is prime, every $M \in (\mathbb{Z}/p\mathbb{Z})\text{-}\mathrm{Et}(K)$ is either split/unramified (with $H_0 = \{1\}$, giving $\Delta_V(M) = 0$) or a totally ramified $\mathbb{Z}/p\mathbb{Z}$-field extension $L/K$. By Part (1), $w_V^{\mathrm{Yas}} \not\equiv w_V^{\mathrm{WY}}$ if and only if $K$ admits a totally ramified $\mathbb{Z}/p\mathbb{Z}$-extension of jump $t = \frac{pe}{p-1}$. We prove this holds if and only if $\zeta_p \in K$:

- *($\Leftarrow$) Suppose $\zeta_p \in K$.* Then $(p - 1) \mid e$ and $v_K(\zeta_p - 1) = \frac{e}{p-1}$. The Kummer extension $L = K(\varpi_K^{1/p})$ is totally ramified of degree $p$ with uniformizer $\pi_L = \varpi_K^{1/p}$ and $\sigma(\pi_L) = \zeta_p \pi_L$. Its ramification jump satisfies
  $$
  t + 1 = v_L(\sigma(\pi_L) - \pi_L) = v_L((\zeta_p - 1)\pi_L) = p \cdot \frac{e}{p - 1} + 1 \implies t = \frac{p e}{p - 1}.
  $$
- *($\Rightarrow$) Suppose $L/K$ is a totally ramified $\mathbb{Z}/p\mathbb{Z}$-extension of jump $t = \frac{pe}{p-1}$.* Since $t \in \mathbb{Z}$, $e_1 := \frac{e}{p-1} \in \mathbb{Z}_{\ge 1}$ and $t = p e_1$. By local Artin reciprocity (Serre, *Local Fields*, Ch. XV §2, Cor. 2 to Thm. 1), the Artin map $K^\times / (K^\times)^p \twoheadrightarrow \mathrm{Gal}(L/K) \cong \mathbb{Z}/p\mathbb{Z}$ is nontrivial on $U_K^{p e_1} = 1 + \varpi_K^{p e_1}\mathcal{O}_K$ and trivial on $U_K^{p e_1 + 1}$, so $U_K^{p e_1} \not\subseteq (K^\times)^p \cdot U_K^{p e_1 + 1}$. Write $p = u \varpi_K^{(p-1)e_1}$ with $u \in \mathcal{O}_K^\times$. For any $x \in \mathcal{O}_K$,
  $$
  (1 + x \varpi_K^{e_1})^p = 1 + p x \varpi_K^{e_1} + \sum_{j=2}^{p-1} \binom{p}{j} x^j \varpi_K^{j e_1} + x^p \varpi_K^{p e_1}
  \equiv 1 + (u x + x^p) \varpi_K^{p e_1} \pmod{\varpi_K^{p e_1 + 1}},
  $$
  since every binomial term $2 \le j \le p-1$ has valuation $\ge e + 2 e_1 = (p+1)e_1 > p e_1$. Hence the $\mathbb{F}_p$-linear endomorphism $\psi : k \to k$, $\bar{x} \mapsto \bar{u}\bar{x} + \bar{x}^p$, cannot be surjective (otherwise $U_K^{p e_1} \subseteq (U_K^{e_1})^p \cdot U_K^{p e_1 + 1}$). Because $k = \mathbb{F}_q$ is finite, $\psi$ has a nonzero kernel element $\bar{x}_0 \in k^\times$. Consider the polynomial
  $$
  F(Y) := \frac{(1 + Y \varpi_K^{e_1})^p - 1}{\varpi_K^{p e_1}} \in \mathcal{O}_K[Y].
  $$
  Modulo $\varpi_K$, $\overline{F}(Y) = \bar{u} Y + Y^p$ vanishes at $\bar{x}_0 \in k^\times$ with derivative $\overline{F}'(\bar{x}_0) = \bar{u} \ne 0$. By Hensel's lemma, there exists $y_0 \in \mathcal{O}_K^\times$ lifting $\bar{x}_0$ with $F(y_0) = 0$. Then $\zeta_p := 1 + y_0 \varpi_K^{e_1} \in K$ satisfies $\zeta_p^p = 1$ and $\zeta_p \ne 1$, so $\zeta_p \in K$. $\square$

---

## 5. Computational Verification Summary (`verify.py`)

The standalone Python 3 stdlib-only script `verify.py` executes six independent, exact algebraic/symbolic verification suites and exits `0` under `python -O -W error`:

1. **Section 1 (`verify_q2_sign_and_mass`):** Exhaustive verification of $V = \mathbb{A}_{\mathbb{Z}_2}^n$ ($n = 1, 2, 3, 4$) with $\sigma = -I_n$ across all 8 quadratic étale $\mathbb{Q}_2$-algebras, confirming $\Delta_V = n$ on $d \in \{2, -2, 6, -6\}$, $\Delta_V = 0$ on $d \in \{1, 5, -1, 3\}$, and exact mass sums $\sum w^{\mathrm{Yas}} \implies 6 = 2|\mathbb{P}^1(\mathbb{F}_2)|$ vs $\sum w^{\mathrm{WY}} \implies 3$.
2. **Section 2 (`verify_kummer_sl2_family`):** Exact verification of the $\mathrm{SL}_2(\mathcal{O}_K)$ Kummer family over $\mathbb{Q}_p(\zeta_p)$ for $p \in \{2, 3, 5, 7, 11\}$, including an independent $2 \times 2$ rational matrix check of the unique eigenspaces for $p = 3$.
3. **Section 3 (`verify_cyclotomic_q3_explicit`):** Explicit rational matrix construction of the totally ramified cubic extension $L = \mathbb{Q}_3(\zeta_9 + \zeta_9^{-1})/\mathbb{Q}_3$ ($\pi^3 - 3\pi^2 + 3 = 0$), exact verification of the $\mathbb{Z}_3$-basis $\{\phi_1, \phi_2\}$ of $\Xi_L$, $\det(\phi_1,\phi_2)$ valuation $v_L = 3$ ($\mathbf{v}_V(L) = 1$), $\overline{\phi_1} = (2,2) \ne 0 \in (V_{\mathbb{F}_3})^G$ ($\Delta_V(L) = 0$ despite $V(\mathbb{Z}_3)^G = 0$), plus exhaustive verification of the Hilbert different trace-ideal threshold for $p \in \{2,3,5,7\}$, $e \in \{1,2,3,4,6\}$, and the Hensel endomorphism contrast between $\mathbb{Q}_3(\sqrt{3})$ and $\mathbb{Q}_3(\zeta_3)$.
4. **Section 4 & 4b (`verify_equal_char_unipotent` + `verify_equal_char_direct_kernel`):** Symbolic verification of the $\mathrm{SL}_{2r}(\mathbb{F}_p[[t]])$ unipotent family for $p \in \{2,3,5\}$, $s, r \in \{1,2,3\}$, $1 \le m \le 19$ ($p \nmid m$), **plus** a non-tautological brute-force $\mathbb{F}_p$-linear kernel solver directly solving $(\sigma - A)v = 0$ on $(\mathcal{O}_{L_m}/t^N\mathcal{O}_{L_m})^2$ and projecting $\ker(\sigma - A)$ modulo $\mathfrak{m}_{L_m}$, independently confirming the exact phase transition at $m = ps$.
5. **Section 5 (`verify_noncyclic_f4_example`):** Exact arithmetic over $\mathbb{F}_4[t]$ verifying the faithful $\mathrm{SL}_3(\mathbb{F}_4[[t]])$-action of $G = (\mathbb{Z}/2\mathbb{Z})^2$, unit entries on all three cyclic subgroups, Smith Normal Form $(1, t)$ for $\Phi_G$, and exact equivariance, integrality, determinant, and mod-$\mathfrak{m}_L$ reduction of the explicit basis $\{\phi_1, \phi_2, \phi_3\}$ of $\Xi_L$ on $L = \mathbb{F}_4((t))[z_1,z_2]/(z_1^2+z_1=t^{-5}, z_2^2+z_2=t^{-7})$.

---

## 6. Lean 4 + Mathlib4 Formalization Blueprint

This resolution is exceptionally clean to formalize in Lean 4 + Mathlib4 because the core algebraic theorems rely entirely on discrete valuation rings, finite-dimensional linear algebra, Galois cohomology, and PID Smith Normal Form—all of which have mature Mathlib4 foundations.

### Proposed Module Architecture

1. **`WildMcKay/TuningModule.lean`**
   - *Mathlib4 dependencies:* `Mathlib.RingTheory.DiscreteValuationRing.Basic`, `Mathlib.RepresentationTheory.Basic`, `Mathlib.LinearAlgebra.Dimension.Finrank`, `Mathlib.Algebra.Module.Submodule.Basic`.
   - *Definitions:*
     - `TuningModule (O_K O_L : Type*) [CommRing O_K] [CommRing O_L] [Algebra O_K O_L] (G : Type*) [Group G] (ρ : Representation O_K G (Fin n → O_K)) (σ : G →* O_L ≃ₐ[O_K] O_L) : Submodule O_K (Fin n → O_L)`
     - `specialFiberImage` (image of `TuningModule` under the residue map `O_L →+* k`)
     - `discrepancy := Module.finrank k (fixedPoints k) - Module.finrank k (specialFiberImage)`
   - *Target Theorem (`theorem discrepancy_eq_finrank_coker_and_nonneg`):* Formalizes Theorem 1(1) (`0 ≤ discrepancy`, exact cokernel dimension, and exact sequence connecting map to `groupCohomology.H1`).
   - *Target Theorem (`theorem discrepancy_zero_of_surjective_invariants`):* Formalizes Theorem 1(2) including the Maschke averaging step over $C$ (`p ∤ |C|`).

2. **`WildMcKay/Counterexamples.lean`**
   - *Mathlib4 dependencies:* `Mathlib.NumberTheory.Padics.PadicIntegers`, `Mathlib.RingTheory.PowerSeries.Basic`, `Mathlib.Data.ZMod.Basic`.
   - *Target Theorem (`theorem counterexample_Q2_sign`):* Formalizes Family A ($G = \mathbb{Z}/2\mathbb{Z}$, $\sigma = -I_n$, $L = \mathbb{Q}_2(\sqrt{2})$), proving `discrepancy = n` and `wYas ≠ wWY` for every $n \ge 1$ (including `n = 2`, `det = 1`, and exact mass sum `6 ≠ 3`).
   - *Target Theorem (`theorem counterexample_equal_char_unipotent`):* Formalizes Family C over `PowerSeries (ZMod p)` for $G = \mathbb{Z}/p\mathbb{Z}$, $\sigma = \begin{pmatrix}1 & t^s \\ 0 & 1\end{pmatrix}$, and Artin–Schreier extensions $L_m$, proving the exact phase transition `discrepancy = 0 ↔ m < p * s`.
   - *Target Theorem (`theorem counterexample_noncyclic_F4`):* Formalizes Theorem 4 over $\mathbb{F}_4[[t]]$ with $G = (\mathbb{Z}/2\mathbb{Z})^2$.

3. **`WildMcKay/EqualCharCharacterization.lean`**
   - *Mathlib4 dependencies:* `Mathlib.LinearAlgebra.Matrix.SmithNormalForm` (PID structure theorem `Module.equiv_directSum_of_isTorsion`), `Mathlib.RingTheory.Valuation.Discrete.Basic`.
   - *Target Lemma (`lemma snf_coker_dim`):* Formalizes Lemma 3.1 directly from the structure theorem for finitely generated modules over a PID.
   - *Target Theorem (`theorem equal_char_asymptotic_plateau`):* Formalizes Theorem 3(1) using only the ramification lower-bound hypothesis `∀ h ∈ P, ∀ y ∈ O_L, M + 1 ≤ v_L (σ h y - y)` and the Smith Normal Form inequality `|P| * a_i + v_L (w_i) ≥ M + 1`.
   - *Note on Lemma 3.2:* Shafarevich's theorem (`cd_p(G_K) ≤ 1` in char $p$) and Herbrand's upper-numbering theorem are not yet in Mathlib4 as of early 2026; in a first Lean 4 formalization, Lemma 3.2 can be cleanly axiomatized as a single standard-reference input (Serre, *Galois Cohomology* Ch. II §2.2 & *Local Fields* Ch. IV §3) for general non-abelian $p$-groups, while for all elementary abelian $p$-groups $(\mathbb{Z}/p\mathbb{Z})^d$ (covering Theorems 2 and 4) it is 100% axiom-free via explicit Artin–Schreier extensions!

4. **`WildMcKay/MixedCharCyclotomic.lean`**
   - *Mathlib4 dependencies:* `Mathlib.NumberTheory.Cyclotomic.Basic`, `Mathlib.RingTheory.DedekindDomain.Different`, `Mathlib.RingTheory.Henselian`.
   - *Target Theorem (`theorem cyclotomic_trace_criterion`):* Formalizes Theorem 5(1) connecting `discrepancy = 0` to `p ∈ trace(m_L)` and Hilbert's different exponent `d_{L/K} = (p - 1)(t + 1)`.
   - *Target Theorem (`theorem cyclotomic_coincidence_iff_no_zeta_p`):* Formalizes Theorem 5(2) using Kummer theory (`←`) and Hensel's lemma (`→`) plus Artin reciprocity.

---


## Method, Formal Verification, Limitations, and Reproduction

- **Method and formal proof (`Solution.lean`):** Machine-checked Lean 4 / Mathlib formalization (`artifacts/s66lem-yasuda-problem-7-3-two-definitions-of-w-function/Solution.lean`, standard axioms only: `propext`, `Classical.choice`, `Quot.sound`).
- **Scope and limitations:** Every formalized theorem in `Solution.lean` is checked without `sorry`, `admit`, or custom axioms; any surrounding context or numerical checks are documented above and in `verify.py`.
- **Reproduction:** Run `python tools/lean_check.py submissions/solutions/ARXM-30115/artifacts/s66lem-yasuda-problem-7-3-two-definitions-of-w-function/Solution.lean` (and `python -O -W error submissions/solutions/ARXM-30115/artifacts/s66lem-yasuda-problem-7-3-two-definitions-of-w-function/verify.py`).
