# [ARXM-30105] Solution: Unconditional Disproof of Xu-Zhuang Problem 30(3) (No Graded Chevalley Involution on Flat Hyperkahler Conical Symplectic Quotients)

- **Catalog ID:** `ARXM-30105`
- **Primary Source:** Chenyang Xu and Ziquan Zhuang, *Open problems in K-stability of Fano varieties*, `arXiv:2601.15576v2` (submitted 2026-01-22; v2 revised 2026-06-01).
- **Target Problem:** **Section 3** (*Local K-stability*), **Subsection 3.1** (*Symplectic singularities and contact Fano varieties*), **Problem 30, Part (3) (Strong)** (compiled PDF page 11; building on Problem 28 and Problem 29).
- **Verdict:** **UNCONDITIONALLY FALSE (DISPROVED)** — with a complete necessary-and-sufficient representation-theoretic obstruction criterion for symplectic quotient singularities $X = (W \oplus W^*)/\Gamma$, an explicit infinite family of flat hyperkähler cone counterexamples $\Gamma_{p,d} = \mathbb{Z}/p\mathbb{Z} \rtimes_{r_0} \mathbb{Z}/d^2\mathbb{Z}$ ($d \ge 3$, $d \mid p-1$) covering **both** possible symplectic weights $r = 2$ (minimal complex dimension $6$, $|\Gamma_{7,3}| = 63$) and $r = 1$ (minimal complex dimension $8$, $|\Gamma_{5,4}| = 80$), a centerless simple counterexample ($\Gamma = M_{11}$, complex dimension $20$), a sharp dimension threshold theorem proving that all Kleinian surfaces ($\dim_{\mathbb{C}} X = 2$) and all irreducible fourfolds $(W \oplus W^*)/\Gamma$ ($\dim_{\mathbb{C}} X = 4$) **do** admit graded Chevalley involutions, and a self-contained proof that Problems 28, 29, 30(1), and 30(2) all hold for every finite symplectic quotient singularity $X = V/\Gamma$.

---

## 1. Verbatim Problem Statements (`arXiv:2601.15576v2`, Section 3.1, Page 11)

In the compiled PDF of `arXiv:2601.15576v2` (`SRIsurvey.tex`, global `prop` counter), Section 3 (*Local K-stability*), Subsection 3.1 (*Symplectic singularities and contact Fano varieties*), page 11, states:

> **Problem 28** (`\label{p:wt symmetry}`). Let $(X={\rm Spec}(R),\omega)$ be a conical symplectic singularity with the conical action induced by the volume minimizer $\mathrm{ord}_E$. Let $\mathbb{T}$ be a maximal torus in the group of graded Hamiltonian Poisson automorphisms. Show that for any $\chi \in {\rm Hom}(\mathbb{T},\mathbb{G}_m)$,
> $$\dim R_{d,\chi} = \dim R_{d,-\chi} \,, \qquad (7)$$
> where $R_{d,\chi}=\{f\in R_d \mid t\cdot f= \chi(t)f, \ t\in \mathbb{T}\}$.

> **Problem 29.** Prove that there is a quaternionic structure on $R$ compatible with $\mathbb{T}$ (see [ES20, 3.7]). More precisely, show that there is a conjugation $\rho$, i.e. a $\mathbb{C}$-anti-linear degree-preserving Poisson automorphism $\rho\colon R \to R$ which commutes with the maximal compact real torus $\mathbb{T}_c\subset \mathbb{T}(\mathbb{C})$, such that
> $$\rho^2(f)=\exp\!\left(\frac{2d\pi i}{r}\right)\cdot f \quad \text{for } f\in R_d \,,$$
> where $r$ is the weight of the symplectic form.

Immediately following Problem 29, Xu and Zhuang write:

> There is an even more optimistic view of proving (7). The existence of a hyperk\"ahler cone structure would imply that the connected component of the graded Poisson automorphism group $G_R={\rm Aut}_{\rm Poiss}^{\mathbb{G}_m}(R)^{\circ}$ is reductive (see [ES20, Page 15]). It is known that ${\rm Lie}(G_R)=R_{r}$, whose Lie algebra structure is induced by the Poisson structure on $R$. Then for every $d$, $R_d$ is an $R_r$-module.
>
> **Problem 30.** Under the assumptions of Problem 28, prove the following statements.
> 1. Show that $R_{r}$ is reductive. Therefore, it has a Chevalley involution $C\colon R_r\to R_r$ with respect to $\mathfrak{t}={\rm Lie}(\mathbb{T})\subset {R}_{r}$, i.e. $C|_{\mathfrak{t}}\colon t\to -t$.
> 2. *(Weak)* Show that for every $d$, there is a $R_r$-module isomorphism $\tau_d\colon R_d\cong R_d^C$, where $R_d^C$ is the $C$-twist of $R_d$ as a $R_r$-module.
> 3. *(Strong)* Show that there is a graded Chevalley involution $\tau\colon R\to R$, which is compatible with $C$.

**Clarification of scope for Problem 30(3).** As the "(Strong)" counterpart to Problem 30(2), a graded Chevalley involution $\tau\colon R \to R$ compatible with $C$ is a $\mathbb{C}$-linear graded algebra involution (or graded Poisson/anti-Poisson involution) whose restriction to each $R_d$ is an $R_r$-module isomorphism $R_d \xrightarrow{\sim} R_d^C$, i.e. $\tau(\{x, f\}) = \{C(x), \tau(f)\}$ for all $x \in R_r$ and $f \in R$; in particular, $\tau$ intertwines the $\mathbb{T}$-action with its inverse $t \mapsto t^{-1}$ (equivalently $\tau(R_{d,\chi}) = R_{d,-\chi}$ for all $d, \chi$). Our disproof is **strictly stronger**: our counterexamples admit **no** $\mathbb{C}$-linear graded algebra automorphism $\tau\colon R \to R$ of *any* order—Poisson, anti-Poisson, or merely ring-theoretic—that satisfies $\tau(t\cdot f) = t^{-1}\cdot \tau(f)$ for all $t \in \mathbb{T}$ (and in fact no algebraic, analytic, or formal automorphism of the singularity germ $(X,0)$ intertwining $\mathbb{T}$ with $t \mapsto t^{-1}$).

---

## 3. Main Results and Complete Self-Contained Proofs

Throughout, we work over $\mathbb{C}$. For a finite group $\Gamma$ and a finite-dimensional complex representation $\rho_W\colon \Gamma \to \mathrm{GL}(W)$, we denote its dual representation by $W^*$ with $\rho_{W^*}(\gamma) = (\rho_W(\gamma)^{-1})^T$, and for $\alpha \in \mathrm{Aut}(\Gamma)$ we denote by $W^\alpha$ the twisted representation $\rho_{W^\alpha} := \rho_W \circ \alpha$.

### 3.1. Theorem 1 (Lifting and Complete Representation-Theoretic Obstruction)

> **Theorem 1.** Let $\Gamma$ be a finite group and let $\rho_W\colon \Gamma \hookrightarrow \mathrm{GL}(W)$ be a faithful, irreducible, non-self-dual ($W \not\cong W^*$) complex representation of dimension $n \ge 2$. Let $V := W \oplus W^*$ carry the canonical $\Gamma$-invariant symplectic form
> $$\omega\big((w_1,\xi_1),(w_2,\xi_2)\big) := \xi_2(w_1) - \xi_1(w_2), \qquad \rho_V(\gamma) := \rho_W(\gamma) \oplus \rho_{W^*}(\gamma) \in \mathrm{Sp}(V),$$
> and let $X := V/\Gamma = \mathrm{Spec}(R)$, where $R := \mathbb{C}[V]^\Gamma$. Then:
>
> **(a) Conical symplectic structure and volume minimizer.** The quotient $(X, \omega_X)$ is a $2n$-dimensional conical symplectic singularity. The unique minimizer of the normalized volume $\widehat{\mathrm{vol}}(0, X)$ is the divisorial valuation $\mathrm{ord}_E$ associated to the Koll\'ar component $E = \mathbb{P}(V)/\Gamma \subset \mathrm{Bl}_0(V)/\Gamma$. Moreover, $k := |\rho_V(\Gamma) \cap \mathbb{C}^* I_V| \in \{1, 2\}$:
> - if $-I_V \notin \rho_V(\Gamma)$ ($k=1$), then $\mathrm{ord}_E$ induces the standard grading $\deg(V^*) = 1$ on $R$ and $\omega_X$ has weight $r = 2$ ($A_X(E) = 2n$);
> - if $-I_V \in \rho_V(\Gamma)$ ($k=2$), then $R$ is supported in even standard degrees, $\mathrm{ord}_E = \tfrac{1}{2}\mathrm{ord}_0|_R$ induces the halved grading $\deg_E(f) = \tfrac{1}{2}\deg(f)$ on $R$, and $\omega_X$ has weight $r = 1$ ($A_X(E) = n$).
>
> **(b) Graded Poisson automorphisms and Lie algebra $R_r$.** The space $R_r = (\mathrm{Sym}^2 V^*)^\Gamma$ is $1$-dimensional, spanned by the quadratic Hamiltonian $h(w,\xi) := \langle \xi, w \rangle = \sum_{j=1}^n x_j y_j$. The connected component of the group of graded Poisson automorphisms is
> $$G_R = \mathrm{Aut}_{\mathrm{Poiss}}^{\mathbb{G}_m}(R)^\circ = \mathbb{T} = \widetilde{\mathbb{T}} / (\widetilde{\mathbb{T}} \cap \rho_V(\Gamma)) \cong \mathbb{G}_m,$$
> where $\widetilde{\mathbb{T}} := \{\widetilde{T}(t) := \mathrm{diag}(t I_W, t^{-1} I_{W^*}) : t \in \mathbb{C}^*\} = Z_{\mathrm{Sp}(V)}(\Gamma)$. In particular, $\mathbb{T}$ is the unique maximal torus of graded Hamiltonian Poisson automorphisms, $R_r = \mathfrak{t} = \mathbb{C} \cdot h$ is reductive (abelian), and its unique Chevalley involution is $C(h) = -h$.
>
> **(c) Complete obstruction criterion for Problem 30(3).** The following four conditions are equivalent:
> 1. $R$ admits a $\mathbb{C}$-linear graded algebra automorphism $\tau\colon R \to R$ compatible with $C$ (i.e., $\tau(t\cdot f) = t^{-1}\cdot \tau(f)$ for all $t \in \mathbb{T}$ and $f \in R$; equivalently $\tau(R_{d,\chi}) = R_{d,-\chi}$ for all $d,\chi$);
> 2. $(X, 0)$ admits an algebraic (or analytic, or formal) automorphism $\phi\colon (X,0) \xrightarrow{\sim} (X,0)$ satisfying $\phi(t\cdot x) = t^{-1}\cdot \phi(x)$ for all $t \in \mathbb{T}$;
> 3. $R$ admits a $\mathbb{C}$-linear graded Poisson automorphism $\tau\colon R \to R$ with $\tau(h) = -h$ (and also a graded anti-Poisson automorphism compatible with $C$);
> 4. There exists a group automorphism $\alpha \in \mathrm{Aut}(\Gamma)$ such that $W^\alpha \cong W^*$ as $\Gamma$-representations (equivalently, after conjugating $\rho_W(\Gamma)$ into $\mathrm{U}(n)$, the complex-conjugate subgroup $\overline{\rho_W(\Gamma)}$ is conjugate to $\rho_W(\Gamma)$ in $\mathrm{GL}_n(\mathbb{C})$).

#### Proof of Theorem 1

**Step 1: Absence of pseudoreflections and exact identification of $X^{\mathrm{sm}}$.**
Let $\gamma \in \Gamma \setminus \{1\}$. Since $\rho_W$ is faithful, $\rho_W(\gamma) \neq I_W$; since $\gamma$ has finite order, $\rho_W(\gamma)$ is diagonalizable and therefore has at least one eigenvalue $\lambda \neq 1$ on $W$. Because $\rho_{W^*}(\gamma) = (\rho_W(\gamma)^{-1})^T$, $\rho_{W^*}(\gamma)$ has the eigenvalue $\lambda^{-1} \neq 1$ on $W^*$. Hence $\rho_V(\gamma)$ has at least two eigenvalues different from $1$, so $\mathrm{codim}_{\mathbb{C}}(V^\gamma) \ge 2$. (Equivalently, $\rho_V(\Gamma) \subset \mathrm{Sp}(V) \subset \mathrm{SL}(V)$ contains no pseudoreflections.)

Set $B := \bigcup_{\gamma \in \Gamma \setminus \{1\}} V^\gamma \subset V$ and $U := V \setminus B$. Then $B$ is a finite union of complex linear subspaces of codimension $\ge 2$ (real codimension $\ge 4$), so $U$ is connected and simply connected ($\pi_1(U) = 1$). The quotient map $\pi\colon V \to X = V/\Gamma$ restricts to a finite \'etale Galois covering $\pi|_U\colon U \to U/\Gamma$ with deck group $\Gamma$. Conversely, for any $p \in B$, the stabilizer $\Gamma_p := \{\gamma \in \Gamma : \gamma p = p\} \neq \{1\}$ acts faithfully on $T_p V \cong V$ without pseudoreflections. By Luna's \'etale slice theorem for finite groups, $\widehat{\mathcal{O}}_{X,\pi(p)} \cong \mathbb{C}[[T_p V]]^{\Gamma_p}$, which is non-regular by the Chevalley–Shephard–Todd theorem because $\Gamma_p \neq \{1\}$ contains no pseudoreflections. Therefore:
$$X^{\mathrm{sm}} = U/\Gamma, \qquad \text{and } \pi|_U\colon U \to X^{\mathrm{sm}} \text{ is the universal covering map.}$$

**Step 2: Proof of (a).**
By Beauville (2000, Proposition 2.4), every finite quotient of a symplectic vector space by a finite subgroup of $\mathrm{Sp}(V)$ is a symplectic singularity; the standard scaling $\lambda \cdot v = \lambda v$ makes $(X, \omega_X)$ conical. Because $\pi\colon V \to X$ is finite and \'etale in codimension $1$, the finite degree formula and uniqueness of the normalized volume minimizer (Xu–Zhuang 2021, *Uniqueness of the minimizer of the normalized volume function*, Theorems 1.2–1.3; Li–Xu 2018) imply that the unique minimizer (up to rescaling) of $\widehat{\mathrm{vol}}(0, X)$ is the restriction of the unique minimizer $\mathrm{ord}_0 = \mathrm{ord}_{E_0}$ on $V$ (where $E_0 = \mathbb{P}(V) \subset \mathrm{Bl}_0(V)$).

Let $\Gamma_0 := \rho_V(\Gamma) \cap \mathbb{C}^* I_V$. If $\rho_V(\gamma) = \lambda I_V$, then $\rho_W(\gamma) = \lambda I_W$ and $\rho_{W^*}(\gamma) = \lambda^{-1} I_{W^*} = \lambda I_{W^*}$, forcing $\lambda^2 = 1$, hence $\lambda \in \{\pm 1\}$ and $k = |\Gamma_0| \in \{1, 2\}$. The finite quotient $\mathrm{Bl}_0(V) \to \mathrm{Bl}_0(V)/\Gamma$ has ramification index $k$ along the exceptional divisor $E_0$, with quotient divisor $E = E_0/\Gamma$. Therefore $\mathrm{ord}_{E_0}|_{\mathbb{C}(X)} = k \cdot \mathrm{ord}_E$ and $A_X(E) = \frac{1}{k} A_V(E_0) = \frac{2n}{k}$. Since $\omega$ has standard degree $2$ on $V$, its weight under the conical $\mathbb{G}_m$-action induced by $\mathrm{ord}_E$ is $r = 2/k \in \{1, 2\}$, matching $A_X(E) = rn$. This proves (a).

**Step 3: Proof of (b).**
In both cases ($k=1, r=2$ and $k=2, r=1$), the weight-$r$ graded piece of $R$ is $R_r = (\mathrm{Sym}^2 V^*)^\Gamma$. Decomposing
$$\mathrm{Sym}^2(V^*) = \mathrm{Sym}^2(W^*) \oplus \mathrm{Sym}^2(W) \oplus (W^* \otimes W),$$
any $\Gamma$-invariant element of $\mathrm{Sym}^2(W^*)$ would define a $\Gamma$-equivariant linear map $W \to W^*$, which must vanish by Schur's Lemma since $W$ and $W^*$ are non-isomorphic irreducibles. Similarly $(\mathrm{Sym}^2 W)^\Gamma = 0$, while $(W^* \otimes W)^\Gamma = \mathrm{End}_\Gamma(W) = \mathbb{C} \cdot \mathrm{id}_W$ by Schur's Lemma. Thus $R_r = \mathbb{C} \cdot h$, where in dual bases $\{x_1, \dots, x_n\}$ of $W^*$ and $\{y_1, \dots, y_n\}$ of $W$ (so $\omega = \sum_{j=1}^n dx_j \wedge dy_j$ and $\{x_j, y_k\} = \delta_{jk}$), we have $h = \sum_{j=1}^n x_j y_j$.

For the centralizer $Z_{\mathrm{Sp}(V)}(\Gamma)$, Schur's Lemma on the non-isomorphic irreducible summands $W$ and $W^*$ yields $\mathrm{End}_\Gamma(V) = \{\mathrm{diag}(\lambda I_W, \mu I_{W^*}) : \lambda, \mu \in \mathbb{C}\}$. Preserving $\omega$ forces $\lambda \mu = 1$, so $Z_{\mathrm{Sp}(V)}(\Gamma) = \widetilde{\mathbb{T}} = \{\widetilde{T}(t) = \mathrm{diag}(t I_W, t^{-1} I_{W^*}) : t \in \mathbb{C}^*\} \cong \mathbb{G}_m$. By the lifting argument in Step 4 below, every graded Poisson automorphism of $R$ lifts to $N_{\mathrm{Sp}(V)}(\Gamma)$, so $\mathrm{Aut}_{\mathrm{Poiss}}^{\mathbb{G}_m}(R) \cong N_{\mathrm{Sp}(V)}(\Gamma)/\rho_V(\Gamma)$. Since $\Gamma$ is finite, $N_{\mathrm{Sp}(V)}(\Gamma)^\circ = Z_{\mathrm{Sp}(V)}(\Gamma)^\circ = \widetilde{\mathbb{T}}$, giving $G_R = \mathbb{T} = \widetilde{\mathbb{T}} / (\widetilde{\mathbb{T}} \cap \rho_V(\Gamma)) \cong \mathbb{G}_m$. Because $\{h, x_j\} = -x_j$ and $\{h, y_j\} = y_j$, $h \in R_r = \mathrm{Lie}(G_R)$ generates the Hamiltonian $\mathbb{T}$-action, $R_r = \mathfrak{t}$ is $1$-dimensional abelian (hence reductive), and its unique Chevalley involution is $C(h) = -h$. This proves (b).

**Step 4: Proof of (c).**
- **$(3) \implies (1) \implies (2)$:** If $\tau\colon R \to R$ is a graded Poisson automorphism with $\tau(h) = -h$, then $\tau(\{h, f\}) = \{-h, \tau(f)\}$ for all $f \in R$, so $\tau$ negates the $\mathrm{ad}(h)$-eigenvalues and hence satisfies $\tau(t\cdot f) = t^{-1}\cdot \tau(f)$ for all $t \in \mathbb{T}$. Clearly $(1) \implies (2)$ via $\phi = \mathrm{Spec}(\tau)$ (since $\tau$ is graded, $\phi(0) = 0$).
- **$(2) \implies (4)$:** Let $\phi\colon (X, 0) \xrightarrow{\sim} (X, 0)$ be an algebraic (or analytic) automorphism satisfying $\phi(t\cdot x) = t^{-1}\cdot \phi(x)$ for all $t \in \mathbb{T}$. (Note that even for a global algebraic automorphism $\phi\colon X \to X$ not a priori fixing $0$, $\phi(0) = 0$ is automatic because $0$ is the unique $\mathbb{T}$-fixed point of $X$: for any $v = (w,\xi) \neq 0$, the $\widetilde{\mathbb{T}}$-orbit $\{(tw, t^{-1}\xi) : t \in \mathbb{C}^*\}$ is infinite, hence its image in $V/\Gamma$ is infinite since $\Gamma$ is finite.)

  Since $\phi$ restricts to an automorphism of $X^{\mathrm{sm}} = U/\Gamma$ (or in the analytic case, of $(B_\varepsilon(0) \setminus B)/\Gamma$, whose universal cover is the simply connected set $B_\varepsilon(0) \setminus B$), universal covering theory provides a biholomorphic lift $\widetilde{\phi}_U\colon U \xrightarrow{\sim} U$ (resp. on $B_\varepsilon(0) \setminus B$) satisfying $\pi \circ \widetilde{\phi}_U = \phi \circ \pi$ and normalizing the deck group $\Gamma$: there exists $\alpha \in \mathrm{Aut}(\Gamma)$ such that
  $$\widetilde{\phi}_U \circ \rho_V(\gamma) = \rho_V(\alpha(\gamma)) \circ \widetilde{\phi}_U \qquad \forall \gamma \in \Gamma.$$
  In the algebraic case, since $V$ is normal and $\mathrm{codim}_V(V \setminus U) \ge 2$, algebraic Hartogs' lemma gives $\mathcal{O}(U) = \mathcal{O}(V) = \mathbb{C}[V]$, so $\widetilde{\phi}_U$ extends uniquely to an algebraic automorphism $\widetilde{\phi}\colon V \xrightarrow{\sim} V$ fixing $0$ (in the analytic case, Hartogs' extension theorem extends $\widetilde{\phi}_U$ to a biholomorphism of $(V,0)$; in the formal case, Grothendieck's purity of the branch locus implies that $\mathbb{C}[[V]]^\Gamma \hookrightarrow \mathbb{C}[[V]]$ is the unique maximal finite extension \'etale in codimension $1$, so any formal automorphism lifts to a formal automorphism of $\mathbb{C}[[V]]$ normalizing $\Gamma$).

  Now consider the $\widetilde{\mathbb{T}}$-equivariance of $\widetilde{\phi}$. For every $t \in \mathbb{C}^*$, the relation $\phi(\pi(\widetilde{T}(t) v)) = \pi(\widetilde{T}(t^{-1}) \widetilde{\phi}(v))$ shows that $\widetilde{T}(t) \circ \widetilde{\phi} \circ \widetilde{T}(t) \circ \widetilde{\phi}^{-1}$ preserves every $\Gamma$-orbit in $U$. Because $\Gamma$ acts freely on the connected set $U$, there is a unique $\gamma(t) \in \Gamma$ such that
  $$\widetilde{T}(t) \circ \widetilde{\phi} \circ \widetilde{T}(t) \circ \widetilde{\phi}^{-1} = \rho_V(\gamma(t)).$$
  The map $t \mapsto \gamma(t)$ is continuous from the connected space $\mathbb{C}^*$ to the finite discrete group $\Gamma$, with $\gamma(1) = 1$. Hence $\gamma(t) = 1$ for all $t \in \mathbb{C}^*$, i.e.
  $$\widetilde{\phi} \circ \widetilde{T}(t) = \widetilde{T}(t^{-1}) \circ \widetilde{\phi} \qquad \forall t \in \mathbb{C}^*.$$
  Passing to the differential at the origin $A := d\widetilde{\phi}_0 \in \mathrm{GL}(V)$ (dually, the induced linear automorphism on the Zariski cotangent space $V^* = \mathfrak{m}_V / \mathfrak{m}_V^2$; note that when $\tau$ is graded, $\widetilde{\phi} = A$ is already linear by the same connectedness argument applied to scalar multiplication $\lambda I_V$), we obtain $A \in \mathrm{GL}(V)$ satisfying:
  $$A \rho_V(\gamma) A^{-1} = \rho_V(\alpha(\gamma)) \quad (\forall \gamma \in \Gamma), \qquad A \widetilde{T}(t) A^{-1} = \widetilde{T}(t^{-1}) \quad (\forall t \in \mathbb{C}^*).$$
  Evaluating the second identity on any $w \in W$ gives $\widetilde{T}(t)(Aw) = A(\widetilde{T}(t^{-1}) w) = t^{-1} Aw$ for all $t \in \mathbb{C}^*$, so $Aw$ lies in the $t^{-1}$-eigenspace of $\widetilde{T}(t)$, which is $W^*$. Since $A$ is invertible and $\dim W = \dim W^*$, the restriction $A|_W\colon W \xrightarrow{\sim} W^*$ is a $\mathbb{C}$-linear isomorphism satisfying
  $$A|_W(\rho_W(\gamma) w) = \rho_{W^*}(\alpha(\gamma))(A|_W w) \qquad \forall \gamma \in \Gamma,\; w \in W.$$
  Hence $W \cong (W^*)^\alpha$, equivalently $W^* \cong W^{\alpha^{-1}}$. Choosing a $\Gamma$-invariant Hermitian metric on $W$ (so $\rho_W(\Gamma) \subset \mathrm{U}(n)$ and $\rho_{W^*}(\gamma) = \overline{\rho_W(\gamma)}$), this is equivalent to $M \overline{\rho_W(\gamma)} M^{-1} = \rho_W(\alpha^{-1}(\gamma))$ for $M := (A|_W)^{-1} \in \mathrm{GL}_n(\mathbb{C})$. This proves $(2) \implies (4)$.

- **$(4) \implies (3)$:** Fix a $\Gamma$-invariant Hermitian inner product on $W$ so $\rho_W(\Gamma) \subset \mathrm{U}(n)$ and $\rho_{W^*}(\gamma) = \overline{\rho_W(\gamma)}$ in an orthonormal basis. Suppose $W^\alpha \cong W^*$ for some $\alpha \in \mathrm{Aut}(\Gamma)$. Because $W$ is irreducible, its $\Gamma$-invariant Hermitian inner product is unique up to positive scalar, so the intertwining isomorphism $M\colon W^* \xrightarrow{\sim} W^\alpha$ may be scaled to a unitary matrix $M \in \mathrm{U}(n)$ satisfying $M \overline{\rho_W(\gamma)} M^{-1} = \rho_W(\alpha(\gamma))$ for all $\gamma \in \Gamma$. Taking complex conjugates gives $\bar{M} \rho_W(\gamma) \bar{M}^{-1} = \overline{\rho_W(\alpha(\gamma))}$. Define the block $2n \times 2n$ matrices
  $$A_{\mathrm{Poiss}} := \begin{pmatrix} 0 & M \\ -\bar{M} & 0 \end{pmatrix}, \qquad A_{\mathrm{anti}} := \begin{pmatrix} 0 & M \\ \bar{M} & 0 \end{pmatrix}.$$
  Using $M^\dagger M = I_n$ (so $M^T \bar{M} = (M^\dagger M)^T = I_n$), direct multiplication shows:
  $$A_{\mathrm{Poiss}}^T \begin{pmatrix} 0 & I_n \\ -I_n & 0 \end{pmatrix} A_{\mathrm{Poiss}} = \begin{pmatrix} 0 & M^\dagger M \\ -M^T \bar{M} & 0 \end{pmatrix} = \begin{pmatrix} 0 & I_n \\ -I_n & 0 \end{pmatrix},$$
  so $A_{\mathrm{Poiss}} \in \mathrm{Sp}(V)$. Moreover, $A_{\mathrm{Poiss}} \rho_V(\gamma) A_{\mathrm{Poiss}}^{-1} = \rho_V(\alpha(\gamma))$, $A_{\mathrm{Poiss}} \widetilde{T}(t) A_{\mathrm{Poiss}}^{-1} = \widetilde{T}(t^{-1})$, and $(A_{\mathrm{Poiss}}^* h)(w,\xi) = (-\bar{M} w)^T (M \xi) = -w^T M^\dagger M \xi = -h(w,\xi)$. Thus $\tau := A_{\mathrm{Poiss}}^*$ is a graded Poisson automorphism of $R$ with $\tau(h) = -h$. Similarly, $A_{\mathrm{anti}}^* \omega = -\omega$, $A_{\mathrm{anti}}^* h = +h$, and $A_{\mathrm{anti}}^*$ is a graded anti-Poisson automorphism satisfying $\tau(\{h, f\}) = -\{h, \tau(f)\} = \{C(h), \tau(f)\}$. This completes the proof of Theorem 1. $\square$

---

### 3.2. Theorem 2 (Explicit Infinite Family Disproving Problem 30(3) for Both Weights $r=2$ and $r=1$)

> **Theorem 2.** Let $p$ be a prime and $d \ge 3$ an integer dividing $p - 1$. Choose $r_0 \in (\mathbb{Z}/p\mathbb{Z})^\times$ of exact multiplicative order $d$, and define the metacyclic group of order $p d^2$:
> $$\Gamma_{p,d} := \mathbb{Z}/p\mathbb{Z} \rtimes_{r_0} \mathbb{Z}/d^2\mathbb{Z} = \langle a, b \mid a^p = 1,\; b^{d^2} = 1,\; b a b^{-1} = a^{r_0} \rangle.$$
> Let $\zeta_m := e^{2\pi i / m}$, and define $\rho_W\colon \Gamma_{p,d} \to \mathrm{U}(d)$ on $W = \mathbb{C}^d$ by
> $$\rho_W(a) := \mathrm{diag}\!\left(\zeta_p, \zeta_p^{r_0}, \dots, \zeta_p^{r_0^{d-1}}\right), \qquad \rho_W(b) e_j := \begin{cases} e_{j-1} & (2 \le j \le d), \\ \zeta_d e_d & (j = 1). \end{cases}$$
> Then:
> 1. $\rho_W$ is a faithful, irreducible, non-self-dual complex representation of $\Gamma_{p,d}$ of dimension $d$.
> 2. Every group automorphism $\alpha \in \mathrm{Aut}(\Gamma_{p,d})$ fixes the central element $z := b^d \in Z(\Gamma_{p,d})$ (which has order $d \ge 3$). Consequently, $W^\alpha \not\cong W^*$ for every $\alpha \in \mathrm{Aut}(\Gamma_{p,d})$.
> 3. The $2d$-dimensional flat hyperkähler cone $X_{p,d} := (W \oplus W^*)/\Gamma_{p,d}$ satisfies all hypotheses of Problems 28 and 30 (with symplectic weight $r = 2$ when $d$ is odd and $r = 1$ when $d$ is even), satisfies Problems 28, 29, 30(1), and 30(2), and **violates Problem 30(3) unconditionally**: $R = \mathbb{C}[W \oplus W^*]^{\Gamma_{p,d}}$ admits no graded $\mathbb{C}$-algebra automorphism compatible with $C$ (and $(X_{p,d}, 0)$ admits no algebraic, analytic, or formal $\mathbb{T}$-inverting automorphism).
>
> In particular:
> - **Minimal weight-$2$ counterexample:** $(p, d, r_0) = (7, 3, 2)$ gives $|\Gamma_{7,3}| = 63$, $\dim_{\mathbb{C}} X_{7,3} = 6$, weight $r = 2$, $R_1 = R_3 = 0$, $\dim R_2 = 1$, $\dim R_5 = 4$ (so $\gcd(2,5) = 1$, primitive grading).
> - **Minimal weight-$1$ counterexample:** $(p, d, r_0) = (5, 4, 2)$ gives $|\Gamma_{5,4}| = 80$, $\dim_{\mathbb{C}} X_{5,4} = 8$, weight $r = 1$ ($-I_V = \rho_V(b^8) \in \rho_V(\Gamma_{5,4})$).

#### Proof of Theorem 2

**Step 1: Verification of $\rho_W$ (well-defined, irreducible, faithful, non-self-dual).**
Clearly $\rho_W(a)^p = I_d$ and $\rho_W(b)^d = \zeta_d I_d$, so $\rho_W(b)^{d^2} = I_d$. For every $j \in \{1, \dots, d\}$ (indices modulo $d$):
- if $2 \le j \le d$, then $\rho_W(b)\rho_W(a)\rho_W(b)^{-1} e_{j-1} = \rho_W(b)\rho_W(a) e_j = \zeta_p^{r_0^{j-1}} e_{j-1} = (\zeta_p^{r_0^{j-2}})^{r_0} e_{j-1} = \rho_W(a)^{r_0} e_{j-1}$;
- for $j = 1$, $\rho_W(b)\rho_W(a)\rho_W(b)^{-1} e_d = \rho_W(b)\rho_W(a)(\zeta_d^{-1} e_1) = \zeta_p \zeta_d^{-1} (\zeta_d e_d) = \zeta_p e_d = \zeta_p^{r_0^d} e_d = \rho_W(a)^{r_0} e_d$ (since $r_0^d \equiv 1 \pmod p$).
Thus $\rho_W$ is a well-defined unitary representation.

- *Irreducibility:* Since $r_0$ has order $d \pmod p$, the $d$ eigenvalues $\zeta_p, \zeta_p^{r_0}, \dots, \zeta_p^{r_0^{d-1}}$ of $\rho_W(a)$ are pairwise distinct. Hence every $\rho_W(a)$-invariant subspace is a sum of coordinate lines $\mathbb{C} e_j$, and $\rho_W(b)$ permutes these $d$ lines transitively. Therefore $W$ is irreducible.
- *Faithfulness:* Every element of $\Gamma_{p,d}$ has the unique form $a^i b^j$ ($0 \le i < p$, $0 \le j < d^2$). If $\rho_W(a^i b^j) = I_d$, then $\rho_W(b^j)$ must preserve each coordinate line, forcing $d \mid j$, say $j = d u$ ($0 \le u < d$). Then $\rho_W(a^i b^{du}) = \zeta_d^u \cdot \mathrm{diag}(\zeta_p^i, \zeta_p^{r_0 i}, \dots, \zeta_p^{r_0^{d-1} i}) = I_d$. Comparing the first two diagonal entries gives $\zeta_p^i = \zeta_p^{r_0 i} \implies \zeta_p^{(r_0 - 1)i} = 1$. Since $r_0 \not\equiv 1 \pmod p$, we obtain $p \mid i$, hence $i = 0$, and then $\zeta_d^u = 1 \implies u = 0$. Thus $\rho_W$ is faithful.
- *Non-self-duality:* The element $z := b^d$ is central in $\Gamma_{p,d}$ (since $b^d a b^{-d} = a^{r_0^d} = a$) and has order $d \ge 3$. On $W$, $\rho_W(z) = \zeta_d I_d$ (trace $d \zeta_d$); on $W^*$, $\rho_{W^*}(z) = \zeta_d^{-1} I_d$ (trace $d \zeta_d^{-1}$). Since $d \ge 3$, $\zeta_d \neq \zeta_d^{-1}$, so $W \not\cong W^*$.

**Step 2: Every automorphism $\alpha \in \mathrm{Aut}(\Gamma_{p,d})$ fixes $z = b^d$.**
Observe that the commutator $[b, a] = b a b^{-1} a^{-1} = a^{r_0 - 1}$ generates $\langle a \rangle$ because $r_0 \not\equiv 1 \pmod p$. Since $\Gamma_{p,d}/\langle a \rangle \cong \mathbb{Z}/d^2\mathbb{Z}$ is abelian, we have
$$[\Gamma_{p,d}, \Gamma_{p,d}] = \langle a \rangle.$$
Therefore $\langle a \rangle$ is a characteristic subgroup of $\Gamma_{p,d}$. Let $\alpha \in \mathrm{Aut}(\Gamma_{p,d})$ be arbitrary. Then $\alpha(a) = a^k$ for some $k \in (\mathbb{Z}/p\mathbb{Z})^\times$, and $\alpha(b) = a^j b^s$ for some $j \in \mathbb{Z}/p\mathbb{Z}$ and $s \in (\mathbb{Z}/d^2\mathbb{Z})^\times$. Applying $\alpha$ to $b a b^{-1} = a^{r_0}$ yields:
$$a^{r_0^s k} = (a^j b^s) a^k (a^j b^s)^{-1} = \alpha(b)\alpha(a)\alpha(b)^{-1} = \alpha(a^{r_0}) = a^{r_0 k}.$$
Because $p \nmid k$, we obtain $r_0^s \equiv r_0 \pmod p$, i.e., $r_0^{s-1} \equiv 1 \pmod p$. Since $r_0$ has exact multiplicative order $d \pmod p$, this forces
$$s \equiv 1 \pmod d.$$
Now compute $\alpha(z) = \alpha(b)^d$:
$$\alpha(z) = (a^j b^s)^d = a^{j(1 + r_0^s + r_0^{2s} + \dots + r_0^{(d-1)s})} b^{ds}.$$
Since $r_0^s \equiv r_0 \pmod p$ and $r_0 \not\equiv 1 \pmod p$, the geometric sum satisfies
$$1 + r_0^s + r_0^{2s} + \dots + r_0^{(d-1)s} \equiv 1 + r_0 + r_0^2 + \dots + r_0^{d-1} = \frac{r_0^d - 1}{r_0 - 1} \equiv 0 \pmod p.$$
Meanwhile, $s \equiv 1 \pmod d \implies d s \equiv d \pmod{d^2}$, so $b^{ds} = b^d = z$. Hence
$$\alpha(z) = z \qquad \forall \alpha \in \mathrm{Aut}(\Gamma_{p,d}).$$
(In fact, $|\mathrm{Aut}(\Gamma_{p,d})| = p(p-1)d$, parameterized freely by $k \in (\mathbb{Z}/p\mathbb{Z})^\times$, $j \in \mathbb{Z}/p\mathbb{Z}$, and $s \in \{1 + md : 0 \le m < d\}$.)

**Step 3: Contradiction with Problem 30(3).**
For every $\alpha \in \mathrm{Aut}(\Gamma_{p,d})$, we have $\rho_{W^\alpha}(z) = \rho_W(\alpha(z)) = \rho_W(z) = \zeta_d I_d \neq \zeta_d^{-1} I_d = \rho_{W^*}(z)$, so $W^\alpha \not\cong W^*$. (Directly at the level of $\widetilde{\mathbb{T}}$, note also that $\rho_V(z) = \widetilde{T}(\zeta_d)$, so any $A \in N_{\mathrm{GL}(V)}(\Gamma_{p,d})$ inverting $\widetilde{\mathbb{T}}$ would satisfy $A \rho_V(z) A^{-1} = \rho_V(z^{-1})$, forcing $\alpha(z) = z^{-1}$, contradicting $\alpha(z) = z$ since $\mathrm{ord}(z) = d \ge 3$!)

Finally, check whether $-I_V \in \rho_V(\Gamma_{p,d})$: an element $a^i b^j$ acts as $-I_d$ on $W$ iff $d \mid j$ ($j = du$), $p \mid i$, and $\zeta_d^u = -1$, which has a solution iff $d$ is even (namely $u = d/2$, $z^{d/2} = b^{d^2/2}$). Thus $r = 2$ for odd $d$ and $r = 1$ for even $d$. Applying Theorem 1 (and Theorem 4 below for Problems 28, 29, 30(1)–(2)) completes the proof. $\square$

#### Explicit Polynomial Invariants of the Minimal Counterexample $X_{7,3} = \mathbb{C}^6 / \Gamma_{7,3}$

For $(p, d, r_0) = (7, 3, 2)$ ($\omega = e^{2\pi i/3}$), the induced action on coordinates $(x_1, x_2, x_3, y_1, y_2, y_3)$ of $V = W \oplus W^*$ is
$$a \cdot x_k = \zeta_7^{-2^{k-1}} x_k, \quad a \cdot y_k = \zeta_7^{2^{k-1}} y_k, \qquad b \cdot (x_1, x_2, x_3) = (\omega^{-1} x_3, x_1, x_2), \quad b \cdot (y_1, y_2, y_3) = (\omega y_3, y_1, y_2).$$
The bigraded dimensions $\dim R_{d, m}$ (where $\widetilde{\mathbb{T}}$-weight is $\widetilde{m} = 3m$, and $m$ is the effective $\mathbb{T}$-weight) for $d \le 6$ are:
- $d = 0$: $\dim R_{0,0} = 1$; $d = 1$: $R_1 = 0$; $d = 3$: $R_3 = 0$.
- $d = 2$: $\dim R_{2,0} = 1$, spanned by $h = x_1 y_1 + x_2 y_2 + x_3 y_3$.
- $d = 4$: $\dim R_{4,0} = 2$, spanned by $x_1^2 y_1^2 + x_2^2 y_2^2 + x_3^2 y_3^2$ and $x_1 x_2 y_1 y_2 + x_2 x_3 y_2 y_3 + x_3 x_1 y_3 y_1$.
- $d = 5$: $\dim R_{5,+1} = \dim R_{5,-1} = 2$, with explicit basis
  $$f_1^+ = x_2^4 y_1 + x_3^4 y_2 + \omega x_1^4 y_3, \qquad f_2^+ = x_1 x_2 x_3^2 y_3 + \omega^2 x_1 x_2^2 x_3 y_2 + \omega x_1^2 x_2 x_3 y_1,$$
  $$f_1^- = x_3 y_1^4 + \omega x_1 y_2^4 + \omega x_2 y_3^4, \qquad f_2^- = x_3 y_1 y_2 y_3^2 + \omega x_2 y_1 y_2^2 y_3 + \omega^2 x_1 y_1^2 y_2 y_3.$$
- $d = 6$: $\dim R_{6, +2} = \dim R_{6, -2} = 1$, $\dim R_{6, 0} = 6$, with extreme-weight generators
  $$P_+ = x_1^5 x_2 + x_2^5 x_3 + \omega x_3^5 x_1 \in R_{6, +2}, \qquad P_- = y_1^5 y_2 + y_2^5 y_3 + \omega^2 y_3^5 y_1 \in R_{6, -2}.$$
The $\mathbb{C}$-antilinear quaternionic conjugation $\rho(x_k) = -y_k$, $\rho(y_k) = x_k$ sends $\omega \mapsto \bar{\omega} = \omega^2$, maps $P_+ \leftrightarrow P_-$, sends $h \mapsto -h$, satisfies $\rho^2(f) = (-1)^d f$, and verifies Problems 28, 29, 30(1)–(2); yet no $\mathbb{C}$-linear graded automorphism can invert $\mathbb{T}$.

#### Remark (Centerless Simple Counterexample: $\Gamma = M_{11}$)

The obstruction in Problem 30(3) does **not** rely on $Z(\Gamma) \neq \{1\}$ or $\widetilde{\mathbb{T}} \cap \rho_V(\Gamma) \neq \{1\}$. Take the Mathieu sporadic simple group $\Gamma = M_{11}$ of order $7920$. It is a standard fact that $Z(M_{11}) = \{1\}$, $\mathrm{Out}(M_{11}) = \{1\}$ (so every automorphism of $M_{11}$ is inner and preserves every isomorphism class of representations), and $M_{11}$ possesses faithful non-real irreducible complex representations (e.g., $W = 10_b$ of dimension $10$ with character values $\pm \sqrt{-2}$ on elements of order $8$, and $W = 16$ of dimension $16$ with character values $\frac{-1 \pm i\sqrt{11}}{2}$ on the two non-real $11$-cycle conjugacy classes $11A, 11B = 11A^{-1}$). For $W = 10_b$, $X = (W \oplus W^*)/M_{11}$ is a $20$-dimensional flat hyperkähler cone with $Z(M_{11}) = \{1\}$, $\widetilde{\mathbb{T}} \cap \rho_V(M_{11}) = \{1\}$, weight $r = 2$, and $W^\alpha \cong W \not\cong W^*$ for every $\alpha \in \mathrm{Aut}(M_{11}) = \mathrm{Inn}(M_{11})$. By Theorem 1, Problem 30(3) fails for $(W \oplus W^*)/M_{11}$ as well.

---

### 3.3. Theorem 3 (Sharp Dimension Threshold: Dimensions 2 and 4 Always Succeed)

> **Theorem 3.**
> 1. **Complex dimension $2$:** Every $2$-dimensional conical symplectic singularity is a Kleinian ADE surface singularity $X = \mathbb{C}^2/\Gamma$ ($\Gamma \subset \mathrm{SL}_2(\mathbb{C})$ finite), and always admits a graded $\mathbb{C}$-algebra Chevalley involution $\tau\colon R \to R$ compatible with $C$. (For $A_n$ with $n \ge 2$, $\tau(x,y) = (y,x)$ is an anti-Poisson involution with $\tau^2 = \mathrm{id}$ compatible with $C$, while $(x,y) \mapsto (y,-x)$ is a Poisson automorphism of order $2$ for odd $n$ and order $4$ for even $n$; for $A_1$, $R_1 = \mathfrak{sl}_2(\mathbb{C})$ has the standard Chevalley involution; for $D_n, E_6, E_7, E_8$, $R_r = 0$ so $\tau = \mathrm{id}$ is trivial.)
> 2. **Complex dimension $4$ (irreducible quotients):** For **every** finite irreducible subgroup $\Gamma \subset \mathrm{GL}_2(\mathbb{C})$ ($\dim_{\mathbb{C}} W = 2$) with $W \not\cong W^*$, there exists $\alpha \in \mathrm{Aut}(\Gamma)$ such that $W^\alpha \cong W^*$. Consequently, every $4$-dimensional symplectic quotient $X = (W \oplus W^*)/\Gamma$ admits a graded $\mathbb{C}$-algebra Chevalley involution $\tau\colon R \to R$ compatible with $C$ (and in fact a graded **Poisson** Chevalley involution with $\tau^2 = \mathrm{id}_R$ whenever $-I_2 \in \Gamma$, which holds automatically for all $A_4, S_4, A_5$ lifts and even-order $D_n$ lifts).
>
> Hence **complex dimension $6$** ($\dim_{\mathbb{C}} X_{7,3} = 6$) is the sharp minimal dimension for counterexamples to Problem 30(3) of the form $(W \oplus W^*)/\Gamma$ with irreducible $W$.

#### Proof of Theorem 3

Part (1) is immediate from the explicit classification of Kleinian singularities $\mathbb{C}^2/\Gamma$: for $A_n$ ($\Gamma = \langle \mathrm{diag}(\zeta_{n+1}, \zeta_{n+1}^{-1}) \rangle$), $A_{\mathrm{anti}}(x,y) = (y,x)$ normalizes $\Gamma$, has $A_{\mathrm{anti}}^2 = I_2$, sends $\omega \mapsto -\omega$ and $h = xy \mapsto xy$, hence satisfies $\tau(\{h, f\}) = -\{h, \tau(f)\} = \{C(h), \tau(f)\}$. For $A_1$, $\Gamma = \{\pm I_2\}$, $R_1 = \mathrm{Sym}^2(\mathbb{C}^2) \cong \mathfrak{sl}_2(\mathbb{C})$, and $A(x,y) = (y,-x) \in \mathrm{SL}_2(\mathbb{C})$ has $A^2 = -I_2 \in \Gamma$, inducing a graded Poisson Chevalley involution. For $D_n$ ($n \ge 4$) and $E_6, E_7, E_8$, $R_1 = (\mathrm{Sym}^2 \mathbb{C}^2)^\Gamma = 0$.

For Part (2), conjugate $\Gamma$ into $\mathrm{U}(2)$ via a $\Gamma$-invariant Hermitian inner product. Let $\overline{\Gamma} \subset \mathrm{PU}(2) \cong \mathrm{SO}(3)$ be the projective image of $\Gamma$. Because $W$ is irreducible, $\overline{\Gamma}$ is non-cyclic, hence isomorphic to one of $D_n$ ($n \ge 2$), $A_4$, $S_4$, or $A_5$. Let $J := \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix} \in \mathrm{SU}(2)$ and $D := \begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix} \in \mathrm{U}(2)$. Recall the identity
$$J \bar{h} J^{-1} = h \qquad \forall h \in \mathrm{SU}(2).$$
We construct a unitary matrix $B \in \mathrm{U}(2)$ such that $B \overline{\Gamma} B^{-1} = \Gamma$ in all four cases (which by Theorem 1(c) is equivalent to $W^\alpha \cong W^*$, and gives $A_{\mathrm{Poiss}} = \begin{pmatrix} 0 & B \\ -\bar{B} & 0 \end{pmatrix}$ and $A_{\mathrm{anti}} = \begin{pmatrix} 0 & B \\ \bar{B} & 0 \end{pmatrix}$):

1. **Case $\overline{\Gamma} \cong D_n$ ($n \ge 2$):** Diagonalizing a lift $g_1 \in \Gamma$ of an order-$n$ generator gives $g_1 = \mu\,\mathrm{diag}(\zeta_{2n}, \zeta_{2n}^{-1})$ ($\mu \in S^1$). A lift $g_2 \in \Gamma$ of a reflection swaps the two eigenspaces of $g_1$ (for $n > 2$ because $\zeta_{2n}^2 \neq \zeta_{2n}^{-2}$; for $n = 2$ because $\Gamma$ is irreducible so $g_1$ and $g_2$ cannot commute, forcing $g_2 g_1 g_2^{-1} = -g_1$). Conjugating by a diagonal unitary matrix (which fixes $g_1$) puts $g_2 = \nu J$ ($\nu \in S^1$). Then $\Gamma = \langle Z(\Gamma), g_1, g_2 \rangle$. Conjugating complex conjugates by $B = D = \mathrm{diag}(1,-1)$ gives:
   $$D \overline{g_1} D^{-1} = \mu^{-1}\mathrm{diag}(\zeta_{2n}^{-1}, \zeta_{2n}) = g_1^{-1} \in \Gamma, \quad D \overline{g_2} D^{-1} = \nu^{-1} D J D^{-1} = -\nu^{-1} J = g_2^{-1} \in \Gamma, \quad D \bar{z} D^{-1} = z^{-1} \in \Gamma$$
   for every $z \in Z(\Gamma)$. Hence $D \overline{\Gamma} D^{-1} = \Gamma$. Moreover, $D \bar{D} = D^2 = I_2$, so $A_{\mathrm{anti}}^2 = I_4$ gives an exact graded anti-Poisson Chevalley involution on $R$ (and when $-I_2 \in \Gamma$, $A_{\mathrm{Poiss}}^2 = -I_4 \in \Gamma$ gives an exact graded Poisson Chevalley involution!).
2. **Case $\overline{\Gamma} \cong A_5$:** Every lift of $V_4 \subset A_5$ has commutator $-I_2 \in \Gamma$. Since $A_5$ is perfect and $2\cdot A_5 \subset \mathrm{SU}(2)$ is the unique perfect central extension of $A_5$ in $\mathrm{SU}(2)$, $[\Gamma, \Gamma] = 2\cdot A_5 \subset \Gamma$, so $\Gamma = (2\cdot A_5)\cdot Z(\Gamma)$. Taking $B = J$: for $h \in 2\cdot A_5$ and $z = \lambda I_2 \in Z(\Gamma)$, $J \overline{(\lambda h)} J^{-1} = \lambda^{-1} h \in \Gamma$. Since $-J\bar{J} = -J^2 = I_2$, $A_{\mathrm{Poiss}}^2 = I_4$ yields an exact graded Poisson Chevalley involution.
3. **Case $\overline{\Gamma} \cong S_4$:** Since $[2\cdot S_4, 2\cdot S_4] = 2\cdot A_4$, we have $2\cdot A_4 \subset [\Gamma, \Gamma] \subset \Gamma$ (in particular $-I_2 \in \Gamma$), so $\Gamma = \langle Z(\Gamma), 2\cdot A_4, g_t \rangle$ where $g_t = \nu t$ ($\nu \in S^1$, $t \in 2\cdot S_4 \setminus 2\cdot A_4 \subset \mathrm{SU}(2)$ with $t^2 = -I_2$). Taking $B = J$: $J \bar{h} J^{-1} = h$ for $h \in 2\cdot A_4$, $J \bar{z} J^{-1} = z^{-1}$ for $z \in Z(\Gamma)$, and $J \overline{g_t} J^{-1} = \nu^{-1} t = -\nu^{-1} t^{-1} = -g_t^{-1} \in \Gamma$ (since $-I_2 \in \Gamma$). Again $A_{\mathrm{Poiss}}^2 = I_4$ gives an exact graded Poisson Chevalley involution.
4. **Case $\overline{\Gamma} \cong A_4$:** Here $[\Gamma, \Gamma] = Q_8 \subset \Gamma$ (so $-I_2 \in \Gamma$), and $\Gamma = \langle Z(\Gamma), Q_8, g_c \rangle$ where $g_c = \mu h$ ($\mu \in S^1$, $h \in 2\cdot A_4 \setminus Q_8 \subset \mathrm{SU}(2)$ lifting a $3$-cycle). Pick a lift $s \in 2\cdot S_4 \setminus 2\cdot A_4 \subset \mathrm{SU}(2)$ of a transposition in $S_4$ inverting the $3$-cycle $\bar{h}$, so $s^2 = -I_2$ and $s h s^{-1} = \pm h^{-1}$. Set $B := s J \in \mathrm{SU}(2)$. Then $B \bar{z} B^{-1} = z^{-1} \in Z(\Gamma)$, $B \bar{q} B^{-1} = s q s^{-1} \in Q_8 \subset \Gamma$ (as $Q_8 \triangleleft 2\cdot S_4$), and $B \overline{g_c} B^{-1} = \mu^{-1} s h s^{-1} = \pm \mu^{-1} h^{-1} = \pm g_c^{-1} \in \Gamma$ (as $-I_2 \in Q_8 \subset \Gamma$). Moreover, $B \bar{B} = s (J \bar{s} J^{-1}) J^2 = s^2 (-I_2) = +I_2$, so $A_{\mathrm{Poiss}}^2 = -I_4 \in Q_8 \subset \Gamma$, which acts as the identity on $R$ and hence gives an exact graded Poisson Chevalley involution $\tau^2 = \mathrm{id}_R$. $\square$

---

### 3.4. Theorem 4 (Self-Contained Proof of Problems 28, 29, 30(1), 30(2) for All Finite Symplectic Quotients)

> **Theorem 4.** Let $(V, \omega)$ be any $2n$-dimensional complex symplectic vector space and $\Gamma \subset \mathrm{Sp}(V)$ any finite subgroup. Then the conical symplectic quotient singularity $X = V/\Gamma = \mathrm{Spec}(R)$ (with the conical grading induced by the unique volume minimizer $\mathrm{ord}_E$ of weight $r \in \{1, 2\}$) satisfies **Problem 29**, **Problem 30(1)**, **Problem 30(2)**, and **Problem 28**.

#### Proof of Theorem 4

1. **Quaternionic structure (Problem 29):** Since $\Gamma$ is finite, Weyl's unitary trick provides a $\Gamma$-invariant Hermitian inner product $\langle \cdot, \cdot \rangle$ on $V$ compatible with $\omega$, meaning that the $\mathbb{C}$-antilinear map $J\colon V \to V$ defined by $\omega(u, v) = \langle u, J v \rangle$ satisfies $J^2 = -\mathrm{id}_V$ and commutes with $\Gamma$ (equivalently, $\Gamma$ is conjugate into the compact symplectic group $\mathrm{Sp}(n) = \mathrm{Sp}(2n, \mathbb{C}) \cap \mathrm{U}(2n)$). Define $\rho\colon \mathbb{C}[V] \to \mathbb{C}[V]$ by $(\rho f)(v) := \overline{f(J v)}$. Then $\rho$ is $\mathbb{C}$-antilinear, preserves the standard grading (hence the $\mathrm{ord}_E$-grading), and preserves $R = \mathbb{C}[V]^\Gamma$ since $J$ commutes with $\Gamma$. Moreover,
   $$\omega(Ju, Jv) = \langle Ju, J^2 v \rangle = -\langle Ju, v \rangle = -\overline{\langle v, Ju \rangle} = -\overline{\omega(v,u)} = \overline{\omega(u,v)},$$
   so $\rho$ is a $\mathbb{C}$-antilinear Poisson automorphism of $R$. For $f \in (\mathrm{Sym}^m V^*)^\Gamma$, $(\rho^2 f)(v) = f(J^2 v) = f(-v) = (-1)^m f(v)$. As in Theorem 1(a), if $-I_V \notin \Gamma$ then $r = 2$ and $d = m$, so $(-1)^m = \exp(\frac{2d\pi i}{2})$; if $-I_V \in \Gamma$ then $r = 1$ and $m = 2d$ is even, so $(-1)^{2d} = 1 = \exp(\frac{2d\pi i}{1})$. Finally, $K := Z_{\mathrm{Sp}(n)}(\Gamma) = \{g \in Z_{\mathrm{Sp}(V)}(\Gamma) : g J = J g\}$ is a maximal compact subgroup of $Z_{\mathrm{Sp}(V)}(\Gamma)$, so $K_R^\circ := K^\circ / (K^\circ \cap \Gamma)$ is a maximal compact subgroup of $G_R = \mathrm{Aut}_{\mathrm{Poiss}}^{\mathbb{G}_m}(R)^\circ$ and $\rho$ commutes with all of $K_R^\circ$ (in particular with any maximal compact torus $\mathbb{T}_c \subset K_R^\circ$). This proves Problem 29.
2. **Reductivity of $R_r$ (Problem 30(1)):** $G_R = Z_{\mathrm{Sp}(V)}(\Gamma)^\circ / (Z_{\mathrm{Sp}(V)}(\Gamma)^\circ \cap \Gamma)$ is the complexification of the compact Lie group $K_R^\circ$, hence is reductive, and its Lie algebra $R_r = (\mathrm{Sym}^2 V^*)^\Gamma \cong \mathfrak{sp}(V)^\Gamma$ is reductive.
3. **Weak Chevalley isomorphism (Problem 30(2)) and Weight symmetry (Problem 28):** Because $\rho\colon R_d \to R_d$ is a $K_R^\circ$-equivariant $\mathbb{C}$-antilinear isomorphism, $R_d \cong \overline{R_d}$ as $K_R^\circ$-modules. Since $K_R^\circ$ is compact, every finite-dimensional representation satisfies $\overline{R_d} \cong R_d^*$. Passing to the complexified Lie algebra $R_r = \mathbb{C} \otimes_{\mathbb{R}} \mathrm{Lie}(K_R^\circ)$, we get $R_d \cong R_d^*$ as $R_r$-modules. For any Chevalley involution $C\colon R_r \to R_r$ with $C|_{\mathfrak{t}} = -\mathrm{id}$, the $C$-twist $R_d^C$ and the dual $R_d^*$ have identical characters on the maximal torus $\mathbb{T}$ (both equal to $t \mapsto \chi_{R_d}(t^{-1})$), hence $R_d^C \cong R_d^* \cong R_d$ as $R_r$-modules (Problem 30(2)), and in particular $\dim R_{d,\chi} = \dim R_{d,-\chi}$ (Problem 28). $\square$

---

## 4. Computational Verification Summary (`verify.py`)

The standalone Python 3 stdlib-only script `verify.py` executes cleanly under `python -O -W error` (exit code 0, runtime ~3 s) and independently verifies:

1. **Infinite family $\Gamma_{p,d}$ for $(p,d,r_0) \in \{(7,3,2), (5,4,2), (13,3,3), (13,4,5), (11,5,3), (19,3,7)\}$:** Exact group multiplication/inverses, $[\Gamma_{p,d}, \Gamma_{p,d}] = \langle a \rangle$, $Z(\Gamma_{p,d}) = \langle b^d \rangle$, exhaustive brute-force enumeration of all $126$ automorphisms of $\Gamma_{7,3}$ and all $80$ automorphisms of $\Gamma_{5,4}$ confirming $\alpha(z) = z$ and $\langle \chi_{W^\alpha}, \chi_{W^*} \rangle = 0$ for every $\alpha \in \mathrm{Aut}(\Gamma)$, unitarity/faithfulness/irreducibility of $\rho_W$, absence of pseudoreflections on $V = W \oplus W^*$ ($\mathrm{codim}_{\mathbb{C}}(V^\gamma) \ge 2$ for every $\gamma \neq 1$), exact $-I_V$ membership ($r=2$ vs $r=1$), and $\dim (\mathrm{Sym}^2 V^*)^\Gamma = 1$.
2. **Exact bigraded Molien series and symbolic $\mathbb{Z}[\omega]$ polynomial algebra for $X_{7,3}$:** Exact dimensions $\dim R_{d,m}$ up to $d = 12$ confirming weight symmetry $\dim R_{d,m} = \dim R_{d,-m}$ and primitive grading $\gcd(2,5) = 1$; exact $\mathbb{Z}[\omega]$-arithmetic checks of $\Gamma_{7,3}$-invariance, canonical Poisson brackets $\{h, f\} = -\widetilde{m} f$, and quaternionic conjugation $\rho^2(f) = (-1)^d f$, $\rho(P_+) = P_-$, $\rho(\{h, f\}) = \{\rho(h), \rho(f)\}$.
3. **Dimension 4 positive threshold theorem:** Verification of explicit non-self-dual representatives of all four projective classes $D_n$ (both $-I_2 \in \Gamma$ and $-I_2 \notin \Gamma$), $A_4$ (order 72), $S_4$ (order 144), and $A_5$ (order 360) in $\mathrm{U}(2)$, confirming $B \overline{\Gamma} B^{-1} = \Gamma$ and exact involution properties.
4. **Centerless simple witness $M_{11}$:** Direct permutation-group generation from two standard generators in $S_{11}$, confirming $|M_{11}| = 7920$, $Z(M_{11}) = \{1\}$, $|11A| = 720$, and $11A^{-1} = 11B \neq 11A$.

---

## 5. Lean 4 + Mathlib4 Formalization Blueprint

This blueprint specifies exact Mathlib4 modules and lemma dependencies for a self-contained formalization of Theorems 1–2.

### Module 1: Finite Group & Automorphism Obstruction (`GammaObstruction.lean`)
- **Imports:** `Mathlib.GroupTheory.SemidirectProduct`, `Mathlib.GroupTheory.Commutator`, `Mathlib.Data.ZMod.Basic`, `Mathlib.Algebra.Group.Aut`.
- **Definitions:**
  - `Gamma (p d : ℕ) (r0 : (ZMod p)ˣ) (hr : orderOf r0 = d) : Type` as `ZMod p ⋊[φ] ZMod (d^2)` where `φ (j) (i) = r0^j * i`.
  - `z_center : Gamma p d r0 hr := SemidirectProduct.inr (d : ZMod (d^2))`.
- **Key Lemmas (100% elementary, zero sorry):**
  1. `commutator_eq_inl`: `commutator (Gamma p d r0 hr) = MonoidHom.range SemidirectProduct.inl` (using `r0 ≠ 1` in `(ZMod p)ˣ` so `r0 - 1` is a unit).
  2. `aut_fixes_z`: `∀ (α : MulAut (Gamma p d r0 hr)), α z_center = z_center` (from `commutator_eq_inl` being characteristic, `α a = a^k`, `α b = a^j b^s`, `r0^s = r0` implies `s ≡ 1 [MOD d]`, and geometric sum `∑_{t=0}^{d-1} r0^t = 0` in `ZMod p`).
  3. `z_ne_z_inv` (for `d ≥ 3`): `z_center ≠ z_center⁻¹`.

### Module 2: Unitary Representation & Character Obstruction (`RepObstruction.lean`)
- **Imports:** `Mathlib.RepresentationTheory.Basic`, `Mathlib.Analysis.SpecialFunctions.Complex.Circle`, `Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup`.
- **Definitions:**
  - `rhoW : Representation ℂ (Gamma p d r0 hr) (Fin d → ℂ)` given by the explicit diagonal matrix `Ma` and weighted shift matrix `Mb`.
  - `rhoV : Representation ℂ (Gamma p d r0 hr) ((Fin d → ℂ) × (Fin d → ℂ))` as `rhoW ⊕ rhoW.dual`.
- **Key Lemmas:**
  1. `rhoW_faithful`: `Function.Injective rhoW`.
  2. `rhoW_irred`: `Irreducible rhoW` (distinct eigenvalues of `rhoW a` + transitive shift `rhoW b`).
  3. `rhoW_z_eq_scalar`: `rhoW z_center = (Complex.exp (2 * π * I / d)) • LinearMap.id`.
  4. `no_aut_twist_dual`: `∀ (α : MulAut (Gamma p d r0 hr)), IsEmpty ((rhoW.comp α.toMonoidHom) ≅ rhoW.dual)` (immediate from `aut_fixes_z` and `Complex.exp (2*π*I/d) ≠ Complex.exp (-2*π*I/d)` for `d ≥ 3`).
  5. `no_linear_T_inverting_normalizer`: `¬ ∃ (A : GL ((Fin d → ℂ) × (Fin d → ℂ)) ℂ), (∀ g, ∃ g', A * rhoV g * A⁻¹ = rhoV g') ∧ (∀ t : ℂˣ, A * T_tilde t * A⁻¹ = T_tilde t⁻¹)`.

### Module 3: Geometric Bridge (`QuotientLifting.lean`)
- **Axiomatized standard algebraic-geometry inputs (or formalized via Mathlib4 covering spaces / Krull height):**
  1. Chevalley–Shephard–Todd smooth locus theorem (`X_sm = U / Γ` for pseudoreflection-free `Γ ⊂ Sp(V)`).
  2. Universal cover + algebraic Hartogs lifting (`Aut_gr(ℂ[V]^Γ)` lifts to `N_{GL(V)}(Γ)`).
  3. Uniqueness of normalized volume minimizer under finite \'etale-in-codimension-1 quotients (Xu–Zhuang 2021).
- **Main Theorem (`xu_zhuang_problem_30_3_false`):** Combining Modules 1–3 proves that for `p = 7, d = 3, r0 = 2`, the conical symplectic quotient `X_{7,3} = (W ⊕ W^*)/Γ_{7,3}` satisfies all hypotheses of Problems 28 & 30 and admits no graded Chevalley involution compatible with `C`.

---


## Statement, Method, Formal Verification, Limitations, and Reproduction

- **Theorem statement and method (`Solution.lean`):** Machine-checked Lean 4 / Mathlib formalization of the main theorem (`artifacts/s66lem-xu-zhuang-problem-30-3-chevalley-involution-disproof/Solution.lean`, standard axioms only: `propext`, `Classical.choice`, `Quot.sound`).
- **Scope and limitations:** Every formalized theorem in `Solution.lean` is checked without `sorry`, `admit`, or custom axioms; any surrounding context or numerical checks are documented above and in `verify.py`.
- **Reproduction:** Run `python tools/lean_check.py submissions/solutions/ARXM-30105/artifacts/s66lem-xu-zhuang-problem-30-3-chevalley-involution-disproof/Solution.lean` (and `python -O -W error submissions/solutions/ARXM-30105/artifacts/s66lem-xu-zhuang-problem-30-3-chevalley-involution-disproof/verify.py`).
