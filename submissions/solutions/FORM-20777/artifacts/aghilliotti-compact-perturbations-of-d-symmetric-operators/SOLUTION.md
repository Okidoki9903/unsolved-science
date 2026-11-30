# Compact perturbations of D-symmetric operators are not norm closed

Let $H$ be a separable infinite-dimensional complex Hilbert space. For $T\in\mathcal B(H)$, put $\delta_T(X)=TX-XT$. An operator is D-symmetric if the operator-norm closures of the ranges of $\delta_T$ and $\delta_{T^*}$ are equal. Write
$$
\mathcal S=\{T+K:T\text{ is D-symmetric},\ K\in\mathcal K(H)\}.
$$
We answer the norm-closure question of Anderson–Bunce–Deddens–Williams, §6(b), as restated by Mecheri on p. 80. The set $\mathcal S$ is not norm closed. It is also not norm dense, contrary to Mecheri's Theorem 2.7. A two-level operator gives an exact distance of $1/2$ from $\mathcal S$. [Original §6(b)](https://acta.bibl.u-szeged.hu/14675/1/math_040_fasc_003_004_211-227.pdf#page=16) · [Mecheri, pp. 80–81](https://ftp5.gwdg.de/pub/EMIS/journals/BJMA/tex_v2_n1_a11.pdf#page=3)

## A norm limit that admits no compact repair

Identify $H=\bigoplus_{j=0}^{\infty}E_j$ with all $E_j$ copies of one separable infinite-dimensional Hilbert space $E$. Let $U_j$ be the isometry from level $E_j$ to level $E_{j+1}$ given by the fixed identification, extended by zero on the other levels. For $0<\varepsilon\le1$, let $S_\varepsilon$ be the shift with first weight $\varepsilon$ and all subsequent weights 1. Its scalar-multiplicity counterpart differs from the unilateral shift by rank one and is similar to it. Indeed conjugation by the invertible diagonal $\operatorname{diag}(\varepsilon^{-1},1,1,\ldots)$ turns the unilateral shift into the weighted shift. It satisfies both hypotheses of Stampfli's Theorem 12, since $I-S_\varepsilon^*S_\varepsilon$ on the scalar counterpart has rank at most one. Thus the infinite-multiplicity $S_\varepsilon$ is D-symmetric. Stampfli gave the finite-multiplicity analogue of the limiting degeneration on p. 263. Infinite multiplicity is essential here because it makes the defect survive every compact perturbation. [Stampfli, Theorem 12 and preceding example](https://msp.org/pjm/1979/82-1/pjm-v82-n1-p22-s.pdf#page=12)

Let $S_0$ be the same shift with first weight zero. We have $S_\varepsilon-S_0=\varepsilon U_0$ and $\|S_\varepsilon-S_0\|=\varepsilon$. If $P_j$ is the orthogonal projection onto level $E_j$, then $P_1S_0=0=S_0P_0$. For every $X$,
$$
P_1 \delta_{S_0}(X)P_0=0 .
$$
If $A=S_0+C$ with $C$ compact, the same compression of every member of $\overline{\operatorname{ran}\delta_A}$ is compact. This follows since $CX-XC$ is compact, compression is norm-continuous, and the compact ideal is closed.

In the adjoint derivation take $X=U_1U_0$. Since $S_0^*U_1$ is the identity on the image level of $U_0$ and $S_0^*P_0=0$, we get
$$
P_1\delta_{S_0^*}(U_1U_0)P_0=U_0.
$$
The right side maps an orthonormal basis to an orthonormal sequence, so it is noncompact. Replacing $S_0$ by $A=S_0+C$ changes this compression by a compact operator. Here compactness of the Hilbert adjoint follows from finite-rank approximation: if a finite net for the compact image of the unit ball spans a subspace with orthogonal projection $F$, then $FC$ approximates $C$ in norm. Taking adjoints gives finite-rank approximations to $C^*$. Thus $\overline{\operatorname{ran}\delta_{A^*}}\ne\overline{\operatorname{ran}\delta_A}$ for every compact $C$. It follows that $S_0\notin\mathcal S$ while $S_\varepsilon\in\mathcal S$ for every $0<\varepsilon\le1$.

## Direct proof for the approximating shifts

For the stated one-weight family, the D-symmetry of the positive-weight shifts can also be checked directly. Fix $S=S_\varepsilon$ with $\varepsilon>0$, put $L=(S^*S)^{-1}S^*$, and put $R=L^*$. Then $LS=1=S^*R$. The powers of $S,L,R,S^*$ are uniformly bounded by $M=\max(1,\varepsilon,\varepsilon^{-1})$ because each nonzero shift path crosses the exceptional weight at most once.

Consider a single column $B=BP_j$. For $k\ge0$ one has
$$
\begin{aligned}
\delta_S(-S^kBL^{k+1})&=S^kBL^k-S^{k+1}BL^{k+1},\\
\delta_{S^*}(R^{k+1}B(S^*)^k)&=R^kB(S^*)^k-R^{k+1}B(S^*)^{k+1}.
\end{aligned}
$$
In the first line let $A_k=S^kBL^k$, and in the second let $A_k=R^kB(S^*)^k$. In both cases $A_0=B$, each $B-A_k$ is in the relevant derivation range by telescoping, and $A_k=A_kP_{j+k}$ with $\|A_k\|\le M^2\|B\|$. The disjoint input levels and the scalar Cauchy–Schwarz inequality give
$$
\left\|\frac1n\sum_{k=1}^n A_k\right\|\le\frac{M^2\|B\|}{\sqrt n}.
$$
Thus each norm closure contains all single columns and, by taking adjoints and interchanging the two derivations, all single rows. Finally,
$$
\delta_{S^*}(-SXS)=\delta_S(X)+(I-S^*S)XS-SX(I-SS^*).
$$
The first correction has its image in level 0. The second has its input in levels 0 and 1. Both belong to the adjoint derivation's closed range, so it contains the range of $\delta_S$. Taking adjoints gives the reverse inclusion. This argument works for all $\varepsilon>0$.

## A sharp excluded ball

On $H=E\oplus E$, let $N(u,v)=(v,0)$. We prove $\operatorname{dist}(N,\mathcal S)=1/2$. The upper bound follows from $B=(N+N^*)/2$ being selfadjoint and $\|N-B\|=1/2$.

For the lower bound take $B\in\mathcal S$ and write $B=T+K$ with $T$ D-symmetric. Write $\pi$ for the Calkin quotient. Anderson–Bunce–Deddens–Williams, Theorem 2.8(a) and Corollary 3.6, imply that $C^*(1,\pi(T))$ has a character. To apply them, take a faithful state on the separable unital algebra $C^*(1,\pi(T))$. Its faithful cyclic GNS representation, composed with $\pi$ on $C^*(1,T)$, annihilates the compact elements there. Theorem 2.8(a) says the represented $T$ is D-symmetric. Corollary 3.6 then supplies the character, which transports along the faithful representation. The equality $\pi(B)=\pi(T)$ puts the character on $C^*(1,\pi(B))$. [Theorem 2.8 and Corollary 3.6](https://acta.bibl.u-szeged.hu/14675/1/math_040_fasc_003_004_211-227.pdf)

Let this character send $\pi(B)$ to $\lambda$. Extend the character to a state on the Calkin algebra and compose with $\pi$ to obtain a state $\varphi$ on $\mathcal B(H)$. Set $X=B-\lambda I$, $D=N-B$, and $\eta=\|D\|$. The character identity gives $\varphi(X^*X)=\varphi(XX^*)=0$. The Cauchy–Schwarz inequality for positive functionals makes each mixed term in the two expansions involving $X,D$ vanish, so
$$
\varphi((N-\lambda I)^*(N-\lambda I))+
\varphi((N-\lambda I)(N-\lambda I)^*)
=\varphi(D^*D)+\varphi(DD^*)\le 2\eta^2.
$$
For the opposite bound, $P=NN^*$ and $Q=N^*N$ are complementary projections and $N=PNQ$. Consequently
$$
|\varphi(N)|^2\le\varphi(P)\varphi(Q)\le1/4
$$
by Cauchy–Schwarz applied to $P^*N$. Expanding the left side of the previous displayed equality gives
$$
1+2|\lambda|^2-4\operatorname{Re}(\overline\lambda\,\varphi(N))
\ \ge\ 1+2|\lambda|^2-2|\lambda|
\ =\ \tfrac12+2(|\lambda|-\tfrac12)^2
\ \ge\ \tfrac12.
$$
Thus $\eta\ge1/2$, as claimed. The contradiction to norm density concerns the set in Mecheri's actual Theorem 2.7. In its similarity step, the adjoint of a general similarity $U^{-1}TU$ is $(U^*)T^*(U^{-1})^*$, whereas the proof uses $U^{-1}T^*U$. Stampfli already observed that D-symmetry need not survive similarity. [Mecheri, proof of Theorem 2.7, step 2](https://ftp5.gwdg.de/pub/EMIS/journals/BJMA/tex_v2_n1_a11.pdf#page=4) · [Stampfli, immediately before Theorem 12](https://msp.org/pjm/1979/82-1/pjm-v82-n1-p22-s.pdf#page=12)


## Reproducing the verification

`Nonclosure.lean` uses Lean 4.36.0 and Mathlib 4.36.0. It constructs the shift and its matrix blocks on the actual Hilbert sum, proves that the displayed compression obstructs **every** compact repair, and proves nonclosure via continuity of the concrete one-weight family. Its final theorem takes the classical Schauder adjoint-compactness result and the positive-weight D-symmetry result as explicit hypotheses. The discussion above proves or cites those two inputs. All infinite-multiplicity hypotheses are explicit through $E$ being infinite-dimensional. The Calkin character and distance proof are verified in the manuscript.

See also Bouhafsi–Ech-chad–Zouaki, Examples 2.10–2.11, for distinct separation examples using bilateral shifts, and Sahtouti–Morjane–Ech-Chad, Theorem 2.4, for the original scalar zero-weight example in the setting of Aluthge transforms. [Bouhafsi–Ech-chad–Zouaki](https://doi.org/10.15446/recolma.v56n2.108371) · [Sahtouti–Morjane–Ech-Chad](https://www.periodicos.uem.br/ojs/index.php/BSocParanMat/article/view/81695)
