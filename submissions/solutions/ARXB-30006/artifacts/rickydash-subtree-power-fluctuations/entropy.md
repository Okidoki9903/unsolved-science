# The joint Sackin, Colless and cophenetic limit at the critical parameter

Let $D_n$ be Sackin's sum of leaf depths, $C_n$ Colless's sum of absolute child-size differences, and $\Phi_n$ the total cophenetic index with root depth zero. Song proves marginal convergence for these statistics and asks for a continuum identification and for a joint limit in §12(1,3). The marginal limit of the two centered indices is already known to be the same non-Gaussian law. The question is whether their leading fluctuations on the **same** tree agree, and how they depend on the cophenetic index. [Song, Theorems F and 10.4, Remark 10.3(2), §12](https://doi.org/10.5281/zenodo.23201157)

Use the coupling and notation in `proof.md`. Write $z=\zeta(2)$, $e(u)=-u\log u-(1-u)\log(1-u)$, continuously extended by zero at 0 and 1. For the common fragmentation define its entropy $E(t)=-\sum_jX_j(t)\log X_j(t)$ and

$$W=\lim_{t\to\infty}\big(t-E(t)/z\big)\qquad\text{in }L^2.$$

Then, jointly in mean square,

$$\left(\frac{D_n-\mathbb ED_n}{n\log n},\frac{C_n-\mathbb EC_n}{n\log n},\frac{\Phi_n}{n^2\log n}\right)
\longrightarrow (W,W,I_2/2).$$

In particular, the centered Sackin–Colless difference divided by $n\log n$ vanishes in $L^2$. The limiting covariance of either centered coordinate with the cophenetic coordinate is $1/\pi^2$. This representation specifies a joint law on the published continuum tree. The full joint distribution need not have an elementary density. The discrete index conventions and the Poisson construction below are those of the cited papers. [Critical fragmentation construction](https://arxiv.org/abs/2412.09655) · [General homogeneous-fragmentation martingales](https://doi.org/10.1112/S0024610705006423)

## Split innovations

For either $A=D$ or $A=C$, let $m_k=\mathbb E A_k$. Define the innovation at a split $k\to i,k-i$ by $d_A(k,i)=m_i+m_{k-i}+g_A(k,i)-m_k$, with $g_D=k$ and $g_C=|k-2i|$. Its conditional mean under the discrete split law is zero. Summing over internal clades telescopes to $A_n-m_n$, since $m_1=0$. Set $d_A(k,0)=d_A(k,k)=0$ for ineffective splits. Song's Theorem C(ii) and Corollary 9.4 give

$$m_k=\frac{k\log^2 k}{2z}+b_A k\log k+O(k).$$

The constants $b_D,b_C$ may differ. Expanding the two children around $\log k$ gives, uniformly in $1\le i<k$,

$$d_A(k,i)=-\frac{k\log k}{z}\,e(i/k)+O(k).$$

Indeed the second-order remainder from the leading term is $O(k)$ since $v\log^2v+(1-v)\log^2(1-v)$ is bounded. The $b_A$ term contributes $-b_Ake(v)$, the two tolls are bounded by $k$ and the mean remainders contribute $O(k)$. This estimate is also explicit in Song's equation (10.5). [Primary source for the finite mean expansion](https://doi.org/10.5281/zenodo.23201157)

In the Poisson paintbox construction of the common fragmentation a block of mass $x$ is marked with proportion $u$ at intensity $dt\,\nu(du)$. Given the pre-split partition, each of its sampled labels independently goes to the first child with probability $u$. A block containing $k$ sampled labels has first-child occupancy $J\sim\mathrm{Bin}(k,u)$. The integrated intensity of $1\le J<k$ is $H_{k-1}$ with the required split law. One may take a fresh sequence of independent uniform marks at each split, which realizes all finite restrictions simultaneously. Write $\widetilde N$ for the compensated Poisson integrals over these events, including the labels' marks. The statistic $(A_n-m_n)/(n\log n)$ equals the compensated integral of $d_A(k,J)/(n\log n)$, since its predictable drift is zero separately for each block.

Replace that integrand by $-z^{-1}(k/n)(\log k/\log n)e(J/k)$ for $k\ge2$, and zero for smaller blocks. The remainder is supported on effective splits and bounded by $Kk/(n\log n)$ there. Its terminal mean square is bounded by

$$\frac{K^2}{\log^2 n}\int_0^\infty\mathbb E\sum_{k\ge2}(k/n)^2 H_{k-1}\,dt=O(1/\log n),$$

using the two-tag bound $\mathbb E A_{n,2}(t)\le2e^{-t}$ from `proof.md`. The replacement is identical for the two indices. This already proves that their normalized difference has mean square $O(1/\log n)$.

## Convergence on the continuum tree

The replacement integrals converge in $L^2$ to the common compensated integral with integrand $-xe(u)/z$. Here is a direct check for the infinitely many possible blocks and small splits. There is a universal $K$ such that $e(v)^2\le K v(1-v)$ on $[0,1]$ by continuity and the endpoint asymptotics. For $k\ge2$ this gives $\mathbb E[e(J/k)^2\mid k,u]\le K(1-1/k)u(1-u)$. At fixed $t,u$ and for each block of positive frequency $x$, $k/n\to x$, $\log k/\log n\to1$, and $J/k\to u$ in probability conditional on $k$. The bounded integrands therefore converge in mean square on that block. To sum over blocks, truncate to a finite collection. The squared finite-sample integrands on the complement are bounded in conditional expectation by a constant times $u(1-u)$ times its sample mass, using $(k/n)^2\le k/n$. The sample mass and its limit are made arbitrarily small by increasing the collection, by the dust-free paintbox argument in `proof.md`. The continuum terms obey the same bound.

For domination over $t,u$, the expected sum of squared differences is bounded by a constant times $u(1-u)(\mathbb E A_{n,2}(t)+\mathbb E F_2(t))\le 3K' u(1-u)e^{-t}$. This function is integrable for $dt\,\nu(du)$. Dominated convergence and the Poisson isometry give convergence of the terminal integrals. This argument identifies the coupling directly using the published mean expansion. It requires no marginal convergence assumption about the discrete centered indices.

A split of mass $x$ increases $E(t)$ by $xe(u)$. Entropy is the sum of these jumps up to time $t$. For example, tag a uniform mass point. Its cumulative log loss is the sum of its jump losses along the branch because there is zero erosion. Averaging over the tag conditional on the fragmentation and using Tonelli gives exactly the sum of $xe(u)$ over splits. Also $\int e\,d\nu=z$, by differentiating $h_p$ at $p=1$. Since total mass is one, the entropy compensator is $zt$. The expected terminal squared bracket of $t-E(t)/z$ is finite and equals $z^{-2}\int e^2\,d\nu\int_0^\infty\mathbb E F_2(t)\,dt$. This proves the stated representation of $W$. Together with `proof.md` it gives joint convergence, including with any fixed finite list of the superlinear power sums.

## Covariances

Using $c_{r,p}=h_r+h_p-h_{r+p}+B(r,p)$ from the superlinear calculation gives

$$\operatorname{Cov}(W,I_p)=\frac{\int e(u)a_p(u)\,\nu(du)}{z h_p h_{p+1}}
=\frac{\psi'(1)-\psi'(1+p)+(\psi(1)-\psi(1+p))/p}{z h_p h_{p+1}}.$$

The numerator is $\partial_r c_{r,p}|_{r=1}$. Differentiation under the integral is justified since for $r\ge1$, $0\le\partial_r a_r(u)\le e(u)$ and $e^2$ is integrable against $\nu$. At $p=2$ the numerator is $1/2$ and $h_2=1,h_3=3/2$. This gives $\operatorname{Cov}(W,I_2/2)=1/(6z)=1/\pi^2$.

The mixed derivative $\partial_r\partial_p c_{r,p}|_{(1,1)}=2\zeta(3)-z$ gives $\operatorname{Var}(W)=(2\zeta(3)-z)/z^2$, recovering the known marginal variance. The cophenetic variance is $1/22$, also previously known. The new cross covariance and common-variable identification specify how these three known marginal laws are related. `boundary_check.py` checks the covariance integrals independently, enumerates the finite joint index laws for small trees, and compares them with separate recursive calculations.
