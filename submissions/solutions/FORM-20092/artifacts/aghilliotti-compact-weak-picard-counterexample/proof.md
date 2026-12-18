# A compact counterexample to weak Picard remetrization

Open question 2D of Rus, Petruşel and Şerban asks for a topologically equivalent \(K\)-metric on a compact \(K\)-metric space whenever a continuous self-map \(A\) satisfies \(\bigcap_{j\ge0}A^j(X)=F_A\), where \(F_A\) denotes the fixed point set. The proposed metric \(\rho\) must satisfy
\[
\rho(A^2p,Ap)\le S\rho(Ap,p)
\]
for a positive linear operator \(S:K\to K\) whose powers tend to zero. The conclusion fails for the scalar cone \(K=\mathbb R_{\ge0}\), which is allowed by their definition. [Rus–Petruşel–Şerban, *Fixed Point Theory* 7 (2006), §2 and p. 19](https://www.math.ubbcluj.ro/~nodeacj/download.php?f=061rus.pdf)

On \(X=[0,1]^2\) with its usual topology, set
\[
A(x,y)=\left(\frac{x+y}{1+y},\frac{y}{1+y}\right).
\]
This is a continuous self-map of the compact square. Induction gives
\[
A^j(x,y)=\left(\frac{x+jy}{1+jy},\frac{y}{1+jy}\right).
\]
Its fixed point set is the bottom edge \(y=0\), included in every image. The height of every point of \(A^j(X)\) is at most \(1/(1+j)\), so the intersection is exactly the bottom edge.

A positive linear operator on the real cone acts by multiplication by \(a=S(1)\ge0\). Its powers tending to zero at \(1\) imply \(a<1\). If an equivalent metric \(\rho\) satisfied the requested estimate, summation along the orbit and the triangle inequality would give, for every \(j\),
\[
\rho(A^j p,p)\le \sum_{i=0}^{j-1}\rho(A^{i+1}p,A^i p)
\le \frac{\rho(Ap,p)}{1-a}.
\]
For a fixed point \(p_*\), whenever a sequence \(p_k\to p_*\), continuity and the common topology give \(\rho(Ap_k,p_k)\to0\). The estimate then forces \(A^{j_k}p_k\to p_*\) for every choice of indices \(j_k\).

Take \(p_k=(0,1/k)\), \(j_k=k\), and \(p_*=(0,0)\) for \(k\ge1\). The iterate formula gives \(A^k p_k=(1/2,1/(2k))\to(1/2,0)\), a contradiction. Every trajectory converges to a fixed point, since points of positive height converge to \((1,0)\) and all bottom-edge points are fixed. The pointwise limit is discontinuous at every bottom-edge point except \((1,0)\).

## Earlier results

Rus's 1993 Theorem 1 constructs a complete metric with the step inequality whenever all periodic points are fixed and the fixed point set is nonempty. That construction can change the topology. Janoš's theorem, recalled there as Theorem C and in Petruşel–Rus–Şerban 2013 Example 2.9, preserves topology when the iterated-image intersection is a singleton. The same 2013 paper preserves topology in Meyers's unique-fixed-point setting in Theorem 2.10 and revisits the topology-free result in Theorem 7.9. [Rus 1993](https://www.kurims.kyoto-u.ac.jp/EMIS/journals/CMUC/pdf/cmuc9304/rus.pdf) · [Petruşel–Rus–Şerban 2013](https://www.academia.edu/106362497/The_role_of_equivalent_metrics_in_fixed_point_theory)

Cvetković's 2026 remetrization theorem starts with a triangle-perimeter contraction and excludes prime period two. Strobin–Szuca's 2026 Lemmas 20–21 relate equicontinuity to continuity and uniformity of the pointwise limit. The individual shift in their Example 17 is surjective on the space with a bi-infinite orbit, so its iterated-image intersection is the entire space. [Cvetković 2026](https://doi.org/10.15388/namc.2026.31.47703) · [Strobin–Szuca 2026](https://arxiv.org/abs/2605.30923)

## Formal verification

Run `lake env lean ReMetric.lean` in the repository's Lean 4.36.0 environment. The theorem `WeakPicard2D.counterexample` proves compactness, continuity and the exact identity between the common iterated image and the fixed point set. It excludes every real metric inducing the given topology together with every positive real-linear map satisfying the proposed step inequality and even the weaker requirement \(S^j(1)\to0\).
