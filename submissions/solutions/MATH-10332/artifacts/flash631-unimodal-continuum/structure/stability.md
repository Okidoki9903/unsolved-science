# What can be recovered from approximate overlap data?

Let $C_f(t)=\int f(x)(1-f)(x+t)\,dx$ with both densities extended by zero outside $[-1,1]$, and put $\Omega(f)=\sup_t C_f(t)$. The [inverse theorem](README.md) identifies $f$ up to $Tf(x)=1-f(-x)$ from exact signed overlap data. The results below concern the accuracy needed to distinguish profiles.

## Exponential moments have a uniform error bound

Consider two balanced profiles $f,g$ with peaks at most $0.380927$. Use $T$ if needed to choose the representative with $\int x^2f(x)\,dx>1/3$ for each profile. The [fourth-moment certificate](moment_bound.py) puts both second moments above $1/3+0.0263$. For $|s|\le1/2$ we have
$$
 \left|\int_{-1}^1 e^{sx}(f(x)-g(x))\,dx\right|
 \le 109\int_{-2}^2 |C_f(t)-C_g(t)|\,dt .
$$

Write $A(s)=\int e^{sx} f(x)\,dx,\ H(s)=\sinh(s)/s$, with $H(0)=1$. Write $A=H+E+O$, where $E$ and $O$ are the even and odd parts of $A-H$. For $L(s)=\int e^{st}C_f(t)\,dt$, multiplication of the two density transforms gives $L=(H-O)^2-E^2$. Thus
$$
 O=-L_{\rm odd}/(2H),\qquad E^2=H^2+O^2-L_{\rm even}.
$$
The chosen representative gives the positive square root on $0<|s|\le1/2$. Indeed, the coefficient of $s^2$ in $E$ is greater than $0.0263/2$. Each higher even coefficient of degree $j$ has magnitude at most $1/(j+1)!$, since $0\le\int x^j f\le2/(j+1)$. At $|s|\le1/2$ the sum of the absolute higher terms divided by $s^2$ is less than $1/450$. Its first term is at most $1/480$ and the ratio of consecutive terms is at most $1/168$.

Put $\epsilon=\|C_f-C_g\|_1$ and use $\Delta$ for the difference of a quantity between the two profiles. Both overlaps integrate to one. With $H\ge1$, the power series for the hyperbolic functions give
$$
 |\Delta O|\le \tfrac12\sinh(2|s|)\epsilon\le(6/5)|s|\epsilon,\quad
 |O|\le(\cosh|s|-1)/|s|\le(13/25)|s|,\quad
 |\Delta L_{\rm even}|\le\tfrac12(\cosh(2s)-1)\epsilon\le(11/10)s^2\epsilon .
$$
For the middle bound integrate $\sinh(|s|x)$ on $[0,1]$ and use $|f(x)-f(-x)|\le1$. For the last bound subtract the midpoint of the range of $\cosh(st)$ before integrating the signed difference. The numerical comparisons follow, for example, from $\sinh(1)<6/5,\ \cosh(1)<1.55,\ \cosh(1/2)<1.13$ and the nonnegative Taylor coefficients. Consequently $|\Delta(E^2)|\le(2(13/25)(6/5)+11/10)s^2\epsilon$. The two positive values of $E$ sum to more than $(0.0263-2/450)s^2$. Dividing and adding $|\Delta O|$ gives the displayed constant. At zero both transforms equal one.

## Binary profiles can still be far apart

For **every** cap $U$ strictly above the unrestricted optimum there are sequences of balanced binary profiles $a_N,b_N$, with both peaks below $U$, such that
$$
 \|C_{a_N}-C_{b_N}\|_\infty\longrightarrow0,\qquad
 \liminf_N\min\{\|a_N-b_N\|_1,\|a_N-Tb_N\|_1\}>0 .
$$
For $U=0.380927$ the limiting smaller distance in the construction below is **0.4396564288981889…** (greater than $0.43965$) on a domain of length two. Thus even uniform error on every signed overlap does not give a uniform error bound tending to zero for whole-profile recovery on this class.

Choose a balanced equal-cell step profile $p$ with $\Omega(p)<U$ and every height strictly between zero and one. Such profiles exist. Start with any balanced measurable witness strictly below $U$, approximate it in $L^1$ by its averages on equal cells, and mix in a sufficiently small amount of the constant $1/2$. The peak changes by at most twice the $L^1$ change, by expanding the convolution difference. For the explicit numerical case take Haugland’s [published symmetric 51-cell witness](https://arxiv.org/html/1609.08000) directly. It already meets the cap and gives the two strictly positive distances computed below.

Refine each original cell into equally many cells, choosing an even total $N$. Write $w=2/N$. On each cell independently draw two Bernoulli bits $X_i,Y_i$ of mean $p_i$, with the two words independent. At a nonzero signed lag $d$ in cells, the expected normalized count $w\sum_i X_i(1-X_{i+d})$ equals $C_p(dw)$. Changing a bit changes that count by at most $w$, since its incoming and outgoing contributions have opposite signs. The bounded differences inequality gives a two-sided tail at most $2\exp(-Nt^2/2)$ at tolerance $t$. Both binary counts at lag zero equal zero exactly.

Let $t_N=4\sqrt{\log(4N)/N}$. A union bound over both words and all nonzero lags gives every stated approximation with probability tending to one. The same tail estimate controls each excess mass $w|\sum_i X_i-N/2|$, and the corresponding one for $Y$. Repair each word by flipping just enough bits to balance it. This changes each signed count by at most $t_N$. Both repaired peaks are at most $\Omega(p)+2t_N$ and their signed counts differ by at most $4t_N$ at every grid lag. Linear interpolation between grid lags gives the same bounds at every real shift.

Before repair, the two distances $\|X-Y\|_1,\ \|X-TY\|_1$ concentrate about
$$
 D=\int 2p(x)(1-p(x))\,dx,\qquad
 D_T=\int\bigl[p(x)p(-x)+(1-p(x))(1-p(-x))\bigr]\,dx .
$$
Each distance separately is $w$ times a sum of $N$ independent indicators. Reversing the indices in one word preserves this independence. The two distance events can be included in the same union bound. Repair changes either distance by at most $2t_N$. Both integrals are positive whenever the heights lie strictly inside the unit interval. Hence good realizations at successively finer grids prove the claim. For Haugland’s symmetric witness $D_T=2-D$, and exact summation of its printed decimals gives
$$
 D=\frac{224224778738076382603963538929}{510000000000000000000000000000}.
$$
The construction proves existence. The probability estimate is for the independent draws before the deterministic balance repairs. The standard-library checker verifies the numerical constants in the transform estimate and both limiting Haugland distances. [Exact constants and distances](stability_controls.py)
