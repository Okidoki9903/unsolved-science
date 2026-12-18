# An exact balance test for a common fluctuating resource

## Growth and the probability measure over resource levels

Let $X_i(t)>0$ be the abundance of species $i$, let $R(t)$ take values in $[L,U]$ with $0\le L<U<\infty$, and write

$$\frac{d}{dt}\log X_i(t)=g_i(R(t))-d_i,\qquad
g_i(x)=\mu_i\frac{x}{k_i+x},\quad k_i,\mu_i>0.$$

If $T^{-1}\log(X_i(T)/X_i(0))\to0$ for every persisting species, compactness gives a common subsequential occupation measure $P$ with $\int g_i\,dP=d_i$ for every $i$. This includes positive periodic populations. Conversely, any finite atomic balancing distribution can be realized by prescribing those resources for the corresponding fractions of each period. Each abundance returns to its initial value every period. This construction supplies no stability or endogenous resource dynamics. Armstrong and McGehee established that fluctuations can alter competitive exclusion. Gallego and Narwani’s equations 1 and 2 specify the curves and common mortality used here. [Competition under fluctuations](https://doi.org/10.1086/283553) · [Growth and loss model](https://doi.org/10.1111/ele.14103)

## The finite moment test

Combine matching $k_i$ when their normalized losses $d_i/\mu_i$ agree. Matching $k_i$ with unequal normalized losses cannot simultaneously balance. For $n$ distinct positive poles let $Q(x)=\prod_i(x+k_i)$ and $d\nu=dP/Q$. If $m_j=\int x^j\,d\nu$, the balances impose $\int (x+k_i)^{-1}dP=(1-d_i/\mu_i)/k_i=:h_i$. Partial fractions give every required moment exactly,

$$m_j=\mathbf 1_{j=n}+\sum_{i=1}^n
  \frac{(-k_i)^j h_i}{\prod_{\ell\ne i}(k_\ell-k_i)},\qquad 0\le j\le n.$$

Indeed the coefficient of $(x+k_i)^{-1}$ in $x^j/Q(x)$ is its residue there, and the constant term is one only when $j=n$. Conversely the polynomials $Q/(x+k_i)$ span degree at most $n-1$ by evaluation at the distinct poles. Adding $Q$ gives a basis through degree $n$. A positive measure $\nu$ with these moments therefore makes $Q\,d\nu$ a probability measure satisfying all the balances.

Write $H_j[h]_{ab}=\sum_t h_t m_{a+b+t}$ for $0\le a,b\le j$, where $h(x)=\sum h_t x^t$. The exact test is

| Number of distinct curves | Required positive semidefinite matrices |
|---|---|
| $n=2j$ | $H_j[1]$ and $H_{j-1}[(x-L)(U-x)]$ |
| $n=2j+1$ | $H_j[x-L]$ and $H_j[U-x]$ |

Necessity follows by integrating squares times the displayed nonnegative factors. For sufficiency, the Markov–Lukács interval representation writes every nonnegative polynomial through the indicated degree as a sum of such weighted squares. Thus the moment functional is nonnegative on each polynomial of degree at most $n$ nonnegative on $[L,U]$. The cone of moment vectors of finite positive measures on this compact interval is closed. Indeed, when masses are bounded, weak compactness gives a representing limit, and the masses are the zeroth coordinates. Separating an unattainable vector from this cone would yield a nonnegative polynomial with negative functional value. This proves sufficiency, including singular matrices. The implementation checks all principal minors using exact rational arithmetic. A negative minor is a finite certificate of incompatibility. [Curto and Fialkow, truncated moment problems](https://hjm.math.uzh.ch/v017n4/0603CURTO.pdf) · [Exact implementation](moments.py)

## Pairwise checks, extremal triples and four-strain witnesses

For a pair ordered by $k_a<k_b$, set $s=x/(k_a+x)$ and $f(s)=k_a s/[k_b+(k_a-k_b)s]$. This is an increasing convex function. The attainable mean of $f(s)$ at fixed mean $p=d_a/\mu_a$ ranges from $f(p)$ to the chord between the two support endpoints evaluated at $p$. A mixture of a point at the mean and the two endpoints realizes the full interval. When $L=0$ and the published common loss is positive, a compatible pair has an exact two-point distribution on zero and $r=(qk_b-k_a)/(1-q)$ with $q=(d_b/\mu_b)/(d_a/\mu_a)$. The chord bound proves $r$ is its smallest possible peak. The software checks every positive pair witness against both original growth equations using fractions. [Pair certificates](results/pair-witnesses.csv)

For three distinct curves define $H=(m_{i+j})_{0\le i,j\le1}$ and $J=(m_{i+j+1})_{0\le i,j\le1}$. The three compatible triples here have positive definite $H$. The bounds $J-LH\succeq0$ and $UH-J\succeq0$ force $L$ to be at most the smaller eigenvalue and $U$ to be at least the larger eigenvalue of the pencil $(J,H)$. The two eigenvalues are the roots of

$$(m_0m_2-m_1^2)x^2+(m_1m_2-m_0m_3)x+(m_1m_3-m_2^2).$$

This polynomial is orthogonal to $1,x$ under the prescribed moments. Placing weights at its two roots to match $m_0,m_1$ reproduces all polynomials through degree three by division by the quadratic. The weights are positive because $m_1/m_0$ lies strictly between the roots for positive definite $H$. Multiplying the weights by $Q$ gives the required resource law, showing both endpoint bounds are simultaneously attainable. Rational bisection encloses both roots, and a separate substitution encloses each curve’s mean at the specified loss. [Root and probability enclosures](results/triple-ranges.json)

For the strain groups of four, the same quadratic construction uses $m_1,\ldots,m_4$ for the measure $x\,d\nu$. With two positive nodes $s,t$ and weights $v_s,v_t$ for this tilted measure, take masses $v_s/s,v_t/t$ for $\nu$ and use the remaining mass at zero. Degree-four exactness follows by subtracting the constant term of a polynomial and dividing by $x$. If the monic orthogonal polynomial is $q(x)=x^2+b x+c$, the zero-node mass for $\nu$ is the functional applied to $q(x)^2/c^2$. It is positive for each of the three reported groups. Multiply by $Q$ as above. Exact rational enclosures independently verify positive weights, unit total mass and all four growth balances. [Four-strain distributions](results/four-strain-witnesses.json)

## Sharp three-species discrepancy

Name the first two species $a,b$ and the third species $c$. Let $r=(\mu_b k_a-\mu_a k_b)/(\mu_a-\mu_b)$ be the positive crossing of the first two growth curves. The ratio $h_i(x)=g_i(x)/g_c(x)=(\mu_i/\mu_c)(k_c+x)/(k_i+x)$ has derivative $(\mu_i/\mu_c)(k_i-k_c)/(k_i+x)^2$. Put $w=h_b'(r)/(h_b'(r)-h_a'(r))$ and $\rho=h_a(r)=h_b(r)$. For each measured triple the exact inputs give $0<w<1$, $\rho>1$ and $A=w\mu_a/\mu_c+(1-w)\mu_b/\mu_c-\rho>0$. Clearing the two positive denominator factors gives the checked identity

$$w h_a(x)+(1-w)h_b(x)-\rho
  =\frac{A(x-r)^2}{(x+k_a)(x+k_b)}.$$

The quadratic numerator has both a zero and a zero derivative at $r$, and leading coefficient $A$. This also follows by multiplying out the three coefficients, which the script checks exactly. At $x=0$ all three unnormalized growth rates vanish. It follows that every resource distribution satisfies $wE g_a+(1-w)E g_b\ge\rho E g_c$. Thus no strictly positive common loss can be balanced across all three, regardless of the upper bound on the resource. [Exact coefficients for both triples](results/sharp-gaps.json)

For common loss $d$, if every mean growth is within $e$ of $d$, then $d+e\ge\rho(d-e)$. Hence $e/d\ge\varepsilon=(\rho-1)/(\rho+1)$. With probability $2d/(g_a(r)+g_c(r))$ at $r$ and the remaining probability at zero, the three actual means are $d(1+\varepsilon),d(1+\varepsilon),d(1-\varepsilon)$. The stated probability lies in $(0,1)$ in both applications, and each $r$ lies within its corresponding zero-based interval. This proves exact sharpness. Under a different interpretation, if each curve may change by a relative fraction $\delta$ at every level, balance remains impossible for $\delta<\varepsilon$ because the mixture-to-third ratio remains above one. At equality, scale the first two curves by $1-\varepsilon$, the third by $1+\varepsilon$, and put probability $d/[(1+\varepsilon)g_c(r)]$ at $r$. All three modified means equal $d$. [Formal averaging and lower bound](ResourceBalance.lean) · [Constructive checks](certificates.py)

## Independent checks and scope

For the seven published curves, pairwise convexity, the two exact exclusion identities and the three constructive positive distributions classify every group independently of the moment-matrix verdicts. Every larger group in these data contains an excluded subset. The cross-check covers 127 nonempty groups, three resources and two support intervals. For the strain analysis, each resource–species–strain fit uses one reported growth-rate estimate per distinct well. A second fit analytically eliminates maximum growth and optimizes only the half-saturation parameter, checking residuals against both limiting shapes. A nitrogen fit reached the zero boundary and is reported explicitly. Fractions preserve the original published decimals, and eight-decimal strain estimates define a separate sensitivity analysis. Distinct choices of strains share observations. [Strain fits](results/strain-fits.csv) · [Growth measurements and experimental methods](https://doi.org/10.1111/ele.14103)

The analysis concerns a common environmental input and average demographic growth. Prior catalog submissions treat resource autocorrelation and seasonal pooling of lake observations. The current test instead uses laboratory response curves from individually measured algae, continuous-support feasibility, sharp approximation errors and explicit balancing distributions. [Prior work on autocorrelation](https://github.com/Okidoki9903/unsolved-science/pull/2827) · [Prior work on seasonal pooling](https://github.com/Okidoki9903/unsolved-science/pull/3872)
