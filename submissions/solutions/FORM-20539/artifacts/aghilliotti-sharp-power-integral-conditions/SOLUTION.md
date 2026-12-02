# Sharp parameter ranges for the printed power integral

Nchama's Open Problem 1 on p. 13, originally Liu–Ngô–Huy's Open Problem 4, asks for conditions on the exponents in
\[
 \int_a^b f(x)^{\alpha+\beta}\,dx\ \ge\
 \left(\int_a^b(x-a)^\alpha f(x)^\beta\,dx\right)^\lambda.
 \tag{1}
\]
Fix \(a<b\), \(\alpha,\beta>0\), and write \(p=(\alpha+\beta)/\beta\) and \(I=(b-a)^{\alpha+\beta+1}/(\alpha+\beta+1)\). For continuous \(f\) positive on \((a,b)\), the unrestricted and lower-envelope classes have the following sharp criteria.

| Functions quantified in (1) | Necessary and sufficient conditions |
|---|---|
| Every such \(f\) | \(\lambda=p\) and \(I\le1\) |
| Every such \(f\) with \(f(x)\ge x-a\) on \((a,b)\) | \(\lambda\le p\) and \(I^\lambda\le I\) |

The second line includes exactly \(\lambda\le1\) when \(I>1\), \(\lambda\le p\) when \(I=1\), and \(1\le\lambda\le p\) when \(I<1\). It gives the complete sharp version on the positive \(\alpha,\beta\) parameter range of the lower-envelope class in Theorem 17. In particular, the strict hypotheses \(I>1\) and \(0<\lambda<1\) used there represent one case of the parameter range. The inequality in Problem 1 uses ordinary integrals, even though the paper's other results involve a Caputo–Fabrizio operator. [Nchama, Open Problem 1 and Theorem 17](https://doi.org/10.20852/ntmsci.2020.401) · [Liu–Ngô–Huy, Open Problem 4](https://anhngq.wordpress.com/wp-content/uploads/2010/04/2009-jmi.pdf#page=11)

## Sufficiency

Let \(A\) denote the left integral of (1), and let \(B\) be the integral inside its right power. Both are positive. Hölder with conjugate exponents \(p=(\alpha+\beta)/\beta\) and \(q=(\alpha+\beta)/\alpha\) gives
\[
 B\le A^{1/p}I^{1/q},\qquad A\ge I(B/I)^p.
\]
In the unrestricted class, \(\lambda=p\), and \(I\le1\) implies \(I^p\le I\). Thus \(B^p=I^p(B/I)^p\le A\). In the lower-envelope class, \(B\ge I\) by the pointwise inequality. If \(\lambda\le p\) and \(I^\lambda\le I\), then
\[
 B^\lambda=I^\lambda(B/I)^\lambda\le I(B/I)^p\le A.
\]

## Necessity

For \(f(x)=c(x-a)\) with \(c>0\), the two integrals are \(A=c^{\alpha+\beta}I\) and \(B=c^\beta I\). Inequality (1) is then equivalent to
\[
 c^{\beta\lambda-(\alpha+\beta)}\le I^{1-\lambda}.
\]
In the lower-envelope class, \(c=1\) gives \(I^\lambda\le I\), and \(c\to\infty\) forces \(\lambda\le p\). The unrestricted class allows \(c\downarrow0\) as well, forcing \(\lambda=p\). Because \(p>1\), testing \(c=1\) gives \(I\le1\). If the function class is taken to require strict positivity at the endpoints, replace each strictly violating \(c(x-a)\) by \(c(x-a)+\varepsilon\) for sufficiently small positive \(\varepsilon\). Both integrals converge by uniform continuity of the positive-power functions on bounded nonnegative intervals, and the denominator base stays positive. These perturbations preserve the pointwise lower envelope when \(c\ge1\).

## Prior work and reproduction

Chai–Zhao–Du proved the unrestricted sufficient case by Hölder in Theorem 2.1. Liu–Ngô–Huy's Theorem F includes the linear right power under an integral-tail assumption, and Nchama's Theorem 17 proves the indicated lower-envelope sufficient range. The new statement is the sharp classification, with necessity obtained from scaling and with the full lower-envelope parameter range. [Chai–Zhao–Du, Theorem 2.1](https://www.m-hikari.com/ijcms-2010/37-40-2010/chaiIJCMS37-40-2010.pdf)

Kashuri and Liko's Theorem 2.1 proposes the same inequality for all \(\lambda\ge1\) under the integral-tail condition and a length bound. That assertion fails with \(a=0\), \(b=1\), \(\alpha=\beta=1\), \(\lambda=4\), and \(f(x)=6x\). For every \(x\), \(\int_x^1 t\,dt\le\int_x^1 6t\,dt\), and \(I=1/3\). The two sides of (1) are \(12\) and \(2^4=16\). [Kashuri–Liko, Theorem 2.1](https://files.ele-math.com/articles/jmi-10-70.pdf#page=2)

The same sharp range as in the second line applies to the full integral-tail class in that theorem, under which \(B\ge I\). Write \(a=0\) by translation. For \(0<\beta\le1\), its hypothesis says that \(f^\beta-t^\beta\) has nonnegative integral on every tail \([x,b]\). Integrate these tail inequalities against \(\alpha x^{\alpha-1}\,dx\) and interchange the integrals to obtain \(B\ge I\). For \(\beta>1\), use the tangent bound \(f(t)^\beta-t^\beta\ge\beta t^{\beta-1}(f(t)-t)\). The tail condition now applies to \(f-t\). Integrating it against \((\alpha+\beta-1)x^{\alpha+\beta-2}\,dx\) shows \(\int_0^b t^{\alpha+\beta-1}(f(t)-t)\,dt\ge0\). In both cases the weights on the tails are integrable at zero and continuity makes the interchange legitimate. Conversely the tests \(f(t)=ct\), \(c\ge1\), obey those tail conditions, so the same necessity proof applies.

Run `python tools/lean_check.py --require-compile path/to/SharpIntegral.lean`. The Lean theorems `unrestricted_iff` and `lower_envelope_iff` use actual Lebesgue interval integrals in coordinates \(t=x-a\) on \([0,b-a]\). They certify both directions for arbitrary positive \(\alpha,\beta\) and real \(\lambda\), and `translate_to_source_interval` connects these integrals to the printed arbitrary interval. `lower_moment_iff` gives the exact range under the single moment assumption \(B\ge I\), and `kashuri_liko_counterexample` checks the 2016 counterexample including its integral-tail hypothesis. The reduction of the general tail condition to that moment assumption appears above.
