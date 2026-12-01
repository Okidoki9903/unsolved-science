# Integral inequality on the unit interval

Kashuri and Liko, *Journal of Mathematical Inequalities* 10 (2016), p. 878, Theorem 2.1, case 2 and equations (2.1) and (2.2). Fix $a=0$, $b=1$ and $\alpha=\beta=1$. Let $f$ be continuous and nonnegative. The interval condition is $1/3\le1$. Write

$$T(x)=\int_x^1(f(t)-t)\,dt,\qquad A=\int_0^1 t f(t)\,dt,\qquad L=\int_0^1 f(t)^2\,dt.$$

The tail hypothesis is $T(x)\ge0$ for every $x$. The printed conclusion is $L\ge A^\lambda$ for every $\lambda\ge1$.

## Sufficient exponents

Changing the order of integration gives $\int_0^1 t(f(t)-t)\,dt=\int_0^1T(x)\,dx\ge0$. Consequently
$$L-A=\int_0^1(f(t)-t)^2\,dt+\int_0^1T(x)\,dx\ge0.$$
Cauchy-Schwarz gives $A^2\le L\int_0^1t^2\,dt=L/3$. Therefore $L\ge\max(A,A^2)$. For $A\ge0$ this bounds $A^\lambda$ throughout $1\le\lambda\le2$.

## Sharpness

Set $f(t)=c\ge1$. Since $c\ge t$ on the whole interval, every tail condition holds. Now $L=c^2$ and $A=c/2$. For any real $\lambda>2$, choosing $c>2^{\lambda/(\lambda-2)}$ gives $L<A^\lambda$. For $\lambda=4$ the cutoff is exactly $c=4$. At $c=10$ the shortfall is 525.

This characterizes all allowed exponents $\lambda\ge1$ in the indicated unit-interval specialization. The two questions on p. 878 have broader hypotheses and targets.

[Paper, p. 878](https://files.ele-math.com/articles/jmi-10-70.pdf#page=2)
