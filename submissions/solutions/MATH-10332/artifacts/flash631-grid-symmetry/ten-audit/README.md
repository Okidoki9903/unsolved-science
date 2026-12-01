# Independent check of the unrestricted ten-cell minimum

For ten equal cells on $[0,2]$ with heights $p_i\in[0,1]$ and $\sum_i p_i=5$, the least peak signed overlap is

$$F_5=0.38242711670749960222600411377239056942\ldots.$$

The two attaining profiles are a palindrome and its color complement. The calculation also gives a quantitative bound on the asymmetry of any near-minimizing profile. This audit took the active distances and the algebraic candidate from the accompanying ten-cell proof, then regenerated the candidate coordinates, both signed objectives and the lower certificate from the original pair products. [Original local proof](../ten/README.md) · [Independent checker](check_ten.py)

## Upper bound and exact algebraic value

Use spins $s_i=2p_i-1$. For each $|k|\le9$ the normalized overlap at shift $k/5$ is $C_k(s)/20$, where

$$C_k(s)=\sum_{0\le i,i+k<10}(1+s_i)(1-s_{i+k}).$$

The factor $20$ is the cell-width denominator $5$ times the two factors of $2$ from the spin substitution. Between adjacent grid shifts the overlap is their linear interpolation. Thus its peak is exactly $\max_k C_k/20$, including at zero. Balance is equivalent to $\sum s_i=0$.

For the candidate, the first five spins are $(-1,a,b,t,1-a-b-t)$ and the remaining five are their reverse. The checker forms $C_2-C_1,C_3-C_1,C_4-C_1$ and computes their lexicographic Gröbner basis over the rationals with variable order $a,b,t$. Its last polynomial, made primitive integral, is

$$130t^8-52t^7-3978t^6+10010t^5-9551t^4-4924t^3+20464t^2-7466t+503.$$

It has exactly one real root in $(0.3267,0.3268)$. The other two basis polynomials have the forms $a-A(t),b-B(t)$, fixing the other coordinates exactly. Direct substitution in the three original lag differences gives zero modulo the displayed polynomial. The half-spins are approximately

$$(-1,-0.14430003961801,0.07565707069626,0.32671396496636,0.74192900395540).$$

The four positive distances $1,2,3,4$ attain the same peak, and reflection gives the same values at the four negative shifts. The checker bounds the zero-shift overlap and every remaining signed lag strictly below this value. Eliminating $t$ from the peak gives the primitive polynomial

$$
\begin{split}
5408000000000u^8-70217472000000u^7+232834867200000u^6-351051673440000u^5\\
{}+297001016538000u^4-153106742228000u^3+48332861374360u^2\\
{}-8635549974936u+669145130281 .
\end{split}
$$

Exact factorization shows it is irreducible over $\mathbb Q$. Exact root counting finds one real zero in $(0.3824271167074995,0.3824271167074997)$, which contains the candidate peak.

## Every balanced ten-cell profile

Let $e_i=(s_i+s_{9-i})/2$ and $y_i=(s_i-s_{9-i})/2$ for $0\le i<5$. These coordinates satisfy $\sum e_i=0$ and $|e_i|+|y_i|\le1$. Write $x=(e_0,e_1,e_2,e_3)$, $e_4=-\sum_i x_i$ and $y=(y_0,\ldots,y_4)$. Put $S_d=\sum_{i<d}y_i$ for $1\le d\le4$. Expanding the literal products gives

$$
\frac{C_d-C_{-d}}{2}=2S_d,\qquad
\frac{C_d+C_{-d}}{2}=10-d+x^\top E_d x+y^\top O_d y .
$$

The independent checker produces $E_d,O_d$ by differentiating the second expression obtained from the original products. It checks both displayed formulas as polynomial identities in all nine free variables, including cancellation of every mixed even–odd term. Hence $\max(C_d,C_{-d})$ equals the right-hand average plus $2|S_d|$.

Let $h=(-1,a,b,t)$ from the candidate. Define four weights $\lambda_d$ by the four equations $\sum\lambda_d=1$ and $(\sum\lambda_d E_d h)_i=0$ for $i=1,2,3$. The system is invertible at the isolated root. With $G=\sum\lambda_d E_d$, define $\tau=(Gh)_0$. Since $h_0=-1$, the matrix $G+\tau e^{(0)}(e^{(0)})^\top$ has $h$ in its exact kernel, where $e^{(0)}=(1,0,0,0)^\top$. The numerical enclosures certify strict positivity of all five numbers,

$$
\lambda\approx(0.232505804371414,0.343732411395602,0.288126408222999,0.135635376009985),
\qquad \tau\approx0.024566309978453.
$$

For the odd directions, $|S_d|\le d$ proves $2|S_d|\ge2S_d^2/d$. Let $u_d$ be the five-vector with a one at each index $0\le i<d$ and zeros elsewhere. The checker certifies the following two strict matrix inequalities:

$$
G_{\{1,2,3\},\{1,2,3\}}\succ I_3/8,\qquad
\sum_{d=1}^4\lambda_d\bigl(O_d+(2/d)u_du_d^\top\bigr)\succ I_5/8 .
$$

For each real symmetric matrix $H$ here, it encloses every coefficient of $\det(zI+H-I/8)$ in a strictly positive interval. The polynomial therefore has no nonnegative real zero. All eigenvalues of $H-I/8$ are real, so they are strictly positive.

Let $U=\sum_d\lambda_d(10-d)-\tau$. Since $\lambda_d>0$ and their sum is one, the largest signed count dominates the weighted sum of $\max(C_d,C_{-d})$. Completing that sum using the two matrix bounds gives

$$
\max_k C_k-U\ \ge\ \tau(1-e_0^2)
+\frac18\left(\|(e_1,e_2,e_3)+e_0(a,b,t)\|_2^2+\|y\|_2^2\right).
$$

For the even term, subtract $(-e_0)h$ from $x$. The remainder has first coordinate zero, so its quadratic form is evaluated by the three-coordinate principal block. The subtracted vector lies in the kernel of the corrected matrix. For the odd term, use the second strict matrix bound above. Every quantity on the right is nonnegative for every balanced word.

At the proposed profile the odd term vanishes, $e_0=-1$ and $x=h$. All four positively weighted signed maxima are equal to the peak. It follows **exactly** that $U/20$ equals the candidate value, proving global optimality. Equality at any profile forces $y=0$, $|e_0|=1$ and $x=-e_0h$. These are precisely the candidate and its color complement. Dividing the last inequality by 20 gives the stated stability estimate, which also applies to all asymmetric profiles.

## Reproduction

Run **python -B check_ten.py** with SymPy 1.14.0 and python-flint 0.9.0. SymPy computes the Gröbner basis, polynomial divisions, real-root isolation, irreducibility and the peak resultant using exact rational arithmetic. FLINT uses 230-bit Arb real balls to check the strict inequalities, including both matrix gaps. In the executed local run the kernel-equation system was invertible, both eigenvalue gaps exceeded $1/8$, and the peak enclosure had radius below $1.1\times10^{-64}$. The proof of equality uses the exact kernel equations and the equal active lags; it does not rely on close numerical agreement. [Checker](check_ten.py) · [Saved run](receipt.txt)
