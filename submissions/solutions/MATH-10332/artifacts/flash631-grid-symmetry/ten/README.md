# The exact minimum on ten equal cells

Among all heights $a_i\in[0,1]$ on ten cells of width $1/5$ with $\sum_i a_i=5$, the least peak signed overlap is

$$F_5=0.382427116707499602226004\ldots.$$

Exactly two profiles attain it, and they are complements of one another. The value is the unique real root in $(0.38242711,0.38242712)$ of the polynomial whose coefficients, in ascending order, are

```text
669145130281, -8635549974936, 48332861374360, -153106742228000,
297001016538000, -351051673440000, 232834867200000, -70217472000000,
5408000000000
```

Haugland gave the decimal heights of a symmetric ten-cell profile and reported a peak below $0.382427116707499603$, reached between shifts $1/5$ and $4/5$ in absolute value. The following argument identifies an exact algebraic profile agreeing with his heights to the precision he gave and proves optimality on the full ten-cell grid. [Haugland’s ten-cell construction](https://www.neutreeko.net/mop/010.htm)

## Attaining profile

Use signs $s_i=2a_i-1$. Reflect the five signs $(-1,x,y,z,1-x-y-z)$ to give a symmetric ten-cell word. For any signed word $v$, write $C_d(v)=\sum_{i=0}^{9-d}v_iv_{i+d}$. For this symmetric word the peak at distance $d$, including both signs of the lag, is $(10-d-C_d(s))/20$. Equating the values at distances 1 through 4 gives three quadratic equations. Elimination gives the following polynomial for $z$.

$$130z^8-52z^7-3978z^6+10010z^5-9551z^4-4924z^3+20464z^2-7466z+503=0.$$

Use its unique real root in $(0.3267139,0.3267140)$. The coefficient lists `X` and `Y` in [verify_ten.py](verify_ten.py) specify $x=X(z)/D$ and $y=Y(z)/D$ in ascending powers, where $D=322091186940952$. The checker verifies the three quadratic equations by polynomial division. It also checks that the four unsaturated half-spins lie strictly between $-1$ and $1$, that all six inactive distances $0,5,6,7,8,9$ give smaller overlaps, and that the value at distance 1 satisfies the stated peak polynomial. In particular the upper certificate checks lag zero. Its exact enclosure of the peak has endpoints $382427116707499602226003/10^{24}$ and $382427116707499602226005/10^{24}$.

## Global lower bound

For an arbitrary feasible word use the even and odd half-spins $e_i=(s_i+s_{9-i})/2$, $y_i=(s_i-s_{9-i})/2$ for $0\le i\le4$. Let $E$ be the even reflection of $e$ and let $Y$ be the odd reflection of $y$. Then $\sum e_i=0$, $|e_0|\le1$, and $|y_i|\le1$. Expanding the two signed lags and taking their maximum gives

$$20\max(H(d),H(-d))=10-d-C_d(E)-C_d(Y)+2|y_0+\cdots+y_{d-1}|\qquad(1\le d\le4).$$

Take the weighted average using four positive weights $w_d$ with sum one. Introduce a positive scalar $\tau$. On the balanced even space use the first four $e_i$ as coordinates and eliminate the fifth by balance. Define the symmetric matrix $G$ by

$$\tfrac12 e_{0:3}^{\mathsf T}G e_{0:3}=-\sum_{d=1}^4w_d C_d(E)+\tau e_0^2,$$

where $e_{0:3}$ here includes all four coordinates $e_0,e_1,e_2,e_3$. The coefficients $w_1,\ldots,w_4,\tau$ are defined exactly by the four linear equations $G(-1,x,y,z)^{\mathsf T}=0$ together with $\sum w_d=1$. Interval evaluation of the determinant and Cramer’s rule prove that this system is invertible and

$$1000w_1\in(232,233),\quad 1000w_2\in(343,344),\quad
1000w_3\in(288,289),\quad 1000w_4\in(135,136),\quad 1000\tau\in(24,25).$$

After deleting coordinate zero from $G$, its three leading principal minors exceed $1.23$, $1.14$, and $0.57$, respectively. This complementary block is positive definite. Since the kernel already contains $(-1,x,y,z)$ with a nonzero first coordinate, every vector is the sum of a multiple of that kernel vector and a vector with coordinate zero fixed to zero. It follows that $G$ is positive semidefinite and has exactly this kernel line.

For the odd term let $P$ map $y$ to the first four successive prefix sums of its coordinates. Use the matrix

$$B=\frac1{20}
\begin{pmatrix}1&1&1&1&0\\ 2&2&3&2&1\\ 2&2&3&2&1\\ 1&1&1&1&0\end{pmatrix}.$$

The sum of the absolute entries in row $d$ is at most $2w_d$. The shared checker verifies positive definiteness of the quadratic form $y^{\mathsf T}P^{\mathsf T}By-\sum_d w_d C_d(Y)$ at all 16 corners of the weight box. Its matrix is affine in $w$, so it is positive definite throughout the box. The bound $|y_i|\le1$ gives $y^{\mathsf T}P^{\mathsf T}By\le2\sum_d w_d|(Py)_d|$. Consequently the full odd contribution is positive for every nonzero $y$. [Odd-form checker](../odd_witness.py)

Combining the two parts gives $20\max_d H(d)\ge10-\sum_d d w_d-\tau$. The stated attaining profile has $y=0$, $|e_0|=1$, and even coordinates in the kernel of $G$. All four positively weighted distances have equal peaks, so this lower bound equals its attained value. Equality for any profile requires $y=0$, membership in the even kernel, and $|e_0|=1$ since $\tau>0$. The kernel line therefore gives exactly the two complementary profiles.

From this directory run `python -B verify_ten.py` and `python -B ../odd_witness.py`. Both checks use only the Python standard library. [Exact primal and even-dual checker](verify_ten.py)
