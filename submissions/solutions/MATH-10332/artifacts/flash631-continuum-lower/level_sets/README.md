# How many shifts have nearly maximal overlap?

Write $C(t)$ for the signed overlap of a balanced profile, $M=\sup C$, and $E_c=\{t:C(t)\ge c\}$. The measure below is ordinary interval length on the shift axis $[-2,2]$. The following statements apply to **every** profile with the stated upper bound on $M$.

| Upper bound on $M$ | Threshold $c$ | Region | Lower bound on the length of $E_c$ in the region |
|---:|---:|---|---:|
| 0.381 | 0.38 | All shifts | 0.69047 |
| 0.381 | 0.38 | Each of the positive and negative halves separately | 0.10457 |
| 0.38086 | 0.38 | All shifts | 0.84210 |
| 0.38086 | 0.38 | Each of the positive and negative halves separately | 0.23123 |
| 0.38086 | 0.38 | $[-0.8,0.8]$ | 0.79742 |
| 0.38086 | 0.3805 | All shifts | 0.38037 |

For example, if $M\le0.38086$, then overlap reaches 0.38 on a set of shifts of length greater than 0.84210. These sets can have several components. Their measured lengths give no lower bound on the length of a single interval on which $C$ is constant.

For each of Samar's original 17 certificates let $L$ be its verified lower floor, $N_+$ its positive-weight normalization, and $w(t)=\sum_j\mu_j T_\Delta(t-j\Delta)$ its signed combination of triangular kernels. The [source derivation](../source-proof.md) gives $\int_{-2}^2 w(t)C(t)\,dt\ge N_+L$ before the individual overlaps are bounded by $M$. All quantities in this argument use the original unmodified certificate.

Let $M\le U$, $0<c<U$, and $I$ be one of the displayed regions. Put $W=\int_{-2}^2(w)_+$ and choose any $a>0$. Since $C\ge0$,

$$N_+L\le cW+(U-c)\int_{E_c}(w)_+.$$

On $I$, $(w)_+\le a+(w-a)_+$. On the complement use $(w)_+$ directly. Rearranging gives

$$
|E_c\cap I|\ge\frac{1}{a}\left(
\frac{N_+L-cW}{U-c}
-\int_{[-2,2]\setminus I}(w)_+
-\int_I(w-a)_+
\right).
$$

At each grid knot $j\Delta$, $w$ takes the rational value $\mu_j/\Delta$. Between knots it is linear. The checker splits at the endpoints of $I$ and integrates the positive linear parts exactly, including line segments that cross zero. It uses the rational clipping heights 0.74, 0.92, 0.625, 0.85, 0.65 and 0.925 in table order. A leaf with $L>U$ cannot contain an eligible profile. Every other leaf must pass, in both reflected orientations. Run `python -S -B verify.py` in this directory after replaying the original matrices. [Exact level-set checker](verify.py)
