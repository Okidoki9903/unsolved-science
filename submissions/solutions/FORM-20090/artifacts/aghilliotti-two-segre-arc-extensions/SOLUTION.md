# Two extensions of the same six-arc in PG(3,32)

Hirschfeld and Thas ask in §4.10(e) whether every six-arc in \(\operatorname{PG}(3,2^h)\), \(h>2\), is contained in exactly one \((2^h+1)\)-arc projectively equivalent to
\[
\{(t^{e+1},t^e,t,1):t\in\mathbb F_{2^h}\}\ \cup\ \{(1,0,0,0)\},
\qquad e=2^m,\quad \gcd(m,h)=1.
\]
The answer is no. Two distinct extensions of a single six-arc occur in \(\operatorname{PG}(3,32)\) with the same fixed exponent \(e=4\). [Hirschfeld–Thas, §4.10(e)](https://doi.org/10.1016/j.ffa.2014.10.006) [Thas, open problem (c) in the 2015 author slides](https://bssm.ulb.ac.be/data/past_conference/2015_slides_thas.pdf)

## The field and the points

Use \(F=\mathbb F_2[X]/(X^5+X^2+1)\). Integers from 0 to 31 encode the coefficients of a binary polynomial, with the least significant bit encoding the constant term. The modulus has no monic divisor of degree one or two, which proves irreducibility because its degree is five.

Let \(v(t)=(t^5,t^4,t,1)^\top\) for \(t\in F\), and \(v(\infty)=(1,0,0,0)^\top\). Let \(A=\{[v(t)]:t\in F\cup\{\infty\}\}\), where \([v]\) denotes the projective point represented by a nonzero vector \(v\). Define the matrix with rows
\[
U=
\begin{pmatrix}
31 &17&15&0\\
0&11&10&0\\
0&8&9&0\\
0&26&31&4
\end{pmatrix}
\]
and the point set \(A'=\{[Uv(t)]:t\in F\cup\{\infty\}\}\). The determinant of \(U\) is the nonzero field element 16. Therefore \(A'\) is projectively equivalent to \(A\). The exponent \(e=2^2\) is admissible since \(h=5\) and \(\gcd(2,5)=1\).

The exact common points are given by these parameter correspondences:
\[
\begin{array}{c|rrrrrr}
s\text{ in }[Uv(s)] & \infty&0&1&2&5&31\\
t\text{ in }[v(t)] & \infty&0&1&2&7&15
\end{array}
\]
The sets \(A\) and \(A'\) each have 33 distinct points. For each set, all \(\binom{33}{4}=40\,920\) four-column determinants are nonzero in \(F\). The six displayed common points form a six-arc because every four of them are linearly independent. Its two extensions are distinct since their intersection has only six points. Both are of the printed projective type with the same exponent.

## Exact reconstruction and prior work

Run `python3 verify.py` from the artifact directory. The verifier checks irreducibility, the source's exponent and field-size requirements, the projective transformation, both complete four-point minor checks, and exact intersection by normalizing the first nonzero coordinate to one. It uses binary-polynomial arithmetic and the Leibniz determinant in characteristic two. The finite verifier reproduces every predicate of this counterexample.

The shape of \(A\) is the classical Segre family. The Casse–Glynn classification covers all \((q+1)\)-arcs in this space. For a reading that allows the two extensions to use different exponents, classical facts already give a negative answer. In \(\operatorname{PG}(3,32)\) the exponent-four Segre arc is inequivalent to the twisted cubic, and every six-arc determines a unique twisted cubic. Any six points of the Segre arc therefore have one exponent-four extension and one exponent-two extension. The contribution above supplies two distinct extensions within the same fixed exponent-four projective type. [Ball, §2.5, Proposition 2.5.3](https://cjhb.site/Files.php/books/Differential%20Geometry/01_Textbooks_and_Introductions/An%20Introduction%20to%20Finite%20Geometry.pdf) [Isham, §3](https://doi.org/10.1016/j.ffa.2022.102006) [Segre family and the classification, §8.1](https://doi.org/10.1007/s10801-020-00970-3)
