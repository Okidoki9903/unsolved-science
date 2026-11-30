# The base and carries of every symmetric palintiple

Holt’s Section 4 asks whether a symmetric \((n,b)\)-palintiple forces \(n+1\mid b\), and whether its carries must all lie in \(\{0,n-1\}\). Both answers are yes. The converse \(n+1\mid b\Rightarrow\) every \((n,b)\)-palintiple is symmetric is Holt’s Theorem 6, which also gives existence for those bases. The result below establishes the two open directions for arbitrary base, multiplier, and digit length. [Holt, INTEGERS 14 (2014), A42, Theorems 1, 3, 6 and §4](https://math.colgate.edu/~integers/o42/o42.pdf)

## Reduction to two divisibility arguments

Take a symmetric \((n,b)\)-palintiple with digits \(d_k,\ldots,d_0\), where \(1<n<b\) and \(d_0,d_k>0\). Use the source’s carry conditions \(c_0=c_{k+1}=0\), \(0\le c_j\le n-1\), and \(c_j=c_{k-j}\) for \(0\le j\le k\). In particular \(c_k=0\). Put \(c_{-1}=0\). The multiplication rule in columns \(j\) and \(k-j\), after symmetry, reads
\[
 n d_{k-j}+c_j=d_j+b c_{j+1},\qquad
 n d_j+c_j=d_{k-j}+b c_{j-1}.
\]
Eliminating \(d_{k-j}\) gives
\[
 (n+1)((n-1)d_j+c_j)=b(c_{j+1}+n c_{j-1}).\tag{1}
\]
At \(j=0\), this gives \(b c_1=(n+1)(n-1)d_0>0\).

Write \(g=\gcd(b,n+1)\), \(B=b/g\), and \(a=(n+1)/g\). Then \(\gcd(B,a)=1\). Equation (1) implies \(a\mid c_{j+1}+n c_{j-1}\). The consecutive zeros \(c_{-1}=c_0=0\) therefore imply \(a\mid c_j\) for every carry. Write \(c_j=a e_j\). Dividing (1) by \(n+1\) gives
\[
 (n-1)d_j+a e_j=B(e_{j+1}+n e_{j-1}).
\]
With \(M=n-1\) and \(n\equiv1\pmod M\), this becomes
\[
 B(e_{j-1}+e_{j+1})\equiv a e_j\pmod M.\tag{2}
\]
Here \(e_{-1}=e_0=e_k=e_{k+1}=0\), and \(e_1>0\).

## Prime powers force all normalized carries to be multiples of \(M\)

Fix a prime power \(p^v\) dividing \(M\).

- If \(p\nmid B\), use (2) successively modulo \(p^v\). Whenever \(p^v\) divides \(e_{j-1},e_j\), it also divides \(B e_{j+1}\), hence \(e_{j+1}\). The two initial zeros start this induction.
- If \(p\mid B\), then \(p\nmid a\). Suppose \(p^r\) divides every \(e_j\) for some \(r<v\). The left side of (2) is divisible by \(p^{r+1}\) at every index. Since \(p^{r+1}\mid M\), the right side is too, which implies \(p^{r+1}\mid e_j\) for every \(j\). Start at \(r=0\) and iterate to \(v\).

Thus \(M\) divides every \(e_j\). This includes \(M=1\), where it is automatic. Since \(e_1>0\), the bounds give \(M\le e_1\le M/a\). Hence \(a=1\), or \(n+1\mid b\). Now \(c_j=e_j\) is a multiple of \(M\) between zero and \(M\), as required.

## Earlier attempts and verification

Holt’s first arXiv version of *A Determination of Symmetric Palintiples* claims these conclusions. Its proof assumes that \(\gcd(b,n-1)\) and \((n-1)/\gcd(b,n-1)\) are relatively prime, an inference that fails, for example, at \((n,b)=(9,12)\). The revised version states the carry claim as Conjecture 1 and the base condition as a conditional Corollary 2. Kendrick’s characterization of the 1089 Young graph concerns the graph for the base–multiplier pair. His Remark 15 distinguishes it from the conjectured classification of every individual symmetric carry word. Holt’s published follow-up still lists the equivalent carry and divisibility assertions as a problem. The proof above uses the reflected column equation and prime-power divisibility. [Holt, arXiv v1, Theorem 1](https://arxiv.org/pdf/1410.2356v1) [Holt, arXiv v2, Conjecture 1 and Corollary 2](https://arxiv.org/pdf/1410.2356v2) [Kendrick, Theorem 14 and Remark 15](https://cs.uwaterloo.ca/journals/JIS/VOL18/Kendrick/ken1.pdf) [Holt, 2016, §7](https://math.colgate.edu/~integers/q27/q27.pdf#page=16)

`SymmetricCarries.lean` proves both conclusions from the two reflected column rules and the carry bounds. The formal indexing sets \(C_j=c_{j-1}\), pads the digits and carries by zeros beyond the word, and starts with \(C_0=C_1=0\). At the first index beyond the digits the reflected rule remains valid because \(c_k=c_{k+1}=0\). These conventions apply the Lean theorem to the finite word in the source. The other open questions about asymmetric palintiples are outside the two claims here.
