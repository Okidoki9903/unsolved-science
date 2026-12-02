# The MA-group of every cyclic group

The first open problem on p. 34 of Oliver V. Shtawzen asks for the MA-group \(F_G\) of an arbitrary cyclic group. For an abelian group \(G\), the paper's \(F_G\) consists of all power maps, with pointwise addition. A power map \(f:G\to G\) commutes with every automorphism and satisfies \(f(-x)=-f(x)\). In the abelian case the second condition already follows from the first because negation is an automorphism. [Shtawzen, pp. 13 and 32–34](https://doi.org/10.54216/GJMSA.010102)

Martin R. Pettet uses the classical centralizer near-ring \(C(A,G)\) of identity-preserving maps commuting with a group \(A\) of automorphisms. Shtawzen permits arbitrary equivariant maps. When \(G\) is abelian and \(A=\operatorname{Aut}(G)\), evaluation at zero identifies the additional direct factor \(G^A\) of constant maps: \(f(0)\) is fixed by \(A\), and \(f-f(0)\) belongs to \(C(A,G)\). We use the standard orbit evaluation argument and compute its factors explicitly for cyclic groups. [Pettet, *Partitioned groups and the additive structure of centralizer near-rings*, Proceedings of the Edinburgh Mathematical Society 27(1), 47–56 (1984)](https://doi.org/10.1017/S0013091500022100)

**Theorem.** For \(n\ge1\) let \(C_n=\mathbb Z/n\mathbb Z\). Then
\[
 F_{C_n}\ \cong\ \prod_{d\mid n} C_{\operatorname{lcm}(d,\gcd(n,2))}.
\]
For an infinite cyclic group,
\[
 F_{\mathbb Z}\ \cong\ \prod_{j=1}^{\infty}\mathbb Z.
\]
The infinite product allows arbitrary integer coordinates.

## Orbit evaluation

Let \(H=\operatorname{Aut}(G)\). For each \(H\)-orbit choose one representative \(x\). The value \(f(x)\) of an \(H\)-equivariant map belongs to the subgroup \(G^{H_x}\) fixed by the point stabilizer \(H_x\). Conversely any \(y_x\in G^{H_x}\) determines the map on that orbit by \(f(hx)=hy_x\). If \(hx=h'x\), then \(h'^{-1}h\in H_x\), so the formula is independent of \(h\). Evaluation on the representatives therefore gives an additive isomorphism \(F_G\cong\prod_x G^{H_x}\).

For \(C_n\), the orbits consist of elements of each additive order \(d\mid n\). Indeed, the elements of order \(d\) are \(u(n/d)\) for units \(u\) modulo \(d\), and every such unit lifts to a unit modulo \(n\) by lifting on each prime-power component and applying the Chinese remainder theorem. Use the representative \(x=n/d\pmod n\). Its stabilizer in \((\mathbb Z/n\mathbb Z)^\times\) consists of the units \(u\equiv1\pmod d\).

A value \(y\) is fixed by that stabilizer exactly when \((u-1)y=0\pmod n\) for all the stabilizer units. Put
\[
g_d=\gcd\bigl(n,\{u-1:u\in(\mathbb Z/n\mathbb Z)^\times,\ u\equiv1\pmod d\}\bigr).
\]
Bézout's identity gives the equivalent congruence \(g_d y=0\pmod n\). The fixed subgroup is cyclic of order \(g_d\), with generator \(n/g_d\pmod n\).

To compute \(g_d\), take a prime power \(p^k\) exactly dividing \(n\) and write \(s=v_p(d)\). CRT makes the unit and congruence conditions independent across the prime powers of \(n\). If \(s=k\), the contribution to \(g_d\) is \(p^k\). If \(1\le s<k\), it is \(p^s\), because each local unit difference is divisible by \(p^s\) and \(u=1+p^s\) realizes exact valuation \(s\). If \(s=0\) and \(p\) is odd, \(u=2\) gives valuation zero. If \(s=0\) and \(p=2\), every unit difference is even, and \(u=3\) attains valuation one when \(k\ge2\). For \(k=1\) the factor is already 2. These cases give \(g_d=\operatorname{lcm}(d,\gcd(n,2))\).

For \(\mathbb Z\), the automorphisms are the identity and negation. Zero must map to zero. On each orbit \(\{j,-j\}\) with \(j\ge1\), the positive representative has trivial stabilizer and may map to any integer. This gives the stated unrestricted product.

## Squarefree example

The formula also gives a correction to the squarefree assertion on pp. 33–34 of the source. For \(n=15\), the factors have orders \(1,3,5,15\), so \(F_{C_{15}}\cong C_{15}\times C_{15}\) has order 225. The product of the two groups of power-map homomorphisms on \(C_3\) and \(C_5\) has order 15. For a concrete additional power map, fix every element of order 15 and send every other element to zero. Automorphisms preserve order, so this is a power map. It fixes the generator 1 but sends 3 to zero, which an additive homomorphism fixing 1 would never do.

## Exact check

Run python3 verify.py. It enumerates every map up to order six and checks the closed formula against a direct automorphism test. It separately checks all orbit stabilizers, fixed subgroups and constructible orbit-supported generators through order 60.
