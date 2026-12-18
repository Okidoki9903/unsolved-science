# Power subgroups do not determine a finite monic group

Shtawzen calls a finite group monic with respect to relatively prime divisors \(m,n\) of its order when its sets of \(m\)-th and \(n\)-th powers are subgroups. Write these as \(G_m\) and \(G_n\). Conjecture 1 asks whether the isomorphism types of \(G_m,G_n\) determine \(G\). Two finite groups refute the conjecture already for $m=2$ and $n=3$. [Shtawzen, 2022, pp. 48–51](https://doi.org/10.54216/GJMSA.010105)

## Shared construction

Let \(K\) be a group of order a power of seven, and suppose the commuting automorphisms \(\alpha,\beta\) satisfy \(\alpha^2=\beta^3=1\). Form \(P=K\rtimes(C_2\times C_3)\) using these two actions. The projection to \(C_2\times C_3\) sends squares into \(\{1\}\times C_3\). Conversely every \(p\in K\rtimes C_3\) has odd order and therefore has a square root in its own cyclic subgroup. Thus \(P_2=K\rtimes C_3\). Likewise projection sends cubes into \(C_2\times\{1\}\), and each element of \(K\rtimes C_2\) has order coprime to three and is a cube in its own cyclic subgroup. Thus \(P_3=K\rtimes C_2\). Both divisors divide the order of \(P\), and \(P_2,P_3\) are proper.

## Conjecture 1

Take \(K=(\mathbb F_7^2,+)\). In both groups let \(\alpha(x,y)=(-x,y)\). For \(G\) use \(\beta(x,y)=(2x,y)\), and for \(H\) use \(\beta(x,y)=(x,2y)\). The scalar 2 has order three in \(\mathbb F_7^\times\). The cube subgroups are identical as semidirect products, and their square subgroups are isomorphic by swapping the two coordinates in the normal factor while fixing the \(C_3\) coordinate.

In both groups the action of the complement on \(K\) is faithful. In \(G\), the scalar on the first coordinate is \((-1)^i2^j\), which is 1 only if both exponents are zero in \(C_2\) and \(C_3\), since the two scalars have coprime orders. In \(H\), the two coordinates show the same implication separately. Consequently any central element projects trivially to the complement, as can be seen by commuting with every element of \(K\). Within \(K\), central elements are exactly those fixed by the complement. In \(G\) this is the seven-element second coordinate axis. In \(H\) the only common fixed point is zero. The group centers have different orders, so the two groups of order \(294\) are nonisomorphic.

## Scope and prior work

This answers Conjecture 1 on reconstructing a finite group from two actual coprime power sets that are subgroups. Gardam studied detection of laws, including metabelianity, in *generated* coprime power subgroups. His revised journal result credits Olshanskii's construction. The reconstruction question and two isomorphic-subgroup pairs here concern Conjecture 1. Conjectures 2 and 3 are outside the new claim. [Gardam, 2019](https://doi.org/10.1080/00927872.2018.1513019), [metanilpotent Fitting classes](https://doi.org/10.1017/S1446788700017067).

## Reproduction

Run `python3 verify.py` from this directory. It enumerates the two actual power sets, checks every product for the subgroup isomorphisms, and compares the group centers. From the repository root run `python3 tools/lean_check.py --require-compile submissions/solutions/FORM-21076/artifacts/aghilliotti-monic-group-power-subgroups/Model.lean`. Lean checks the group laws, orders, exact power images, corresponding isomorphisms, and whole-group nonisomorphism.
