# Sharp bounds for acyclic matchings in complementary graphs

For a finite simple graph \(G\), write \(\nu_{\mathrm{ac}}(G)\) for the maximum size of a matching whose endpoints induce a forest in \(G\). Let \(\overline G\) denote the ordinary graph complement on the same \(n\) vertices. These are the acyclic-matching sum and product questions in [6 of Fenstermacher, Ganguly, Hedetniemi and Laskar](https://arxiv.org/pdf/1805.03334#page=7), using their definition in Example 3.6.

## Result

Put \(S=\lfloor n/2\rfloor+2\). The sharp extrema, over all simple graphs on \(n\) vertices, are

| Order \(n\) | Minimum sum | Maximum sum | Minimum product | Maximum product |
|---|---:|---:|---:|---:|
| \(0,1\) | \(0\) | \(0\) | \(0\) | \(0\) |
| \(2\) | \(1\) | \(1\) | \(0\) | \(0\) |
| \(3\) | \(1\) | \(2\) | \(0\) | \(1\) |
| \(n\ge4\) | \(1\) | \(S\) | \(0\) | \(\lfloor S^2/4\rfloor\) |

The same graph attains both maxima at any fixed order. The empty graph attains both minima.

## Upper bounds

Take acyclic matchings of sizes \(a\) in \(G\) and \(b\) in \(\overline G\). Let \(X\) and \(Y\) be their endpoint sets. On the \(t\) shared vertices in \(X\cap Y\), the two induced graphs are complementary forests. For \(t\ge1\), their edge counts add to \(\binom t2\), and each count is at most \(t-1\). Thus \(\binom t2\le2(t-1)\), which gives \(t\le4\). The same conclusion holds when \(t=0\).

Since \(2a+2b=|X\cup Y|+t\le n+4\), we have \(a+b\le S\). The identity \(4ab=(a+b)^2-(a-b)^2\) gives \(ab\le\lfloor S^2/4\rfloor\). These bounds apply in particular when both matchings are maximum.

## Graphs attaining the upper bounds

For \(n\ge4\), choose \(a=\lfloor S/2\rfloor\) and \(b=\lceil S/2\rceil\). Use four shared vertices \(C=\{0,1,2,3\}\), a disjoint set \(L\) of \(2(a-2)\) vertices, and a disjoint set \(R\) of \(2(b-2)\) vertices. This uses \(2S-4=2\lfloor n/2\rfloor\) vertices. Any remaining vertex may be isolated in \(G\).

- On \(C\), give \(G\) the path \(0,1,2,3\). Its complement on \(C\) is the path \(2,0,3,1\).
- On \(L\), give \(G\) exactly \(a-2\) disjoint edges. Leave all edges between \(C\) and \(L\) absent in \(G\).
- On \(R\), give \(\overline G\) exactly \(b-2\) disjoint edges. Leave all edges between \(C\) and \(R\) absent in \(\overline G\).
- Leave edges between \(L\) and \(R\) absent in \(G\). They are outside both induced forests and can also be chosen arbitrarily.

On \(C\cup L\), the two end edges of the first path together with the edges on \(L\) form an acyclic matching of size \(a\) in \(G\). On \(C\cup R\), the end edges of the complementary path and the edges on \(R\) give size \(b\) in \(\overline G\). Their sum equals \(S\), so neither matching number can be larger. Since \(a\) and \(b\) differ by at most one, their product is \(\lfloor S^2/4\rfloor\). The Lean construction uses the same two induced forests.

For example, at \(n=6\) take \(C=\{0,1,2,3\}\), \(L=\varnothing\), and \(R=\{4,5\}\). In \(G\), join each of \(4,5\) to all of \(C\) and leave \(45\) absent. The matchings \(\{01,23\}\) in \(G\) and \(\{02,13,45\}\) in \(\overline G\) attain sum \(5\) and product \(6\).

## Lower bounds and small orders

When \(n\ge2\), any chosen pair of distinct vertices is an edge in one of the two graphs, giving an acyclic matching of size one there. The product is nonnegative. The empty graph has matching number zero, and its complement has acyclic matching number one because a complete graph on at least three endpoints contains a triangle.

For \(n=0,1\), both matching numbers are zero. For \(n=2\), exactly one graph has an edge. For \(n=3\), each matching number is at most one because a second edge would require four endpoints. A one-edge graph and its two-edge complement both attain one.

## Lean formalization

[Solution.lean](./Solution.lean) represents a size-\(k\) matching by an injection from \(\mathrm{Fin}(2k)\), taking each consecutive pair of even and odd indices as an edge. Every matching has such an enumeration after ordering and orienting its edges. Injectivity ensures the edges are disjoint, and the pullback of the original graph along the enumeration is the induced graph on all endpoints.

The file proves the bound for arbitrary feasible matchings, constructs the two complementary induced forests, defines the maximum matching number, and proves the four sharp extrema at every order. Its main statements are `upper_bounds`, `maxima_attained`, `lower_sum_le`, and `lower_bounds_attained`.
