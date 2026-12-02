# Two rooted triangular cacti joined by a long snake

Let \(n=4m+e\), where \(e\in\{-1,0,1,2\}\), and let \(C_1,C_2\) be disjoint rooted triangular cacti with \(K\ge1\) triangles between them. The rooted graph at one end may consist of a single vertex. If
\[
m\ge144(K+2),
\]
join the roots by a pure snake of \(n-K\) triangles, meeting a private vertex in each of its end triangles. The resulting graph is graceful in the ordinary residues and almost graceful in the hooked residues. In the hooked cases the vertex and edge label \(3n\) are omitted. There is no degree restriction on either rooted cactus.

## The two end triangles

Use the four explicit [Skolem pair banks](../terminal/check.py), with their [slot inventories](../rooted/README.md#slot-bank-inventories). A row \((p,q)\) has width \(W=n+q\) and gap \(g=q-p\). Its required edge differences are \(g,W-g,W\). Ordinary banks use slots \(1,\ldots,2n\); hooked banks replace \(2n\) by \(2n+1\). In each bank the \(n\) gaps are \(1,\ldots,n\).

Let \(b=[e=-1,\ m\equiv1\bmod3]\) and \(\beta=[m\text{ even}]\). The late regular rows G have local indices \(0\le j\le\ell\), begin at left endpoint \(L_0\), and have widths \(W_0+\ell-j\). Their parameters are

| \(e\) | \(\ell\) | \(L_0\) | Last width \(W_0\) | Last gap \(\gamma\) | Unused high residue \(\rho\pmod 3\) |
|---:|---:|---:|---:|---:|---:|
| \(-1\) | \(2m-3\) | \(m+1+b\) | \(6m+1\) | \(3\) | \(8m+1\) |
| \(0,1\) | \(2m-3+e\) | \(m\) | \(6m+2+2e\) | \(3\) | \(8m+3e+2\) |
| \(2\) | \(2m\) | \(m+\beta\) | \(6m+5\) | \(2\) | \(8m+6+\beta\) |

Omit two early G rows \(h_1,h_2\). Take \(h_1\) as the largest even integer at most \(5m/8\) for \(e=0,1,2\). For \(e=-1\), use the largest even integer at most \(3m/4\) with \(h_1\equiv-b-1\bmod3\). Take \(h_2\) as the largest odd integer at most \(13m/16\). All further omissions have indices \(\ell-d\) at distinct even distances \(2\le d\le30(K+2)\). These omissions come after both \(h_i\), are nonconsecutive, and use \(j\ge m+1\). Their gaps are \(\gamma+2d\).

The nested spine changes one endpoint at each row, alternating the side. A move into G row \(j\) goes right exactly when \(j\) minus the number of preceding G omissions is even. The jumps over \(h_1,h_2\) both go right. If \(R\) regular rows are removed, the ordinary late moves contribute \(\lceil(\ell-R-2)/2\rceil\) left units, and the jumps over those regular omissions contribute \(\lfloor(R+[\ell\ {\rm odd}])/2\rfloor\) more. Their sum is \(\lceil\ell/2\rceil-1\). Thus the final left endpoint is
\[
U=L_0+\lceil\ell/2\rceil-1.
\]
Use the last G row's low tip \(v=U+\gamma\) as the joint to a new end triangle. For \(h_2\) place its row at \((v,v+g_2,v+W_2)\). Call the two new marks \(x_2,y_2\) in that order.

At the other end, the first move leaves the opening triangle's exterior endpoint private. The exterior is the top label \(T=3n+[e=2]\) in \(e=0,1,2\), and zero before reflection in \(e=-1\). Use the \(h_1\) row at \((T,T-W_1,T-g_1)\) or \((0,W_1-g_1,W_1)\), respectively. Call the new marks \(x_1,y_1\) in that order. Both added triangles have their required differences, and \(x_1,x_2\) are the roots of the two cacti. The explicit slot formulas give

| \(e\) | \(x_1\) | \(y_1\) | \(x_2\) | \(y_2\) |
|---:|---|---|---|---|
| \(-1\) | \(4m-1+h_1\) | \(8m-2-h_1\) | \(6m+b+1-2h_2\) | \(10m+b-h_2\) |
| \(0,1\) | \(4m+1+h_1\) | \(8m+1+e+2h_1\) | \(6m+2e-2h_2\) | \(10m+3e-h_2\) |
| \(2\) | \(4m+2+h_1\) | \(8m+5+2h_1\) | \(6m+\beta+3-2h_2\) | \(10m+\beta+6-h_2\) |

## Free labels on the spine

Choose high tips on retained G rows other than the last. Their form \(L_j+n+p_j\) strictly increases because the left rail is nondecreasing and the \(p_j\) increase. Every gap exceeds the remaining width decrease, so all these tips lie below the final right rail. The final left and right rails enclose every retained G tip. The tip \(v\) is above \(U\), below the start of the G-high band, and below the fixed F and H tips. When necessary, switch the one early row whose low equals \(v\) to its high.

Here are the early checks. The early standard low and high candidates are strictly decreasing and increasing, respectively. Keep a low if it exceeds \(U\) and avoids the fixed tips and \(v\). In the ordinary banks the candidates sum to \(12m+3e-[i\text{ odd}]\), and highs have residues \(8m+3e\) or \(8m+3e+1\). A high forced by the fixed F low \(3m-1\) is at most \(9m+1+3e\). A high forced by a low at most \(v=2m+1\), including the rail cutoff, is at least \(10m+3e-2\). All selected highs lie in the macro gap \((9m-1+3e,11m+3e)\). In Hilton's bank \(v=2m+\beta+1<2m+3\), the fixed A low. The B lows exceed A, and a switch in D has high at least \(10m+1+2\beta\). The D highs miss \(\rho\) and lie in \((9m+5+\beta,11m+5+\beta)\). The gap-one unit C uses its fixed skipped label. Its low, when needed, is at most \(m/2+1\), and its high otherwise is at least \(11m+6\). Both clear the terminal lanes. In O'Keefe's bank the candidates sum to \(12m-1+[i\text{ odd}]\), and high residues are \(8m,8m+2\); an F-forced high is exactly \(9m\) and occurs only for \(m\equiv2\bmod3\). The rail or \(v\) switches have highs at least \(10m-3-b\). All selected highs lie in \((9m-1+b,11m-1)\). These bounds put the chosen highs above the fixed low tips, the G highs and the final right rail. The other fixed tips are those of the [unshortened banks](../rooted/README.md#tip-selection).

In every case the spare low interval contains \([4m+15,5m-16]\). The other bridge tips \(y_2\) and, except in \(e=-1\), \(y_1\), lie in the gaps between the two types of selected early highs. In fact \(147m/16\le y_2<147m/16+9\) and \(37m/4-3<y_1\le37m/4+5\) in the three applicable residues. These intervals are disjoint for \(m\ge432\). The normalized lane \([4m+16,5m-16]\), translated by \(W_0\) and restricted to residue \(\rho\), lies in the macro gap above both bridge tips.

For \(e=-1\), the opening bridge's tip \(y_1=8m-2-h_1\) is instead inside the final rails and above all chosen low tips. For \(j<m\), the retained G high is at most \(5m+b+\lceil3j/2\rceil<y_1\). For \(j\ge m\) and before the regular omissions, both right jumps have occurred. The exact G high there is
\[
5m+b+1+\lceil3j/2\rceil.
\]
The term \(\lceil3j/2\rceil\) is 0 or 2 modulo 3, while \(y_1-(5m+b+1)\equiv1\). At \(j=\lfloor7m/4\rfloor\), this high already exceeds \(y_1\), and the first possible regular omission is later since \(30(K+2)\le5m/24\). Strict increase handles the rest of the G stream.

For \(e=-1\) and \(b=1\), insert the separate gap-one row Z at \((m+1,m+2,6m+1)\) between H and F. Before \(h_1\) the G highs are \(5m+1+\lceil3j/2\rceil\), which avoid \(6m+1\) because \(m\equiv1\bmod3\). The high at \(h_1+1\) is already larger, since \(h_1>3m/4-6\) and only the first right jump has occurred. The Z tip is distinct from all other labels. The initial left move skips 1, and reflection about \(3n+1\) moves this omission to \(3n\). For Hilton the initial right move directly skips \(3n\).

## Both arbitrary rooted pieces

A forest of rooted triangular blocks can be built by adding one triangle at a time at an already named parent, introducing two child vertices. For \(e=2\) or \(b=1\), give each of the \(K\) blocks a regular donor. In the other cases reserve Z for a leaf block, taken last. On the path to its parent, assign the low child to the next vertex so that Z's parent has a low mark.

Normalize a low label to itself and a high label by subtracting \(W_0\). Both roots lie in \([4m+16,5m-16]\), at distance at least two from each other, by the preceding table. Choose a donor distance \(d\) and direct the step toward \(9m/2\). For a normalized anchor \(u\) and \(g=\gamma+2d\), the two new normalized marks are

| Anchor | Direction | Low mark | High mark with \(W_0\) subtracted |
|---|---|---:|---:|
| Low | Up | \(u+g\) | \(u+d\) |
| Low | Down | \(u-g\) | \(u-\gamma-d\) |
| High | Up | \(u+\gamma+d\) | \(u+g\) |
| High | Down | \(u-d\) | \(u-g\) |

In each row the physical differences are \(g,W_0+d-g,W_0+d\). Fix the absolute high mark's residue to \(\rho\pmod3\). For either type of anchor this restricts \(d\) to one residue modulo three, and the evenness condition fixes one class modulo six. The interval \(2\le d\le30(K+2)\) contains \(5(K+2)\) integers in that class. After \(i\) regular blocks there are \(i+2\) low labels and \(i\) high labels. Exclude \(d\) already used, a new low equal to an old low or its two neighbors, and a new high equal to an old high. The four affine formulas have nonzero slopes in \(d\); these constraints and up to two Z reserves reject at most \(i+3(i+2)+i+2=5i+8\) candidates. Thus there is a choice for every step. Each displaced coordinate moves toward the midpoint by at most \(3+60(K+2)\le3+5m/12<m/2-16\). Even if it crosses the midpoint it stays within the lane.

For a reserved Z, let its width be \(W_Z=5m+1+2e\) for \(e=0,1\), and \(W_Z=5m\) for \(e=-1\). Use \((u,u-1,u+W_Z-1)\). The low mark is free by the neighbor exclusions. Its far mark lies in \([9m+15,10m-14]\), below the regular upper lane and between the two types of early high. When choosing the regular marks, forbid the potential low parents \(y_i-W_Z+1\) to avoid a bridge-tip collision. The roots themselves avoid these positions: the largest of the two forbidden values is at most \(17m/4+4\), and the smallest root is at least \(35m/8-4\).

Every successive pair of ordinary spine moves changes both endpoints. Therefore a rail label within the spine can be used by at most two consecutive rows. The O'Keefe Z splice meets H at \(m+1\) and F at \(m+2\), without adding any other contacts. The new end triangles meet the spine at the opening exterior and the final low tip respectively, and their root marks each start a disjoint rooted piece. Together the two end rows, retained spine rows, and all donated rows use every bank row exactly once. This proves the graph and edge claims. The same proof with either root unused still works for \(K\ge1\), including \(K=1\) with no regular donations in a reserve case.

## Dominant segments on a fixed skeleton

Use the tree of triangles and shared vertices, with edges for containment. Suppress degree-two nodes and retain the types of the essential nodes. Let \(E\ge2\) be its number of segments. Each segment's additional triangle count can be any nonnegative integer. Cutting the interior of one segment gives two rooted pieces, with a terminal root at the endpoint vertex supplied by each piece. Their combined triangle count is the sum of the other segments' additional counts plus a constant depending only on the skeleton and the chosen segment.

For any chosen segment, select all the other counts with sum at most \(n/576-O(1)\), where the fixed constant absorbs the shortest segments and \(m\ge144(K+2)\). Then the chosen segment is long enough for the theorem. The \(E\) regions are disjoint for all sufficiently large \(n\), as each has its specified segment using more than half the triangles. Relative to all ordered weak compositions of the fixed total, each region has limiting fraction \(576^{-(E-1)}\), by the formula \(\binom{L+E-1}{E-1}\) for the number of choices with total at most \(L\).

The type-preserving automorphism group acts faithfully on the edges when \(E\ge2\). A nonidentity element forces at least two length coordinates equal and fixes only \(O(n^{E-2})\) compositions. The same bound applies within the union of the dominant regions. Burnside's orbit formula therefore gives the same limiting fraction for these regions among unlabelled shapes. The labelable fraction has lower limit at least \(E/576^{E-1}\) in each order residue. A single segment gives a pure snake. For \(E\ge2\), choose a small fixed \(c>0\) with \(2c(E-1)<1/576\). Requiring each of the \(E-1\) smaller lengths to lie in \([cn,2cn]\) still gives \(\Theta(n^{E-1})\) qualifying choices. Thus a positive fraction is possible with every segment growing proportionally to \(n\).

## Independent replay

From this directory run `python -I -B -O audit.py`. The checker replaces only the constructor's output receiver. It ignores emitted abstract vertex IDs and derives the complete slot and edge spectra, the successive intersections of the snake, and both rooted pieces from the actual graph labels. Both the main constructor and this independent replay accept a single-vertex piece directly. The constructor's default test checked 72 graphs. The independent replay checked 108 graphs with two nontrivial pieces and 48 with a trivial piece, totaling 934,430 triangles. Three corrupted graph inputs and four invalid construction inputs were rejected. [Constructor](bridge.py) · [Independent scorer](audit.py) · [Replay record](replay.json)
