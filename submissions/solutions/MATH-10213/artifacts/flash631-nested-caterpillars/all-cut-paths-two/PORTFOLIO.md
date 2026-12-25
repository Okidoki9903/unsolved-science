# A smaller uniform cutoff using the local front portfolio

Every triangular cactus with \(4m+2\) triangles whose cut vertices induce a path has an almost-graceful Skolem labeling for \(m\ge87\). The labeling omits both the vertex label and edge label \(3(4m+2)\). Together with the [literal small-order proof](README.md), this covers \(0\le m\le7\) and \(m\ge87\).

This argument uses the [isolated-center reduction](ISOLATED.md), the [exact donor intervals](INTEGER-BRIDGE.md), and the [non-isolated-center proof](REPEATED.md). It changes only the choice of front repairs and two numerical margins.

## Isolated centers

Above \(m=86\), the integer donor admission holds for H-left, O-left, and O-right with one deletion. It also holds for all three geometries from the two-deletion proof. This leaves out H-right with one deletion. The [portfolio checker](PortfolioAudit.cs) checks that a front repair can always be chosen among the other cases.

Use the normalized old central word LRL and the two windows in the original proof. A one-deletion candidate has its new center equal to the old L immediately after the old center. The new head's suffix count \(A_i\) for old L is the old head's complementary suffix count minus the deleted bit, with the same index shift as in the original proof. In H, the physical directions remain the old directions. Use H only at a left joint and only when one of its unit bonuses \(b\) satisfies \(A_k+b\ge k\) and lacks a hit in the modeled crossing range. A K-high hit at a regular index \(i\) would have \(3i\le2m-4\) and \(A_i+b=i+5\). The lower bound at \(k\) then gives \(i\ge k-5\). This rules out K-high collisions outside the inspected range for that H branch alone.

For O, suppose first that the old move at \(2m+2\) is R. This is the new macro, so physical L is old L. Since the preceding new move is L, use the E-low choice. A bad E-low crossing has \(2i+A_i+b=2m\) and \(i\le k\). There are at most \(k+5\) physical L moves in the shortened suffix from \(k\) to the macro, including the preceding L, so \(A_k\le k+4\). With \(A_i\le A_k+k-i\), a failed E-low requires \(i\ge k-4\). Thus absence of this crossing in the checked O window suffices for O alone. If the old move at \(2m+2\) is L instead, exchange the physical directions. The preceding move and the macro are both R and E uses the high choice. Both O joint types are admitted in the threshold considered, so this alternative is always available for that selected deletion.

For each residue of \(m\) modulo three, the checker first makes the exact possible half types from the two windows, tests the allowed one-deletion fronts above, and discards half types that have no reciprocally compatible counterpart. Residues zero and one have no paired residuals. Residue two has three paired residual types. On every compatible residual pair lacking a one-deletion solution, both half counts at \(k\) are \(k\), and at least one half satisfies the conditions of the original two-deletion proof. Its old bonus window has five successive R moves starting at \(m-3\), and either \(w_{k-1}=R\) or \(w_{k-2}=w_{k-1}=L\). Thus the original two-deletion test applies. The type and window formulas translate with \(m\mapsto m+3\) and \(k\mapsto k+2\), so the finite checks with \(m=120,121,122\) cover the indicated residues.

## Non-isolated centers

The original proof's greedy donor count is
\[
\left\lfloor m/2\right\rfloor-2-\left\lfloor(m-2)/3\right\rfloor-2 .
\]
It is at least nine for every \(m\ge77\), by checking \(m=77,\ldots,82\) and observing an increase of one at each increment of six.

When an interior donor \(z\le\lfloor3m/2\rfloor\) forces an early row to use its high, the original calculation already gives that row index \(i\le z-2\). Its high is therefore at most \(u+8m+4+\lfloor3m/2\rfloor\). Originally selected early highs have \(i\le m\), so they are below the same bound. The largest graft high is at most \(u+7m+2\) for the interior donors and at most \(u+6m+5+\lfloor m/2\rfloor\) for the terminal donors. The K-switch's possible new high is at least \(u+10m-34\). For \(m\ge77\), the gap between that lower bound and the upper bound on early highs is at least \(\lceil m/2\rceil-38>0\). It also exceeds all graft highs. These two sharper comparisons give the non-isolated result from \(m=77\), using the same choices and the same remaining label inequalities.

The final restricted mask calculation retains these front conditions. [Restricted portfolio](RESTRICTED-PORTFOLIO.md) · [Independent finite mask verifier](PortfolioAudit.cs)
