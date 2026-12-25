# Refined hooked-order cutoff

Every triangular cactus with \(4m+2\) triangles whose cut vertices induce a path has an almost-graceful labeling from a hooked Skolem pairing for \(m\ge72\). This includes unrestricted vertex degrees and omits the vertex label and edge label \(3(4m+2)\). The [finite census](HALF-BRIDGE.md) separately covers \(0\le m\le11\).

The [previous portfolio argument](PORTFOLIO.md) proves the non-isolated case for \(m\ge77\). It proves the isolated case from \(m=87\) by using all O'Keefe joint types and the left-joint exchanged Hilton repair. The change here is to use the O'Keefe one-deletion left-joint interval only within a more precise count range.

## Choosing the physical orientation

Normalize the old central pattern to LRL and put \(k=\lfloor(2m-1)/3\rfloor\). A potential donor comes from deleting one copy in a repeated pair in either of the two old windows. The new central move is the old L immediately after the old center. In O'Keefe (O), the new macro is the next old move after that L. Define the head excess \(\delta=S_k-k\), with the old suffix count \(S_k\) as in the [isolated-center proof](ISOLATED.md).

If the new macro is old R, keep the old physical letters and use O's E-low test. Here the exact one-deletion O-left interval is available for every allowable \(\delta\). If the macro is old L, exchange the physical letters. The preceding move and the macro are then both physical R, so O uses E-high and there is no E-low crossing to check. At a repeated old R pair this exchange gives a right joint, whose interval is available for every \(\delta\). At a repeated old L pair the exchange gives a left joint, for which the current numerical certificate requires \(\delta\le2\).

The [checker](PortfolioAudit.cs) first tests repair in the unexchanged case with the genuine H-left or O crossing conditions. If that test succeeds, the mask also admits a repair in the exchanged case whenever \(\delta\le2\) or its two windows contain a repeated old R pair. The position used for the exchanged case may differ from the one used for the unexchanged case. This criterion works for either unknown macro letter. It can leave an individual half mask unresolved even when the other half supplies a repair.

## Pairing the residual halves

For the three representatives \(m=120,121,122\), the exact local masks leave respectively zero, two, and five half states whose repair is not certified by the criterion above. A state records its old K-switch compatibility type, its suffix excess, and whether it satisfies the head conditions of the two-deletion repair. The type combines the actual K-offset with the possible offsets of conflicting regular early highs in both unit forms. It is the same type used in the original [front reduction](ISOLATED.md).

For each pair of unresolved states, the solver first checks reciprocal compatibility. The only compatible pairs have both suffix excesses zero, and at least one member meets the head conditions for the existing two-deletion repair. Its window contains five consecutive old R moves starting at \(m-3\), and it has either \(w_{k-1}=R\) or \(w_{k-2}=w_{k-1}=L\). Hence one of the original two-deletion geometries completes the construction. All paired front conditions retain their form under \(m\mapsto m+3,\ k\mapsto k+2\).

For \(m\ge72\), five of the six retained integer interval implications hold without a finer case condition. The O-left one-deletion implication holds with the extra condition that physical L is old L or \(\delta\le2\). This is exactly the condition used above. The six implications test the full unbounded integer domain from the cutoff using exact integers.

## Reserving one additional label for a non-isolated center

Use the [original non-isolated construction](REPEATED.md). Before choosing the adjustable donors there are at least nine candidates after the earlier exclusions. The count \(\lfloor m/2\rfloor-2-\lfloor(m-2)/3\rfloor-2\) has this lower bound for \(m=72,\ldots,77\) and increases by one at every increment of six.

If K takes its low and forces a late row to switch to high, the new high is \(u+10m+2-3q\) for some integer \(0\le q\le12\). Every originally selected early high is at most \(u+9m+6\), and all graft highs are at most \(u+\max(7m+2,6m+5+\lfloor m/2\rfloor)\). Both bounds lie strictly below \(u+10m-34\) for \(m\ge72\). An early high created by a donor-induced switch is at most \(u+8m+4+\lfloor3m/2\rfloor\), as shown in the [previous portfolio note](PORTFOLIO.md). The only possible K-switch value that can reach that band is \(u+10m-34\) at \(q=12\). Indeed a collision requires \(3q\ge\lceil m/2\rceil-2\ge34\). Exclude any adjustable donor whose early switch would use this one label. There is at most one such donor because the lower donor marks are strictly decreasing in donor index and therefore the distinct switched early highs are strictly increasing in donor index. At least eight candidates remain. The original maximum-degree-two conflict graph now yields three independent donors by the same greedy choice. This covers all non-isolated centers at \(m\ge72\).

## Replay

Run `python -I -B -O check.py proof` from this directory. It checks coupled anchor bounds, both macro orientations, the two-deletion conclusion, six unbounded integer implications and the extra excluded donor. [Finite mask verifier](PortfolioAudit.cs) · [Integer checks](intervals.py)
