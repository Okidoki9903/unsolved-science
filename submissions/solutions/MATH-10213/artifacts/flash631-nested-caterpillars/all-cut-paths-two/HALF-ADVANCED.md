# Stronger geometric guards for the half census

The [baseline half method](HALF-BRIDGE.md) joins only halves for which all tested direct frames fail. This supplement adds more sufficient frames before joining. The additional decisions use the half letter counts, one late switch index on an isolated half, and the crossing run lengths for a non-isolated pair. The exact pairing portfolio and independent final graph score are reused.

The [native source](HalfAdvanced.cs) adds these guards to the half catalogue.

## Isolated centers

Normalize the middle moves to RLR. The exchanged Hilton frame has its macro moving left at the center. The original Hilton frame reads the complement and has its macro moving right at the same center. The previously proved early stream and rail comparisons remain in force in each case.

### Exchanged Hilton with low K

Write \(u\) for the macro's left coordinate. Its next left coordinate is \(u+2m-2\), and K-low is \(u+4m+1\). The left end never reaches K-low, since at most \(2m-1\) further moves are physical L. The only possible private conflict is with one late low, whose offset from \(u\) is \(6m+Q_j-2j\). Here \(j=0,\ldots,2m-1\) indexes the late row and \(Q_j\) counts the left moves from the macro through that row. The equality is \(2j-Q_j=2m-1\) and determines at most one \(j\ge m\). This index depends only on the opposite half, which supplies the entire sequence \(Q_j\).

When the equality holds, move that late row's private label to its high \(u+4m+2+3j\). It exceeds the late low stream and the fixed B/F labels because \(j\ge m\) and \(m\ge4\). It is below the final right rail because that row's gap exceeds the remaining width loss. The remaining possible collision is with a selected ordinary early high. For each unit choice check the usual early right rail and record the indices \(j\) with this equality to a selected high. A head can bypass matching with low K if either unit choice clears the index supplied by the opposite head. A missing hit has no alternate label and uses its own sentinel state.

### Original Hilton

Complement the half names and put \(u\) at F. The macro is then right. The final left endpoint is \(U=T+f+b\), with the physical L total \(T\), initial indicator \(f\), and unit indicator \(b\). The regular early gaps and widths are \(4m+1-2i\) and \(12m+6-i-[i>j]\), where \(j=m-1-\mathrm{turn}\) is the unit's double move. The first G right endpoint is \(J=u+8m+5\).

Use A-low \(2m+3\) when above \(U\), or use A-high \(10m+4\) when it is strictly above \(J\). The high lies inside the skipped macro gap. For each early row use its low if above \(U\) and unequal to A, or use its high if above \(J\) and unequal to A. Every chosen early high is below the last pre-macro right endpoint. The F-low is \(u+4m+1\) and all regular late highs are strictly above it, strictly ordered, and below the final right endpoint by the remaining-width argument. All chosen early lows are below F-low. If \(u=0\) the early left coordinates are zero, which also gives this separation. The unit and opening holes are as in the base table.

## Non-isolated centers

Normalize the center letter to L and read a half ending L. Suppose the opposite half ends in a run of \(r\) L moves, so \(d=r+1\) repeated copies can be removed from the old central joint, retaining at least one on the read side. Use the complemented physical letters. The new left macro follows the held left endpoint \(u\). The run with no subsequent opposite letter cannot pass the capacity test below because \(d=2m+1\) exceeds the donor pool size.

For each unit choice, use the exchanged Hilton frame with K-high \(u+8m+1\). Its base early rule and B/F marks are the same as for the isolated case, since the last retained move before F is physically R. The final right endpoint is at least
\[
8m+3 + (4m+1-T_{\rm old}) + f+b.
\]
Indeed, deleting old L moves does not change the total count of physical L. The left macro contributes \(2m-3\) additional width units, any other omitted steps only add left displacement, and the last remaining width is at least \(6m+6\). Use this lower bound to protect every selected early high from the right rail.

A late row \(z\in[m+3,2m-1]\) donates
\[
(u,\ u+4m+2-2z,\ u+8m+5-z).
\]
Its lower mark lies strictly inside the skipped left macro gap. The upper mark is strictly above B, F and all late lows, which are at most \(u+6m+1\). It is strictly below K-high, and is required to be below the lower bound on the final right endpoint. Exclude any upper mark that equals an already selected early high. A donor lower mark can hit at most one ordinary early low. Its high alternative must clear the final right threshold and avoid K-high and that donor's upper mark.

With these exclusions, the only remaining conflicts between two donors occur when a forced alternate high equals the other's upper mark. The upper marks are distinct and the alternate highs are distinct, so the undirected conflict graph has maximum degree two. In each path component with \(k\) vertices one can take \(\lceil k/2\rceil\), and in each cycle one can take \(\lfloor k/2\rfloor\). The capacity is the sum of these numbers. When it reaches \(d\), remove any independent selection of \(d\) donor rows and restore them at \(u\). The gaps and widths of all selected rows retain their differences. The remaining G low tips are still above the final left endpoint because their gaps exceed the remaining width loss.

Neither late rail bound uses the order of the remaining right-hand moves. The graph capacity depends only on the read head and the global letter count. A reciprocal half pair bypasses matching if a reading with a retained L run has capacity at least the opposite run length plus one.

## Finite runs

The finite verifier uses these additional tests at orders 38, 42 and 46. It reconstructs all matching failures from the two halves, then scores a complete labeled graph for each. A separate literal construction samples both Hilton variants and one through four donors. [Literal controls](finite_controls.py) The ordered graph-stream SHA-256 digests reproduce the original census. [Recorded counts and digests](finite-counts.json) · [Exact replay](check.py)
