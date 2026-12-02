# Extending the half census with low-K reserves

This guard extends the [central donor proof](HALF-ADVANCED.md) to choices that use low K. It closes all cut paths at \(m=12\), or 50 triangles. The earlier checked range through \(m=11\) uses the higher-K capacity and literal residual repairs.

Normalize the old center to L and retain at least one old L immediately before it. Write \(A\) for the number of old L moves in this head and \(T\) for the whole word's old L count. Delete \(d\) copies at and after the center and use physical L for old R. The new macro goes left. Its first left coordinate is \(u+2m-2\). K-low is \(u+4m+1\) and the final left rail is at most \(u+4m-2\), because the width from K to the last retained row drops by at most \(2m\). K-low also lies between the donor low and high bands.

If a retained late row has low equal to K-low, write \(j\) for its zero-based raw late-row index and \(q=2m-j\). The amount of left displacement after K through that row is \(2j-2m+1\). The corresponding total width drop equals \(j+1\), so the amount of right displacement through that row is \(q\). This gives \(1\le q\le m\). The number of ordinary right moves available after deletion is at most \(T-A-d\), and the \(d\) omitted width steps can contribute at most \(d\) further right units. It follows that
\[
1\le q\le\min(m,T-A).
\]
The unique late low that hits K must change to its high \(u+10m+2-3q\). This lies above B, F and the late low stream, since it is at least \(u+7m+2\). It remains below the final right rail because the row's gap exceeds its remaining width decrease.

Reserve every possible high in this interval of \(q\). Discard a low-K capacity if an already chosen early high uses a reserved label. Exclude an individual donor if its upper mark or the early high it forces uses a reserved label. The other exclusions and the degree-two conflict count are the same as before. This argument does not inspect the order of any late letters. The stronger capacity is the maximum over both K choices and both unit forms.

At \(m=12\), the 140,737,496,743,936 shapes leave 54,564,919 candidates. These comprise 36,443,409 isolated centers and 18,121,510 non-isolated centers. Each of the nine matching residuals has a literal low-K labeling. Run `python -I -B -O check.py finite --orders 12` to check the full census and all nine labelings. [Native guard](HalfAdvanced.cs) · [Counts and witness digest](finite-counts.json)
