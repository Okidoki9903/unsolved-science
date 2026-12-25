# A sparse row prescription with arbitrary completion

Fix a positive triangle budget \(b\), put \(T=40(b+1)\), and write \(n=4m+e\) as in the [fixed-table theorem](UNIFORM.md). At every \(n\ge4800(b+1)\) we have \(m\ge30T\). There is an explicit list of at most \(37T+3=1480(b+1)+3\) pairs of slots with the following property. **Every valid ordinary or hooked table of order \(n\) containing these pairs labels every hub-rooted triangular cactus of order \(n\) with \(K\le b\) off-hub triangles.** The list depends on \(n,b\) alone. Its size bound is independent of \(n\). At least one completion exists because the list is extracted from the published full table.

## Which pairs are prescribed

Use the same three formula pieces as in the fixed-table theorem. Select the following subsets of the reference table, retaining their physical endpoints in any completion.

* Use the early rows with indices \(i\in[2T,4T]\) as hosts.
* Use the early rows with indices \(j\in[2m-3T,2m-2T]\) as donors at the hosts' right tips.
* From the late rows \(G\), select every row with either endpoint in \([2m-17T,2m+17T]\). These are the donors at the left tips.

The first two groups have \(2T+1\) and \(T+1\) rows. The third has at most \(34T+1\) rows because no two rows share a slot. The formula for a host remains \((4m+i+a,8m-i+b_0)\), where \(a,b_0\) are the left constants in the table of the fixed-table proof; use \(a',b'\) from that table for the right-tip donors. The bounds \(m\ge30T\) place those indices on the indicated regular pieces, including in Hilton's and O'Keefe's tables. All low marks now belong to \(X=[2m-12T,2m+18T]\subset[1,n]\).

## Candidate counts

At any low \(x=2m+u\in X\), choose host indices in \([2T,5T/2]\) if \(u\le3T\), and \([7T/2,4T]\) otherwise. For \(h=4m+i+a\), the slot \(t=h-x=2m+i+a-u\) belongs to \([2m-17T,2m+17T]\subseteq[1,4m]\). No more than six index choices miss \(G\). Every other slot determines a prescribed donor, with its other low given by

\[
                   y=2m+2i-u+2a-\delta .
\]

For the lower range, \(T-4\le y-2m\le17T+7\). For the upper range, \(-11T-4\le y-2m\le5T+7\). Both give \(y\in X\). Every host gap is at least \(4m-8T-2>2m+18T\). This frees its high without losing candidates to its own gap. At least \(T/2-7\) distinct left highs are available through every low.

At any fixed left high, choose \(x=2m+u\), \(0\le u\le2T\). The same slot is in the prescribed interval, and \(2T-4\le y-2m\le8T+7\). At most six values miss a late donor and each candidate accounts for at most two choices of \(x\). This gives at least \(T-3\) candidates. At any right high, write \(j=2m-s\), \(2T\le s\le3T\). Its two lows are \(2m-s-i+b_0-b'\) and \(2m+s-i+b_0-a'\). Subtracting \(2m\), these lie in \([-7T-4,-4T+4]\) and \([-2T-4,T+4]\). Thus all \(T+1\) donors qualify.

The minimum count \(T/2-7=20b+13>16K\) suffices for the fixed-table embedding, with \(2T+1\) paired host rows available. The codegree and occupation bounds depend only on the slot partition and the uniqueness of each gap. All rows used for attachments and for releasing high labels are among the prescribed rows. Every other row of any valid completion starts as its own hub triangle. The spectrum, shape and \(6^K2^{n-r-3K}\) vertex-label-set bound now follow from the same proof.

## A completion that changes three actual pairs

Run **python -B sparse_audit.py** in this directory. The example has \(b=K=8\), two hub vanes with both tips decorated, and depth two beyond all four tips. It uses \(m=10800\), so the tested orders are \(43199,43200,43201,43202\). The first of these also satisfies the exact \(m\ge30T\) condition. For the ordinary \(n=43200\) case the replay changes three unprescribed pairs and reverses the order of all input rows. It checks the resulting slot and gap inventories, then reconstructs the desired labeled cactus from the modified table. A second valid table missing prescribed pairs exercises the rejection path. The record contains every changed row, both versions of the three-pair trade, and the actual numbers of prescribed pairs. [Replay](sparse_audit.py) · [Recorded checks](sparse-replay.json)
