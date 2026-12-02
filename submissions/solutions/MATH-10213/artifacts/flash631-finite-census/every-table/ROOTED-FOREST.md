# Attaching arbitrary rooted pieces to a windmill from any supplied table

Let a rooted piece be a finite collection of triangles grown from one vertex by adding one triangle at a time. Each added triangle meets the existing graph at exactly one vertex. Branches may continue from both new vertices, and any vertex may support any number of further triangles.

Prescribe \(r\) nonempty pieces with \(K>0\) triangles in total. Start each piece at one private tip of a different retained windmill vane. The whole graph has \(n\) triangles, including its \(n-K\) windmill vanes. If \(n\ge10{,}000(K+1)\), every ordinary or hooked Skolem table of order \(n\) labels this prescribed graph. The central vertex has label zero. Each row keeps its three original edge lengths. At least \(6^K\) different sets of rows supply the off-hub triangles. Including the optional vane orientations, each table gives at least \(6^K2^{n-r-3K}\) distinct vertex-label sets. The bound also allows \(K\) to grow with \(n\). When \(K=0\), every table at every admissible order gives \(2^n\) distinct sets directly by the vane orientations below.

## Counting candidate triangles

For a row \(A=(p,q)\), its three original marks are \(0,n+p,n+q\). Its gap is \(g_A=q-p\). Let \(h\) range over all left endpoints. The row containing the left endpoint \(h\) is its owner \(C=(h,q_C)\), with gap \(g_C\). For each \(q<h\le p+n\), introduce the candidate triangle

\[
             \{n+h,\ h-q,\ h-p\}.
\]

Call \(n+h\) its high mark and the other two its low marks. The lows lie in \([1,n]\), and direct subtraction recovers \(g_A,n+p,n+q\). Discard a candidate if one of its lows equals \(g_C\). At fixed \(h\) this discards at most one candidate because the offending input endpoint must equal \(h-g_C\).

Use the proved two-good-endpoint bound in the preceding [every-table report](EVERY-TABLE.md). With \(t=\lfloor n/48\rfloor\), at least \(n/3-8t+5/3\ge n/6\) rows have at least \(t\) donors at their left endpoint. Hence the retained candidate count \(E\) satisfies

\[
       E\ge(n/6)(n/48-1)-n=n^2/288-7n/6 .
\]

View candidates as triples on \(n\) possible highs and \(n\) lows. Any two distinct marks occur together in at most one candidate. A high and a low determine one endpoint of the donor. Two lows determine the gap, hence the donor, and the smaller low then determines the high. Two highs never occur together. At a fixed mark a specified donor supports at most two candidates, one for each assignment of a fixed low to its two endpoints. At a fixed high there is at most one.

Set \(d=\lfloor E/(2n)\rfloor\). Repeatedly delete any mark belonging to fewer than \(d\) remaining candidates, discarding its incident candidates. This process cannot delete all candidates. At most \(2n\) marks can be removed and each discards fewer than \(d\) candidates. The resulting family has minimum degree at least \(d\), meaning each surviving mark belongs to at least \(d\) candidates. Each surviving low has at least \(d\) distinct high neighbors, by the two-mark bound. The stated order assumption gives \(d\ge n/576-19/12>16K\).

## Assigning the pieces

Choose distinct surviving high marks as the piece roots. There are at most \(K\) nonempty pieces. Protect their owner rows, keeping these vanes at zero in their original orientation. Process the remaining triangles in any order that visits a parent before its children. For a new triangle with existing vertex \(v\), choose a surviving candidate containing \(v\). Its other two marks become new vertices.

If \(v\) is high, its owner row has already been dealt with. If \(v\) is low, the candidate introduces a new high \(n+h\). Reorient its owner \(C=(h,q_C)\) from \((0,n+h,n+q_C)\) to

\[
                      (0,g_C,n+q_C).
\]

This keeps the vane at zero and preserves its edge lengths. It releases the high mark \(n+h\) for the new triangle. Reserve \(g_C\) as a private hub-vane tip. The owner and donor are different because the donor ends strictly before \(h\).

The following count justifies each choice. Protected rows consist of the selected root rows, previous donors and previous reoriented owners. There are at most \(3K\). Occupied marks consist of all selected roots, up to two new marks per earlier piece triangle and at most one extra low tip per earlier reorientation. There are at most \(4K\) occupied marks and at most \(3K\) occupied lows.

* Protected donor rows exclude at most \(6K\) candidates through \(v\).
* Reusing an occupied mark other than \(v\) excludes at most \(4K\), by the two-mark bound.
* At a low \(v\), a protected new owner excludes at most \(3K\). Each owner specifies its high, and the high together with \(v\) specifies at most one candidate.
* At a low \(v\), a proposed owner gap equal to an already occupied low excludes at most \(3K\). Distinct owners have distinct gaps. Equality with either low of the proposed candidate was already filtered out.

The total is at most \(16K\). A legal candidate therefore remains. Protect its donor and its newly reoriented owner, if any. The only shared vertex with the growing piece forest is \(v\). A fresh low is absent from the original ordinary vanes. A fresh high can occur in an original vane only as the left mark of its owner, which the reorientation removes. Each unchanged or reoriented vane has exactly its prescribed incidence at zero. Induction proves the claimed shape.

Every row retains its original spectrum. For ordinary tables, the full edge spectrum is \(1,\ldots,3n\). Hooked tables give \(1,\ldots,3n-1,3n+1\), and the vertex mark \(3n\) is absent.

## Counting label sets

Fix the roots, a traversal and a deterministic assignment of the two new marks to the two prescribed tips. After \(j\) placements the bounds for protected rows, occupied marks and occupied lows are \(r+2j,r+3j,3j\). The four exclusions above cost at most \(4r+12j\). At least \(12(K-j)\) candidates remain. This gives at least \(12^K K!\) sequences. A given set of donor rows has at most \(K!\) possible orders. At a specified parent, a specified donor gives at most two candidates. Thus each donor set accounts for at most \(2^K K!\) sequences, yielding at least \(6^K\) distinct sets of off-hub donor rows.

For any one such construction, let \(F\) count the placements at a low parent. Exactly \(r+K+F\) rows are protected. Each placement at a high parent adds two new lows. Each placement at a low parent adds one new low vertex and one new owner gap. There are therefore exactly \(2K\) occupied lows, including all \(F\) distinct reoriented-owner gaps. Among untouched and unprotected hub vanes, omit every row whose gap is already occupied. The number of available rows is at least \(n-[(r+K+F)+2K-F]=n-r-3K\).

Flip any subset of these remaining vanes at zero. Their low gaps are distinct and fresh, and their removed highs are private hub tips. Different subsets yield different vertex-label sets. The high right-endpoint marks \(n+q\) that disappear are exactly those of the off-hub donors. Every original or reoriented hub vane retains its right mark, while every high in the pieces is a left mark. Thus different donor sets still yield disjoint families of final vertex-label sets, proving the product bound.

## Evidence and limits

The [builder](forest.py) constructs literal triples from a supplied table. It constructs the incidence family in memory using quadratic work and, in the worst case, quadratic space. The [replay](forest_audit.py) uses the existing independent row-spectrum and rooted-incidence checks and published-formula fixtures in the [earlier checker](check.py). The [record](forest-replay.json) includes each successful row change and each failed smaller attempt.

The example has three rooted pieces and 21 off-hub triangles. It includes a depth-nine path and a triangle with branches continuing through both of its new tips. At orders 400, 401, 402 and 403 the greedy construction passed. Their minimum core degrees were 25, 25, 24 and 25, and their independent optional vane counts were 336, 337, 339 and 339. For each table, all 16 subsets of four chosen optional vanes yielded distinct verified label sets. Flipping every optional vane also passed. A duplicated source row was rejected in each positive run. Orders 160–163 exhausted the deterministic greedy choices for this same example. The theorem's sufficient threshold for this prescription is 220,000. These small computations do not measure the least order at which every table works.

The starting vane of each nonempty piece has one decorated tip in this theorem. The result does not settle the general triangle-cactus conjectures or the case of every fixed cactus at its unpadded order. This is a local proof and reproducible check, without an independent novelty or peer-review determination.
