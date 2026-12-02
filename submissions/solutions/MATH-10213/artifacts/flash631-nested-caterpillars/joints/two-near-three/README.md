# Two joint pendants at order $4s-1$

For every $s\ge2$, start with a triangular snake on $4s-3$ triangles. Add two triangles at prescribed joints, which may be distinct or the same. Every such shape admits a labeling with labels in $[0,12s-2]\setminus\{12s-3\}$ and edge differences $[1,12s-4]\cup\{12s-2\}$. At a coincident site the chosen junction belongs to four triangles. At distinct sites each belongs to three.

The hand proofs cover the coincident sites, both end joints, and the late-part family, for all large $s$. The other distinct sites use the finite table of unbounded integer cases below. For $2\le s\le7$ the literal checker constructs every shape directly. At $s=1$ there are no joints on the starting snake. [Hand proofs](FAMILIES.md) · [Constructor and literal checker](construct.py)

## Prescribed moves and exhaustive split

Number the joints from zero. In a word beginning with R the doubled runs at joints $a<b$ require two repeated move letters, at zero-based indices $r=a+1$ and $t=b+2$. Start with the alternating word and flip L and R in $[r,t)$. A joint of the originally pure snake then has two moves in its run if and only if prescribed. Reflection of the block path sends $(r,t)$ to $(4s-2-t,4s-2-r)$, so assume $r+t\le4s-2$. The same prefix formula applies to coincident sites by taking $t=r+1$.

For distinct sites, the possible values satisfy $1\le r$, $r+2\le t\le4s-3$. Split the range as follows.

| Condition | Construction |
|---|---|
| $r=1,\ t=4s-3$ | Both end joints |
| $r\ge2,\ t\le2s-2$ | Reflect to the late-part family |
| $r\le2s-1,\ 2s\le t\le4s-4$ | Graft case `cross` |
| $r=1,\ t\le2s-2$ | Graft case `end` |
| $t=2s-1$ | Graft case `central` |

The last three rows are split by $s$ modulo three and the free move-index parities. This gives twelve `cross`, six `end` and six `central` cases. A separate elementary integer query checks that the split covers the entire stated range. [Recipe table](cases.json) · [Exact arithmetic replay](certify.py)

## Why the two-pass test is complete for a recipe

Use O'Keefe's rows in the width order A, B, H, F, late, C. Each row of width $w$ and gap $g$ has the two private choices $L+g$ and $R-g$ and realizes the differences $g,w-g,w$. The Graft cases keep these rows nested, with either F or C reserved to append at the end. The first move drops the right endpoint by two, from $12s-2$ to $12s-4$, skipping the hook. The width and gap table below is O'Keefe's. Each success uses every pair once. For the small search a second table is available from Hilton. [O'Keefe, 1961](https://doi.org/10.7146/math.scand.a-10624) · [Explicit O'Keefe pairing, p. 63](https://jims-a.org/index.php/jimsa/article/download/216/pdf#page=3) · [Hilton, 1969](https://doi.org/10.7146/math.scand.a-10931) · [Hilton's table, reprinted as Table 15](https://combinatorialpress.com/article/ars/graceful-labellings-of-variable-windmills-using-skolem-type-sequences.pdf#page=32)

| Row | Width | Gap |
|---|---:|---:|
| A | $12s-2$ | $4s-1$ |
| $B_i$, $1\le i\le2s-2$ | $12s-3-i$ | $4s-2-2i$ |
| H | $10s-2$ | $4s-2$ |
| F | $8s-2$ | $2s-1$ |
| Late $j$, $1\le j\le2s-3$ | $8s-2-j$ | $4s-1-2j-2\mathbf1_{j\ge s}$ |
| C | $5s$ | 1 |

Under decreasing width, the B left tips strictly decrease and the B right tips strictly increase. Their ranges are disjoint, as the left tips are at most $4s-4$ and the right tips at least $8s$. Likewise the late regular left tips decrease and the right tips increase. In the first late row the right tip exceeds the left by three, which separates these two late streams throughout.

If the large move after H shrinks the left endpoint, the late left tips lie in $[4s-1,7s-2]$. These bounds come from the first and last late rows. In each row the prefix left count is at most one from the alternating count, and the large move contributes $2s-1$ extra units, or $2s$ when F is omitted. Thus every B left tip avoids both late streams, and every late left tip avoids both B streams. If the large move shrinks the right endpoint, the late right tips lie in $[5s-1,8s-3]$, since there are no extra units in the left count of regular late rows. Now every B and late right tip avoids the other stream. Call the side in either case the safe side.

Fix the tips in A, H, F and C if present, and fix the last late tip if it is used as the anchor for the appended row. Reserve the two new labels of an appended row. First take the safe tip in each unfixed row whenever it is available. If a safe tip is blocked by a rail, the hook or one of the prescribed labels, use the other tip. This procedure can fail only if a row has both tips blocked by the fixed labels and rails, or if an early row and a late row forced to their unsafe tips need the same label. Such a pair cannot be repaired by choosing another safe tip. Every other pair is separated by the two-stream bounds. This gives a collision test that does not need general matching.

The symbolic checker evaluates these conditions for all $s,r,t$ in each case. Between consecutive large drops the retained endpoints visit contiguous integer intervals, so testing for a collision with an endpoint uses finitely many closed intervals. The only large drops are the first move, the move after H, and the move to C if retained. An omitted F merges its drop with the following unit drop. Its effect on the count is computed explicitly. The prefix rule uses integer division throughout. [Symbolic geometry](geometry.py) · [Symbolic collision tests](arithmetic.py) · [Independent literal comparison](check_symbolic.py)

## Reading one recipe

The recipe lists an orientation, a withheld row, five side flags, and a two-number placement rule. Side flags follow A, H, F, C and the last late tip if pinned, with one meaning left. The placement rule first chooses a rail anchor or the last private label. For a rail anchor use the preceding shared label on a repeated move and the other endpoint otherwise. A private anchor is available only on a nonrepeated move. Its second number selects one of the translations of $\{0,g,w\}$ or $\{0,w-g,w\}$, by specifying which point coincides with the anchor. Two other labels must be fresh. No earlier private label is used again except the intended last private anchor.

Run these with assertions enabled.

```sh
python -I -B construct.py
python -I -B certify.py
python -I -B check_symbolic.py
```

Only the arithmetic replays require `z3-solver`. The literal replay uses the shared pairing tables and graph scorer in this artifact. The literal check builds the graph from actual triples, verifies the exact hooked edge spectrum, and recovers every repeated joint and its position. Exploratory menu searches and their timeout results are outside the proof.

[Verification record](../../verification.json)
