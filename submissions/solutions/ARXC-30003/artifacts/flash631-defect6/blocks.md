# Cores with a partition into cliques

Here $8\le k\le11$, $s=k-6$ and $K$ has a partition into $s$ cliques. We use the notation and assumptions of the main proof, including $c(S)\ge21$. We need only the sizes of the cliques. Extra edges between them will be constrained by the search.

Call the cliques **blocks**, and regard them together with the individual states of $J$ as slots. Every row of $D_6$ is a transversal, meaning that it picks exactly one state from each slot. No block has size one. Such a state would occur in every row despite having a neighbor that occurs in some row. The list of sizes below follows by distributing six extra states among $s$ blocks, putting at least one extra in each.

## Dimension and distances

Call the member of $S$ in each slot its root. Use six indicator coordinates for the six nonroots. These determine any transversal by an affine map, since the root indicator in a block equals one minus the sum of its other indicators. Thus the affine dimension of $D_6$ is at most six. Strict growth of the original row spans shows that the affine dimension of $D_i$ is exactly $i$ for $0\le i\le6$. In particular $D_1$ consists of the roots and just one other transversal $T$. A line intersects the binary cube in at most two points.

Call pairs in a single block internal. All internal pairs are edges of $P_{14}$. Between two blocks of sizes $a,b$ there are at most $(a-1)(b-1)$ edges. In fact the rows projected to those two blocks have linear rank $a+b-1$, since the six nonroot coordinates have full affine dimension. The projection must exhibit at least that many distinct choices of one state from each block. Each choice is a nonedge. If the block sizes are $1+e_i$, then
$$
|P_{14}|\le \sum_i\binom{1+e_i}{2}+\sum_{i<j} e_i e_j=21.
$$
Here and below $|P_h|$ counts edges. Nonempty distance layers imply $|P_h|\le h+7$ through depth 14.

## The constraint at depth five

Every letter maps each member of $D_5$ to a transversal. In the six coordinates, count the input states that go to a specified target slot, then subtract one. This is a linear form since the roots map to a transversal. Its coefficients are in $\{-1,0,1\}$. All negative coefficients come from the one input slot whose root supplies the target. The form vanishes on $D_5$. All nonzero forms, over all letters and targets, are proportional because the span in the six coordinates has codimension one. At least one form is nonzero. Otherwise every letter would take every transversal to a transversal, precluding a reset. A letter with a nonzero form is called a splitter.

There are two possibilities.

* **A missing state.** If a state $x$ has not appeared by depth five, exactly one new state appears at each depth from one to six. The equation at depth five is that the coordinate of $x$ is zero. A letter maps all slots whole except that $x$ can go to a different slot. In a row of $D_6$ containing $x$, this exception doubles the destination slot, meaning that two selected states go to that slot. They cannot coincide and their distance must be 14. A collision or a merge within 13 more steps would compress $S$ by step 20. Thus the destination must be a block. Write $A=\{x\}$ and $B=\varnothing$. Here $T$ changes only one root.
* **Full coverage.** Every state occurs by depth five. Any nonzero form has both signs. The forms of one splitting letter sum to zero over output slots, so there are opposite forms. Each sign is supported on just one input block by the negative-coefficient observation. The two blocks are distinct, since two disjoint nonempty subsets in the same block cannot always be selected together and both occur. Thus the equation says that selection meets a fixed nonempty set $A$ of nonroots in one block if and only if it meets a fixed nonempty set $B$ in another. For any splitter, the two affected blocks exchange these subsets before being sent whole. Indeed, each nonroot that changes destination relative to its root contributes to precisely one negative and one positive coefficient across targets. This gives exactly the exchange described, with no restriction that $|A|=|B|$. Some row of $D_6$ breaks the equation. Its image under any splitter doubles a block. Again the two images are distinct and have distance 14, and one of them is the image of a member of $A\cup B$.

For fixed block sizes we may rename equal blocks and permute nonroots within each block. For a missing state choose its block size and choose the changed block of $T$, distinguishing whether the two blocks are the same. For full coverage choose the two blocks, the marked counts and for each the type of choice in $T$ (root, marked, other nonroot). Interchange of the two marked blocks is immaterial. For each remaining size only the number of changed blocks matters. The driver also compares these representatives with literal enumeration of the masks and transversals up to these symmetries.

## Generating a letter

For a letter, choose whether it splits and whether $S$ maps to $S$ or $T$. Send the $s$ block roots to distinct slots. For roots sent to $J$, use distinct temporary names. The remaining target blocks receive their selected states from $J$, giving an entering set $V$. Any unused singleton targets are supplied from $J$ as well. This enumeration can allow more temporary names than available, which only enlarges the search. The six other states follow their assigned slots as above. Within a destination block all choices are tried, except that a separated missing state avoids $V$ since no collision involves $J$.

To check the defect of a product of up to three letters, observe that $Qf$ contains all of $J$ because $Sf$ does. If the current core part is $C$, the loss of size under $g$ equals $|C|-|Cg|$, counting the temporary names in the latter term. This follows because $g$ is injective on $J$ and $Jg$ is disjoint from $Kg$. When the current set contains $J$, the new core part is $(Cg\cap K)\cup V_g$. Thus the first two core parts and all three losses are exact. The program checks powers of each letter and products in each chosen family, rejecting any defect above four.

## Recovering the nested spans

Let $V_i$ be all transversals whose characteristic rows lie in the linear span of $D_i$. The sets $V_0,V_1,V_5,V_6$ are known by construction. We can work on the projected rows, since adding back $J$ preserves ranks and linear relations here.

For $d=5,4,3,2$ and each current letter $f$, retain those rows in $V_d$ whose images lie in $V_d$. Every row of $V_5$ maps to a transversal, by the slot equations. The retained rows include $V_{d-1}$ because $f$ takes the span of $D_{d-1}$ into that of $D_d$. A retained family of rank $d+1$ must be all of $V_d$, by linearity. Otherwise its rank must be $d$ and the family equals $V_{d-1}$. Some letter must give this second outcome, since otherwise the span of $D_d$ would be invariant.

Branch on the distinct families of rank $d$, keeping also the letters which retain all rows. Each proposed $V_{d-1}$ must contain $V_1$ and cover at least $s+d-1$ states of $K$. In the missing-state case this number is exact, since a column absent in a spanning family is absent in its span. At subsequent steps a witness to each previous proper restriction must remain possible. At $d=2$ the rank and containment determine $V_1$ uniquely.

## Tests for possible letters

Use two kinds of checks. A pool of letters may contain the real alphabet plus many extra letters. A chosen family contains only letters required to coexist on its branch.

For a pool, contract $J$ to one vertex and require strong connectivity. Require a splitter, an image $T$ of the roots, a collision, and a route from every internal pair to a collision within 14 steps. A shortest such route only visits pairs within $K$. On the first step from an internal pair it must merge or move to a different pair. If it moves to $\{u,v\}$ under $f$, the set of core states mapping into $\{u,v\}$ lies in a single fiber of the merging word. The transversals containing at most one such state must have rank seven, since they include $D_6$. The code calls such moves eligible. The same test applies at any later internal pair on the route.

For a chosen family, propagate upper bounds on merge distances. Begin with collisions at step one and include all internal pairs by step 14. A preimage under any chosen letter adds at most one step. We may ignore preimages involving $J$, except for the following necessary checks.

* A pair consisting of an entrant and a distinct core state of $Qf$ occurs in an image at depth at most seven. Take a row of $D_6$ containing a preimage of the other state and apply $f$. Thus its distance exceeds 13. If the preimage already occurs by depth five, the distance exceeds 14. This includes any two entrants.
* By step $h\le14$ at most $h+7$ pairs can have been reached. For $14\le h\le20$, forbid the reached pairs in $V_{20-h}$. The remaining rows must have rank $21-h$, since they contain $D_{20-h}$.

The initial single-letter checks apply these principles to powers, in particular to preimages of internal pairs. Self-loops of a pair never shorten a merge. Skipping a distance test when it yields no new pairs weakens the test.

## A refinement using internal paths

When there are at most 13 internal pairs, let $H$ consist of those having no route to a collision using only internal pairs before the collision. Write $m$ for the number of internal pairs outside $H$. All these other pairs merge in at most $m$ steps by a shortest internal route with no repetition. They still need such a route in any candidate pool. Each pair of $H$ avoids immediate collapse and any internal image of it belongs to $H$.

A splitter gives a doubled pair of distance 14. This pair belongs to $H$, so $H$ is nonempty. A shortest merge from a pair in $H$ must eventually leave the internal pairs, by an eligible move. One endpoint of the departing pair has changed destination block relative to its root and the other has not. Indeed the only changes on a single block are to one common other slot. Thus at least one pair of $H$ has exactly one endpoint in $A\cup B$.

In the missing-state case the block of the missing state cannot have a pair in $H$ disjoint from that state. Otherwise take the union of all blocks carrying a pair of $H$. Each ordinary block in this union maps wholly into another block of the union, by the internal image condition. Even in the exceptional block the ordinary part would carry the disjoint pair onward. The separated state goes to a block with a doubled pair, also in the union. This would make the nonempty union closed under every letter, contradicting strong connectivity since $J$ is outside.

There is a further time bound in this case. Write $x_t$ for the unique state first seen at depth $t$, $1\le t\le6$. Give an internal pair the larger of the first appearance times of its two states. The program recovers these levels from the supports of $V_t$. Any step raises a level by at most one. Before level six a pair of $H$ can neither split nor collapse. For each $t<6$ some letter takes $x_t$ to $x_{t+1}$, by first appearance. It advances **every** pair of $H$ at level $t$ to one at level $t+1$. The occupied levels of $H$ therefore form a suffix beginning at some $a$.

If any of these levels has just one pair of $H$, let $u$ be the last such level. A shortest merge starting from level $a$ in $H$ must visit that unique pair before splitting. It takes at least $u-a$ steps to get there. Consequently its distance is at most $14+a-u$. From any pair in $H$ at level $t\le u$ we can reach it in $u-t$ advancing steps. This gives the upper bound $14+a-t$ at level $t$. In particular no doubled pair can lie at a level $a<t\le u$.

The program tries every $H$ meeting these necessary conditions, with the resulting deadlines included in the common distance tests. For each splitter the search allows any doubled internal pair of its image with at least one endpoint from the moved set and with distance 14 still possible. For more than 13 internal pairs the whole refinement is omitted.

## Selecting witnesses

Require witnesses for the image $T$, a splitter, each proper restriction in the span recursion, each nontrivial incoming and outgoing state arrow needed at a contracted vertex, and a collision or eligible first move for each internal pair. When using $H$ also require an eligible departure from $H$. Choose a requirement with the fewest potential witnesses. Branch on the first witness in pool order, discarding earlier witnesses for that requirement and candidates incompatible with the new chosen family. This keeps every actual alphabet on at least one branch.

If those requirements have all been met, a pair forced to merge within 14 may still lack such a path using the chosen letters alone. Follow a shortest merge in a genuine completion. The first new transition must start at a pair reachable in at most 13 steps with chosen letters. It can be a collapse or an arrow to a distinct pair still able to merge within 14 in the pool. Branch on a letter supplying such a transition. Likewise, if the chosen state graph is not strongly connected, branch on an arrow leaving a proper set of reachable vertices. A branch passing all tests without requiring a further witness would be unresolved.

| Block sizes | Starting cases |
|---|---:|
| 2,6 | 12 |
| 3,5 | 25 |
| 4,4 | 17 |
| 2,2,5 | 25 |
| 2,3,4 | 65 |
| 3,3,3 | 17 |
| 2,2,2,4 | 32 |
| 2,2,3,3 | 52 |
| 2,2,2,2,3 | 33 |

All 278 starting cases were excluded. The run enumerated 17,007,112 candidate maps before the power checks, kept 7,194,919 after them and kept 5,327,500 after the individual distance checks. There were 4,001 completed span chains and 279,893 nodes in the witness search.
