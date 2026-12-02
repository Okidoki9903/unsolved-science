# Exact distance ceiling for abelian covers of the 330-qubit surface code

**The maximum distance among connected regular elementary abelian 2-covers of this fixed surface is 12.** The 2,048-sheet cover in [certificate.json](certificate.json) attains it in both CSS sectors. For arbitrary finite abelian deck groups, the same base has a uniform upper bound of 20 in each sector. Whether 20 is attained remains open here.

| Construction | Physical qubits | Logical qubits | Distance | Check weight |
|---|---:|---:|---:|---:|
| Published base | 330 | 68 | 6 | 5 |
| Earlier 16-sheet cover in the catalog | 5,280 | 1,058 | 8 | 5 |
| Certified 2,048-sheet cover | 675,840 | 135,170 | 12 | 5 |

The 2,048-sheet instance has rate 0.200003. Its large block length makes it a witness for the maximum in this class. We did not minimize the number of sheets. The bounds rule out square-root distance growth along abelian covers of this base. Other bases, nonabelian covers, and circuit-level thresholds remain open in this investigation. The catalog’s small-block record compares codes through 144 qubits. This construction addresses a different question about limits to distance growth when the base surface is fixed. [Base code](https://qecchallenge.com/codes/330-68-6.html) · [Earlier finite covers](../aghilliotti-finite-voltage-cover/HYPERBOLIC-COVERS.md)

## Reproduce

From this directory, run the following with standard Python 3.10+ and assertions enabled. Both programs read the sparse base in the adjacent `aghilliotti-finite-voltage-cover` directory, available at catalog commit `54eb6fadbcfe91be45dd7965fd867428c14969ba`. The certificate records the SHA-256 digest of the input.

```sh
python certify.py > /tmp/phys-0001-cover.json
diff -u certificate.json /tmp/phys-0001-cover.json
python verify_balls.py ../aghilliotti-finite-voltage-cover/base.json certificate.json
```

[certify.py](certify.py) regenerates the certificate, including the 330 edge voltages. [verify_balls.py](verify_balls.py) reads those voltages and independently returns distance 12.

## Finite construction

A sheet is an 11-bit integer. If base edge `e` joins vertices `u<v`, its lift at sheet `s` joins `(u,s)` to `(v,s XOR voltage[e])`. Each base face lifts once from each starting sheet. Vertex stars give X checks and face boundaries give Z checks. Each check has five qubits, each qubit belongs to two checks of each type, and every face boundary meets every vertex star evenly. Connectivity of both lifted graphs gives incidence ranks of `132h−1` for `h` sheets. Thus `n=330h` and `k=66h+2`.

We projected the 68-dimensional binary homology of the surface onto 11 bits. A greedy search selected binary functionals to give as many remaining short-cycle classes as possible a nonzero bit. A final consistent system of binary equations supplied the last bit. The 11 explicitly listed masks in the checker reconstruct the construction directly. Their map has full rank, which makes the cover connected.

## Why the distance reaches 12

The checker contracts a primal spanning tree and quotients the remaining edge space by the face boundaries. It represents dual edges in the same 68 coordinates by walking from the two incident face anchors to the same primal endpoint. It enumerates simple cycles through length 11 in both graphs. For every zero-homology cycle, cutting along the cycle yields a complementary region with Euler characteristic one and one boundary component, hence a disk. The checker verifies the surface links and polygon incidence needed for this test.

Each graph has the following census. The combined set of nonzero homology classes across both graphs has 94,902 members. The 11-bit map has nonzero image on every member.

| Length | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Simple cycles per graph | 132 | 220 | 1,320 | 4,785 | 14,300 | 49,236 | 182,220 |
| Disk boundaries per graph | 132 | 0 | 0 | 330 | 0 | 0 | 1,320 |

A simple cycle in a lift projects to a cyclically nonbacktracking walk. Through length 11, a repeated base vertex splits it into two closed segments of length at least five, since each segment contains a cycle and the girth is five. The only possible segment lengths are (5,5) and (5,6). Each segment must itself be a simple cycle because a tail plus a cycle would need at least seven edges. A length-five segment bounds a disk, so its voltage vanishes. For the entire walk to close, the second segment must also have zero voltage and hence bound a disk. Their concatenation is contractible. If the projection is simple, the census already handles it. Consequently every lifted simple cycle through length 11 is homologically trivial. Every binary cycle decomposes into simple cycles, so the same lower bound applies to all logical supports.

The generic catalog CSS verifier accepts up to 4,096 qubits. The supplied independent checker works directly in the specified lifted graphs. Each cycle of length at most 11 fits in an induced radius-five ball about any one of its vertices. Deck translations leave 132 root cases per graph. At each of the 264 roots, the ball has 1,201 vertices and cycle-space rank 270. Lifted face boundaries entirely inside each ball span all 270 dimensions. Separate checks exhibit a nonseparating weight-12 cycle in each sector.

## Why no elementary abelian 2-cover does better

In each graph the certificate supplies two edge-disjoint six-cycles whose removal leaves the dual graph connected. Let their combined base support be S, and let the cover have h sheets. In the lift, deleting all edges over S leaves at most h dual components, since each component covers the entire connected dual remainder. A sum of lifted faces supported over S must have constant coefficients within each such component. The sum of all faces has zero boundary, so at most h−1 independent boundaries are supported over S.

Over either six-cycle, every component is a simple cycle of length 6 or 12, because each deck element has order at most two. There are at least h/2 such components for each base cycle. The cycles from the two sets of components have disjoint edge supports, yielding at least h independent cycles over S. At least one component survives modulo boundaries. This proves the claimed upper bound in both sectors for every sheet count.

## A ceiling for every finite abelian deck group

In each graph the checker also verifies two edge-disjoint theta subgraphs, each formed by three internally disjoint paths P,Q,R between the same endpoints, totaling ten edges. The dual remains connected after removing all twenty edges. The preceding argument bounds the dimension of boundaries supported above this set by h−1 for any connected regular h-sheet cover.

Orient the three paths from the same endpoint, with respective additive voltages p,q,r. If two voltages agree, the union of the corresponding paths lifts to a closed cycle of length at most seven. Its projection is a nonzero support that cannot be a base boundary, by connectivity of the dual remainder. Its lift therefore survives in homology.

Otherwise the walk P Q⁻¹ R P⁻¹ Q R⁻¹ closes in every sheet by commutativity. It has length 20. On a fixed edge of Q its two traversals have sheet difference r−p≠0. The restrictions of all its translates to the fiber over that edge span a space of dimension h−h/ord(r−p) ≥ h/2. Indeed the restricted chains are incidence vectors of pairs separated by translation by r−p, whose orbits all have size ord(r−p). The two theta subgraphs have disjoint edge sets, giving at least h independent cycles in their combined support. Since that support contains at most h−1 independent boundaries, at least one of the translated length-20 walks represents a nontrivial logical of weight at most 20. The argument applies independently to both graphs.

## Prior work

Hyperbolic surface codes, binary homology covers, and bounded girth in abelian graph covers are established constructions and techniques. Girth alone cannot certify a quantum logical, since a closed cycle may bound faces. The specific conclusions here use the face boundaries and explicit subgraphs of the cited 330-edge base. [Breuckmann and Terhal](https://arxiv.org/abs/1506.04029) · [Erickson and Nayyeri](https://jeffe.cs.illinois.edu/pubs/pdf/homcover.pdf) · [Friedman, Izsak and Silberman](https://arxiv.org/abs/1511.03678)

The catalog graveyard records a separate obstruction for two-block abelian group-algebra codes. The result above concerns cellular covers of the specified 330-edge surface. [Catalog graveyard](../../../../graveyard/PHYS-0001) · [Two-block antecedent](https://arxiv.org/abs/2502.17052)
