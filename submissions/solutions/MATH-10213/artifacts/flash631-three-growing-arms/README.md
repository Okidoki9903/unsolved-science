# Extending any rooted triangular cactus by a long snake

Choose any vertex of a triangular cactus with K ≥ 1 triangles. Attach a chain of triangles there, using a free vertex of the chain's end triangle. Write the total number of triangles as n = 4m + e, where e is −1, 0, 1 or 2. If m ≥ 4096(K + 2), the resulting graph has the labeling required by Rosa's conjecture. The construction assigns labels to the whole graph from scratch. It works at every qualifying order and allows any degrees inside the original cactus. [Terminal extension proof](terminal/README.md)

At ordinary orders the distinct edge differences are 1 through 3n. At hooked orders they are 1 through 3n−1, together with 3n+1, and the vertex labels skip 3n. A triangular snake is a chain in which neighboring triangles meet at one vertex, the two joints on every internal triangle are distinct, and all other pairs of triangles are disjoint.

## Consequences

* **Fixed branching patterns.** Record which branching points are triangles and which are shared vertices, suppress the intervening chains, and fix the resulting tree. At each large order a positive fraction of the unlabelled ways of lengthening those chains have the required labeling. This remains true if every chain must grow proportionally to the order. The lower bound depends on the fixed tree. [Counting argument and definition of the denominator](terminal/README.md#fixed-typed-incidence-skeletons)
* **Attachments inside a snake.** Arbitrary rooted cacti with K triangles in total can also attach at specified internal sites in a range of the spine. The sites can be chosen independently with the spacing given in the proof. [Internal attachment theorem](rooted/README.md)
* **Three growing arms.** Suppose three chains meet the three different vertices of a central triangle. A more economical choice of rows gives explicit labelings for a family whose fraction among all such shapes tends to 1/36, in each order residue. A subfamily with all three arms growing proportionally already has limiting fraction 11/1152, using the same denominator. For example, the ordinary construction at order 2,400 gives arms of 1,401, 972 and 26 triangles. [Ordinary orders](ordinary/README.md) · [Orders two modulo four](two/README.md) · [Orders three modulo four](third/README.md)

## Construction

A Skolem pair fixes three differences for each triangle. The proof starts with a bank of pairs whose differences together have the required spectrum. It places most of those triangles in a snake. The remaining triangles must realize the exact intersections of the given cactus. Two separated intervals of labels allow a triangle to share any prescribed old vertex while adding two fresh labels. At each step earlier labels and already-used rows rule out fewer choices than the bank provides. Choosing the sign toward the middle of the interval makes the same estimate work at arbitrary depth. A separate placement at the snake's first triangle provides the terminal attachment point. [Slot inventories and choice of fresh labels](rooted/README.md) · [Placement at the chain end](terminal/README.md)

## Prior work and scope

Moulton proved the labeling result for pure triangular snakes. Dyer, Payne, Shalaby and Wicks used Skolem-type sequences for windmill families. Alkasasbeh, Dyer and Shalaby discuss further windmill families and the question of using a Skolem construction for snakes. Earlier catalog submissions cover parity, finite orders, specified hubs and cut paths. The statement here concerns a prescribed, arbitrarily branching rooted graph and a single end-attached snake. Rosa's conjecture for an arbitrary cactus at an arbitrary order remains open. [Moulton's result and later work, as discussed in the 2025 paper](https://ajc.maths.uq.edu.au/pdf/91/ajc_v91_p242.pdf) · [2012 windmill constructions](https://ajc.maths.uq.edu.au/pdf/53/ajc_v53_p151.pdf) · [Finite catalog search](https://github.com/Okidoki9903/unsolved-science/pull/2160) · [Cut-path submission](https://github.com/Okidoki9903/unsolved-science/pull/3794) · [Earlier rooted fan extension](https://github.com/Okidoki9903/unsolved-science/pull/3754)

## Verification

Each Python checker uses the standard library and runs on one processor. From this directory the following commands verify vertex identities, prescribed intersections, and the individual and combined edge differences. The terminal replay includes 22 complete graphs totaling 1,933,463 triangles. The internal replay includes a root of degree 28. The three arm-specific runs check 8,267 complete constructions. [Terminal receipt](terminal/replay.json) · [Internal receipt](rooted/replay.json)

```text
python -I -B -O terminal/check.py
python -I -B -O rooted/check.py
python -I -B -O ordinary/check.py
python -I -B -O two/check.py
python -I -B -O third/check.py
```

Lean checks the signed single-row placements, the stability of their interval under repeated attachments, the distinct joint and tip formulas for the prescribed arms, and invariance of edge differences under reflection. The written proofs supply the complete bank inventories, available-choice count, graph incidence, and asymptotic counts. [Lean source](ThreeArms.lean)
