# Which groups of order at most ten are MH groups?

Mohammad Abobala's *A Study of Novel Algebraic Game Over Some Finite Groups and Open Problems* (2022), Definition 3.14, calls a finite group an MH group if one of its three players has a winning strategy in the MH game. Result 3.15 leaves the cyclic group of order nine undecided. The recommendations on the same page identify four additional examples for future study. The two open problems ask for classifications without an order bound. [Source, pp. 43–46](https://www.americaspg.com/article/1301/pdf/stream)

The cyclic group of order nine is **not** an MH group. Among the four groups named in the recommendations, the elementary abelian group of order eight is an MH group and the cyclic, mixed abelian, and dihedral groups of order eight are not. The following census covers all groups of order at most ten. The unbounded classifications remain open here.

| Order | MH groups | Groups without a forcing winner |
| --- | --- | --- |
| 1 | Trivial group | |
| 2 | C₂ | |
| 3 | C₃ | |
| 4 | C₄, C₂ × C₂ | |
| 5 | C₅ | |
| 6 | C₆, S₃ | |
| 7 | C₇ | |
| 8 | C₂ × C₂ × C₂ | C₈, C₂ × C₄, D₄, Q₈ |
| 9 | | C₉, C₃ × C₃ |
| 10 | C₁₀, D₅ | |

Here Cₘ is cyclic of order m and Dₘ is dihedral of order 2m. In each affirmative case, A is the sole player with a forcing strategy at the initial position. The classification of group types in the table is the standard small-order group classification. The enumerators take these representatives as input.

## Reading the scoring rule

A play is a permutation of the group. A, B, and C claim unchosen elements in cyclic order, beginning with A. Break the permutation into rounds of three moves, with a possible final shorter round. The product of the elements in each round awards one point to the eventual owner of that product. Example 3.6 fixes these details. Its rows produce 9, 4, 4, and 8 modulo 10. The 9 is claimed in round two and still scores for A. Both occurrences of 4 score for B. The singleton 8 also scores. Similarly, the order-two case of Theorem 3.3 awards the sole point to A even though both scoreless players tie and B owns the identity.

For nonabelian groups the replay uses pick order within each round. If a product convention reverses this order, inverting every move is a bijection from plays in one convention to plays in the other. It inverts each round product, preserves its ownership, and fixes the identity. The two conventions have identical forcing winners.

With a unique highest score, that player wins. Definition 3.1 describes the identity as the tie-breaker. We check two readings when two or three players share the highest score. One gives the win to the identity holder only if that player shares the highest score, and otherwise designates no winner. The other designates the identity holder in any tie at the top, even if the holder has a lower score. The table is identical under both readings. We additionally test an inclusive tie rule in which either any tied leader or the identity holder counts as successful. The conclusions for C₈, C₂ × C₄, C₉, and C₃ × C₃ remain negative even with that extra latitude. The D₄ and Q₈ conclusions concern the two identity tie-breaks.

## Exact calculation

Fix a target player and a history h. At a full history, the target succeeds exactly when the scoring rule designates that player. If the target moves next, the target can force a win if at least one legal continuation allows it. If either other player moves next, the target can force a win only if every legal continuation allows it. Induction on the number of free elements proves this test. In particular, failure produces a blocking choice by the other players for every possible target strategy. We test the predicate separately for each target. A failure for A does not by itself settle MH membership.

The independent implementations use this recurrence in different ways. `verify.py` computes one player's predicate at a time with short-circuit Boolean quantifiers and recomputes scores from the complete play. `census.cpp` visits every permutation, maintains the round products incrementally, and computes the three player predicates together with bitmasks. Its printed results give the masks for the two identity policies and the inclusive policy, plus the exact leaf count for each group. A mask uses bits 1, 2, and 4 for A, B, and C. The C++ program validates the identity, inverse, associativity, and range conditions on the supplied group tables. The two implementations use different representations for quaternion multiplication.

For separate proof checking, `MHGame.lean` defines the quantified game directly, proves the general equivalence of the Boolean recurrence and the quantified game, and proves the implication from either identity rule to the inclusive rule. Kernel evaluation checks the claims for C₈, C₂ × C₄, C₂ × C₂ × C₂, D₄, Q₈, C₉, and C₃ × C₃. The remaining finite census rows are reproduced by both external enumerators.

## A direct strategy for C₂ × C₂ × C₂

Write the operation additively. A starts with 0. If B and C choose b and c in round one, A takes x = b + c at the start of round two. This is unclaimed because b, c are distinct and nonzero. Thus A owns the first round sum. Let d and e be B's and C's round-two choices. The final round contains the remaining two elements. The sum of the entire group is 0, so the second and third round sums are x + d + e and d + e.

At the end of round two, neither opponent can already own both sums. If d + e belongs to B, it must be b because e is nonzero. Then x + d + e = c belongs to C. The analogous implication holds when d + e is C's. If d + e or x + d + e was still free after round two, A claims one of these unclaimed sums in round three, giving A a second point. If both were already claimed, A retains its first point and no one exceeds it. A wins a top-score tie by owning 0. This verifies the positive case under either identity policy.

## Two source corrections

Result 3.15 lists C₈ as an MH group while the recommendations say its game remains to be analyzed. The exhaustive recursion shows that C₈ has no forcing winner even under the inclusive tie rule.

The conclusion in Theorem 3.12 about A starting with 0 in C₉ holds, but the suggested responses to A's choice 4 fail. One possible completion of the paper's prescribed first two rounds is

```text
0 1 3 | 4 7 8 | 2 5 6
```

The round sums are 4, 1, and 4 modulo 9, so A beats B by two points to one. A valid replacement starts with the opponents' choices 1 and 2. The table gives their second-round replies after each of A's possible second choices.

| A's second choice | B's reply | C's reply |
| --- | --- | --- |
| 3 | 5 | 6 |
| 4 | 3 | 5 |
| 5 | 3 | 4 |
| 6 | 3 | 4 |
| 7 | 3 | 4 |
| 8 | 4 | 7 |

In the last round, after A's choice, B takes the smaller of the two remaining elements and C takes the other. Checking the three choices for A in each row shows that neither A's ownership of the identity nor a possible tied lead can rescue A. The complete recursion handles the other A openings and both other target players.

## Reproduction

From this directory run `python3 verify.py`. For an independent implementation run `c++ -std=c++20 -O3 census.cpp -o /tmp/mh-census && /tmp/mh-census`. Compare its output with `census.txt`. From the repository root, run `python3 tools/lean_check.py --require-compile <path-to-MHGame.lean>` with Lean 4.36.0.

Publication searches for the source DOI, its title, the MH-game name, and results on C₈ and C₉ disclosed references to Abobala's paper and related algebraic games. The references located gave no subsequent classification or resolution of the named examples. The earlier positive examples in the table are credited to the source.
