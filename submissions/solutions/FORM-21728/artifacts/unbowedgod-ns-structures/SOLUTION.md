# FORM-21728: all NS structures on {*} ∪ L, and a correction to Example 1

**Claim type: reduction.** The source states no open problem. It asks one question (p. 36) and answers it. This submission
refutes one sentence of the source and proves the correct statement in its place. It does not solve a catalog question.

## The text, verbatim

Source: Zhongqiang Yang, *Normally supercompact spaces and completely distributive poset*, RIMS Kôkyûroku 1107 (1999), 32–40.

p. 36:

> Thus we ask whether every NS structure on a space may be a homeomorphic image of a fixed NS structure. The answer is no. We
> give two counterexamples.

pp. 36–37, Example 1:

> Let X = {∗} ∪ L, where ∗ ∉ L and L = ω₁ × [0, 1) ∪ {ω₁} is ordered in such a way that ω₁ × [0, 1) is in the lexicographical
> order and ω₁ is the last element. Topologize X such that ∗ is an isolated point and L has the ordering topology. Then X is a
> NS space. We extend the order on L into two linear orders on X such that ∗ is the last element and the least element,
> respectively. The two linear orders produce two NS structures on X. It is easy to see that these two NS structures are not
> homeomorphic. **On the other hand, by the following Corollary 1, these are the only NS structures on X.**

The last sentence (bold added) is false. Corollary 1 is about connected spaces, and X is not connected.

## What is proved (Lean, `NSStructures.lean`)

Let L be a complete, densely ordered linear order with at least two points and its order topology (that is, a connected compact
linearly ordered space with more than one point), and X = L ⊔ {∗} with ∗ isolated. For p ∈ L let `Str p` consist of the closed
intervals [a, b] of L (also the empty one), the sets {∗} ∪ [a, b] with a ≤ p ≤ b, and {∗} (`mem_Str_iff`).

1. `isNS_Str`: `Str p` is an NS structure on X for **every** p ∈ L.
2. `isNS_iff` (classification): a family S is an NS structure on X **if and only if** S = `Str p` for exactly one p ∈ L.
3. `lastOrder_eq`, `firstOrder_eq`: the two structures of Example 1 are `Str ⊤` and `Str ⊥`.
4. `third_structure`: for every interior point p, `Str p` is not a homeomorphic image of either of them, so the sentence is also
   false if "only" is read up to homeomorphism.
5. `example1_claim_false`, `example1_corrected`: items 2 and 4 for the space of Example 1 itself,
   L = ω₁ × [0, 1) ∪ {ω₁} with the lexicographic order.

What is *not* affected: the answer "no" to the question on p. 36, Theorem 2, Corollary 1 and Corollary 2 of the source.

## Correspondence of definitions

| Lean | source |
|---|---|
| `IsNS.subbase` | S is a closed subbase: the complements of members of S generate exactly the topology of X |
| `IsNS.binary` | every linked subfamily has a common point; linked means that any two members meet, a member with itself included |
| `IsNS.normal` | disjoint A, B ∈ S have C, D ∈ S with C ∪ D = X and D ∩ A = C ∩ B = ∅ |
| `IsNS.inter` | closed under arbitrary intersections (the empty one gives X) |
| `hull S a b` | I_S(a, b) |
| `L ⊕ Unit` with its sum topology | X = L ∪ {∗}, ∗ isolated, L with its order topology |
| `lastOrder`, `firstOrder` | all closed intervals [a, b] of X when ∗ is the last, resp. the least, element |
| `Ray W`, `LongRay` | (W × [0, 1)) ∪ {last}, with W = ω₁; `ray_order` checks by `rfl` that the order is the lexicographic one |

Two conventions: the empty set counts as a closed interval and X is a member of every NS structure. Both are forced by the
source's definition (closed under intersection and, by Corollary 1, equal to {[a, b] : a, b ∈ X}, which contains ∅ when a > b).
The statement is not vacuous: item 1 constructs the structures and `LongRay` is an actual instance.

## Proof idea

In an NS structure any three points have a median m(a, x, z) ∈ I(a, x) ∩ I(x, z) ∩ I(a, z), and a ↦ m(a, x, z) is continuous
(binarity and normality). L is connected and clopen in X, so this map sends L into L as soon as it sends one point of L into L.
Hence the trace on L of every member of S is a closed interval, and the traces of the members that contain ∗ and meet L are
directed under intersection. By compactness they share a point p, so S ⊆ `Str p`, and equality follows from Theorem 2 of the
source (`eq_of_subset`, re-proved here). That `Str p` is an NS structure is a direct check with Helly's theorem for intervals.

## Prior art

* Theorem 2 of the source is used and re-proved. The general facts about intervals and retractions are in or close to Facts 3–7
  of the source, which it attributes to van Mill (1977) and Yang (1993); those two were not read. Nothing of this is claimed as new.
* The source has a journal version: Z. Yang, *Normally supercompact spaces and completely distributive posets*, Topology Appl. 109
  (2001), 257–265, doi:10.1016/S0166-8641(99)00161-3. **It could not be read** (the publisher refused automated access and no
  other open copy was found), so whether Example 1 was corrected there is unknown. The refutation concerns the RIMS text only,
  which is the source of the catalog entry.
* Searches (2026-12-01): Crossref for the title and for "normally supercompact"; OpenAlex works citing W1539438861 (0 results);
  web searches for the title, the journal version, and for uniqueness or classification of normal binary subbases / NS structures
  on ordered compacta. No correction of Example 1 and no statement of the classification was found.

## Scope

The classification is for X = L ⊔ {∗} with L connected, compact, linearly ordered and not a single point. That the two structures
of Example 1 are not homeomorphic to each other is stated in the source and is not formalized here.
