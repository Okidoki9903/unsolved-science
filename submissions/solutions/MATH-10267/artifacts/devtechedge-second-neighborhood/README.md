# Second neighborhood problem: further statement defects and an exhaustive convention scan

Contribution for MATH-10267, contribution type `spec_audit`.

## Statement audited

The catalog statement for MATH-10267 is, verbatim from Wikipedia ("List of
unsolved problems in mathematics", section "Miscellaneous graph theory"):

> The second neighborhood problem: does every oriented graph contain a vertex
> for which there are at least as many other vertices at distance two as at
> distance one?

The problem is Seymour's Second Neighborhood Conjecture. The catalog copies the
Wikipedia sentence without the hypothesis and without a definition of
"distance two".

## Relation to the earlier audit

The audit by Jakeybakeypants, merged as
`jakeybakeypants-spec-audit-math-10267-missing-finiteness-and-directionality`,
already records two defects of the same statement:

* the missing finiteness and nonemptiness quantifiers, which makes the
  sentence false for the empty oriented graph and for the infinite transitive
  tournament;
* the unspecified direction of distance, which makes the sentence false under
  the undirected reading for every tournament on n >= 2 vertices.

Those two are acknowledged and are not reargued here. This audit covers three
further defects: the missing out-degree hypothesis, the fact that the vertex
class and the second out-neighbourhood set have to be fixed together, and the
stale catalog status.

## Defect 1: the hypothesis is missing, so the statement is vacuous

The conjecture only bites for oriented graphs of minimum out-degree at least 1.
As written, the sentence is satisfied by any oriented graph that has a sink: a
sink v has |N+(v)| = 0 and no second neighbourhood at all, so |N++(v)| >= |N+(v)|
holds as 0 >= 0. The vertex satisfies the requirement without any second
neighbourhood existing. The hypothesis has to be added for the statement to
say anything.

## Defect 2: the class and the set have to be fixed together

The statement says "oriented graph", which excludes 2-cycles, and that
exclusion is exactly what keeps the statement true. With digraphs allowed:

* the exact second out-neighbourhood reading
  `N++(v) = {u != v, u not in N+(v) : some w in N+(v) has w -> u}` is already
  false on 3 vertices. The symmetric triangle with all six arcs gives
  |N+(v)| = 2 and |N++(v)| = 0 for every vertex.
* the reading that keeps the members of N+(v) in the second neighbourhood is
  false on 4 vertices. Two disjoint 2-cycles 0->3, 3->0, 1->2, 2->1 give
  |N+(v)| = 1 and no second out-neighbour other than itself, and the minimum
  out-degree is 1, so the missing hypothesis does not rescue it.

A reader who reads "oriented" as "directed" therefore imports a false
statement, and the catalog never says that the exclusion of 2-cycles is the
thing doing the work. This is separate from the direction of distance: once
the direction is fixed, the class and the set still have to be fixed together.

## What the scan shows

`artifacts/devtechedge-second-neighborhood/snc_verify.py` enumerates every
graph on n vertices in two classes and checks four readings of the phrase.

| reading | definition |
|---|---|
| `strict` | N++(v) = {u != v, u not in N+(v) : some w in N+(v) has w -> u} |
| `excl_v` | N++(v) = {u != v : some w in N+(v) has w -> u} |
| `incl` | N++(v) = {u : some w in N+(v) has w -> u} |
| `undirected` | distance measured in the underlying undirected graph |

The `oriented` class has three states per unordered pair (no arc, i->j, j->i);
the `digraph` class has four (no arc, i->j, j->i, both). The number of graphs
that violate the property, that is graphs in which every vertex has fewer
vertices at distance two than at distance one, is:

| n | class | strict | excl_v | incl | undirected |
|---|---|---|---|---|---|
| 2 | oriented | 0 | 0 | 0 | 0 |
| 2 | digraph | 1 | 1 | 0 | 1 |
| 3 | oriented | 0 | 0 | 0 | 2 |
| 3 | digraph | 4 | 0 | 0 | 18 |
| 4 | oriented | 0 | 0 | 0 | 32 |
| 4 | digraph | 355 | 24 | 0 | 867 |
| 5 | oriented | 0 | 0 | 0 | 1444 |
| 5 | digraph | 17835 | 0 | 0 | 181854 |

Minimal counterexamples:

* `strict`, digraph, 3 vertices: the symmetric triangle with all six arcs.
  Every vertex has |N+(v)| = 2 and |N++(v)| = 0.
* `excl_v`, digraph, 4 vertices: two disjoint 2-cycles 0->3, 3->0, 1->2,
  2->1. Every vertex has |N+(v)| = 1 and no second out-neighbour other than
  itself, and the minimum out-degree is 1.
* `undirected`, oriented, 3 vertices: the directed 3-cycle 0->1->2->0. The
  same family is the one the earlier audit uses, and the counts in the table
  reproduce it.

The `strict` reading has no counterexample among oriented graphs up to 5
vertices. That is consistent with the published state of the art, which is
stronger: Kaneko and Locke proved the conjecture for minimum out-degree at
most 6 and Fisher proved it for tournaments, so in particular it holds for
every oriented graph on at most 15 vertices, and a counterexample would need
at least 17 vertices (Brukhman, arXiv:2608.11530). This scan is therefore
evidence about the wording of the statement, not a new bound on the
conjecture.

## Defect 3: the status is stale

The catalog records the problem as open. It is no longer an unclaimed open
problem: an OpenAI preprint of 23 September 2026 claims a proof (DOI
10.83295/t6bv-hetm), Bourneuf, Charbit, Coulomb and Thomasse give an
alternative proof on 24 November 2026 (arXiv:2611.32872), and an earlier
claimed proof is Glover (arXiv:2501.00614). Those proofs were not checked
here. The audit only reports that they exist, so that the status can be
reviewed by someone who will read them.

## Reproduction

```
python snc_verify.py --self-test
python snc_verify.py --conventions 5 --out snc_conventions.json
```

The self-test compares the vectorised second-neighbourhood computation with a
breadth-first reference on 300 random graphs in both classes and checks that
out-degrees agree with the arc list.

## Limitations

* The scan covers labelled graphs, so isomorphic copies are counted
  repeatedly. The counts are counts of labelled graphs.
* Only the four readings listed above are checked. Other conventions exist in
  the literature, for example the variants collected by Sullivan in
  arXiv:math/0605646 section 6.2, and they are not claimed to be covered.
* Nothing here proves or disproves Seymour's Second Neighborhood Conjecture.
