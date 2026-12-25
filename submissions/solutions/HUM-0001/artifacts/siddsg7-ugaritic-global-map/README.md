# Exact ceiling for a single Ugaritic-to-Hebrew sign map

The public NeuroDecipher cognate file contains 2,182 distinct
Ugaritic word forms with an annotated Hebrew counterpart. Across
four alignment rules, the same deterministic many-to-one mapping
of source signs to target signs attains the optimum. What changes
substantially is how the aligner treats unpaired characters.

| Alignment rule | Individually possible words | Joint maximum under one function | Fraction of 2,182 |
|---|---:|---:|---:|
| No unmatched characters | 1,529 | 1,347 | 61.73% |
| At most one unmatched character, at a word boundary | 2,046 | 1,472 | 67.46% |
| At most one unmatched character, at any position | 2,118 | 1,894 | 86.80% |
| At most two unmatched characters, at any positions | 2,178 | 2,107 | 96.56% |

Every alignment must retain at least one character pair. The gap
budget counts omitted characters across the two words combined,
and the remaining characters are paired in order. “Individually
possible” allows a different function for each source word. “Joint”
requires the same function across the whole dataset. Success means
one gold target variant agrees with the aligned source. A new
internal gap option raises the one-gap ceiling by 422 words while
leaving the maximizing map unchanged. This isolates how much
exact-form coverage depends on the treatment of unmatched
characters in this particular corpus.
[NeuroDecipher paper](https://aclanthology.org/P19-1303/) ·
[Source file and format](https://github.com/j-luo93/NeuroDecipher/tree/480bad2487820e3737fecfdd108214efa769e34b/data)

The optimum is unique for both the no-gap and unrestricted one-gap
rules. Testing uniqueness permits every other source mapping to
change at the same time. The smallest cost of forbidding one
mapping is four annotated words in the no-gap case and five in
the one-gap case. Thus uniqueness and tolerance to small changes in
the labels are distinct properties.

## Certificate

For each annotated target variant, enumerate all permitted gaps.
A monotone alignment then imposes a set of assignments s→t.
A candidate that requires the same source character to map to
different targets is infeasible. A candidate requiring a superset
of another assignment set for the same query is dispensable.

The branch-and-bound search fixes one source character at a time.
A query with an entirely satisfied assignment set counts toward
the objective. One with at least one surviving set can still
contribute. The sum of those two counts is an upper bound on the
branch. Every value that occurs in a surviving assignment appears
in the branch list. A value absent from that list discards every
remaining assignment involving the source character and is weakly
dominated by a listed value. Target-character reuse is allowed, so
such a replacement has no feasibility effect on other sources.
After the optimum is fixed, each sign's selected value is banned
in turn and the whole problem is optimized again. Positive margins
certify uniqueness of the selected values. A separate dynamic program
over the original strings checks each optimal witness.

## Replay and interpretation

The source file has 2,214 annotated rows. Repeated Ugaritic forms
are grouped into a single query and their annotated target variants
are united. Unpaired rows supply the observed alphabet but no
success labels. The report compares to the identity map on shared
romanized symbols to document the representation's direct overlap.

Run with Python 3.10+.

```sh
curl -fL 'https://raw.githubusercontent.com/j-luo93/NeuroDecipher/480bad2487820e3737fecfdd108214efa769e34b/data/uga-heb.no_spe.cog' -o uga-heb.no_spe.cog
python verify.py uga-heb.no_spe.cog
```

The calculation uses the published annotations throughout. The
optimum is a coverage ceiling for the stated substitution model on
this corpus. It provides no unsupervised accuracy estimate, and
cognate retrieval with a wider model has a different ceiling.
The common maximizing map is expressed in the dataset's encoded
characters. Historical phonetic claims require independent evidence.
[Snyder et al.'s alphabet and word-form tasks](https://aclanthology.org/P10-1107/)
