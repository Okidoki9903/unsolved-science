# How slowly can the cover difference grow?

[Worley's Problem 42](https://arxiv.org/pdf/2509.25446v3#page=4) asks for a necessary growth rate for a sequentially differential distributive lattice. The parameter $r_n$ is the number of upper covers minus the number of lower covers at each element of rank $n$. A cover is one step up or down in the order. We assume that every rank occurs. Otherwise unused parameters can be assigned arbitrarily.

## Statement

**An exact test for the next term.** From any feasible prefix we compute the least admissible next integer whenever the next rank is present. After $1,2,3,4$ this minimum is $6$. If the lattice has ended, all later parameters are free. A second threshold requires that the prefix admit an extension to unbounded rank. The [integer recurrence](moments.md) takes polynomial time in the bit length of the explicit input. It counts choices by their shared predecessors, without building the lattice. An infinite sequence is realizable if and only if every prefix passes.

**The smallest possible lower exponential rate is 2.** For any realization with the integer sequence $r$ bounded below and unbounded above, $r$ is eventually strictly increasing and

$$
\min(r_n,r_{n+1}-r_n)\ge 2^{n-O(\sqrt n)}.
$$

In particular $\liminf r_n^{1/n}\ge2$. This covers all sequences tending to infinity, even those that begin with negative terms or decrease at some ranks. The example $r_n=a\,2^n$ works for every positive integer $a$. A [slower example](slow.md) starts with $1,2,3,5,9,17,32,59,107,193$. Its ratio to $2^n/n$ tends to zero. Thus the result concerns exponential rate, with room for smaller factors.

**Guaranteeing every sequence is a different requirement.** For nondecreasing positive integer sequences, $r_k\ge k r_{k-1}$ at every step guarantees existence. When $r_0=a$ is fixed the multiplier can be reduced to $k-1$ for $k>a$. Each multiplier above one is optimal even if all the other lower ratio requirements are made arbitrarily strong.

## Method and proof

The key to the [reduction](moments.md) is to choose several points that can be added together and mark some maximal points below every choice. Deleting the marked points turns them into a smaller instance of the same counting problem. Binomial inversion recovers the number of configurations with each possible count of common predecessors. A negative insertion count rules out the prefix. The converse follows by applying the test to all maxima of an ideal at once.

1. [The main argument](growth.md) passes to finite downward closed sets of points in a partially ordered set. It expresses insertion counts and higher differences of $r$ by alternating sums. It proves both rate statements and gives two sequences with identical exponential rate but different existence answers.
2. [The slow construction](slow.md) defines one infinite sequence by adding adjacent entries in a growing array of differences. Counting common predecessors certifies every insertion. A stopped random walk bounds its growth.
3. [A closer comparison](envelope.md) bounds the gap between the necessary estimate and that construction. Starting at $n$, repeatedly take base-two logarithms until reaching at most two. If this takes $m$ steps, the two estimates for $\log_2 r_n$ differ by at most $16m+O_r(1)$.

For the lower bound the main difficulty is justifying many simultaneous difference inequalities. At high ranks we can leave two addable points untouched, with no maximal predecessor. Adding one creates many new choices above it. The other breaks the common-predecessor condition when the parity of the difference order requires it. This yields enough consecutive inequalities to apply repeated addition and obtain exponential growth.

## What Lean verifies

[Submission.lean](Submission.lean) uses Lean 4.36.0 and Std. Its main theorem is `solution`. For every integer $q\ge2$, eventually $r_n\ge2^{\lfloor(q-1)n/q\rfloor}$. This implies the lower exponential rate by letting $q$ increase. `Worley42.square_root_from_counts` gives the stronger bound on both the sequence and its increments with exponent $n-(c+2(\lfloor\sqrt n\rfloor+1)+3)$ for $n\ge c$, using natural subtraction.

The input `Worley42.Realizes` consists of a strict partial order, a finite ideal at every rank, and the cover equation on **all** finite ideals. For each rank cutoff there is a finite list containing all the points belonging or addable to these ideals. Membership and addability are tested against the full order. Section 1 explains why every lattice in the question has such a presentation. No bound on differences, reserve of points or eventual positivity is an input to either conclusion.

| Step | Lean declarations in the Worley42 namespace |
| --- | --- |
| Count a cube of freely addable points | `cube_difference_of_cover` |
| Delete and restore marked maxima, count the choices above them | `remove_marks`, `adjoin_marks`, `marked_lists_iff`, `marked_pool_size` |
| Control signed sequences | `batch_window`, `third_of_high`, `signed_positive` |
| Force many nonnegative differences | `reserveAtRank`, `higher_difference_of_inactive`, `tail_of_realization` |
| Obtain integer exponential estimates | `bounds_from_counts`, `newton_doubling`, `square_root_growth`, `eventual_growth` |
| Check the numerical insertion inequality for $2^n$ | `powers_of_two_insertion` |

## Reproduction

Run these commands from the repository root with the pinned Lean toolchain and Python 3.10 or later. The Python checks use the standard library.

```console
python -I -X utf8 -B tools/lean_check.py --require-compile --require-kernel-recheck submissions/solutions/ARXM-30092/artifacts/flash631-worley-growth/Submission.lean
python -I -X utf8 -B tools/unsolved.py check submissions/solutions/ARXM-30092/flash631-worley-growth.json
python -X utf8 -B submissions/solutions/ARXM-30092/artifacts/flash631-worley-growth/counts.py 1 2 3 4
python -X utf8 -B submissions/solutions/ARXM-30092/artifacts/flash631-worley-growth/literal.py
python -I -X utf8 -B submissions/solutions/ARXM-30092/artifacts/flash631-worley-growth/check.py
```

[The threshold program](counts.py) gives the minimum $6$ in this example. Compare the output of [literal.py](literal.py) with [counts-replay.json](counts-replay.json). It reconstructs the underlying points and ideals directly on 9,023 distinct prefixes. Of these, 8,431 have an absent next rank. On each of the other 592 it tests a value one below the required bound. Larger independent checks use partitions through size 50, the Boolean lattice on 30 elements and a parameter of 513 bits.

Compare the last command's output with [replay.json](replay.json). The script tests 4,823 insertion identities and 13,919 choices of addable sets over 408 naturally labelled posets of up to five points. It checks 31,156 defined array entries and constructs all 76,921 ideals through rank seven for the slow example. At the final rank it counts the required new points without allocating them. It also tests the ratio bounds and obstructions on finite prefixes.

## Scope and limitations

The formal theorem is the necessary growth bound in the finite-ideal presentation. Lean also checks the maps on marked lists and the pool size used in equation (8). The sums over unordered choices, binomial inversion, bit complexity, passage from general distributive lattices, existence of the infinite examples, ratio thresholds and logarithmic refinements have written proofs. The finite checks test the counting formulas and examples. They cannot establish the infinite assertions. The prefix test detects every finite failure but gives no general stopping rule for accepting infinite input. No single limiting growth rate characterizes realizability, and the refined estimates still leave a gap. This submission concerns Problem 42 only.

## References and prior work

- [D. R. Worley, *On the combinatorics of tableaux*, Problem 42](https://arxiv.org/pdf/2509.25446v3#page=4) and the [author's updated notebook](https://theworld.com/~worley/Math/problem-notebook.pdf#page=4).
- [R. P. Stanley, *Variations on differential posets*, Section 2](https://math.mit.edu/~rstan/pubs/pubfiles/78.pdf#page=2) gives the axioms, uniqueness and the question about rapid growth.
- [Worley's construction, Section 2](https://arxiv.org/pdf/2603.23741#page=2) builds the order by assigning new points to lower ideals. Here alternating sums compute the counts and force a long range of inequalities.
- [Catalog PR 4088](https://github.com/Okidoki9903/unsolved-science/pull/4088) concerns the separate arithmetic-progression question, Problem 44.
