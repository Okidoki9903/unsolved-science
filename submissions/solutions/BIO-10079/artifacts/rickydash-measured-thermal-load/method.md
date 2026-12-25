# Exact error for temperature predictions ordered by leaf area

Let each record have area Aᵢ, sampling block bᵢ, and thermal outcome yᵢ. Fit any nondecreasing function f and any intercept α for each block. The absolute maximum error is the greatest absolute difference between yᵢ and αᵦ + f(Aᵢ).

If a smaller-area observation is hotter than a larger-area observation within the same block by a gap g, at least one absolute error must be at least g/2. This follows by subtracting the predicted temperatures and using the triangle inequality. A block-only constant at the midpoint of each group’s minimum and maximum outcomes has worst error at most half the widest within-block range. For the five reported endpoints these elementary lower and upper bounds coincide. Distinct city–species summary records and individual leaf readings are kept in their own analyses.

The general solver also gives a certificate if several blocks jointly constrain f. For a proposed error t, set hᵦ = −αᵦ. Each measurement imposes f(Aᵢ) − hᵦ ≤ yᵢ+t and hᵦ − f(Aᵢ) ≤ −yᵢ+t. Each consecutive pair of distinct areas adds f(Aⱼ) ≤ f(Aⱼ₊₁). These are differences between potentials at vertices of a directed graph. Every directed cycle must have nonnegative total weight by telescoping. Conversely, when all cycles have nonnegative weight, shortest distances from an auxiliary source give feasible values for all potentials.

The script starts at t = 0, finds a negative cycle and increases t to the exact value at which that cycle has weight zero. At each iteration it obtains a strictly larger lower bound from a finite set of simple cycles. It stops with both a feasible set of potentials and a lower-bound cycle. All arithmetic is rational. The independent verification checks every witness edge against the reported measurements and independently solves the finite linear programs.

For a separate curve in each block, the exact worst error is half the largest within-block monotonicity violation. At that tolerance, the running maximum of all lower response bounds at smaller or equal areas lies inside every corresponding upper bound and gives a feasible monotone curve. For a constant response in each block the exact error is half the largest range.

The two datasets record different units of replication and different thermal outcomes. A measured reversal is a statement about those records. Neither a rank count nor this minimax fitting error measures the effect of experimentally enlarging a leaf.
