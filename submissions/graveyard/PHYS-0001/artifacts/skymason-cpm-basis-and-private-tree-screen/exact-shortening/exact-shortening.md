# Exact small same-axis shortening of the 196-qubit benchmark

For the pinned `[[196,28,10]]` matrix from the parent comparison, no nonempty set of at most ten same-axis measurements preserves generation by checks of weight at most six. This holds for either measured Pauli axis, regardless of resulting k. Eleven is sufficient for the static weight/rate criteria: the full search finds exactly one eleven-site support orbit per sector under the verified 14-fold simultaneous rotation. Both produce `[[185,28,5]]`, rate 15.14% and maximum check weight six. The code has exact ideal distance five, not the original ten. This does not exclude bigger measurement sets, mixed-axis choices, or other circuit designs.

## Criterion

For the side that is shortened, let H have the 84 original independent rows. The parent's exact low-kernel spectrum shows there are no other nonzero weight-six-or-lighter words in its stabilizer span. For a deleted site set S, write T for rows touching S. The shortened side has dimension 84−rank(H restricted to S). A small generator lifts by inserting zeroes on S, so it must be one of the 84−|T| untouched original rows. They are independent. Thus retaining weight-six spanning is equivalent to rank(H restricted to S)=|T|, or equivalently its column span contains every singleton syndrome at a touched row. Mixed X/Z stabilizer generators cannot bypass this pure-sector spanning requirement: their projection to the shortened sector is still of weight at most six.

If S works, choose an independent subset of its columns spanning the same image. Its supports touch exactly the same rows and it must itself work. Thus testing independent supports is enough. Since no support through ten works, every working S of size eleven is itself independent and has no working proper subset.

## Exact replay

The C++ enumeration constructs all independent-column supports of at most the chosen limit for each of six singleton-syndrome targets, one per 14-fold row orbit. The Python driver checks the simultaneous row/column rotation directly from the matrix. Every rotated support is checked for exact syndrome, size, independence, and uniqueness.

For a selected partial support the current syndrome is the target XOR the selected columns. Choose an unsatisfied row and branch on the first selected available column of that row, excluding earlier siblings. Any valid completion must include an odd number of its available columns, so some branch represents it. Pruning a dependent column preserves every independent support, and the remaining syndrome weight must be at most three times the number of columns left, since column weight is at most three. Stop at a zero syndrome: a nonempty extension yielding it again would contradict independence. This gives complete witness lists.

For each representative row start with every witness. If touched singleton j is not in the current span, branch by adjoining one enumerated witness for j that fits the size budget. Prune dependent unions. An independently feasible final set can be rotated so some touched row is a representative. Each wanted singleton has an independent witness contained within the feasible set. Thus all these closure steps have a branch staying inside it until a feasible subset is found. For the eleven cutoff that subset is the full set, by the no-ten result; retaining all successes therefore completely enumerates the eleven-site orbits. This logic is why the all-solutions flag is used for eleven here, not claimed to exhaust all larger supersets.

The ten cutoff produces singleton witness counts 247,254,280,289,270,299 in the X sector and 299,280,289,270,254,247 in Z, with no success among 1654 and 1652 distinct closure supports, respectively. In the eleven run the all-solutions search finds one rotation class in each sector. Binary elimination verifies (n=185,k=28) and weight at most six after either choice. An independent syndrome collision search finds a weight-five logical in one sector and no shorter logical in either; the opposite sector has no logical through weight six in either example.

## Commands

From this directory fetch the pinned 196-qubit input described in the parent note or pass it as `--input` (checked against the recorded SHA-256). The original parent replay supplies the low-stabilizer premise. The finite enumeration needs Python 3.10+ and a C++17 compiler.

    python reproduce.py --limit 10
    python reproduce.py --limit 11 --all
    python shorten_controls.py

Compare the three outputs with receipt-10.json, receipt-11-all.json and shortened-11.json, respectively (the control script reads receipt-11-all.json). No circuit threshold or larger-shortening distance bound is claimed.
