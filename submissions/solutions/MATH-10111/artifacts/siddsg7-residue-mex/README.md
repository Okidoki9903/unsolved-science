# Exact residue thresholds for a proposed period of Grundy's game

Given a proposed onset \(a\ge1\) and period \(p\ge1\), the actual Grundy values through \(a+p-1\) determine the only possible periodic continuation. The test below characterizes it using one table of first attainable option nimbers. An equivalent test needs actual values through \(2a+p-2\) and an algebraic check that no tail position can have its own nimber as an option. This reduces the largest heap at which one needs to compute the actual sequence, relative to the existing sufficient window that compares \(G(n)\) and \(G(n+p)\) for \(a\le n<2a+2p\). It leaves eventual periodicity over all possible onsets and periods open. [Existing formal reduction](https://github.com/Okidoki9903/unsolved-science/blob/main/submissions/solutions/MATH-10111/artifacts/k-sandhu-grundy-game-periodicity-reduction/MATH10111.lean)

## First attainable split sums

Let \(h\) be the continuation of the prefix through \(a+p-1\) that repeats its block \(a,\ldots,a+p-1\). A split at heap \(n\) is into distinct positive \(u,v\) with sum \(n\), and its option has nimber \(h(u)\mathbin{\oplus}h(v)\), with binary XOR. Let \(M_r(x)\) denote the smallest heap sum of residue \(r\) that realizes option value \(x\) with at least one child in the periodic tail. Put absent entries at infinity. Construct this finite table as follows.

1. Pair each fixed heap \(1\le u<a\) with each representative \(a\le v<a+p\). Its first possible sum is \(u+v\).
2. Pair two different representatives in \([a,a+p-1]\). Their first possible sum is also \(u+v\).
3. Pair a representative with itself. Two equal child heaps would be illegal. Its first possible sum is \(2u+p\), reached using the distinct children \(u\) and \(u+p\).

In each case, all larger sums in the same residue are attained by adding multiples of \(p\) to one tail child. Every split with a tail child is of one of these types. For the identical-residue case, the two children can be unequal only if the sum of their nonnegative block offsets is positive, explaining the extra period in the first sum. Taking the minimum for each \((r,x)\) is therefore exact. For \(n\ge 2a-1\) there can be no split with both children below \(a\). The complete option set then consists of precisely the values with \(M_{n\bmod p}(x)\le n\).

## Finite characterization

For residue \(r\), let \(b_r\) be the first heap at least \(2a-1\) in that residue and let \(c_r=h(b_r)\). The candidate is the true Grundy sequence if and only if all three conditions hold.

- Ordinary unequal-split mex agrees with \(h(n)\) on \(a\le n<2a-1\).
- For every residue and each \(x<c_r\), \(M_r(x)\le b_r\).
- For every residue, \(M_r(c_r)=\infty\).

The second condition assures that every required smaller nimber is already present when the residue first enters the threshold range. Those options persist at each later heap in the residue. The third condition excludes the proposed nimber forever. Together these conditions enforce the mex in every heap after the given prefix. Conversely, if \(h\) is the true Grundy sequence, the finite pre-threshold checks hold and the defining mex requires both residue conditions. The recurrence determines the actual sequence uniquely from smaller heaps, which proves sufficiency.

Equivalently, check that the actual sequence agrees with the period through \(\max_r b_r=2a+p-2\), and enforce the third condition by the table. Agreement with the actual sequence through that heap supplies the first two conditions. The table can instead enforce all three conditions directly from the prefix through \(a+p-1\), requiring no generation of further actual nimbers. The known all-onset obstruction from a zero-valued heap divisible by \(p\) appears here as one way to generate a self-option. The table also detects obstructions from two different tail residues and records the earliest appearance of each option. [Zero-divisor obstruction](https://github.com/Okidoki9903/unsolved-science/pull/3539)

## Computational checks

The verifier compares the table to explicit split enumeration for 4,800 arbitrary prefixes and periodic blocks, covering 55,920 option sets. The check spans a complete cycle after every possible first appearance. The earliest recurrence disagreement agrees for every control.

For actual Grundy values, all 10,000 proposed settings with \(1\le a,p\le100\) were eliminated. Of these, 120 satisfy the shortened numerical window and are rejected by the self-option test. Twenty of these cases have a nonempty shortened window, since an onset of one leaves no comparisons beyond the seed block. For \((a,p)=(3,46)\), equality holds through heap 50. The first conflict at heap 56 is certified by the split \(5+51\), whose two child nimbers are both 2. Their XOR is the predicted value 0. For \((a,p)=(6,43)\), the split \(26+30\) likewise forces the predicted value 3 into the option set at heap 56. All 120 first failures independently agree with the direct calculation through heap 2,500.

```sh
python3 verify.py > /tmp/math-10111-replay.json
cmp results.json /tmp/math-10111-replay.json
```

For the game rule and earlier experimental work, see [Flammenkamp's computations](https://wwwhomes.uni-bielefeld.de/achim/grundy.html) and [Guy and Smith (1956)](https://doi.org/10.1017/S0305004100031509).
