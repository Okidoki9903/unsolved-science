# Exact DFA separation for a shifted common block

Fix a padding letter 0 and any nonempty word W whose first and last letters are different from 0. Let a,d ≥ 0 and Δ ≥ 1. Compare

    u = 0^a W 0^(d+Δ),       v = 0^(a+Δ) W 0^d.

Define m(Δ) to be the least positive integer that does not divide Δ. The minimum number of states in a complete deterministic finite automaton separating u and v is exactly

    min{m(Δ), a+3, d+2}.                                     (1)

The state count is independent of the contents and length of W. The start state is arbitrary, and acceptance of either one of the two strings suffices.

## Proof

For the first upper bound, let 0 cycle through m(Δ) states and let every other letter reset to state 0. Since W ends with a letter other than 0, the final states differ by Δ on that cycle. For the second bound, use a chain from state 0 to a sink after a+1 zeroes, plus a second fixed sink. On the first letter of W, send the chain state reached by the shorter prefix to the second sink. Keep both sinks fixed under every letter. The longer prefix has already reached the first sink. For the third bound, use a chain that reaches its single sink after d+1 zeroes. Reset to its start on every letter other than 0. The two suffixes then reach different states. In each construction, accept one of the two final states.

Suppose a machine has s fewer states than all three upper bounds. Then each possible cycle length of its 0-transition divides Δ, d ≥ s−1 and a ≥ s−2. If the initial 0-orbit is on a cycle by step a, the two prefixes end at the same state. They read the same W, and any 0-orbit reaches a cycle after at most s−1 steps. The two suffix lengths differ by a multiple of its cycle length. The only remaining case is a = s−2 and the initial 0-orbit has transient length s−1. Its chain and sink occupy all s states, so every suffix of at least d ≥ s−1 zeroes ends in the same sink, regardless of the state after W. No machine of size s separates the words. This proves (1).

## Sharp thresholds and reversal

For fixed W of length w and total padding P, its shifts form P+1 distinct words. Let L be lcm(1,…,k−1), A = max(0,k−3), D = k−2 and M = P−A−D, for k ≥ 2. Set q = max(0, floor(M/L)). The number of unordered shift pairs requiring at least k states is

    q(M+1) − L q(q+1)/2.

Indeed, (1) requires a ≥ A, d ≥ D and Δ a positive multiple of L. For Δ = jL there are M−jL+1 choices for a and d. The shortest two shifts requiring k states have total length w+A+D+L, and the threshold witness actually requires exactly k states. For W = 1, the first lengths for k = 2 through 8 are 2, 4, 10, 18, 68, 70 and 432.

Reversing both words interchanges a and d and replaces W with its reversal. The state requirement changes by at most one. It changes by exactly one if a ≠ d and m(Δ) ≥ min(a,d)+3. For example, 1000 and 0010 require three states, while 0001 and 0100 require two.

## Permutation automata with a unique marker

Require each letter transition to be a permutation. If some nonpadding letter occurs exactly once in W, the exact minimum is max{3,m(Δ)}. The lower bound m(Δ) comes from the 0-transition's cycles, with zero transient. On two states the permutation group is abelian, so equal letter counts force the same final state.

For m(Δ) ≥ 3, use an m(Δ)-cycle for 0 and the identity for other letters except the unique marker. Its two input states differ by Δ modulo m(Δ). Choose a marker permutation taking them to consecutive states in whichever order produces a difference other than Δ. This is possible because +1 and −1 differ modulo m(Δ). The remaining zero counts differ by Δ and cannot cancel the chosen difference. For m(Δ) = 2, use a 0-transposition and a third fixed state. At the unique marker send one input to the fixed state and the other to a transposed state. The rest of either run stays in its own 0-cycle.

Thus with W = 1, a = 0 and d ≥ 1, choosing Δ divisible by lcm(1,…,k−1) for k ≥ 3 gives an ordinary separator of size 3 and requires at least k states in the permutation model.

## Verification and relation to earlier work

Goralčík–Koubek and Demaine et al. use the eventual periodicity of finite unary transitions in general separation bounds. Demaine et al. include the four-letter example above. Robson studies permutation automata, and Nicol studies cyclic shifts of arbitrary strings. Equation (1) concerns the exact size for shifting a common block within pads of a single letter. The count and reversal gap follow from the exact size, and the permutation formula applies to the unique-marker subclass. The general worst-case order of deterministic separation remains open. [Demaine et al.](https://arxiv.org/abs/1103.4513) · [Robson](https://www.numdam.org/item/ITA_1996__30_1_81_0/) · [Nicol](https://arxiv.org/abs/2608.30928)

The C++ replay enumerates arbitrary labeled complete transition tables through four states, testing 36,480 pairs from all 32 binary cores of length at most six with nonzero endpoints. All 9,765,625 five-state binary transition tables are checked on four boundary cases. Permutation tables are tested independently through five states for the one-marker core with up to 36 pad letters. A separate loop checks the pair-count formula directly.

```sh
c++ -std=c++17 -O3 verify.cpp -o verify
./verify
```
